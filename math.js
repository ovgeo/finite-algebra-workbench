// Notation: turns the plain text that the calculator writes into properly set mathematics, in the page and in LaTeX.
{
  // Every text on the page goes through one tokenizer: letters that stand for elements, variables and operations are set in italics,
  // indices and powers as real sub- and superscripts. The article “a” is told apart from the letter a by what stands next to it.
  const LOW = '₀₁₂₃₄₅₆₇₈₉₊₋ᵢⱼₖₘₙₛₓ',
    LOWT = '0123456789+−ijkmnsx',
    UPP = '⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻ᵏⁿᵐⁱ',
    UPPT = '0123456789+−knmi';
  const AFTER =
    /^(from|to|and|is|in|of|or|repeats?|together|at|with|for|does|by|as|that|then|which|lies|holds|the|on|has|sees|are|also|under|below|above|when|if|but|cannot|can|may|must|already|never|always|fails|designates|sends|goes)$/;
  const PLAIN =
    /^(conv|neg|inv|min|max|abs|top|bot|true|false|and|or|not|the|id|sup|inf|gcd|lcm|succ|dia|box|imp|star|mod)$/;
  const rising = (w) => /^([a-g]{2,}|[x-z]{2,})$/.test(w) && [...w].every((c, i) => !i || w[i - 1] < c);
  function math(s, label) {
    const T = [];
    s = String(s);
    let buf = '';
    const flush = () => {
        if (buf) T.push(['t', buf]);
        buf = '';
      },
      put = (k, v, raw) => {
        flush();
        T.push([k, v, raw ?? v]);
      };
    const n = s.length;
    let i = 0,
      deep = 0,
      set = 0;
    const idx = () => {
      let m = /^[₀₁₂₃₄₅₆₇₈₉₊₋ᵢⱼₖₘₙₛₓ]+(,[₀₁₂₃₄₅₆₇₈₉]+)*/.exec(s.slice(i, i + 12));
      if (m) {
        put('d', [...m[0]].map((c) => (c === ',' ? c : LOWT[LOW.indexOf(c)])).join(''), m[0]);
        i += m[0].length;
      }
      m = /^[⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻ᵏⁿᵐⁱ]+/.exec(s.slice(i, i + 12));
      if (m) {
        put('u', [...m[0]].map((c) => UPPT[UPP.indexOf(c)]).join(''), m[0]);
        i += m[0].length;
      }
    };
    while (i < n) {
      const c = s[i],
        p = i ? s[i - 1] : '';
      if (LOW.includes(c) || UPP.includes(c)) {
        idx();
        continue;
      }
      if (c === '^' && i) {
        const m = /^\^(\d+|\[k\])/.exec(s.slice(i, i + 9));
        if (m && /[^\s^]/.test(p)) {
          put('u', m[1], m[0]);
          i += m[0].length;
          continue;
        }
      }
      if (c === '⊨' && s.slice(i - 3, i) === 'Alg') {
        put('d', '⊨');
        i++;
        continue;
      }
      if (/[{(⟨[]/.test(c)) deep++;
      if (/[})⟩\]]/.test(c)) deep = Math.max(0, deep - 1);
      if (c === '{') set++;
      if (c === '}') set = Math.max(0, set - 1);
      if (/[α-ωφ]/.test(c)) {
        put('v', c);
        i++;
        continue;
      }
      // a little room after a comma inside brackets and around an operation that is written without spaces
      if (!label && i && i < n - 1 && /\S/.test(p) && /\S/.test(s[i + 1])) {
        if (c === ',' && deep > 0 && !/^,\d{3}(?!\d)/.test(s.slice(i))) {
          put('c', c);
          i++;
          continue;
        }
        if (/[∨∧→↦=≤≥≠⊨⇒⊕×∘]/.test(c)) {
          put('o', c);
          i++;
          continue;
        }
      }
      if (!/[A-Za-z]/.test(c)) {
        buf += c;
        i++;
        continue;
      }
      const w = /^[A-Za-zÀ-ɏ]+/.exec(s.slice(i))[0],
        q = s[i + w.length] || '',
        rest = s.slice(i + w.length);
      const stick =
        /[0-9A-Za-zÀ-ɏ’'\\_.]/.test(p) &&
        !(/\d/.test(p) && /[₀-₉]/.test(p)) &&
        !(p === '.' && !/\w\.$/.test(s.slice(0, i)));
      let v = false;
      if (w.length === 1) {
        v = /[a-ză]/.test(w) || (w === 'D' && /^( |$|\)|,|\.($| [^A-Z]))/.test(rest) && /(^|[ (])$/.test(p));
        if (stick && !(/\d/.test(p) && label)) v = false;
        if (/^\.[a-z]\b/.test(rest) || (w === 'a' && /^ \.[a-z]/.test(rest))) v = false;
        if (v && w === 'a' && /^ /.test(rest) && !/[=≠≤≥↑↓∨∧·×⊕→↦({∇¬◇□+]\s?$/.test(s.slice(0, i))) {
          const m = /^ ([A-Za-zÀ-ɏ]+|\S)/.exec(rest);
          if (
            m &&
            (/^[A-Z]/.test(m[1]) ||
              /^\d$/.test(m[1]) ||
              (m[1].length > 1 && !AFTER.test(m[1])) ||
              /^ [a-z]-/.test(rest))
          )
            v = false;
        }
        if (w === 'D' && !v) v = false;
      } else
        v =
          !stick &&
          !PLAIN.test(w) &&
          (label || set > 0
            ? /^[a-ză]{2,8}$/.test(w)
            : deep > 0
              ? rising(w)
              : (rising(w) && !/^(be|ad)$/.test(w)) || math.words.has(w));
      if (v) {
        put('v', w);
        i += w.length;
        const m = /^(\d{1,3})(?![\w.·])/.exec(s.slice(i));
        if (m) {
          put('d', m[1]);
          i += m[1].length;
        }
        continue;
      }
      // a letter with a plain number, such as p1
      const m = /^([a-z])(\d{1,3})(?![A-Za-z\d])/.exec(s.slice(i));
      if (m && !stick) {
        put('v', m[1]);
        put('d', m[2]);
        i += m[0].length;
        continue;
      }
      buf += w;
      i += w.length;
    }
    flush();
    return T;
  }
  math.words = new Set(); // labels of the loaded algebras that are longer than one letter

  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => '&#' + c.charCodeAt(0) + ';');
  // inside an index the letters i, j, k and n are variables, while the m of Algₘ and the s of ×ₛ are names
  const index = (v, raw) => [...v].map((c, i) => (/[ijkn]/.test(c) ? ['v', c] : ['t', c]));
  const htmlOf = (T) =>
    T.map(([k, v, raw]) =>
      k === 't'
        ? esc(v)
        : k === 'v'
          ? `<var>${esc(v)}</var>`
          : k === 'c' || k === 'o'
            ? `<span class="m${k}">${esc(v)}</span>`
            : `<${k === 'd' ? 'sub' : 'sup'} data-raw="${esc(raw)}">${index(v)
                .map(([a, c]) => (a === 'v' ? `<var>${c}</var>` : esc(c)))
                .join('')}</${k === 'd' ? 'sub' : 'sup'}>`,
    ).join('');
  const svgOf = (T) => {
    let y = 0;
    return T.map(([k, v]) => {
      const w = k === 'd' ? 3.5 : k === 'u' ? -5 : 0,
        dy = w - y;
      y = w;
      const at = (dy ? ` dy="${dy}"` : '') + (w ? ' font-size=".74em"' : '');
      return k === 'v' ? `<tspan class="v"${at}>${esc(v)}</tspan>` : at ? `<tspan${at}>${esc(v)}</tspan>` : esc(v);
    }).join('');
  };
  const SKIP = 'script,style,textarea,select,option,input,code,pre,var,sub,sup,title,[data-plain]',
    LABEL = '.op,.vals,#g-ops,svg,[data-label]';
  function typeset(roots) {
    const todo = [];
    for (const r of roots) {
      const L = [];
      if (r.nodeType === 3) L.push(r);
      else if (r.nodeType === 1 && !r.matches(SKIP)) {
        const w = document.createTreeWalker(r, 4);
        while (w.nextNode()) L.push(w.currentNode);
      }
      for (const t of L) {
        const p = t.parentElement,
          s = t.data;
        if (!p || !/\S/.test(s) || p.closest(SKIP)) continue;
        const T = math(s, !!p.closest(LABEL));
        if (T.every((x) => x[0] === 't')) continue;
        const svg = p.namespaceURI.endsWith('svg');
        todo.push([t, T, svg, !svg && T.length > 1 && /flex|grid/.test(getComputedStyle(p).display)]);
      }
    }
    for (const [t, T, svg, box] of todo) {
      if (!t.parentNode) continue;
      const h = document.createElement('template');
      if (svg) h.innerHTML = `<svg>${svgOf(T)}</svg>`;
      else h.innerHTML = box ? `<span>${htmlOf(T)}</span>` : htmlOf(T);
      t.replaceWith(...(svg ? h.content.firstChild : h.content).childNodes);
    }
  }
  // everything that is written into this element later is set before it is shown
  function watch(root) {
    typeset([root]);
    const o = new MutationObserver((l) => {
      const N = new Set();
      for (const m of l) for (const x of m.addedNodes) if (x.isConnected) N.add(x);
      typeset(N);
      o.takeRecords();
    });
    o.observe(root, { childList: true, subtree: true });
    // copied text keeps the plain signs, so that it can be pasted into any box
    document.addEventListener('copy', (e) => {
      const s = getSelection();
      if (!s.rangeCount || s.isCollapsed || /^(INPUT|TEXTAREA)$/.test((document.activeElement || {}).tagName)) return;
      const B = [];
      for (const x of root.querySelectorAll('sub[data-raw],sup[data-raw]'))
        if (s.containsNode(x, true)) B.push([x, x.innerHTML]);
      if (!B.length) return;
      for (const [x] of B) x.textContent = x.dataset.raw;
      const t = s.toString();
      for (const [x, h] of B) x.innerHTML = h;
      e.clipboardData.setData('text/plain', t);
      e.preventDefault();
    });
    return o;
  }
  const api = { math, htmlOf, svgOf, typeset, watch, rising };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else window.NOTATION = api;
}
