// Equational logic: parser, prover (unfailing completion), an independent proof checker, and a finite model finder.
function eqlogic() {
  let tick = () => {};
  const now = () => Date.now();
  /* ---------- syntax ---------- */
  const DIG = '₀₁₂₃₄₅₆₇₈₉';
  const LEVEL = {
      '·': 5,
      '∘': 5,
      ';': 5,
      '⊗': 5,
      '/': 5,
      '\\': 5,
      '+': 4,
      '−': 4,
      '⊕': 4,
      '∧': 3,
      '∨': 2,
      '→': 1,
      '↔': 1,
    },
    PRE = ['¬', '−', '◇', '□'],
    POST = ['⁻¹', '′'];
  const norm = (s) =>
    s
      .replace(/<=>|<->/g, '↔')
      .replace(/=>/g, '⇒')
      .replace(/->/g, '→')
      .replace(/<=|=</g, '≤')
      .replace(/\^-1|\^\(-1\)/g, '⁻¹')
      .replace(/\/\\/g, '∧')
      .replace(/\\\//g, '∨')
      .replace(/&/g, '∧')
      .replace(/\|/g, '∨')
      .replace(/\*/g, '·')
      .replace(/~/g, '¬')
      .replace(/<>/g, '◇')
      .replace(/\[\]/g, '□')
      .replace(/['’]/g, '′')
      .replace(/-/g, '−')
      .replace(/≈/g, '=')
      .replace(/⋅/g, '·');
  const isVar = (s) => /^[t-z][0-9₀-₉]*$/.test(s);
  // plain terms: {v:'x'} or {o:'·',a:[…]}
  function parser(src, sig, mul = false, free = false) {
    const s = src;
    let i = 0;
    const ws = () => {
        while (/\s/.test(s[i] || '')) i++;
      },
      at = (t) => {
        ws();
        return s.startsWith(t, i);
      },
      err = (m) => {
        throw new Error(m + ` in “${src.trim()}”.`);
      };
    const use = (o, n) => {
      if (sig.has(o) && sig.get(o) !== n) err(`${o} is used with ${sig.get(o)} and with ${n} arguments`);
      sig.set(o, n);
    };
    // xy, x(y·z) and e x are products when the axioms use ·; c₀ x and conv x apply an operation
    const START = /^[A-Za-zÀ-ɏͰ-Ͽ0-9(]/;
    const atom = () => {
      let t = factor();
      for (;;) {
        ws();
        if (!mul || !START.test(s.slice(i))) return t;
        const b = factor();
        use('·', 2);
        t = { o: '·', a: [t, b] };
      }
    };
    const factor = () => {
      ws();
      for (const u of PRE)
        if (at(u)) {
          i += u.length;
          const a = factor();
          const o = u === '−' ? 'neg' : u;
          use(o, 1);
          return { o, a: [a] };
        }
      let t;
      if (at('(')) {
        i++;
        t = expr(0);
        if (!at(')')) err('A closing bracket is missing');
        i++;
      } else {
        const m = /^[A-Za-zÀ-ɏͰ-Ͽ][A-Za-z0-9_₀-₉]*|^[0-9]+/.exec(s.slice(i));
        if (!m)
          err(
            i >= s.length
              ? 'Something is missing at the end'
              : s[i] === '\\' && /^\\[A-Za-z]{2,}/.test(s.slice(i))
                ? `This page does not read the LaTeX command ${/^\\[A-Za-z]+/.exec(s.slice(i))[0]}`
                : s[i] === '^'
                  ? 'Powers are not read. Write them out, such as x·x'
                  : `Cannot read “${s.slice(i, i + 6)}”`,
          );
        let nm = m[0];
        // a run of letters that is no known name: in the axioms only variables, e and known constants are split into a product, elsewhere any letters
        if (
          /^([a-z][0-9₀-₉]*){2,}$/.test(nm) &&
          !sig.has(nm) &&
          s[i + nm.length] !== '(' &&
          !/^(inv|neg|conv)$/.test(nm)
        ) {
          const one = nm.match(/[a-z][0-9₀-₉]*/g),
            known = one.every((x) => isVar(x) || x === 'e' || sig.get(x) === 0);
          if (known || free || one.every(isVar)) {
            if (mul) nm = one[0];
            else if (one.every(isVar)) err(`Write an operation between the variables of “${nm}”`);
          }
        }
        i += nm.length;
        if (/^[cd][0-9]+$/.test(nm)) nm = nm.replace(/[0-9]/g, (d) => DIG[d]);
        if (s[i] === '(' && !isVar(nm) && !(mul && (sig.get(nm) === 0 || (nm === 'e' && !sig.has(nm))))) {
          i++;
          const a = [expr(0)];
          while (at(',')) {
            i++;
            a.push(expr(0));
          }
          if (!at(')')) err('A closing bracket is missing');
          i++;
          use(nm, a.length);
          t = { o: nm, a };
        } else if (isVar(nm)) t = { v: nm };
        else {
          ws();
          const next = /^[A-Za-zÀ-ɏͰ-Ͽ0-9¬◇□]/.test(s.slice(i));
          if (next && !(mul && sig.get(nm) !== 1 && nm.length === 1)) {
            const a = factor();
            use(nm, 1);
            return { o: nm, a: [a] };
          }
          use(nm, 0);
          t = { o: nm, a: [] };
        }
      }
      for (let go = true; go;) {
        go = false;
        for (const p of POST)
          if (s.startsWith(p, i)) {
            i += p.length;
            use(p, 1);
            t = { o: p, a: [t] };
            go = true;
          }
      }
      return t;
    };
    const inf = () => {
      ws();
      for (const o of Object.keys(LEVEL)) if (s.startsWith(o, i)) return o;
      return null;
    };
    const expr = (min) => {
      let l = atom(),
        prev = null;
      for (;;) {
        const o = inf();
        if (!o || LEVEL[o] < min) return l;
        const L = LEVEL[o];
        if (prev && prev !== o && LEVEL[prev] === L) err(`Add brackets where ${prev} and ${o} meet`);
        i += o.length;
        const right = o === '→' || o === '↔';
        const r = expr(right ? L : L + 1);
        use(o, 2);
        l = { o, a: [l, r] };
        prev = o;
      }
    };
    const eq = () => {
      const l = expr(0);
      ws();
      if (at('≤')) {
        i++;
        const r = expr(0);
        use('∧', 2);
        return [{ o: '∧', a: [l, r] }, l];
      }
      if (!at('=')) err('An equation needs one = sign');
      i++;
      const r = expr(0);
      return [l, r];
    };
    const list = () => {
      const r = [eq()];
      while (at(',')) {
        i++;
        r.push(eq());
      }
      return r;
    };
    return {
      list,
      end: () => {
        ws();
        return i >= s.length;
      },
      at,
      skip: (k) => {
        i += k;
      },
      err,
    };
  }
  const varsOf = (t, r = []) => {
    if (t.v !== undefined) {
      if (!r.includes(t.v)) r.push(t.v);
    } else t.a.forEach((a) => varsOf(a, r));
    return r;
  };
  function parse(axText, goalText, relText = '') {
    const sig = new Map(),
      ax = [],
      mul = /·/.test(norm(axText.replace(/[%#].*$/gm, '')));
    for (const [raw, rel] of [
      ...axText.split('\n').map((l) => [l, false]),
      ...relText.split('\n').map((l) => [l, true]),
    ]) {
      const line = raw.replace(/[%#].*$/, '').trim();
      if (!line) continue;
      const p = parser(norm(line), sig, mul, rel),
        l = p.list();
      if (!p.end())
        p.err(
          p.at('⇒') || p.at('≠')
            ? 'The prover takes only equations and ≤ as axioms. For if-then conditions and ≠, use the search or “From axioms” under New. This is'
            : 'There is something left over',
        );
      for (const e of l) ax.push({ l: e[0], r: e[1], src: line });
    }
    let prem = [],
      goals = [];
    if (goalText !== null && goalText !== undefined) {
      const g = norm(goalText).trim();
      if (!g) throw new Error('Write an equation to test.');
      const p = parser(g, sig, mul, true);
      goals = p.list();
      if (p.at('⇒')) {
        p.skip(1);
        prem = goals;
        goals = p.list();
      }
      if (!p.end()) p.err('There is something left over');
    }
    for (const o of [...sig.keys()]) if (isVar(o)) throw new Error(`${o} is both a variable and an operation.`);
    return { sig, ax, prem, goals };
  }
  const show = (t, top = true) => {
    if (t.v !== undefined) return t.v;
    const { o, a } = t;
    if (!a.length) return o;
    if (a.length === 1) {
      if (POST.includes(o)) {
        const q = a[0],
          s = show(q, false);
        return (q.a && q.a.length === 1 && (PRE.includes(q.o) || q.o === 'neg' || q.o === '⁻¹') ? `(${s})` : s) + o;
      }
      const u = o === 'neg' ? '−' : o;
      if (PRE.includes(u)) return u + show(a[0], false);
      return `${o}(${show(a[0])})`;
    }
    if (a.length === 2 && LEVEL[o]) {
      const s = `${show(a[0], false)} ${o} ${show(a[1], false)}`;
      return top ? s : `(${s})`;
    }
    return `${o}(${a.map((x) => show(x)).join(', ')})`;
  };

  /* ---------- the prover ---------- */
  // goal = {l,r}, premises and goal are ground: their variables have been replaced by constants
  function prove(
    prob,
    { ms = 20000, maxKeep = 20000, strat = 0, maxSize = 0, pw = 0, dd = 0, ageN = 6, fg = 0, probe = null } = {},
  ) {
    const t0 = now();
    const names = [],
      ar = [],
      ix = new Map();
    for (const [o, n] of prob.sig) {
      ix.set(o, names.length);
      names.push(o);
      ar.push(n);
    }
    const sk = new Map(),
      goalV = [];
    for (const e of [...(prob.prem || []), ...(prob.goals || [])]) for (const t of e) varsOf(t, goalV);
    for (const v of goalV) {
      sk.set(v, names.length);
      names.push(v);
      ar.push(0);
    }
    // short names for the compound terms of the goal; they are written out again in the proof
    const defs = [],
      D0 = names.length;
    if (fg) {
      const key = (t) => (t.v !== undefined ? t.v : t.o + '(' + t.a.map(key).join() + ')'),
        seen = new Set(),
        go = (t) => {
          if (t.v !== undefined || !t.a.length) return;
          t.a.forEach(go);
          const k = key(t);
          if (seen.has(k)) return;
          seen.add(k);
          defs.push(t);
          names.push('δ' + defs.length);
          ar.push(0);
        };
      for (const e of [...(prob.prem || []), ...(prob.goals || [])]) e.forEach(go);
    }
    // Knuth–Bendix ordering: weight 1 everywhere, except that one unary symbol may get weight 0 on top of the precedence
    const F = names.length,
      un = [...Array(F).keys()].filter((f) => ar[f] === 1),
      prec = Array(F),
      wt = Array(F).fill(1);
    const cnt = Array(F).fill(0);
    const count = (t) => {
      if (t.v === undefined) {
        cnt[ix.get(t.o)]++;
        t.a.forEach(count);
      }
    };
    prob.ax.forEach((e) => {
      count(e.l);
      count(e.r);
    });
    const ord = [...Array(F).keys()].sort((a, b) => {
      const ka = ar[a] === 0 ? 0 : ar[a] === 1 ? 2 : 1,
        kb = ar[b] === 0 ? 0 : ar[b] === 1 ? 2 : 1;
      if (ka !== kb) return ka - kb;
      const sa = a >= prob.sig.size,
        sb = b >= prob.sig.size;
      if (sa !== sb) return sa ? 1 : -1;
      return strat % 2 ? cnt[a] - cnt[b] || a - b : cnt[b] - cnt[a] || a - b;
    });
    ord.forEach((f, i) => (prec[f] = i));
    if (un.length && strat < 2) wt[ord[F - 1]] = 0;
    // shared terms
    const VAR = [];
    let HB = 1 << 16,
      tab = new Array(HB).fill(null),
      tn = 0,
      ids = 0;
    const V = (i) =>
      VAR[i] ||
      (VAR[i] = {
        v: i,
        f: -1,
        a: [],
        w: 1,
        s: 1,
        id: ids++,
        g: false,
        vc: null,
        irr: -1,
        ac: null,
        acv: -1,
        nx: null,
      });
    const hsh = (f, a) => {
      let h = f + 1;
      for (let i = 0; i < a.length; i++) h = Math.imul(h, 0x9e3779b1) ^ a[i].id;
      h ^= h >>> 15;
      return h;
    };
    const mk = (f, a) => {
      const n = a.length,
        h = hsh(f, a);
      let b = h & (HB - 1);
      for (let t = tab[b]; t; t = t.nx) {
        if (t.f !== f) continue;
        const c = t.a;
        let i = 0;
        while (i < n && c[i] === a[i]) i++;
        if (i === n) return t;
      }
      let w = wt[f],
        s = 1,
        g = true;
      for (let i = 0; i < n; i++) {
        const x = a[i];
        w += x.w;
        s += x.s;
        if (!x.g) g = false;
      }
      const t = { v: -1, f, a, w, s, id: ids++, g, vc: null, irr: -1, ac: null, acv: -1, nx: tab[b] };
      tab[b] = t;
      if (++tn > HB * 1.5) {
        HB *= 4;
        const o = tab;
        tab = new Array(HB).fill(null);
        for (let x of o)
          while (x) {
            const y = x.nx,
              k = hsh(x.f, x.a) & (HB - 1);
            x.nx = tab[k];
            tab[k] = x;
            x = y;
          }
      }
      return t;
    };
    const vc = (t) => {
      if (t.vc) return t.vc;
      if (t.f < 0) {
        const r = [];
        for (let i = 0; i < t.v; i++) r.push(0);
        r.push(1);
        return (t.vc = r);
      }
      if (t.g) return (t.vc = []);
      const r = [];
      for (const x of t.a) {
        const c = vc(x);
        for (let i = 0; i < c.length; i++) r[i] = (r[i] || 0) + c[i];
      }
      for (let i = 0; i < r.length; i++) r[i] = r[i] || 0;
      return (t.vc = r);
    };
    const gt = (s, t) => {
      if (s === t || s.f < 0) return false;
      if (t.f < 0) return (vc(s)[t.v] || 0) > 0;
      if (s.w < t.w) return false;
      if (!t.g) {
        const a = vc(s),
          b = vc(t);
        for (let i = 0; i < b.length; i++) if (b[i] > (a[i] || 0)) return false;
      }
      if (s.w > t.w) return true;
      if (s.f !== t.f) return prec[s.f] > prec[t.f];
      for (let i = 0; i < s.a.length; i++) if (s.a[i] !== t.a[i]) return gt(s.a[i], t.a[i]);
      return false;
    };
    const conv = (t, m, skol) => {
      if (t.v !== undefined) {
        if (skol) return mk(sk.get(t.v), []);
        if (!m.has(t.v)) m.set(t.v, m.size);
        return V(m.get(t.v));
      }
      return mk(
        ix.get(t.o),
        t.a.map((a) => conv(a, m, skol)),
      );
    };
    let c0 = null;
    {
      const c = [...Array(F).keys()].filter((f) => ar[f] === 0).sort((a, b) => prec[a] - prec[b]);
      if (c.length) c0 = mk(c[0], []);
    }
    const match = (p, t, S) => {
      if (p.f < 0) {
        const b = S[p.v];
        if (b === undefined) {
          S[p.v] = t;
          return true;
        }
        return b === t;
      }
      if (p.f !== t.f) return false;
      if (p.g) return p === t;
      if (p.s > t.s) return false;
      for (let i = 0; i < p.a.length; i++) if (!match(p.a[i], t.a[i], S)) return false;
      return true;
    };
    const inst = (t, S) => {
      if (t.f < 0) return S[t.v] === undefined ? c0 || t : S[t.v];
      if (t.g) return t;
      return mk(
        t.f,
        t.a.map((a) => inst(a, S)),
      );
    };
    // rewriting; every step is written down as [equation, direction, path]
    const root = new Map();
    const rulesFor = (t) => {
      const m = root.get(t.f);
      if (!m) return [];
      return m;
    };
    const addR = (e, dir, ordd) => {
      const l = dir ? e.r : e.l,
        r = dir ? e.l : e.r;
      if (l.f < 0) return;
      let m = root.get(l.f);
      if (!m) root.set(l.f, (m = []));
      const kd = ordd
        ? isC({ l, r })
          ? 1
          : l.f >= 0 && ar[l.f] === 2 && l.f === r.f && three({ l, r }, l.f) === 'X'
            ? 2
            : 0
        : 0;
      m.push({ l, r, e, dir, ordd, kd, h: l.a.map((x) => x.f) });
    };
    const delR = (e) => {
      for (const f of [e.l.f, e.r.f]) {
        const m = root.get(f);
        if (m) for (let i = m.length - 1; i >= 0; i--) if (m[i].e === e) m.splice(i, 1);
      }
    };
    let epoch = 0;
    const rootStep = (t) => {
      const m = rulesFor(t);
      for (let i = 0; i < m.length; i++) {
        const q = m[i];
        if (q.l.s > t.s) continue;
        const h = q.h;
        let ok = true;
        for (let j = 0; j < h.length; j++)
          if (h[j] >= 0 && h[j] !== t.a[j].f) {
            ok = false;
            break;
          }
        if (!ok) continue;
        if ((q.kd === 1 && !gt(t.a[0], t.a[1])) || (q.kd === 2 && !gt(t.a[0], t.a[1].a[0]))) continue;
        const S = [];
        if (!match(q.l, t, S)) continue;
        const r = inst(q.r, S);
        if (q.ordd && !gt(t, r)) continue;
        return [q, r];
      }
      return null;
    };
    const nf = (t, log, path) => {
      if (t.f < 0) return t;
      for (;;) {
        if (t.irr === epoch) return t;
        if (t.a.length) {
          let a = null;
          for (let i = 0; i < t.a.length; i++) {
            const x = t.a[i];
            if (x.f < 0 || x.irr === epoch) continue;
            const y = nf(x, log, [...path, i]);
            if (y !== x) {
              a = a || t.a.slice();
              a[i] = y;
            }
          }
          if (a) t = mk(t.f, a);
          if (t.irr === epoch) return t;
        }
        const s = rootStep(t);
        if (!s) {
          t.irr = epoch;
          return t;
        }
        if (log) log.push([s[0].e.id, s[0].dir, path]);
        t = s[1];
        if (t.f < 0) return t;
      }
    };
    // associative-commutative symbols: equations that hold by AC alone are only needed in three forms
    const AC = new Set();
    let acv = 0;
    const acn = (t) => {
      if (t.f < 0 || !t.a.length) return t;
      if (t.acv === acv) return t.ac;
      let r;
      if (AC.has(t.f)) {
        const l = [];
        const go = (x) => {
          if (x.f === t.f) x.a.forEach(go);
          else l.push(acn(x));
        };
        go(t);
        l.sort((a, b) => a.id - b.id);
        r = l[l.length - 1];
        for (let i = l.length - 2; i >= 0; i--) r = mk(t.f, [l[i], r]);
      } else r = mk(t.f, t.a.map(acn));
      t.ac = r;
      t.acv = acv;
      return r;
    };
    const isC = (e) =>
      e.l.f >= 0 &&
      e.l.f === e.r.f &&
      e.l.a.length === 2 &&
      e.l.a[0].f < 0 &&
      e.l.a[1].f < 0 &&
      e.l.a[0] !== e.l.a[1] &&
      e.r.a[0] === e.l.a[1] &&
      e.r.a[1] === e.l.a[0];
    const three = (e, f) => {
      if (ar[f] !== 2) return null;
      const v = (t) => t.f < 0;
      const P = (t) =>
          t.f === f && v(t.a[0]) && t.a[1].f === f && v(t.a[1].a[0]) && v(t.a[1].a[1])
            ? [t.a[0].v, t.a[1].a[0].v, t.a[1].a[1].v]
            : null,
        Q = (t) =>
          t.f === f && v(t.a[1]) && t.a[0].f === f && v(t.a[0].a[0]) && v(t.a[0].a[1])
            ? [t.a[0].a[0].v, t.a[0].a[1].v, t.a[1].v]
            : null;
      const d = (a) => a && new Set(a).size === 3;
      const a = Q(e.l),
        b = P(e.r);
      if (d(a) && b && a.join() === b.join()) return 'A';
      const a2 = Q(e.r),
        b2 = P(e.l);
      if (d(a2) && b2 && a2.join() === b2.join()) return 'A';
      const p = P(e.l),
        q = P(e.r);
      if (d(p) && q && p[0] === q[1] && p[1] === q[0] && p[2] === q[2]) return 'X';
      return null;
    };
    const have = new Map();
    const note = (e) => {
      let f = null,
        k = null;
      if (isC(e)) {
        f = e.l.f;
        k = 'C';
      } else if (e.l.f >= 0 && e.l.f === e.r.f && ar[e.l.f] === 2) {
        k = three(e, e.l.f);
        f = e.l.f;
      }
      if (!k) return;
      const s = have.get(f) || new Set();
      s.add(k);
      have.set(f, s);
      if (s.size === 3 && !AC.has(f)) {
        AC.add(f);
        acv++;
      }
    };
    const acRed = (l, r) => {
      if (!AC.size || acn(l) !== acn(r)) return false;
      const e = { l, r };
      return !(isC(e) || (l.f >= 0 && three(e, l.f)));
    };
    // equations
    const E = [],
      active = [],
      loose = [];
    const heap = [];
    let seq = 0,
      dropped = false,
      kept = 0,
      gen = 0;
    const less = (a, b) => a.p < b.p || (a.p === b.p && a.q < b.q);
    const push = (x) => {
      x.q = seq++;
      let i = heap.length;
      heap.push(x);
      while (i) {
        const p = (i - 1) >> 1;
        if (!less(heap[i], heap[p])) break;
        [heap[i], heap[p]] = [heap[p], heap[i]];
        i = p;
      }
    };
    const pop = () => {
      const r = heap[0],
        l = heap.pop();
      if (heap.length) {
        heap[0] = l;
        let i = 0;
        for (;;) {
          let c = 2 * i + 1;
          if (c >= heap.length) break;
          if (c + 1 < heap.length && less(heap[c + 1], heap[c])) c++;
          if (!less(heap[c], heap[i])) break;
          [heap[i], heap[c]] = [heap[c], heap[i]];
          i = c;
        }
      }
      return r;
    };
    const nvar = (l, r) => {
      const a = vc(l),
        b = vc(r);
      let n = 0;
      for (let i = 0; i < Math.max(a.length, b.length); i++) if ((a[i] || 0) + (b[i] || 0) > 0) n++;
      return n;
    };
    const dep = (t) => {
      if (t.dp) return t.dp;
      let d = 0;
      for (const x of t.a) {
        const k = dep(x);
        if (k > d) d = k;
      }
      return (t.dp = d + 1);
    };
    const pri =
      pw === 0
        ? (l, r) => l.s + r.s
        : pw === 1
          ? (l, r) => (gt(l, r) ? 2 * l.s + r.s : gt(r, l) ? 2 * r.s + l.s : 2 * (l.s + r.s))
          : pw === 2
            ? (l, r) => 4 * Math.max(l.s, r.s) + Math.min(l.s, r.s)
            : pw === 3
              ? (l, r) => l.s + r.s + 2 * nvar(l, r)
              : (l, r) => 2 * (l.s + r.s) + dep(l) + dep(r);
    // variants up to associativity and commutativity: a cheap key, equal for most of them
    const blind = (t) => {
      if (t.f < 0) return '*';
      if (t.bk && t.bv === acv) return t.bk;
      let l = t.a.map(blind);
      if (AC.has(t.f)) {
        l = [];
        const go = (x) => {
          if (x.f === t.f) x.a.forEach(go);
          else l.push(blind(x));
        };
        go(t);
        l.sort();
      }
      t.bv = acv;
      return (t.bk = names[t.f] + '(' + l.join() + ')');
    };
    const seenK = new Set();
    const akey = (l, r) => {
      const num = new Map();
      const lay = (t) => {
        if (t.f < 0) {
          if (!num.has(t.v)) num.set(t.v, num.size);
          return;
        }
        let c = t.a;
        if (AC.has(t.f)) {
          c = [];
          const go = (x) => {
            if (x.f === t.f) x.a.forEach(go);
            else c.push(x);
          };
          go(t);
          const occn = (x) => (x.f < 0 ? -(cntv[x.v] || 0) : 0);
          c.sort((a, b) => {
            const p = blind(a),
              q = blind(b);
            return p < q ? -1 : p > q ? 1 : occn(a) - occn(b) || 0;
          });
        }
        c.forEach(lay);
      };
      const cntv = [];
      const add = (t) => {
        const v = vc(t);
        for (let i = 0; i < v.length; i++) cntv[i] = (cntv[i] || 0) + v[i];
      };
      add(l);
      add(r);
      const bl = blind(l),
        br = blind(r);
      if (bl > br || (bl === br && l.s > r.s)) [l, r] = [r, l];
      lay(l);
      lay(r);
      const w = (t) => {
        if (t.f < 0) return 'v' + num.get(t.v);
        let c = t.a;
        if (AC.has(t.f)) {
          c = [];
          const go = (x) => {
            if (x.f === t.f) x.a.forEach(go);
            else c.push(x);
          };
          go(t);
          return names[t.f] + '(' + c.map(w).sort().join() + ')';
        }
        return names[t.f] + '(' + c.map(w).join() + ')';
      };
      return w(l) + '=' + w(r);
    };
    const old = [];
    let op = 0; // the oldest waiting equation gets its turn too
    const wait = (l, r, why, la, lb, boost = 0) => {
      const x = { l, r, why, la, lb, p: pri(l, r) - boost, done: false };
      push(x);
      old.push(x);
    };
    const renum = (...ts) => {
      const m = [];
      let k = 0;
      const go = (t) => {
        if (t.f < 0) {
          if (m[t.v] === undefined) m[t.v] = V(k++);
          return m[t.v];
        }
        if (t.g) return t;
        return mk(t.f, t.a.map(go));
      };
      const out = ts.map(go);
      out.map = m;
      out.go = go;
      return out;
    };
    prob.ax.forEach((e, i) => {
      const m = new Map();
      wait(conv(e.l, m), conv(e.r, m), { t: 'ax', i }, [], [], 1000);
    });
    (prob.prem || []).forEach((e, i) =>
      wait(conv(e[0], null, true), conv(e[1], null, true), { t: 'pr', i }, [], [], 1000),
    );
    defs.forEach((t, i) => wait(conv(t, null, true), mk(D0 + i, []), { t: 'df', i }, [], [], 1000));
    const goals = (prob.goals || []).map((g) => {
      const l = conv(g[0], null, true),
        r = conv(g[1], null, true);
      return { l, r, L: l, R: r, la: [], lb: [], done: l === r };
    });
    // unification of a left side (variables 0…) with a subterm of another equation (variables shifted by OFF)
    const OFF = 1000;
    const shift = (t) => (t.f < 0 ? V(t.v + OFF) : t.g ? t : mk(t.f, t.a.map(shift)));
    const walk = (t, S) => {
        while (t.f < 0 && S[t.v] !== undefined) t = S[t.v];
        return t;
      },
      occ = (v, t, S) => {
        t = walk(t, S);
        if (t === v) return true;
        if (t.f < 0 || t.g) return false;
        return t.a.some((x) => occ(v, x, S));
      };
    const unify = (s, t, S) => {
      s = walk(s, S);
      t = walk(t, S);
      if (s === t) return true;
      if (s.f < 0) {
        if (occ(s, t, S)) return false;
        S[s.v] = t;
        return true;
      }
      if (t.f < 0) {
        if (occ(t, s, S)) return false;
        S[t.v] = s;
        return true;
      }
      if (s.f !== t.f || (s.g && t.g)) return false;
      for (let i = 0; i < s.a.length; i++) if (!unify(s.a[i], t.a[i], S)) return false;
      return true;
    };
    const full = (t, S) => {
      t = walk(t, S);
      if (t.f < 0 || t.g) return t;
      return mk(
        t.f,
        t.a.map((x) => full(x, S)),
      );
    };
    const at = (t, p) => {
        for (const i of p) t = t.a[i];
        return t;
      },
      put = (t, p, x, k = 0) => {
        if (k === p.length) return x;
        const a = t.a.slice();
        a[p[k]] = put(a[p[k]], p, x, k + 1);
        return mk(t.f, a);
      };
    // overlap of from (direction df) into to (direction dt) at path p
    const overlap = (from, df, to, dt, p) => {
      const l1 = df ? from.r : from.l,
        r1 = df ? from.l : from.r,
        l2 = dt ? to.R : to.L,
        r2 = dt ? to.L : to.R,
        S = [];
      if (!unify(l1, at(l2, p), S)) return null;
      const u = full(l2, S),
        x = full(r1, S),
        b = full(r2, S);
      return renum(put(u, p, x), b, u);
    };
    const paths = (t) => {
      const r = [];
      const go = (x, p) => {
        if (x.f < 0) return;
        r.push(p);
        x.a.forEach((y, i) => go(y, [...p, i]));
      };
      go(t, []);
      return r;
    };
    const sup = (from, to) => {
      for (const df of from.or ? [0] : [0, 1]) {
        const l1 = df ? from.r : from.l;
        if (l1.f < 0) continue;
        for (const dt of to.or ? [0] : [0, 1]) {
          const l2 = dt ? to.r : to.l;
          for (const p of dt ? to.pr : to.pl) {
            const u = at(l2, p);
            if (u.f !== l1.f) continue;
            if (!p.length && ((from === to && df === dt) || (from !== to && from.id < to.id))) continue;
            const S = [];
            if (!unify(l1, at(dt ? to.R : to.L, p), S)) continue;
            if (!from.or) {
              const [ls, rs] = renum(full(l1, S), full(df ? from.l : from.r, S));
              if (ls === rs || gt(rs, ls)) continue;
            }
            if (!to.or) {
              const [t1, b1] = renum(full(dt ? to.R : to.L, S), full(dt ? to.L : to.R, S));
              if (t1 === b1 || gt(b1, t1)) continue;
            }
            const [a, b] = renum(full(put(dt ? to.R : to.L, p, df ? from.l : from.r), S), full(dt ? to.L : to.R, S));
            gen++;
            const la = [],
              lb = [];
            const x = nf(a, la, []),
              y = nf(b, lb, []);
            if (x === y || acRed(x, y)) continue;
            if (maxSize && x.s + y.s > maxSize) {
              dropped = true;
              continue;
            }
            if (heap.length > 400000) {
              dropped = true;
              continue;
            }
            if (dd && AC.size) {
              const k = akey(x, y);
              if (seenK.has(k)) {
                dropped = true;
                continue;
              }
              seenK.add(k);
            }
            wait(x, y, { t: 'cp', a: from.id, da: df, b: to.id, db: dt, p }, la, lb);
          }
        }
      }
    };
    const subsumed = (s, t) => {
      for (;;) {
        for (const e of loose) {
          let S = [];
          if (match(e.l, s, S) && match(e.r, t, S)) return true;
          S = [];
          if (match(e.l, t, S) && match(e.r, s, S)) return true;
        }
        if (s.f < 0 || t.f < 0 || s.f !== t.f) return false;
        let k = -1;
        for (let i = 0; i < s.a.length; i++)
          if (s.a[i] !== t.a[i]) {
            if (k >= 0) return false;
            k = i;
          }
        if (k < 0) return true;
        s = s.a[k];
        t = t.a[k];
      }
    };
    const red1 = (t, e) => {
      const go = (x) => {
        if (x.f < 0 || x.s < e.ms) return false;
        for (const d of e.or ? [0] : [0, 1]) {
          const l = d ? e.r : e.l,
            r = d ? e.l : e.r;
          if (l.f !== x.f) continue;
          const S = [];
          if (match(l, x, S) && (e.or || gt(x, inst(r, S)))) return true;
        }
        return x.a.some(go);
      };
      return go(t);
    };
    const enter = (l, r, why, la, lb) => {
      let flip = false,
        or = false;
      if (gt(l, r)) or = true;
      else if (gt(r, l)) {
        or = true;
        flip = true;
      }
      if (flip) [l, r] = [r, l];
      [l, r] = renum(l, r);
      const e = { id: E.length, l, r, or, why, la, lb, flip, ms: or ? l.s : Math.min(l.s, r.s) };
      E.push(e);
      return e;
    };
    const install = (e) => {
      e.L = shift(e.l);
      e.R = shift(e.r);
      e.pl = paths(e.l);
      e.pr = e.or ? [] : paths(e.r);
      active.push(e);
      if (e.or) addR(e, 0, false);
      else {
        addR(e, 0, true);
        addR(e, 1, true);
        loose.push(e);
      }
      note(e);
    };
    const remove = (e) => {
      active.splice(active.indexOf(e), 1);
      const k = loose.indexOf(e);
      if (k >= 0) loose.splice(k, 1);
      delR(e);
    };
    const goalStep = () => {
      let all = true;
      for (const g of goals) {
        if (g.done) continue;
        g.l = nf(g.l, g.la, []);
        g.r = nf(g.r, g.lb, []);
        if (g.l === g.r) {
          g.done = true;
          continue;
        }
        for (const e of loose) {
          for (const d of [0, 1]) {
            const S = [];
            if (match(d ? e.r : e.l, g.l, S) && match(d ? e.l : e.r, g.r, S)) {
              g.la.push([e.id, d, [], S.map((x) => x)]);
              g.l = g.r;
              g.done = true;
              break;
            }
          }
          if (g.done) break;
        }
        if (!g.done) all = false;
      }
      return all;
    };
    const skt = (t) => (t.v !== undefined ? { o: t.v, a: [], sk: true } : { o: t.o, a: t.a.map(skt) });
    const out = (t) =>
      t.f < 0
        ? { v: 'v' + t.v }
        : t.f >= D0
          ? skt(defs[t.f - D0])
          : t.f >= prob.sig.size
            ? { o: names[t.f], a: [], sk: true }
            : { o: names[t.f], a: t.a.map(out) };
    let nextProbe = 6;
    const api = {
      nfTerm: (t) => nf(t, null, []),
      mk,
      c: (n) => mk(ix.has(n) ? ix.get(n) : sk.get(n), []),
      ixOf: ix,
      outT: (t) => out(t),
    };
    let turn = 0,
      status = goalStep() && goals.length ? 'proved' : null;
    while (!status) {
      if (now() - t0 > ms) {
        status = 'time';
        break;
      }
      if ((turn & 15) === 0) tick({ kept, waiting: heap.length, gen });
      let x = null;
      if (turn % ageN === ageN - 1) {
        while (op < old.length && old[op].done) op++;
        if (op < old.length) x = old[op];
      }
      while (!x && heap.length) {
        const y = pop();
        if (!y.done) x = y;
      }
      turn++;
      if (op > 5000 && op * 2 > old.length) {
        old.splice(0, op);
        op = 0;
      }
      if (!x) {
        status = dropped ? 'dropped' : 'complete';
        break;
      }
      x.done = true;
      const l = nf(x.l, x.la, []),
        r = nf(x.r, x.lb, []);
      if (l === r || acRed(l, r) || subsumed(l, r)) continue;
      const e = enter(l, r, x.why, x.la, x.lb);
      kept++;
      // simplify what is there with the new equation
      epoch++;
      const move = [];
      for (const a of active.slice()) {
        if (red1(a.l, e) || (!a.or && red1(a.r, e))) {
          remove(a);
          move.push(a);
        } else if (a.or && red1(a.r, e)) {
          move.push(a);
        }
      }
      install(e);
      epoch++;
      for (const a of move) {
        if (active.includes(a)) {
          const lb = [],
            rr = nf(a.r, lb, []);
          remove(a);
          const n = enter(a.l, rr, { t: 'sim', p: a.id }, [], lb);
          install(n);
          epoch++;
        } else {
          const la = [],
            lb = [],
            p = nf(a.l, la, []),
            q = nf(a.r, lb, []);
          if (p !== q && !acRed(p, q)) wait(p, q, { t: 'sim', p: a.id }, la, lb, 4);
        }
      }
      if (goals.length && goalStep()) {
        status = 'proved';
        break;
      }
      if (kept >= maxKeep) {
        status = 'limit';
        break;
      }
      if (probe && kept >= nextProbe) {
        nextProbe = Math.ceil(kept * 1.35) + 4;
        if (probe(api)) {
          status = 'stopped';
          break;
        }
      }
      if (active.includes(e)) {
        for (const a of active.slice()) {
          sup(e, a);
          if (a !== e) sup(a, e);
          if (now() - t0 > ms) break;
        }
      }
    }
    // write out terms with the original names
    const res = { status, kept, gen, waiting: heap.length, ms: now() - t0 };
    if (status === 'complete') {
      res.wt = {};
      res.prec = {};
      names.forEach((n, f) => {
        if (f < D0) {
          res.wt[n] = wt[f];
          res.prec[n] = prec[f];
        }
      });
    }
    if (status === 'proved') {
      // collect the lemmas that are used, then replay each as a chain of terms
      const need = new Set();
      const dep = (e) => {
        const w = e.why,
          r = [...e.la, ...e.lb].map((s) => s[0]);
        if (w.t === 'cp') r.push(w.a, w.b);
        if (w.t === 'sim') r.push(w.p);
        return r;
      };
      const stack = goals.flatMap((g) => [...g.la, ...g.lb].map((s) => s[0]));
      while (stack.length) {
        const i = stack.pop();
        if (need.has(i)) continue;
        need.add(i);
        stack.push(...dep(E[i]));
      }
      const replay = (t, log) => {
        const T = [t],
          by = [];
        for (const [id, d, p, S0] of log) {
          const e = E[id],
            l = d ? e.r : e.l,
            r = d ? e.l : e.r,
            x = at(t, p),
            S = [];
          if (!match(l, x, S)) throw new Error('replay');
          let y = S0 ? inst(r, S0) : inst(r, S);
          t = put(t, p, y);
          T.push(t);
          by.push(id);
        }
        return { T, by };
      };
      const chain = (e) => {
        const w = e.why;
        let a, b, mid, mby;
        if (w.t === 'cp') {
          const c = overlap(E[w.a], w.da, E[w.b], w.db, w.p);
          a = c[0];
          b = c[1];
          mid = [c[2]];
          mby = [w.a, w.b];
        } else if (w.t === 'sim') {
          a = E[w.p].l;
          b = E[w.p].r;
          mid = [];
          mby = [w.p];
        } else {
          const s = w.t === 'ax' ? prob.ax[w.i] : null;
          if (s) {
            const m = new Map();
            a = conv(s.l, m);
            b = conv(s.r, m);
          } else if (w.t === 'df') {
            a = conv(defs[w.i], null, true);
            b = mk(D0 + w.i, []);
          } else {
            a = conv(prob.prem[w.i][0], null, true);
            b = conv(prob.prem[w.i][1], null, true);
          }
          mid = [];
          mby = [(w.t === 'ax' ? 'A' : w.t === 'df' ? 'D' : 'P') + w.i];
        }
        const x = replay(a, e.la),
          y = replay(b, e.lb);
        let T = [...x.T.slice().reverse(), ...mid, ...y.T],
          by = [...x.by.slice().reverse(), ...mby, ...y.by];
        if (e.flip) {
          T.reverse();
          by.reverse();
        }
        const q = renum(T[0], T[T.length - 1]);
        return { T: T.map((t) => q.go(t)), by };
      };
      const sm = (a, b) =>
          a.v !== undefined || b.v !== undefined
            ? a.v === b.v
            : a.o === b.o && a.a.length === b.a.length && a.a.every((x, i) => sm(x, b.a[i])),
        tidy = (c) => {
          const T = [c.T[0]],
            by = [];
          for (let i = 0; i < c.by.length; i++)
            if (!sm(c.T[i + 1], T[T.length - 1])) {
              T.push(c.T[i + 1]);
              by.push(c.by[i]);
            }
          return { ...c, T, by };
        };
      let list = [...need]
        .sort((a, b) => a - b)
        .map((i) => {
          const e = E[i],
            c = chain(e);
          return tidy({ id: i, l: out(e.l), r: out(e.r), T: c.T.map(out), by: c.by });
        })
        .filter((m) => !sm(m.l, m.r));
      const gl = goals.map((g) => {
        const x = replay(g.L, g.la),
          y = replay(g.R, g.lb);
        return tidy({
          l: out(g.L),
          r: out(g.R),
          T: [...x.T, ...y.T.slice().reverse().slice(1)].map(out),
          by: [...x.by, ...y.by.slice().reverse()],
        });
      });
      {
        const used = new Set(),
          byId = new Map(list.map((m) => [m.id, m])),
          st = gl.flatMap((g) => g.by);
        while (st.length) {
          const i = st.pop();
          if (typeof i === 'string' || used.has(i)) continue;
          used.add(i);
          st.push(...byId.get(i).by);
        }
        list = list.filter((m) => used.has(m.id));
      }
      res.lemmas = list;
      res.goals = gl;
    } else {
      res.rules = active.filter((e) => e.l).map((e) => ({ l: out(e.l), r: out(e.r), or: e.or }));
      res.nf = goals.filter((g) => !g.done).map((g) => [out(g.l), out(g.r)]);
      if (status === 'complete')
        res.reduce = (t) => {
          const m = new Map();
          return out(nf(conv(t, m, true), null, []));
        };
      res.nfTerm = (t) => nf(t, null, []);
      res.mk = mk;
      res.c = (n) => mk(ix.has(n) ? ix.get(n) : sk.get(n), []);
      res.ixOf = ix;
      res.outT = out;
    }
    return res;
  }

  /* ---------- the proof checker: shares nothing with the prover but the proof text ---------- */
  function check(prob, pf) {
    const same = (a, b) =>
      a.v !== undefined || b.v !== undefined
        ? a.v === b.v && a.v !== undefined
        : a.o === b.o && a.a.length === b.a.length && a.a.every((x, i) => same(x, b.a[i]));
    const fits = (p, t, S) => {
      if (p.v !== undefined) {
        if (S.has(p.v)) return same(S.get(p.v), t);
        S.set(p.v, t);
        return true;
      }
      return t.v === undefined && p.o === t.o && p.a.length === t.a.length && p.a.every((x, i) => fits(x, t.a[i], S));
    };
    const inst = (e, a, b) => {
      let S = new Map();
      if (fits(e[0], a, S) && fits(e[1], b, S)) return true;
      S = new Map();
      return fits(e[1], a, S) && fits(e[0], b, S);
    };
    const step = (e, a, b) => {
      if (inst(e, a, b)) return true;
      if (a.v !== undefined || b.v !== undefined || a.o !== b.o || a.a.length !== b.a.length) return false;
      const d = a.a.map((x, i) => i).filter((i) => !same(a.a[i], b.a[i]));
      return d.length === 1 && step(e, a.a[d[0]], b.a[d[0]]);
    };
    const sk = (t) => (t.v !== undefined ? { o: t.v, a: [] } : { o: t.o, a: t.a.map(sk) });
    const known = new Map();
    prob.ax.forEach((e, i) => known.set('A' + i, [e.l, e.r]));
    (prob.prem || []).forEach((e, i) => known.set('P' + i, [sk(e[0]), sk(e[1])]));
    let steps = 0;
    const run = (c, l, r, what) => {
      if (c.T.length !== c.by.length + 1) return `${what}: wrong length`;
      if (!same(c.T[0], l) || !same(c.T[c.T.length - 1], r)) return `${what}: the ends do not match`;
      for (let i = 0; i < c.by.length; i++) {
        const e = known.get(c.by[i]);
        if (!e) return `${what}: uses ${c.by[i]} before it is proved`;
        steps++;
        if (!same(c.T[i], c.T[i + 1]) && !step(e, c.T[i], c.T[i + 1]))
          return `${what}: step ${i + 1} is not an instance of ${c.by[i]}`;
      }
      return null;
    };
    for (const m of pf.lemmas) {
      const w = run(m, m.l, m.r, 'lemma ' + m.id);
      if (w) return { ok: false, why: w };
      known.set(m.id, [m.l, m.r]);
    }
    if (pf.goals.length !== prob.goals.length) return { ok: false, why: 'goal missing' };
    for (let i = 0; i < pf.goals.length; i++) {
      const w = run(pf.goals[i], sk(prob.goals[i][0]), sk(prob.goals[i][1]), 'goal');
      if (w) return { ok: false, why: w };
    }
    return { ok: true, steps };
  }

  /* ---------- finite counterexamples ---------- */
  // looks for a model with exactly n elements of the axioms and premises in which one goal equation fails (or, without a goal, any model).
  // an axiom is an equation {l,r}, or {lits:[{l,r,neq}]}: for all values of the variables, one of these equations holds (fails, with neq)
  function find1(prob, n, { ms = 20000, t0 = now(), goal = 0, all = null, cap = 0, fix = null } = {}) {
    const ops = [],
      ix = new Map();
    let total = 0;
    const addOp = (o, a, sk) => {
      const cells = n ** a;
      if (total + cells > 4e6) throw new Error('big');
      ix.set(o, ops.length);
      ops.push({ o, a, at: total, cells, sk });
      total += cells;
    };
    for (const [o, a] of prob.sig) addOp(o, a, false);
    const gv = [];
    const G = prob.goals && prob.goals.length ? [prob.goals[goal]] : [];
    for (const e of [...(prob.prem || []), ...G]) for (const t of e) varsOf(t, gv);
    for (const v of gv) addOp('$' + v, 0, true);
    const val = new Int16Array(total).fill(-1),
      opOf = new Int16Array(total),
      maxArg = new Int16Array(total);
    ops.forEach((p, k) => {
      for (let i = 0; i < p.cells; i++) {
        let r = i,
          m = -1;
        for (let j = 0; j < p.a; j++) {
          m = Math.max(m, r % n);
          r = (r / n) | 0;
        }
        opOf[p.at + i] = k;
        maxArg[p.at + i] = m;
      }
    });
    // tables given beforehand: then the elements are no longer interchangeable
    if (fix)
      for (const [o, t] of fix) {
        const p = ops[ix.get(o)];
        for (let i = 0; i < p.cells; i++) val[p.at + i] = t[i];
      } // -1: still open
    // clauses: an equation with its variables numbered; sk turns goal variables into constants
    const cl = [];
    const comp = (t, vs) => {
      if (t.v !== undefined) {
        if (!vs) return { c: ops[ix.get('$' + t.v)].at, a: [] };
        let i = vs.indexOf(t.v);
        if (i < 0) {
          i = vs.length;
          vs.push(t.v);
        }
        return { x: i };
      }
      return { c: ops[ix.get(t.o)].at, a: t.a.map((x) => comp(x, vs)) };
    };
    for (const e of prob.ax) {
      const vs = [];
      if (e.lits) {
        const m = e.lits.map((q) => ({ l: comp(q.l, vs), r: comp(q.r, vs), neq: !!q.neq }));
        cl.push({ m, k: vs.length });
        continue;
      }
      const l = comp(e.l, vs),
        r = comp(e.r, vs);
      cl.push({ l, r, k: vs.length, neq: false });
    }
    for (const e of prob.prem || []) cl.push({ l: comp(e[0]), r: comp(e[1]), k: 0, neq: false });
    for (const e of G) cl.push({ l: comp(e[0]), r: comp(e[1]), k: 0, neq: true });
    const inst = [];
    cl.forEach((c, q) => {
      const N = n ** c.k;
      if (inst.length + N > 3e6) throw new Error('big');
      for (let i = 0; i < N; i++) {
        const env = [];
        let r = i;
        for (let j = 0; j < c.k; j++) {
          env.push(r % n);
          r = (r / n) | 0;
        }
        inst.push({ c, env });
      }
    });
    let block = -1,
      top = -1;
    const ev = (t, env, isTop) => {
      if (t.x !== undefined) return env[t.x];
      let i = 0;
      const a = t.a;
      for (let j = 0; j < a.length; j++) {
        const v = ev(a[j], env, false);
        if (v < 0) return -1;
        i = i * n + v;
      }
      const c = t.c + i,
        v = val[c];
      if (v < 0) {
        block = c;
        if (isTop) top = c;
      }
      return v;
    };
    const watch = Array.from({ length: total }, () => null),
      trail = [],
      queue = [];
    let steps = 0;
    const set = (c, v) => {
      if (val[c] === v) return true;
      if (val[c] >= 0) return false;
      val[c] = v;
      trail.push(c);
      queue.push(c);
      return true;
    };
    const put = (c, q) => {
      (watch[c] || (watch[c] = [])).push(q);
      trail.push(-c - 1);
    };
    // several alternatives: done when one holds; when all but one are out, the last one is treated as an equation of its own
    const many = (q, c, env) => {
      const w = [];
      let last = null;
      for (const e of c.m) {
        const a = ev(e.l, env, false),
          b1 = block,
          b = ev(e.r, env, false),
          b2 = block;
        if (a >= 0 && b >= 0) {
          if ((a === b) !== e.neq) return true;
          continue;
        }
        w.push(a < 0 ? b1 : b2);
        last = e;
      }
      if (!w.length) return false;
      if (w.length === 1) return one(q, last, env);
      put(w[0], q);
      if (w[1] !== w[0]) put(w[1], q);
      return true;
    };
    const visit = (q) => {
      const { c, env } = inst[q];
      steps++;
      return c.m ? many(q, c, env) : one(q, c, env);
    };
    const one = (q, c, env) => {
      top = -1;
      const a = ev(c.l, env, true),
        b1 = block,
        t1 = top;
      top = -1;
      const b = ev(c.r, env, true),
        b2 = block,
        t2 = top;
      if (a >= 0 && b >= 0) return c.neq ? a !== b : a === b;
      if (c.neq) {
        put(a < 0 ? b1 : b2, q);
        return true;
      }
      if (a >= 0) {
        if (t2 >= 0) return set(t2, a);
        put(b2, q);
        return true;
      }
      if (b >= 0) {
        if (t1 >= 0) return set(t1, b);
        put(b1, q);
        return true;
      }
      if (t1 >= 0 && t1 === t2) return true;
      put(b1, q);
      if (b2 !== b1) put(b2, q);
      return true;
    };
    const prop = () => {
      while (queue.length) {
        const c = queue.pop(),
          w = watch[c];
        if (!w) continue;
        for (let i = 0; i < w.length; i++)
          if (!visit(w[i])) {
            queue.length = 0;
            return false;
          }
      }
      return true;
    };
    const undo = (k) => {
      while (trail.length > k) {
        const c = trail.pop();
        if (c >= 0) val[c] = -1;
        else watch[-c - 1].pop();
      }
    };
    for (let q = 0; q < inst.length; q++) if (!visit(q)) return { found: false, done: true, steps };
    if (!prop()) return { found: false, done: true, steps };
    let found = 0,
      out = null,
      stopped = false;
    const model = () => ({
      n,
      ops: ops.map((p) => ({ name: p.o, ar: p.a, sk: p.sk, t: Array.from(val.subarray(p.at, p.at + p.cells)) })),
    });
    const byMax = Array.from({ length: n + 1 }, () => []);
    for (let c = 0; c < total; c++) if (val[c] < 0) byMax[maxArg[c] + 1].push(c);
    // elements that no choice has mentioned yet are interchangeable, so one new element at a time is enough
    const go = (mdn) => {
      if ((steps & 1023) < 40 && now() - t0 > ms) {
        stopped = true;
        return true;
      }
      if ((++nodes & 511) === 0) tick({ size: n, nodes });
      let best = -1,
        bs = -1e9,
        lim = mdn;
      for (;;) {
        for (let m = 0; m <= lim + 1; m++)
          for (const c of byMax[m])
            if (val[c] < 0) {
              const w = watch[c] ? watch[c].length : 0;
              const s = w * 4 - m;
              if (s > bs) {
                bs = s;
                best = c;
              }
            }
        if (best >= 0 || lim >= n - 1) break;
        lim++;
      }
      if (best < 0) {
        found++;
        const M = model();
        if (all) return all(M) === true || (cap && found >= cap);
        out = M;
        return true;
      }
      const hi = Math.min(n - 1, lim + 1);
      for (let v = 0; v <= hi; v++) {
        const k = trail.length;
        let ok = set(best, v) && prop();
        if (ok && go(Math.max(lim, v))) return true;
        undo(k);
        queue.length = 0;
        if (stopped) return true;
      }
      return false;
    };
    let nodes = 0;
    go(fix ? n - 1 : -1);
    return { found: !!out, model: out, count: found, done: !stopped, steps, nodes };
  }
  // evaluate everything again on the finished tables
  function verify(prob, M, goal = 0) {
    const f = new Map(M.ops.map((o) => [o.name, o])),
      n = M.n,
      ev = (t, e) => {
        if (t.v !== undefined) return e ? e[t.v] : f.get('$' + t.v).t[0];
        let i = 0;
        for (const a of t.a) i = i * n + ev(a, e);
        return f.get(t.o).t[i];
      };
    for (const o of M.ops)
      if (o.t.length !== n ** o.ar || o.t.some((v) => !(v >= 0 && v < n))) return 'a table is incomplete';
    for (const x of prob.ax) {
      const vs = varsOf(x.r, varsOf(x.l, []));
      for (let i = 0; i < n ** vs.length; i++) {
        const e = {};
        let r = i;
        for (const v of vs) {
          e[v] = r % n;
          r = (r / n) | 0;
        }
        if (ev(x.l, e) !== ev(x.r, e)) return `${show(x.l)} = ${show(x.r)} fails`;
      }
    }
    for (const p of prob.prem || []) if (ev(p[0]) !== ev(p[1])) return 'a premise fails';
    if (prob.goals && prob.goals.length && ev(prob.goals[goal][0]) === ev(prob.goals[goal][1]))
      return 'the equation holds';
    return null;
  }
  function find(prob, { ms = 20000, from = 2, to = 12 } = {}) {
    const t0 = now();
    let clear = from - 1;
    const G = Math.max(1, (prob.goals || []).length);
    for (let n = from; n <= to; n++) {
      let ok = true;
      for (let g = 0; g < G; g++) {
        let r;
        try {
          r = find1(prob, n, { ms, t0, goal: g });
        } catch (e) {
          if (e.message !== 'big') throw e;
          return { found: false, clear, ms: now() - t0, big: n };
        }
        if (r.found) {
          const w = verify(prob, r.model, g);
          if (w) throw new Error('The counterexample did not pass the check: ' + w);
          return { found: true, model: r.model, goal: g, clear, ms: now() - t0 };
        }
        if (!r.done) ok = false;
      }
      if (!ok) return { found: false, clear, ms: now() - t0, at: n };
      clear = n;
    }
    return { found: false, clear, ms: now() - t0, all: true };
  }

  /* ---------- generators and relations ---------- */
  // Todd and Coxeter's idea for any equational theory: name terms one after another, smallest first, and identify two whenever an axiom says so
  function enumerate(prob, { ms = 20000, maxLive = 260, maxRaw = 1600, maxInst = 6e6 } = {}) {
    const t0 = now(),
      M = maxRaw,
      ops = [...prob.sig].map(([o, a]) => ({ o, a }));
    for (const p of ops) ((p.t = p.a > 2 ? new Map() : new Int32Array(M ** p.a).fill(-1)), (p.w = new Map()));
    const ix = new Map(ops.map((p, i) => [p.o, i]));
    if (ops.some((p) => p.a > 3)) return { status: 'arity' };
    const get = (p, k) => (p.a > 2 ? (p.t.has(k) ? p.t.get(k) : -1) : p.t[k]),
      put = (p, k, v) => {
        if (p.a > 2) p.t.set(k, v);
        else p.t[k] = v;
      };
    const par = [],
      size = [],
      term = [];
    let live = 0,
      made = 0,
      insts = 0,
      over = null;
    const find = (x) => {
      while (par[x] !== x) x = par[x] = par[par[x]];
      return x;
    };
    const comp = (t, vs) => {
        if (t.v !== undefined) {
          let i = vs.indexOf(t.v);
          if (i < 0) {
            i = vs.length;
            vs.push(t.v);
          }
          return { x: i };
        }
        return { p: ops[ix.get(t.o)], a: t.a.map((x) => comp(x, vs)) };
      },
      ax = prob.ax.map((e) => {
        const vs = [],
          l = comp(e.l, vs),
          r = comp(e.r, vs);
        return { l, r, k: vs.length };
      });
    let bp = null,
      bk = 0,
      tp = null,
      tk = 0;
    const ev = (t, e, top) => {
      if (t.x !== undefined) return find(e[t.x]);
      let k = 0;
      for (const a of t.a) {
        const v = ev(a, e, false);
        if (v < 0) return -1;
        k = k * M + v;
      }
      const v = get(t.p, k);
      if (v < 0) {
        bp = t.p;
        bk = k;
        if (top) {
          tp = t.p;
          tk = k;
        }
        return -1;
      }
      return find(v);
    };
    const todo = [],
      merges = [];
    const watch = (p, k, i) => {
        const w = p.w.get(k);
        if (w) w.push(i);
        else p.w.set(k, [i]);
      },
      define = (p, k, v) => {
        put(p, k, v);
        const w = p.w.get(k);
        if (w) {
          p.w.delete(k);
          for (const i of w) todo.push(i);
        }
      };
    const visit = (i) => {
      const e = i.e;
      for (let j = 0; j < e.length; j++) if (par[e[j]] !== e[j]) return;
      tp = null;
      const a = ev(i.c.l, e, true),
        p1 = bp,
        k1 = bk,
        t1 = tp,
        s1 = tk;
      tp = null;
      const b = ev(i.c.r, e, true),
        p2 = bp,
        k2 = bk,
        t2 = tp,
        s2 = tk;
      if (a >= 0 && b >= 0) {
        if (a !== b) merges.push([a, b]);
        return;
      }
      if (a >= 0) {
        if (t2) define(t2, s2, a);
        else watch(p2, k2, i);
        return;
      }
      if (b >= 0) {
        if (t1) define(t1, s1, b);
        else watch(p1, k1, i);
        return;
      }
      if (t1 && t2 && t1 === t2 && s1 === s2) return;
      watch(p1, k1, i);
      if (p1 !== p2 || k1 !== k2) watch(p2, k2, i);
    };
    const alive = () => {
      const r = [];
      for (let i = 0; i < par.length; i++) if (par[i] === i) r.push(i);
      return r;
    };
    const join = (a, b) => {
      a = find(a);
      b = find(b);
      if (a === b) return;
      if (size[a] < size[b] || (size[a] === size[b] && a < b)) [a, b] = [b, a];
      par[a] = b;
      live--; // a disappears into b
      const L = alive(),
        mv = (p, k, k2) => {
          const v = get(p, k);
          const w = p.w.get(k);
          if (w) {
            p.w.delete(k);
            for (const i of w) todo.push(i);
          }
          if (v < 0) return;
          put(p, k, -1);
          const u = get(p, k2);
          if (u < 0) define(p, k2, v);
          else if (find(u) !== find(v)) merges.push([u, v]);
        };
      for (const p of ops) {
        if (p.a === 1) mv(p, a, b);
        else if (p.a === 2) {
          mv(p, a * M + a, b * M + b);
          for (const c of L) {
            mv(p, a * M + c, b * M + c);
            mv(p, c * M + a, c * M + b);
          }
        } else if (p.a === 3) {
          for (const [k, v] of [...p.t]) {
            const z = k % M,
              y = ((k / M) | 0) % M,
              x = (k / M / M) | 0;
            if (x === a || y === a || z === a)
              mv(p, k, ((x === a ? b : x) * M + (y === a ? b : y)) * M + (z === a ? b : z));
          }
        }
      }
    };
    const settle = () => {
      for (;;) {
        if (merges.length) {
          const [a, b] = merges.pop();
          join(a, b);
          continue;
        }
        if (todo.length) {
          visit(todo.pop());
          if ((++made & 4095) === 0) {
            tick({ elements: live, named: par.length });
            if (now() - t0 > ms) {
              over = 'time';
              return false;
            }
          }
          continue;
        }
        return true;
      }
    };
    const born = (s, tm) => {
      const x = par.length;
      if (x >= M) {
        over = 'size';
        return -1;
      }
      par.push(x);
      size.push(s);
      term.push(tm);
      live++;
      return x;
    };
    const seed = (x) => {
      const L = alive();
      for (const c of ax) {
        if (!c.k) {
          if (x === -1) todo.push({ c, e: [] });
          continue;
        }
        if (x < 0) continue;
        const N = L.length;
        insts += N ** (c.k - 1) * c.k;
        if (insts > maxInst) {
          over = 'size';
          return false;
        }
        const e = Array(c.k);
        const go = (j, has) => {
          if (j === c.k) {
            if (has) todo.push({ c, e: e.slice() });
            return;
          }
          if (j === c.k - 1 && !has) {
            e[j] = x;
            todo.push({ c, e: e.slice() });
            return;
          }
          for (const y of L) {
            e[j] = y;
            go(j + 1, has || y === x);
          }
        };
        go(0, false);
        if (!settle()) return false;
        if (par[x] !== x) return true;
      }
      return true;
    };
    const add = (p, k, s, tm) => {
      const x = born(s, tm);
      if (x < 0) return false;
      define(p, k, x);
      if (!settle()) return false;
      return par[x] !== x || seed(x);
    };
    for (const p of ops) if (p.a === 0 && get(p, 0) < 0 && !add(p, 0, 1, { o: p.o, a: [] })) return { status: over };
    seed(-1);
    if (!settle()) return { status: over };
    for (;;) {
      if (!live) return { status: 'empty' };
      if (live > maxLive) return { status: 'size', live };
      if (now() - t0 > ms) return { status: 'time', live }; // the smallest term that has no name yet
      const L = alive().sort((a, b) => size[a] - size[b] || a - b);
      let best = null,
        bs = 1e9;
      for (const p of ops) {
        if (p.a === 1) {
          for (const x of L) {
            if (size[x] + 1 >= bs) break;
            if (get(p, x) < 0) {
              best = [p, x, [x]];
              bs = size[x] + 1;
              break;
            }
          }
        } else if (p.a === 2) {
          for (const x of L) {
            if (size[x] + 2 >= bs) break;
            for (const y of L) {
              const s = size[x] + size[y] + 1;
              if (s >= bs) break;
              if (get(p, x * M + y) < 0) {
                best = [p, x * M + y, [x, y]];
                bs = s;
                break;
              }
            }
          }
        } else if (p.a === 3)
          for (const x of L) {
            if (size[x] + 3 >= bs) break;
            for (const y of L) {
              if (size[x] + size[y] + 2 >= bs) break;
              for (const z of L) {
                const s = size[x] + size[y] + size[z] + 1;
                if (s >= bs) break;
                if (get(p, (x * M + y) * M + z) < 0) {
                  best = [p, (x * M + y) * M + z, [x, y, z]];
                  bs = s;
                  break;
                }
              }
            }
          }
      }
      if (!best) break;
      if (!add(best[0], best[1], bs, { o: best[0].o, a: best[2].map((i) => term[i]) })) return { status: over, live };
    }
    const L = alive().sort((a, b) => size[a] - size[b] || a - b),
      pos = new Map(L.map((x, i) => [x, i])),
      n = L.length;
    const T = ops.map((p) => ({
      name: p.o,
      ar: p.a,
      t: Array.from({ length: n ** p.a }, (_, i) => {
        const a = [];
        let q = i;
        for (let j = 0; j < p.a; j++) {
          a.unshift(L[q % n]);
          q = (q / n) | 0;
        }
        return pos.get(
          find(
            get(
              p,
              a.reduce((s, x) => s * M + x, 0),
            ),
          ),
        );
      }),
    }));
    const w = verify({ ...prob, goals: [], prem: [] }, { n, ops: T });
    if (w) throw new Error('The finished table did not pass the check: ' + w);
    return { status: 'done', n, elements: L.map((x) => show(term[x])), ops: T, named: par.length, ms: now() - t0 };
  }
  // completes the theory together with ground relations; if that ends, the normal forms are the elements
  // The elements are normal forms of the equations derived so far. If their tables satisfy every axiom and relation, the answer is exact:
  // every term provably equals one of them, and the tables show that no two of them are provably equal.
  function present(prob, { ms = 20000, cap = 200 } = {}) {
    const consts = [...prob.sig].filter(([, a]) => a === 0).map((x) => x[0]);
    if (!consts.length) return { status: 'empty' };
    const P = { ...prob, goals: [], prem: [] },
      t0 = now();
    let best = null,
      why = '',
      over = 0;
    const build = (r) => {
      const el = [],
        pos = new Map(),
        add = (t) => {
          const q = r.nfTerm(t);
          if (!pos.has(q)) {
            if (el.length >= cap) return -1;
            pos.set(q, el.length);
            el.push(q);
          }
          return pos.get(q);
        };
      for (const c of consts) if (add(r.c(c)) < 0) return null;
      const ops = [...prob.sig].map(([o, a]) => ({ name: o, ar: a, f: r.ixOf.get(o), t: null }));
      let lo = 0;
      while (lo < el.length) {
        const hi = el.length;
        for (const o of ops) {
          if (!o.ar) continue;
          const N = hi ** o.ar;
          if (N > 4e6) return null;
          for (let i = 0; i < N; i++) {
            const a = [];
            let q = i,
              fresh = false;
            for (let j = 0; j < o.ar; j++) {
              const v = q % hi;
              a.unshift(v);
              if (v >= lo) fresh = true;
              q = (q / hi) | 0;
            }
            if (!fresh) continue;
            if ((i & 4095) === 0 && now() - t0 > ms) return null;
            if (
              add(
                r.mk(
                  o.f,
                  a.map((v) => el[v]),
                ),
              ) < 0
            ) {
              over = cap;
              return null;
            }
          }
        }
        lo = hi;
      }
      const n = el.length;
      for (const o of ops) {
        const N = n ** o.ar;
        o.t = new Array(N);
        for (let i = 0; i < N; i++) {
          const a = [];
          let q = i;
          for (let j = 0; j < o.ar; j++) {
            a.unshift(q % n);
            q = (q / n) | 0;
          }
          o.t[i] = add(
            r.mk(
              o.f,
              a.map((v) => el[v]),
            ),
          );
        }
      }
      const bad = verify(P, { n, ops });
      if (bad) {
        why = bad;
        return null;
      }
      return { n, elements: el.map((t) => show(r.outT(t))), ops: ops.map(({ name, ar, t }) => ({ name, ar, t })) };
    };
    const r = prove(P, {
      ms,
      maxKeep: 4000,
      dd: 1,
      pw: 3,
      probe: (api) => {
        best = build(api);
        return !!best;
      },
    });
    const base = { status: r.status, kept: r.kept, ms: now() - t0 };
    if (best) return { ...base, ...best };
    // a finished completion with too many normal forms shows that the algebra is larger than the limit
    if (r.status !== 'complete') {
      const q = prove(P, { ms: Math.max(1000, ms / 3), maxKeep: 3000 });
      if (q.status === 'complete') {
        over = 0;
        best = build(q);
        return {
          ...base,
          status: 'complete',
          rules: q.rules,
          ...(best || {}),
          ...(best ? {} : { over: over || cap }),
          ms: now() - t0,
        };
      }
      return { ...base, ms: now() - t0 };
    }
    best = build(r);
    return { ...base, rules: r.rules, ...(best || { over: over || cap }) };
  }
  /* ---------- short laws of a finite algebra ---------- */
  // terms up to a given size, one for each term function; when two terms agree the equation is a law, kept if the earlier laws do not prove it
  function shortLaws(A, { vars = 3, size = 7, ms = 20000, maxLaws = 24 } = {}) {
    const t0 = now(),
      n = A.n,
      N = n ** vars,
      V = ['x', 'y', 'z'].slice(0, vars),
      opn = (o) => (o === 'neg' ? 'neg' : o === 'inv' ? '⁻¹' : o),
      by = new Map(),
      lv = [null],
      laws = [],
      sig = new Map(A.ops.map((o) => [opn(o.name), o.ar]));
    let tried = 0,
      left = 0,
      cut = false;
    const prob = (g) => ({ sig: new Map(sig), ax: laws.map((l) => ({ l: l[0], r: l[1] })), prem: [], goals: [g] });
    const cand = [];
    const key = (f) => {
      let s = '';
      for (let i = 0; i < f.length; i++) s += String.fromCharCode(f[i] + 32);
      return s;
    };
    // variables in order of first appearance, so that renamed copies are not listed again
    const canon = (l, r) => {
      const v = varsOf(r, varsOf(l, []));
      return v.every((x, i) => x === V[i]);
    };
    const put = (t, f, s) => {
      const k = key(f),
        o = by.get(k);
      if (o) {
        if (canon(o, t) || canon(t, o)) cand.push([o, t, s]);
        return;
      }
      by.set(k, t);
      lv[s].push([t, f]);
    };
    for (let s = 1; s <= size; s++) {
      lv.push([]);
      if (s === 1) {
        V.forEach((v, j) =>
          put(
            { v },
            Uint8Array.from({ length: N }, (_, i) => ((i / n ** (vars - 1 - j)) | 0) % n),
            1,
          ),
        );
        for (const o of A.ops) if (o.ar === 0) put({ o: opn(o.name), a: [] }, new Uint8Array(N).fill(o.t[0]), 1);
      } else
        for (const o of A.ops) {
          const nm = opn(o.name);
          if (o.ar === 1)
            for (const [t, f] of lv[s - 1])
              put(
                { o: nm, a: [t] },
                f.map((x) => o.t[x]),
                s,
              );
          if (o.ar === 2)
            for (let i = 1; i < s - 1; i++)
              for (const [t, f] of lv[i])
                for (const [u, g] of lv[s - 1 - i]) {
                  const h = new Uint8Array(N);
                  for (let j = 0; j < N; j++) h[j] = o.t[f[j] * n + g[j]];
                  put({ o: nm, a: [t, u] }, h, s);
                }
          if (o.ar === 3)
            for (let i = 1; i < s - 2; i++)
              for (let j = 1; j < s - 1 - i; j++)
                for (const [t, f] of lv[i])
                  for (const [u, g] of lv[j])
                    for (const [w, h] of lv[s - 1 - i - j]) {
                      const r = new Uint8Array(N);
                      for (let q = 0; q < N; q++) r[q] = o.t[(f[q] * n + g[q]) * n + h[q]];
                      put({ o: nm, a: [t, u, w] }, r, s);
                    }
          if (by.size > 30000 || cand.length > 4000 || now() - t0 > ms * 0.4) {
            cut = true;
            break;
          }
        }
      // the new laws of this size, shortest first
      const C = cand
        .splice(0)
        .map(([l, r]) => {
          const w = (t) => (t.v !== undefined ? 1 : 1 + t.a.reduce((a, b) => a + w(b), 0));
          return [r, l, w(l) + w(r)];
        })
        .sort((a, b) => a[2] - b[2]);
      for (const [l, r] of C) {
        if (now() - t0 > ms || laws.length >= maxLaws) {
          left += 1;
          cut = true;
          continue;
        }
        tried++;
        if ((tried & 3) === 0) tick({ laws: laws.length, tried });
        if (laws.length) {
          const p = prove(prob([l, r]), { ms: laws.length > 10 ? 250 : 400, dd: 1, pw: 3, fg: 1 });
          if (p.status === 'proved') continue;
        }
        laws.push([l, r]);
      }
      lv[s] = lv[s];
      if (cut) break;
    }
    // drop laws that the others prove
    for (let i = laws.length - 1; i >= 0 && now() - t0 < ms * 1.3; i--) {
      const g = laws[i],
        rest = laws.filter((_, j) => j !== i);
      const p = prove(
        { sig: new Map(sig), ax: rest.map((l) => ({ l: l[0], r: l[1] })), prem: [], goals: [g] },
        { ms: 500, dd: 1, pw: 3, fg: 1 },
      );
      if (p.status === 'proved') laws.splice(i, 1);
    }
    return {
      laws: laws.map(([l, r]) => show(l) + ' = ' + show(r)),
      size: cut ? null : size,
      terms: by.size,
      tried,
      cut,
      ms: now() - t0,
    };
  }
  /* ---------- a finished rewriting system is checked from scratch before it is trusted ---------- */
  // If the rules decrease in the ordering, all their critical pairs join, and both sides of every axiom have the same normal form,
  // then provably equal terms have equal normal forms. So different normal forms refute an equation.
  function certify(prob, rules, wt, prec) {
    if (rules.some((r) => !r.or)) return { ok: false };
    const same = (a, b) =>
      a.v !== undefined || b.v !== undefined ? a.v === b.v : a.o === b.o && a.a.every((x, i) => same(x, b.a[i]));
    const W = (t) => (t.v !== undefined ? 1 : wt[t.o] + t.a.reduce((s, x) => s + W(x), 0)),
      cnt = (t, m = {}) => {
        if (t.v !== undefined) m[t.v] = (m[t.v] || 0) + 1;
        else t.a.forEach((x) => cnt(x, m));
        return m;
      };
    const gt = (s, t) => {
      if (same(s, t) || s.v !== undefined) return false;
      const a = cnt(s),
        b = cnt(t);
      if (t.v !== undefined) return !!a[t.v];
      for (const v in b) if ((a[v] || 0) < b[v]) return false;
      const x = W(s),
        y = W(t);
      if (x !== y) return x > y;
      if (s.o !== t.o) return prec[s.o] > prec[t.o];
      for (let i = 0; i < s.a.length; i++) if (!same(s.a[i], t.a[i])) return gt(s.a[i], t.a[i]);
      return false;
    };
    const top = Math.max(...Object.values(prec));
    for (const o in wt) if (wt[o] === 0 && prec[o] !== top) return { ok: false };
    for (const r of rules) if (!gt(r.l, r.r)) return { ok: false };
    const fits = (p, t, S) => {
        if (p.v !== undefined) {
          if (S[p.v]) return same(S[p.v], t);
          S[p.v] = t;
          return true;
        }
        return t.v === undefined && p.o === t.o && p.a.every((x, i) => fits(x, t.a[i], S));
      },
      sub = (t, S) => (t.v !== undefined ? S[t.v] || t : { o: t.o, a: t.a.map((x) => sub(x, S)) });
    let fuel = 4e6;
    const red = (t) => {
        for (const r of rules) {
          if (--fuel < 0) throw new Error('fuel');
          const S = {};
          if (r.l.o === t.o && fits(r.l, t, S)) return put(r.r, S);
        }
        return t;
      },
      put = (t, S) => (t.v !== undefined ? S[t.v] || t : red({ o: t.o, a: t.a.map((x) => put(x, S)) })),
      nf = (t) => put(t, {});
    const ren = (t, k) => (t.v !== undefined ? { v: t.v + k } : { o: t.o, a: t.a.map((x) => ren(x, k)) }),
      walk = (t, S) => {
        while (t.v !== undefined && S[t.v]) t = S[t.v];
        return t;
      },
      occ = (v, t, S) => {
        t = walk(t, S);
        return t.v !== undefined ? t.v === v : t.a.some((x) => occ(v, x, S));
      },
      uni = (a, b, S) => {
        a = walk(a, S);
        b = walk(b, S);
        if (a.v !== undefined) {
          if (b.v === a.v) return true;
          if (occ(a.v, b, S)) return false;
          S[a.v] = b;
          return true;
        }
        if (b.v !== undefined) return uni(b, a, S);
        return a.o === b.o && a.a.every((x, i) => uni(x, b.a[i], S));
      },
      full = (t, S) => {
        t = walk(t, S);
        return t.v !== undefined ? t : { o: t.o, a: t.a.map((x) => full(x, S)) };
      };
    try {
      let cps = 0;
      for (const p of rules)
        for (const q of rules) {
          const l1 = ren(p.l, '¹'),
            r1 = ren(p.r, '¹');
          const go = (t, ctx, root) => {
            if (t.v !== undefined) return true;
            if (!(root && p === q)) {
              const S = {};
              if (uni(l1, t, S)) {
                cps++;
                if (!same(nf(full(ctx(r1), S)), nf(full(q.r, S)))) return false;
              }
            }
            return t.a.every((x, i) => go(x, (y) => ctx({ o: t.o, a: t.a.map((z, j) => (j === i ? y : z)) }), false));
          };
          if (!go(q.l, (y) => y, true)) return { ok: false };
        }
      const sk = (t) => (t.v !== undefined ? { o: t.v, a: [] } : { o: t.o, a: t.a.map(sk) });
      for (const e of prob.ax) if (!same(nf(e.l), nf(e.r))) return { ok: false };
      for (const e of prob.prem || []) if (!same(nf(sk(e[0])), nf(sk(e[1])))) return { ok: false };
      return {
        ok: true,
        cps,
        nf: (t) => {
          fuel = 3e6;
          return nf(t);
        },
        sk,
        same,
      };
    } catch (e) {
      if (e.message !== 'fuel') throw e;
      return { ok: false };
    }
  }

  /* ---------- tasks ---------- */
  const NAMES = ['x', 'y', 'z', 'u', 'w', 't', 'x₁', 'y₁', 'z₁', 'u₁', 'w₁', 't₁', 'x₂', 'y₂', 'z₂', 'u₂', 'w₂', 't₂'];
  const pretty = (ts) => {
    const m = new Map();
    const go = (t) => {
      if (t.v !== undefined) {
        if (!m.has(t.v)) m.set(t.v, NAMES[m.size] || 'v' + m.size);
        return { v: m.get(t.v) };
      }
      return { o: t.o, a: t.a.map(go) };
    };
    return ts.map((t) => show(go(t)));
  };
  const sec = (ms) => (ms < 1000 ? `${Math.max(1, Math.round(ms))} ms` : `${(ms / 1000).toFixed(1)} s`);
  const QRUN = {
    prove({ ax, goal, ms }) {
      const prob = parse(ax, goal),
        t0 = now();
      if (!prob.goals.length) throw new Error('Write an equation to test.');
      const left = () => ms - (now() - t0);
      let tries = 0,
        kept = 0;
      const plan = [
        [{}, Math.min(1500, ms * 0.1)],
        [{ dd: 1, pw: 3, fg: 1 }, ms * 0.4],
        [{ dd: 1, pw: 2, fg: 1 }, ms * 0.25],
        [{ dd: 1, pw: 1 }, ms * 0.15],
        [{ dd: 1, pw: 3, fg: 1, strat: 1, ageN: 3 }, ms],
      ];
      for (const [o, t] of plan) {
        const T = Math.min(t, left());
        if (T < 50) break;
        tries++;
        const r = prove(prob, { ...o, ms: T });
        kept += r.kept;
        if (r.status === 'proved') {
          // a lemma that is one step from an earlier fact is that fact in special form: refer to the source instead
          const al = new Map(),
            rs = (b) => (al.has(b) ? al.get(b) : b);
          r.lemmas = r.lemmas.filter((m) => {
            m.by = m.by.map(rs);
            if (m.by.length === 1) {
              al.set(m.id, m.by[0]);
              return false;
            }
            return true;
          });
          for (const g of r.goals) g.by = g.by.map(rs);
          const c = check(prob, r);
          if (!c.ok) throw new Error('The proof did not pass the check: ' + c.why);
          const no = new Map(r.lemmas.map((m, i) => [m.id, i + 1])),
            ref = (b) =>
              typeof b === 'string'
                ? b[0] === 'A'
                  ? 'axiom ' + (+b.slice(1) + 1)
                  : 'premise ' + (+b.slice(1) + 1)
                : '(' + no.get(b) + ')';
          return {
            v: true,
            ms: now() - t0,
            steps: c.steps,
            axioms: prob.ax.map((e, i) => `${show(e.l)} = ${show(e.r)}`),
            premises: prob.prem.map((e) => `${show(e[0])} = ${show(e[1])}`),
            lemmas: r.lemmas.map((m) => {
              const p = pretty([m.l, m.r, ...m.T]);
              return { n: no.get(m.id), eq: p[0] + ' = ' + p[1], T: p.slice(2), by: m.by.map(ref) };
            }),
            goals: r.goals.map((g) => ({
              eq: show(g.l) + ' = ' + show(g.r),
              T: g.T.map((t) => show(t)),
              by: g.by.map(ref),
            })),
          };
        }
        if (r.status === 'complete' && !o.dd) {
          const c = certify(prob, r.rules, r.wt, r.prec);
          if (c.ok)
            for (const g of prob.goals) {
              const a = c.nf(c.sk(g[0])),
                b = c.nf(c.sk(g[1]));
              if (!c.same(a, b))
                return {
                  v: false,
                  ms: now() - t0,
                  rules: r.rules.map((e) => {
                    const p = pretty([e.l, e.r]);
                    return p[0] + ' → ' + p[1];
                  }),
                  nf: [show(a), show(b)],
                  goal: show(g[0]) + ' = ' + show(g[1]),
                  cps: c.cps,
                };
            }
        }
      }
      return { v: null, ms: now() - t0, kept, tries };
    },
    find({ ax, goal, ms, to = 12 }) {
      const prob = parse(ax, goal),
        r = find(prob, { ms, to });
      if (!r.found) return { v: null, clear: r.clear, ms: r.ms };
      const nm = (o) => (o === '⁻¹' ? 'inv' : o),
        M = r.model;
      return {
        v: false,
        ms: r.ms,
        size: M.n,
        clear: r.clear,
        at: M.ops.filter((o) => o.sk).map((o) => `${o.name.slice(1)} = ${o.t[0]}`),
        goal: show(prob.goals[r.goal][0]) + ' = ' + show(prob.goals[r.goal][1]),
        alg: {
          name: `counterexample of size ${M.n}`,
          n: M.n,
          ops: M.ops.filter((o) => !o.sk).map((o) => ({ name: nm(o.name), ar: o.ar, t: o.t })),
        },
      };
    },
    present({ ax, rel, ms }) {
      const prob = parse(ax, null, rel);
      prob.goals = [];
      prob.prem = [];
      const consts = [...prob.sig].filter(([, a]) => a === 0).map((x) => x[0]);
      if (!consts.length)
        throw new Error('Name at least one generator. Letters t to z are variables; use a, b, c, … for generators.');
      const t0 = now(),
        nm = (o) => (o === '⁻¹' ? 'inv' : o);
      const T = enumerate(prob, { ms: ms * 0.7 });
      if (T.status === 'done')
        return {
          v: true,
          ms: now() - t0,
          n: T.n,
          consts,
          elements: T.elements,
          named: T.named,
          alg: {
            name: `⟨${consts.join(', ')}⟩ of size ${T.n}`,
            n: T.n,
            labels: T.elements,
            ops: T.ops.map((o) => ({ ...o, name: nm(o.name) })),
          },
        };
      const r = prove(prob, { ms: Math.max(1500, ms * 0.3), maxKeep: 4000 });
      if (r.status === 'complete') {
        const c = certify(prob, r.rules, r.wt, r.prec);
        if (c.ok) {
          const seen = new Map();
          let layer = consts.map((o) => ({ o, a: [] }));
          const all = [];
          const key = (t) => show(t, false),
            add = (t) => {
              let q;
              try {
                q = c.nf(t);
              } catch (e) {
                if (e.message !== 'fuel') throw e;
                return false;
              }
              const k = key(q);
              if (seen.has(k)) return false;
              seen.set(k, q);
              all.push(q);
              return true;
            };
          layer.forEach(add);
          const lim = 200,
            bins = [...prob.sig].filter((x) => x[1] === 2),
            uns = [...prob.sig].filter((x) => x[1] === 1);
          for (let i = 0; i < all.length && all.length < lim; i++) {
            for (const [o] of uns) if (all.length < lim) add({ o, a: [all[i]] });
            for (const [o] of bins)
              for (let j = 0; j < Math.min(6, all.length) && all.length < lim; j++) {
                add({ o, a: [all[j], all[i]] });
                if (all.length < lim) add({ o, a: [all[i], all[j]] });
              }
          }
          let lo = 0;
          while (lo < all.length && all.length < lim && now() - t0 < ms * 1.5) {
            const hi = all.length;
            for (const [o, a] of prob.sig) {
              if (a === 1) for (let i = lo; i < hi && all.length < lim; i++) add({ o, a: [all[i]] });
              if (a === 2)
                for (let i = 0; i < hi && all.length < lim; i++)
                  for (let j = i < lo ? lo : 0; j < hi && all.length < lim; j++) add({ o, a: [all[i], all[j]] });
            }
            lo = hi;
          }
          return {
            v: null,
            ms: now() - t0,
            more: all.length >= lim || lo < all.length ? Math.min(lim, all.length) : null,
            count: all.length,
            rules: r.rules.map((e) => {
              const p = pretty([e.l, e.r]);
              return p[0] + ' → ' + p[1];
            }),
            sample: all.slice(0, 14).map((t) => show(t)),
          };
        }
      }
      return { v: null, ms: now() - t0, live: T.live };
    },
    laws({ A, vars, size, ms }) {
      return shortLaws(A, { vars, size, ms });
    },
  };
  // theories to start from
  const LAT = 'x∧y = y∧x\nx∨y = y∨x\n(x∧y)∧z = x∧(y∧z)\n(x∨y)∨z = x∨(y∨z)\nx∧(x∨y) = x\nx∨(x∧y) = x',
    DIS = LAT + '\nx∧(y∨z) = (x∧y)∨(x∧z)',
    BOO = DIS + '\nx∨¬x = 1\nx∧¬x = 0',
    GRP = '(x·y)·z = x·(y·z)\ne·x = x\nx⁻¹·x = e',
    RNG =
      '(x+y)+z = x+(y+z)\nx+y = y+x\n0+x = x\n−x+x = 0\n(x·y)·z = x·(y·z)\nx·(y+z) = (x·y)+(x·z)\n(x+y)·z = (x·z)+(y·z)',
    C = (i) => `c${i}(0) = 0\nx ≤ c${i}(x)\nc${i}(x∧c${i}(y)) = c${i}(x)∧c${i}(y)`,
    ORT = LAT + '\nx∧¬x = 0\nx∨¬x = 1\n¬¬x = x\n¬(x∨y) = ¬x∧¬y';
  const THEORY = {
    Groups: [GRP, '(x·y)⁻¹ = y⁻¹·x⁻¹'],
    'Groups with x² = e': [GRP + '\nx·x = e', 'x·y = y·x'],
    'Abelian groups': [GRP + '\nx·y = y·x', '(x·y)⁻¹ = x⁻¹·y⁻¹'],
    Semigroups: ['(x·y)·z = x·(y·z)', 'x·y = x·z ⇒ y = z'],
    Bands: ['(x·y)·z = x·(y·z)\nx·x = x', '(x·y)·x = x·y'],
    Semilattices: ['(x·y)·z = x·(y·z)\nx·y = y·x\nx·x = x', 'x·(x·y) = x·y'],
    Quasigroups: ['x\\(x·y) = y\nx·(x\\y) = y\n(y·x)/x = y\n(y/x)·x = y', 'x/(y\\x) = y'],
    Loops: ['e·x = x\nx·e = x\nx\\(x·y) = y\nx·(x\\y) = y\n(y·x)/x = y\n(y/x)·x = y', '(x·y)·z = x·(y·z)'],
    'Steiner quasigroups': ['x·x = x\nx·y = y·x\nx·(x·y) = y', '(x·y)·z = (x·z)·(y·z)'],
    Rings: [RNG, 'x·0 = 0'],
    'Rings with x² = x': [RNG + '\nx·x = x', 'x·y = y·x'],
    'Rings with x³ = x': [RNG + '\nx·(x·x) = x', 'x·y = y·x'],
    Lattices: [LAT, 'x∧(y∨z) = (x∧y)∨(x∧z)'],
    'Modular lattices': [LAT + '\nx∧(y∨(x∧z)) = (x∧y)∨(x∧z)', 'x∨(y∧(x∨z)) = (x∨y)∧(x∨z)'],
    'Distributive lattices': [DIS, 'x∨(y∧z) = (x∨y)∧(x∨z)'],
    Ortholattices: [ORT, 'x∨(¬x∧(x∨y)) = x∨y'],
    'Orthomodular lattices': [ORT + '\nx∨(¬x∧(x∨y)) = x∨y', 'x = (x∧y)∨(x∧¬y) ⇒ y = (y∧x)∨(y∧¬x)'],
    'Boolean algebras': [BOO, '¬(x∨y) = ¬x∧¬y'],
    'Boolean algebras (Huntington)': [
      'x∨y = y∨x\nx∧y = y∧x\nx∨(y∧z) = (x∨y)∧(x∨z)\nx∧(y∨z) = (x∧y)∨(x∧z)\nx∨0 = x\nx∧1 = x\nx∨¬x = 1\nx∧¬x = 0',
      'x∨(y∨z) = (x∨y)∨z',
    ],
    'Heyting algebras': [
      LAT + '\nx→x = 1\nx∧(x→y) = x∧y\ny∧(x→y) = y\nx→(y∧z) = (x→y)∧(x→z)\n0∧x = 0',
      'x→(y→z) = (x∧y)→z',
    ],
    'De Morgan algebras': [DIS + '\n¬¬x = x\n¬(x∨y) = ¬x∧¬y', 'x∧¬x ≤ y∨¬y'],
    'MV-algebras': ['x⊕(y⊕z) = (x⊕y)⊕z\nx⊕y = y⊕x\nx⊕0 = x\n¬¬x = x\nx⊕¬0 = ¬0\n¬(¬x⊕y)⊕y = ¬(¬y⊕x)⊕x', 'x⊕¬x = ¬0'],
    'S4 algebras': [BOO + '\n◇0 = 0\n◇(x∨y) = ◇x∨◇y\nx ≤ ◇x\n◇◇x = ◇x', '◇¬◇¬◇¬◇x = ◇¬◇x'],
    'Monadic algebras (CA₁)': [BOO + '\n' + C(0), 'c0(¬c0(x)) = ¬c0(x)'],
    'Cylindric algebras CA₂': [
      BOO +
        '\n' +
        C(0) +
        '\n' +
        C(1) +
        '\nc0(c1(x)) = c1(c0(x))\nc0(d01) = 1\nc1(d01) = 1\nc0(d01∧x)∧c0(d01∧¬x) = 0\nc1(d01∧x)∧c1(d01∧¬x) = 0',
      'd01∧c0(d01∧x) = d01∧x',
    ],
    'Relation algebras': [
      BOO +
        '\n(x;y);z = x;(y;z)\n(x∨y);z = (x;z)∨(y;z)\nx;Id = x\nconv(conv(x)) = x\nconv(x∨y) = conv(x)∨conv(y)\nconv(x;y) = conv(y);conv(x)\nconv(x);¬(x;y) ≤ ¬y',
      'Id;x = x',
    ],
  };
  return {
    QRUN,
    THEORY,
    certify,
    shortLaws,
    parse,
    prove,
    check,
    present,
    enumerate,
    find,
    find1,
    verify,
    show,
    norm,
    varsOf,
    isVar,
    setTick: (f) => {
      tick = f;
    },
  };
}
if (typeof module !== 'undefined') module.exports = eqlogic;
