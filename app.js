// General view: library, table editor, lattices, computations, constructions.
{
  const E = engine(),
    Q = eqlogic(),
    $ = (i) => document.getElementById(i),
    esc = (s) => String(s).replace(/[&<>"']/g, (c) => '&#' + c.charCodeAt(0) + ';');
  const { math } = NOTATION;
  // first the terms that have a definition, then the mathematics inside and around them
  GLOSSARY.watch(document.getElementById('v-any'));
  NOTATION.watch(document.getElementById('v-any'));
  let lib = [],
    cur = 0,
    panel = 'table',
    opi = 0,
    cell = null,
    undo = [],
    info = null,
    con = null,
    sub = null,
    pickC = null,
    pickS = null,
    ab = [null, null],
    res = [],
    uid = 1,
    ready = false;
  const A = () => lib[cur];
  const pure = (B) => ({
    name: B.name,
    n: B.n,
    ...(B.labels && B.labels.length === B.n ? { labels: B.labels } : {}),
    ops: B.ops.map((o) => ({ name: o.name, ar: o.ar, t: Array.from(o.t) })),
  });
  const okA = (B) => {
    try {
      return B && typeof B.name === 'string' && B.ops.every((o) => typeof o.name === 'string') && !E.check(B);
    } catch {
      return false;
    }
  };
  const cells = (B) => B.ops.reduce((s, o) => s + o.t.length, 0);
  const fresh = (n) => {
    let q = n,
      i = 2;
    while (lib.some((x) => x.name === q)) q = n + ' ' + i++;
    return q;
  };
  const short = (B) => !B.labels || B.labels.every((l) => l.length <= 5);
  const lb = (B, x) => (short(B) ? E.lab(B, x) : String(x));

  /* ---------- workers ---------- */
  function job() {
    const E = engine(),
      Q = eqlogic();
    E.setFinder(Q);
    E.setCore(core());
    onmessage = (e) => {
      const { id, name, A, p } = e.data;
      let last = 0;
      const tk = (n) => {
        const t = Date.now();
        if (t - last > 150) {
          last = t;
          postMessage({ id, tick: n });
        }
      };
      E.setTick(tk);
      Q.setTick(tk);
      E.setEmit((x) => postMessage({ id, part: x }));
      try {
        postMessage({ id, r: name.startsWith('q.') ? Q.QRUN[name.slice(2)]({ ...p, A }) : E.run(name, A, p) });
      } catch (x) {
        postMessage({
          id,
          err: x.message === 'cap' ? 'Undecided: this grew past the size limit.' : x.message || String(x),
        });
      }
    };
  }
  const src = URL.createObjectURL(
    new Blob([engine.toString() + ';' + eqlogic.toString() + ';' + core.toString() + ';(' + job.toString() + ')()'], {
      type: 'text/javascript',
    }),
  );
  class Pool {
    constructor() {
      this.w = null;
      this.q = [];
      this.now = null;
    }
    ask(name, B, p, tick, part) {
      return new Promise((ok, no) => {
        this.q.push({ id: uid++, name, A: B ? pure(B) : null, p, ok, no, tick, part });
        this.next();
      });
    }
    next() {
      if (this.now || !this.q.length) return;
      this.now = this.q.shift();
      if (!this.w) {
        this.w = new Worker(src);
        this.w.onmessage = ({ data: d }) => {
          const j = this.now;
          if (!j || d.id !== j.id) return;
          if ('tick' in d) {
            j.tick && j.tick(d.tick);
            return;
          }
          if ('part' in d) {
            j.part && j.part(d.part);
            return;
          }
          this.now = null;
          d.err ? j.no(new Error(d.err)) : j.ok(d.r);
          this.next();
        };
        this.w.onerror = () => {
          const j = this.now;
          this.stop();
          j && j.no(new Error('The computation failed.'));
        };
      }
      const { id, name, A, p } = this.now;
      this.w.postMessage({ id, name, A, p });
    }
    stop() {
      if (this.w) this.w.terminate();
      this.w = null;
      const l = [this.now, ...this.q].filter(Boolean);
      this.now = null;
      this.q = [];
      l.forEach((j) => j.no(new Error('stopped')));
    }
  }
  const auto = new Pool(),
    lat = new Pool(),
    task = new Pool(),
    hunt = new Pool(),
    eqP = new Pool(),
    eqM = new Pool();

  /* ---------- library ---------- */
  function open(B, quiet) {
    if (!quiet) unlink();
    B = pure(B);
    B.name = fresh(B.name || 'untitled');
    lib.push(B);
    if (!quiet) {
      cur = lib.length - 1;
      reset();
    }
    return B;
  }
  function reset() {
    dia = newDia();
    opi = 0;
    cell = null;
    undo = [];
    pickC = pickS = null;
    ab = [null, null];
    refresh();
  }
  function refresh() {
    info = con = sub = null;
    dia.O = null;
    if (!keepDia) moved.dia.clear();
    dia.view = null;
    moved.con.clear();
    moved.sub.clear();
    auto.stop();
    lat.stop();
    drawAll();
    drawSug();
    drawSet();
    const B = A(),
      me = JSON.stringify(B);
    const set = (f) => (r) => {
      if (A() === B && JSON.stringify(A()) === me) {
        f(r);
      }
    };
    auto.ask('overview', B).then(
      set((r) => {
        info = r;
        drawInfo();
      }),
      (e) => {
        if (e.message !== 'stopped') {
          info = { err: e.message };
          drawInfo();
        }
      },
    );
    lat.ask('con', B).then(
      set((r) => {
        con = r;
        if (panel === 'con' || panel === 'dia') drawPanel();
      }),
      (e) => {
        if (e.message !== 'stopped') {
          con = { err: e.message };
          if (panel === 'con' || panel === 'dia') drawPanel();
        }
      },
    );
    lat.ask('sub', B).then(
      set((r) => {
        sub = r;
        if (panel === 'sub' || panel === 'dia') drawPanel();
      }),
      (e) => {
        if (e.message !== 'stopped') {
          sub = { err: e.message };
          if (panel === 'sub' || panel === 'dia') drawPanel();
        }
      },
    );
    WB.snap();
    save();
  }
  const opts = (sel, none) =>
    (none ? `<option value="">${none}</option>` : '') +
    lib.map((B, i) => `<option value="${i}" ${i === sel ? 'selected' : ''}>${esc(B.name)} (${B.n})</option>`).join('');
  let second = null,
    vf = { b: null, c: null, s: 0, q: 0, S: [], Q: [] };
  function drawAll() {
    math.words = new Set(
      lib
        .flatMap((B) => (B.labels || []).flatMap((l) => l.match(/[a-ză]{2,}/g) || []))
        .filter(
          (w) =>
            w.length < 6 &&
            !/^(am|an|as|at|be|by|do|go|he|if|in|is|it|me|my|no|of|on|or|so|to|up|us|we|all|and|any|are|for|has|its|not|one|the|two|was|with|then|that|this|from|into|both|each|more|less|term|terms|maps|sets|block|class|chain|every|least|right|left|side)$/.test(
              w,
            ),
        ),
    );
    $('g-lib').innerHTML = opts(cur);
    $('g-del').disabled = lib.length < 2;
    $('g-undo').disabled = !undo.length;
    if (second === null || second >= lib.length) second = lib.length > 1 ? (cur ? 0 : 1) : 0;
    $('g-second').innerHTML = opts(second);
    for (const s of [$('m-b'), $('me-b')]) {
      const o = s.value,
        ok = lib.map((_, i) => i).filter((i) => E.similar(A(), lib[i])),
        v = o !== '' && ok.includes(+o) ? +o : cur;
      s.innerHTML = ok
        .sort((x, y) => (y === cur) - (x === cur) || x - y)
        .map(
          (i) =>
            `<option value="${i}" ${i === v ? 'selected' : ''}>${i === cur ? '𝔄 itself, ' : ''}${esc(lib[i].name)} (${lib[i].n})</option>`,
        )
        .join('');
    }
    drawPanel();
    drawInfo();
    drawV();
  }

  /* ---------- panels ---------- */
  function drawPanel() {
    for (const b of $('g-tabs').children) b.setAttribute('aria-pressed', b.dataset.p === panel);
    if (panel === 'table') drawTable();
    else if (panel === 'dia') drawDia();
    else drawLat(panel);
  }
  function drawTable() {
    const B = A(),
      o = B.ops[opi] || B.ops[0],
      n = B.n;
    let h = '';
    if (!B.ops.length) {
      $('g-panel').innerHTML = '<p>No operations.</p>';
      return;
    }
    h += `<div class="chips" id="g-ops">${B.ops.map((p, i) => `<button data-o="${i}" aria-pressed="${p === o}">${esc(p.name)}<span class="sm"> /${p.ar}</span></button>`).join('')}</div>`;
    const L = (x) => esc(lb(B, x)),
      td = (i) => `<td><button data-c="${i}" class="${cell === i ? 'on' : ''}">${L(o.t[i])}</button></td>`,
      big = o.t.length > 1300;
    if (big)
      h += `<p>This table has ${o.t.length.toLocaleString('en')} entries, too many to show. It is used in full in every computation.</p>`;
    else if (o.ar === 0) h += `<table class="op"><tr>${td(0)}</tr></table>`;
    else if (o.ar === 1)
      h += `<div class="scroll"><table class="op"><tr><th>x</th>${E.range(n)
        .map((x) => `<th>${L(x)}</th>`)
        .join('')}</tr><tr><th>${esc(o.name)}</th>${E.range(n).map(td).join('')}</tr></table></div>`;
    else {
      const sl = n ** (o.ar - 2);
      h += `<div class="slices">`;
      for (let s = 0; s < sl; s++) {
        let v = s,
          pre = [];
        for (let j = 0; j < o.ar - 2; j++) {
          pre.unshift(v % n);
          v = (v / n) | 0;
        }
        h += `<div class="scroll"><table class="op"><tr><th>${o.ar === 2 ? esc(o.name) : esc(o.name) + '(' + pre.map(L).join(',') + ',·,·)'}</th>${E.range(
          n,
        )
          .map((y) => `<th>${L(y)}</th>`)
          .join('')}</tr>${E.range(n)
          .map(
            (x) =>
              `<tr><th>${L(x)}</th>${E.range(n)
                .map((y) => td((s * n + x) * n + y))
                .join('')}</tr>`,
          )
          .join('')}</table></div>`;
      }
      h += '</div>';
    }
    if (cell !== null && !big) {
      const ix = [];
      let v = cell;
      for (let j = 0; j < o.ar; j++) {
        ix.unshift(v % n);
        v = (v / n) | 0;
      }
      h += `<p style="margin:12px 0 6px;font-weight:500">${esc(o.name)}${o.ar ? '(' + ix.map(L).join(', ') + ')' : ''} =</p><div class="vals" id="g-vals">${E.range(
        n,
      )
        .map((y) => `<button data-y="${y}" aria-pressed="${o.t[cell] === y}">${L(y)}</button>`)
        .join('')}</div>`;
    } else if (!big)
      h += `<p class="sm" style="margin-top:10px">Tap an entry to change it.${o.ar >= 2 ? ' Rows give the ' + (o.ar === 2 ? 'first' : 'second-to-last') + ' argument, columns the last.' : ''}</p>`;
    if (!short(B))
      h += `<details><summary>Elements</summary><p class="sm" style="overflow-wrap:anywhere">${B.labels.map((l, i) => i + ' = ' + esc(l)).join('; ')}</p></details>`;
    $('g-panel').innerHTML = h;
  }
  // Horizontal positions, in units of the smallest gap within a rank. Several drawings are tried and the clearest one is kept.
  const ucache = new WeakMap();
  function units(L) {
    if (ucache.has(L.up)) return ucache.get(L.up);
    const N = L.N,
      row = [];
    L.rank.forEach((r, i) => (row[r] = row[r] || []).push(i));
    const down = Array.from({ length: N }, () => []);
    L.up.forEach((u, i) => u.forEach((j) => down[j].push(i)));
    const E = L.up.flatMap((u, i) => u.map((j) => [i, j])),
      most = Math.max(...row.map((l) => l.length)) - 1;
    const bary = () => {
      const x = Array(N).fill(0);
      row.forEach((l) => l.forEach((i, k) => (x[i] = k - (l.length - 1) / 2)));
      for (let it = 0; it < 40; it++)
        for (const l of it % 2 ? row : row.slice().reverse()) {
          const want = l
            .map((i) => {
              const nb = [...L.up[i], ...down[i]];
              return [nb.length ? nb.reduce((s, j) => s + x[j], 0) / nb.length : x[i], i];
            })
            .sort((a, b) => a[0] - b[0] || x[a[1]] - x[b[1]]);
          const mean = want.reduce((s, w) => s + w[0], 0) / l.length,
            p = want.map((w) => w[0]);
          for (let k = 1; k < p.length; k++) p[k] = Math.max(p[k], p[k - 1] + 1);
          const sh = mean - p.reduce((s, v) => s + v, 0) / p.length;
          want.forEach((w, k) => (x[w[1]] = p[k] + sh));
        }
      return x;
    };
    const even = (x) => {
      const y = Array(N);
      row.forEach((l) =>
        [...l].sort((a, b) => x[a] - x[b] || a - b).forEach((i, k) => (y[i] = k - (l.length - 1) / 2)),
      );
      return y;
    };
    const norm = (x) => {
      let m = 1 / 0;
      for (const l of row) {
        const v = l.map((i) => x[i]).sort((a, b) => a - b);
        for (let k = 1; k < v.length; k++) m = Math.min(m, v[k] - v[k - 1]);
      }
      return m < 0.05 ? null : m === 1 / 0 ? x : x.map((v) => v / m);
    };
    const score = (x) => {
      let lo = 1 / 0,
        hi = -1 / 0;
      for (const v of x) {
        lo = Math.min(lo, v);
        hi = Math.max(hi, v);
      }
      const w = hi - lo,
        mid = (lo + hi) / 2;
      if (w > most * 1.8 + 1.5) return 1 / 0;
      let s = 0.6 * Math.max(0, w - most);
      const slopes = new Set();
      let run = 0;
      for (const l of row) {
        const c = l.reduce((t, i) => t + x[i], 0) / l.length - mid;
        s += 0.35 * Math.abs(c);
      }
      for (let a = 0; a < E.length; a++) {
        const [i, j] = E[a],
          ri = L.rank[i],
          rj = L.rank[j];
        run += (x[j] - x[i]) ** 2;
        {
          const sl = Math.round(((x[j] - x[i]) / (rj - ri)) * 20);
          if (sl) slopes.add(sl);
        }
        for (let r = ri + 1; r < rj; r++) {
          const t = x[i] + ((x[j] - x[i]) * (r - ri)) / (rj - ri);
          for (const k of row[r]) if (Math.abs(x[k] - t) < 0.45) s += 6;
        }
        for (let b = 0; b < a; b++) {
          const [p, q] = E[b];
          if (p === i || q === j || p === j || q === i) continue;
          const lo = Math.max(ri, L.rank[p]),
            hi = Math.min(rj, L.rank[q]);
          if (lo >= hi) continue;
          const at = (u, v, r) => x[u] + ((x[v] - x[u]) * (r - L.rank[u])) / (L.rank[v] - L.rank[u]),
            d1 = at(i, j, lo) - at(p, q, lo),
            d2 = at(i, j, hi) - at(p, q, hi);
          if (d1 * d2 < -1e-9) s += 1.5;
          else if (Math.abs(d1) < 1e-6 && Math.abs(d2) < 1e-6) s += 8;
        }
      }
      return s + (2 * run) / Math.max(1, E.length) + (5 * slopes.size) / Math.max(6, E.length);
    };
    let best = bary(),
      bs = score(best);
    if (bs === 1 / 0) bs = 1e9;
    if (N > 2 && N <= 64 && E.length <= 170) {
      const le = Array.from({ length: N }, () => new Set()),
        ord = [...Array(N).keys()].sort((a, b) => L.rank[a] - L.rank[b]);
      for (const i of ord) {
        le[i].add(i);
        for (const d of down[i]) for (const v of le[d]) le[i].add(v);
      }
      const J = ord.filter((i) => down[i].length === 1),
        k = J.length;
      let seed = 7;
      const rnd = () => (seed = (seed * 1103515245 + 12345) & 0x7fffffff) / 0x7fffffff;
      const take = (x) => {
        const s = score(x);
        if (s < bs - 1e-9) {
          bs = s;
          best = x;
        }
      };
      take(even(best));
      if (k && k <= 16) {
        // join irreducibles on one chain share a direction
        const chain = Array(k).fill(-1);
        let c = 0;
        for (let i = 0; i < k; i++)
          if (chain[i] < 0) {
            let last = i;
            chain[i] = c;
            for (let j = i + 1; j < k; j++)
              if (chain[j] < 0 && le[J[j]].has(J[last])) {
                chain[j] = c;
                last = j;
              }
            c++;
          }
        const tries = E.length > 90 ? 120 : 320;
        for (let t = 0; t < tries; t++) {
          const by = t % 2 === 0,
            m = by ? c : k,
            p = [...Array(m).keys()];
          for (let i = m - 1; i > 0; i--) {
            const j = (rnd() * (i + 1)) | 0;
            [p[i], p[j]] = [p[j], p[i]];
          }
          const pw = [1, 1, 1.35, 0.7][(t >> 1) & 3],
            w = p.map((v) => {
              const u = v - (m - 1) / 2;
              return Math.sign(u) * Math.abs(u) ** pw;
            }),
            x = Array(N).fill(0);
          for (let i = 0; i < N; i++)
            J.forEach((j, q) => {
              if (le[i].has(j)) x[i] += by ? w[chain[q]] : w[q];
            });
          const y = norm(x);
          if (y) take(y);
          take(even(x));
        }
      }
      // swap neighbours while that helps
      if (E.length <= 120)
        for (let pass = 0, go = true; go && pass < 4; pass++) {
          go = false;
          for (const l of row) {
            const o = [...l].sort((a, b) => best[a] - best[b]);
            for (let i = 0; i < o.length; i++)
              for (let j = i + 1; j < o.length; j++) {
                const x = best.slice();
                [x[o[i]], x[o[j]]] = [x[o[j]], x[o[i]]];
                const s = score(x);
                if (s < bs - 1e-9) {
                  bs = s;
                  best = x;
                  go = true;
                  [o[i], o[j]] = [o[j], o[i]];
                }
              }
          }
        }
    }
    const lo = Math.min(...best),
      out = { x: best.map((v) => v - lo), span: Math.max(...best) - lo, ranks: row.length };
    ucache.set(L.up, out);
    return out;
  }
  function layout(L, W) {
    const u = units(L),
      gap = Math.max(30, Math.min(96, (W - 60) / Math.max(1, u.span)));
    return { x: u.x.map((v) => v * gap), lo: 0, w: u.span * gap, ranks: u.ranks };
  }
  const moved = { con: new Map(), sub: new Map(), dia: new Map() };
  function latSvg(L, W0, { sel = null, cov = null, fill = null, nums = null, shift = null, key = 'i' } = {}) {
    const g = layout(L, W0),
      W = Math.max(W0, g.w + 60),
      H = Math.min(520, Math.max(200, g.ranks * 64 + 30)),
      r = nums ? 14 : L.N > 150 ? 4 : L.N > 50 ? 6 : 9,
      P = [];
    for (let i = 0; i < L.N; i++) {
      const d = (shift && shift.get(i)) || [0, 0];
      P.push([
        g.x[i] - g.lo + (W - g.w) / 2 + d[0],
        H - 28 - (g.ranks < 2 ? H / 2 - 28 : ((H - 56) * L.rank[i]) / (g.ranks - 1)) + d[1],
      ]);
    }
    let s = '',
      t = '';
    const edges = L.up.reduce((n, u) => n + u.length, 0),
      show = cov && edges <= 50;
    L.up.forEach((u, i) =>
      u.forEach((j) => {
        s += `<line x1="${P[i][0]}" y1="${P[i][1]}" x2="${P[j][0]}" y2="${P[j][1]}" stroke="var(--ink)" stroke-width="${edges > 300 ? 0.5 : 1.2}"/>`;
        if (show) {
          const f = 0.42,
            x = P[i][0] + (P[j][0] - P[i][0]) * f,
            y = P[i][1] + (P[j][1] - P[i][1]) * f;
          t += `<circle cx="${x}" cy="${y}" r="9" fill="var(--plane)"/><text x="${x}" y="${y + 5}">${cov.get(i + '>' + j) || '?'}</text>`;
        }
      }),
    );
    s += t;
    for (let i = 0; i < L.N; i++) {
      const f = i === sel ? 'var(--y)' : fill ? fill(i) : 'var(--bg)';
      s += `<g data-${key}="${i}" ${L.N <= 80 ? 'tabindex="0"' : ''} role="button" aria-label="${esc(L.names[i])}"><circle cx="${P[i][0]}" cy="${P[i][1]}" r="${Math.max(r, L.N > 150 ? 7 : 16)}" fill="transparent"/><circle cx="${P[i][0]}" cy="${P[i][1]}" r="${r}" fill="${f}" stroke="var(--ink)" stroke-width="${i === sel ? 3 : 1.5}"/>${nums ? `<text x="${P[i][0]}" y="${P[i][1] + 5}" style="fill:${i === sel ? '#111' : f === 'var(--ink)' ? 'var(--bg)' : 'var(--ink)'}">${nums(i)}</text>` : ''}</g>`;
    }
    return { s, W, H, P };
  }
  let pos = null;
  function drawLat(kind) {
    const D = kind === 'con' ? con : sub,
      box = $('g-panel'),
      B = A();
    if (!D) {
      box.innerHTML = '<p>Computing…</p>';
      return;
    }
    if (D.err) {
      box.innerHTML = `<p>${esc(D.err)}</p>`;
      return;
    }
    const L = D.lat,
      sel = kind === 'con' ? pickC : pickS;
    if (!L) {
      box.innerHTML = `<p>${D.sets.length} subuniverses, too many to draw.</p>`;
      return;
    }
    const cov = kind === 'con' && D.cov ? new Map(D.cov.map(([a, b, t]) => [a + '>' + b, t])) : null,
      G = latSvg(L, box.clientWidth || 340, { sel, cov, shift: moved[kind] });
    pos = G;
    let t = '';
    if (kind === 'con')
      t = `${L.N} congruence${L.N === 1 ? '' : 's'}, ${D.dist ? 'distributive' : D.mod ? 'modular, not distributive' : 'not modular'}.${D.types && D.types.length ? ` Numbers on the edges are tame congruence types${D.complete ? '' : '; ? marks one too large to compute'}.` : ''}`;
    else
      t = `${L.N} subuniverse${L.N === 1 ? '' : 's'}, ${D.dist ? 'distributive' : D.mod ? 'modular, not distributive' : 'not modular'}.`;
    let d = '<p class="sm">Tap a point to select it. Drag it to tidy the drawing.</p>';
    if (sel !== null && sel < L.N) {
      const tr = [L.ji.includes(sel) ? 'join irreducible' : '', L.mi.includes(sel) ? 'meet irreducible' : '']
        .filter(Boolean)
        .join(', ');
      if (kind === 'con') {
        const p = D.parts[sel],
          m = E.nbl(p);
        d = `<p><b style="overflow-wrap:anywhere">${esc(L.names[sel])}</b><br><span class="sm">${m} block${m === 1 ? '' : 's'}${D.pair[sel] ? `, generated by (${D.pair[sel].map(esc).join(', ')})` : ''}${tr ? ', ' + tr : ''}</span></p><div class="row"><button data-a="quot">Open the quotient</button><button data-a="cong">Open it as an algebra</button><button data-a="a">Set as α</button><button data-a="b">Set as β</button><button data-a="show">Show on the diagram</button></div>`;
      } else {
        const S = D.sets[sel];
        d = `<p><b style="overflow-wrap:anywhere">${esc(L.names[sel])}</b><br><span class="sm">${S.length} element${S.length === 1 ? '' : 's'}${tr ? ', ' + tr : ''}</span></p>${S.length ? '<div class="row"><button data-a="sub">Open as an algebra</button><button data-a="show">Show on the diagram</button></div>' : ''}`;
      }
    }
    if (kind === 'con' && (ab[0] !== null || ab[1] !== null)) {
      const nm = (i) => (i === null ? 'not set' : esc(L.names[i]));
      d += `<p style="margin-top:12px">α = ${nm(ab[0])}<br>β = ${nm(ab[1])}</p>${ab[0] !== null && ab[1] !== null ? '<div class="row"><button data-a="comm">Compute the commutators</button></div>' : ''}<p id="g-comm" style="overflow-wrap:anywhere"></p>`;
    }
    box.innerHTML = `<div class="lat scroll" tabindex="-1"><svg viewBox="0 0 ${G.W} ${G.H}" style="width:${G.W}px;height:${G.H}px">${G.s}</svg></div><p style="margin:10px 0">${t}</p>${d}`;
    const sc = box.firstChild;
    sc.scrollLeft = (sc.scrollWidth - sc.clientWidth) / 2;
  }
  let drag = null,
    dragged = false;
  $('g-panel').addEventListener('pointerdown', (e) => {
    const g = e.target.closest('.lat g[data-i]');
    dragged = false;
    if (!g || panel === 'table') return;
    const i = +g.dataset.i,
      m = moved[panel],
      o = m.get(i) || [0, 0];
    drag = { i, x: e.clientX, y: e.clientY, o, id: e.pointerId };
  });
  addEventListener('pointermove', (e) => {
    if (!drag || e.pointerId !== drag.id) return;
    const dx = e.clientX - drag.x,
      dy = e.clientY - drag.y;
    if (!dragged && Math.hypot(dx, dy) < 6) return;
    dragged = true;
    moved[panel].set(drag.i, [drag.o[0] + dx, drag.o[1] + dy]);
    const svg = document.querySelector('#g-panel .lat svg');
    if (!svg) return;
    if (panel === 'dia') {
      svg.innerHTML = diaSvg($('g-panel').clientWidth).s;
      return;
    }
    const D = panel === 'con' ? con : sub,
      cov = panel === 'con' && D.cov ? new Map(D.cov.map(([a, b, t]) => [a + '>' + b, t])) : null;
    pos = latSvg(D.lat, $('g-panel').clientWidth, { sel: panel === 'con' ? pickC : pickS, cov, shift: moved[panel] });
    svg.innerHTML = pos.s;
  });
  for (const n of ['pointerup', 'pointercancel'])
    addEventListener(n, () => {
      drag = null;
    });

  /* ---------- the diagram of the algebra ---------- */
  const newDia = () => ({ O: null, ord: null, map: null, a: 0, b: 1, circ: null, sel: 0, view: null, all: null });
  let dia = newDia(),
    keepDia = false;
  const inf = (s) => !/[A-Za-z0-9_₀-₉]/.test(s);
  // names for the moving element and the fixed ones: never the name of an element or an operation of the algebra
  const mapVars = (B) => {
    const used = new Set([...E.range(B.n).map((x) => dl(B, x)), ...B.ops.map((o) => o.name)]),
      free = (s) => [...s].filter((v) => !used.has(v)),
      x = free('xyzuvwts')[0] || 'x₁',
      c = free('cdpqrsuvw').filter((v) => v !== x);
    return [x, c[0] || 'c₁', c[1] || 'c₂'];
  };
  function maps(B) {
    const r = [],
      V = mapVars(B);
    B.ops.forEach((o, i) => {
      const N = o.name,
        n = B.n;
      if (o.ar === 1) r.push({ id: 'u' + i, i, s: 'u', w: (x) => (inf(N) ? N + x : `${N}(${x})`) });
      if (o.ar === 2) {
        const w = (x, y) => (inf(N) ? `${x} ${N} ${y}` : `${N}(${x}, ${y})`);
        r.push({ id: 'r' + i, i, s: 'r', w: (x, a = V[1]) => w(x, a) });
        let c = true;
        for (let x = 0; x < n && c; x++)
          for (let y = 0; y < x; y++)
            if (o.t[x * n + y] !== o.t[y * n + x]) {
              c = false;
              break;
            }
        if (!c) r.push({ id: 'l' + i, i, s: 'l', w: (x, a = V[1]) => w(a, x) });
      }
      if (o.ar === 3) r.push({ id: 't' + i, i, s: 't', w: (x, a = V[1], b = V[2]) => `${N}(${x}, ${a}, ${b})` });
    });
    return r;
  }
  const ix = (m, x) =>
      m.s === 'u'
        ? x
        : m.s === 'r'
          ? x * A().n + dia.a
          : m.s === 'l'
            ? dia.a * A().n + x
            : (x * A().n + dia.a) * A().n + dia.b,
    val = (m, x) => A().ops[m.i].t[ix(m, x)];
  function setDia() {
    const B = A(),
      n = B.n;
    if (dia.O) return;
    dia.O = E.orders(B).map((o) => {
      const L = E.lattice([...Array(n).keys()], (x, y) => o.le[x * n + y] === 1);
      return { ...o, L };
    });
    dia.maps = maps(B); // on a circle, elements that the first operation connects stand next to each other
    const gen = (m) => {
      if (m.s === 'u') return;
      let alt = null;
      for (let x = 0; x < n; x++) {
        dia.a = x;
        const f = E.range(n).map((y) => val(m, y));
        if (f.every((v, i) => v === i)) continue;
        if (new Set(f).size > 1) return;
        alt ??= x;
      }
      dia.a = alt ?? 0;
    };
    if (dia.ord === null || dia.ord >= dia.O.length) dia.ord = dia.O.length && units(dia.O[0].L).span <= 9 ? 0 : -1;
    dia.b = Math.min(dia.b, n - 1);
    if (dia.map === null || (dia.map !== '' && !curMap())) {
      const S = new Set(E.ordOps(B)),
        u = dia.maps.filter((m) => m.s === 'u'),
        r = dia.maps.filter((m) => m.s !== 'u' && !S.has(m.i)),
        p = dia.ord >= 0 ? u[u.length - 1] || r[0] : r[0] || u[u.length - 1];
      dia.map = '';
      if (p) {
        dia.map = p.id;
        gen(p);
      }
    }
    if (!dia.circ || dia.circ.length !== n) {
      const m = dia.maps.find((m) => m.s !== 'u' && !E.ordOps(B).includes(m.i)) || dia.maps[0],
        was = dia.a,
        o = [];
      if (m) {
        gen(m);
        const s = new Set();
        for (let i = 0; i < n; i++)
          for (let x = i; !s.has(x); x = val(m, x)) {
            s.add(x);
            o.push(x);
          }
      } else o.push(...E.range(n));
      dia.a = was;
      dia.circ = [];
      o.forEach((x, i) => (dia.circ[x] = i));
    }
    dia.sel = Math.min(dia.sel, n - 1);
    dia.a = Math.min(dia.a, n - 1);
    if (dia.all === null) dia.all = dia.ord < 0;
  }
  const dl = (B, x) => (B.labels && B.labels.every((l) => [...l].length <= 10) ? B.labels[x] : lb(B, x));
  const curMap = () => dia.maps.find((m) => m.id === dia.map) || null;
  function diaSvg(W0) {
    const B = A(),
      n = B.n,
      L = dia.ord >= 0 ? dia.O[dia.ord].L : null,
      m = curMap(),
      lab = (x) => dl(B, x),
      U = L ? units(L) : null,
      long = Math.max(...E.range(n).map((x) => [...lab(x)].length));
    // the roomiest style that fits: label with value, smaller label with value, label only, dot
    const S = [
        { f: 15, g: 13, v: !!m },
        { f: 13, g: 12, v: !!m },
        { f: 13, v: false },
      ],
      wide = (s) => Math.max(s.v ? 34 : 28, s.f * 0.56 * long + 12, s.v ? s.g * 0.56 * (long + 2) + 8 : 0);
    let st, w, h, gap, R;
    for (const s of S) {
      st = s;
      w = wide(s);
      h = s.v ? 42 : 28;
      if (U) {
        gap = U.span ? Math.min(130, (W0 - w - 16) / U.span) : 0;
        if (!U.span || gap >= w + 4) break;
      } else {
        R = Math.min((W0 - w) / 2 - 8, Math.max(94, (n * (w + 34)) / 6.283));
        if (n < 2 || 2 * R * Math.sin(Math.PI / n) >= (s.v ? Math.min(w, h * 1.3) + 8 : Math.min(w, h * 1.3))) break;
      }
    }
    let dot = false;
    if (U && U.span) gap = Math.max(gap, w + 4);
    if (!U && 2 * R * Math.sin(Math.PI / Math.max(2, n)) < h) dot = true;
    const W = U ? Math.max(W0, U.span * gap + w + 16) : W0,
      rows = U ? U.ranks : 0,
      rg = U ? Math.max(h + 18, Math.min(92, 430 / Math.max(1, rows - 1))) : 0,
      H = U ? (rows - 1) * rg + h + 36 : 2 * R + h + 30,
      P = [];
    for (let x = 0; x < n; x++) {
      const d = moved.dia.get(x) || [0, 0],
        t = (2 * Math.PI * dia.circ[x]) / n - Math.PI / 2;
      P.push(
        U
          ? [(W - U.span * gap) / 2 + U.x[x] * gap + d[0], H - 18 - h / 2 - L.rank[x] * rg + d[1]]
          : [W / 2 + R * Math.cos(t) + d[0], H / 2 + R * Math.sin(t) + d[1]],
      );
    }
    const v = dia.view,
      D = v && (v.t === 'c' ? con : sub),
      set = v && v.t === 's' && D && D.sets ? D.sets[v.i] : null,
      cl = v && v.t === 'c' && D && D.parts ? D.parts[v.i] : null,
      on = (x) => (set ? set.includes(x) : cl ? cl[x] === cl[dia.sel] : x === dia.sel);
    let s = '';
    if (L) {
      for (let x = 0; x < n; x++)
        for (const y of L.up[x])
          s += `<line x1="${P[x][0]}" y1="${P[x][1]}" x2="${P[y][0]}" y2="${P[y][1]}" stroke="var(--ink)" stroke-width="${cl && cl[x] === cl[y] ? 7 : 1.1}" ${cl && cl[x] !== cl[y] ? 'opacity=".35"' : ''}/>`;
    }
    if (cl) {
      const g = [...Array(n).keys()],
        f = (x) => (g[x] === x ? x : (g[x] = f(g[x])));
      if (L) for (let x = 0; x < n; x++) for (const y of L.up[x]) if (cl[x] === cl[y]) g[f(x)] = f(y);
      const p = [];
      for (let x = 0; x < n; x++)
        for (let y = 0; y < x; y++)
          if (cl[x] === cl[y]) p.push([Math.hypot(P[x][0] - P[y][0], P[x][1] - P[y][1]), x, y]);
      p.sort((a, b) => a[0] - b[0]);
      for (const [, x, y] of p)
        if (f(x) !== f(y)) {
          g[f(x)] = f(y);
          s += `<line x1="${P[x][0]}" y1="${P[x][1]}" x2="${P[y][0]}" y2="${P[y][1]}" stroke="var(--ink)" stroke-width="7"/>`;
        }
    }
    const bw = dot ? 16 : w,
      bh = dot ? 16 : h;
    const arrow = (x, y, big) => {
      if (x === y) return '';
      const [a, b] = P[x],
        [c, d] = P[y],
        dx = c - a,
        dy = d - b,
        ctl = (k) => [(a + c) / 2 - dy * k, (b + d) / 2 + dx * k],
        hits = (k) => {
          const q = ctl(k);
          let h = 0;
          for (let z = 0; z < n; z++)
            if (z !== x && z !== y)
              for (let t = 0.08; t < 0.95; t += 0.06) {
                const X = (1 - t) ** 2 * a + 2 * t * (1 - t) * q[0] + t * t * c,
                  Y = (1 - t) ** 2 * b + 2 * t * (1 - t) * q[1] + t * t * d;
                if (Math.abs(X - P[z][0]) < bw / 2 + 3 && Math.abs(Y - P[z][1]) < bh / 2 + 3) {
                  h++;
                  break;
                }
              }
          return h;
        };
      let kb = 0.16,
        hb = hits(0.16);
      for (const k of [0.3, -0.3, 0.45, -0.45])
        if (hb) {
          const h = hits(k);
          if (h < hb) {
            hb = h;
            kb = k;
          }
        }
      const q = ctl(kb),
        at = (t) => [
          (1 - t) ** 2 * a + 2 * t * (1 - t) * q[0] + t * t * c,
          (1 - t) ** 2 * b + 2 * t * (1 - t) * q[1] + t * t * d,
        ];
      let t = 1;
      while (t > 0.4) {
        const z = at(t);
        if (Math.abs(z[0] - c) > bw / 2 + 2 || Math.abs(z[1] - d) > bh / 2 + 2) break;
        t -= 0.01;
      }
      const e = at(t),
        z = at(t - 0.05),
        l = Math.hypot(e[0] - z[0], e[1] - z[1]) || 1,
        ux = (e[0] - z[0]) / l,
        uy = (e[1] - z[1]) / l,
        k = big ? 11 : 7,
        r = big ? 7 : 4,
        k1 = [a + (q[0] - a) * t, b + (q[1] - b) * t],
        bs = [e[0] - ux * k, e[1] - uy * k],
        path = `M${a} ${b}Q${k1[0]} ${k1[1]} ${bs[0]} ${bs[1]}`,
        head = `M${e[0]} ${e[1]}L${bs[0] - uy * r} ${bs[1] + ux * r}L${bs[0] + uy * r} ${bs[1] - ux * r}Z`;
      return big
        ? `<path d="${path}" fill="none" stroke="var(--ink)" stroke-width="5"/><path d="${path}" fill="none" stroke="var(--y)" stroke-width="3"/><path d="${head}" fill="var(--y)" stroke="var(--ink)"/>`
        : `<path d="${path}" fill="none" stroke="var(--ink)" stroke-width="1.2" ${L ? 'stroke-dasharray="4 4"' : ''}/><path d="${head}" fill="var(--ink)"/>`;
    };
    if (m && dia.all) for (let x = 0; x < n; x++) if (v || x !== dia.sel) s += arrow(x, val(m, x));
    if (m && !v) s += arrow(dia.sel, val(m, dia.sel), true);
    for (let x = 0; x < n; x++) {
      const [px, py] = P[x],
        k = on(x),
        c = k ? 'style="fill:#111"' : '',
        me = x === dia.sel,
        name = m ? `${m.w(lab(x), lab(dia.a), lab(dia.b))} is ${lab(val(m, x))}` : lab(x);
      s +=
        `<g data-i="${x}" ${n <= 64 ? 'tabindex="0"' : ''} role="button" aria-label="${esc(name)}">` +
        (dot
          ? `<circle cx="${px}" cy="${py}" r="14" fill="transparent"/><circle cx="${px}" cy="${py}" r="7" fill="${k ? 'var(--y)' : 'var(--bg)'}" stroke="var(--ink)" stroke-width="${me ? 3 : 1.3}"/>`
          : `<rect x="${px - w / 2}" y="${py - h / 2}" width="${w}" height="${h}" fill="${k ? 'var(--y)' : 'var(--bg)'}" stroke="var(--ink)" stroke-width="${me ? 2.5 : k ? 2 : 1}"/><text x="${px}" y="${py + (st.v ? -3 : st.f * 0.35)}" style="font-size:${st.f}px${k ? ';fill:#111' : ''}">${esc(lab(x))}</text>${st.v ? `<text x="${px}" y="${py + 14}" style="font-size:${st.g}px;font-weight:400${k ? ';fill:#111' : ''}">↦ ${esc(lab(val(m, x)))}</text>` : ''}`) +
        '</g>';
    }
    return { s, W, H, P, dot };
  }
  const HOW = {
    lattice: '',
    join: 'x ≤ y when x ∘ y = y',
    meet: 'x ≤ y when x ∘ y = x',
    implication: 'x ≤ y when x ∘ y is the constant x ∘ x',
    natural: 'the natural order of ∘',
    sum: 'x ≤ y when y = x ∘ z for some z',
  };
  // what is known about the operation behind the chosen map: its kind and, on a Boolean algebra, its atom structure
  const about = (B, i) => {
    const o = B.ops[i],
      out = [];
    if (B.n > 32) return out;
    dia.kinds ??= (() => {
      const r = E.run('laws', B, {});
      return [...r.lines, ...(r.terms || [])];
    })();
    const Z = E.bool(B);
    if (Z && o.ar === 1 && o.t.every((y, x) => y === Z.N(x))) return [`${o.name}: Boolean complement.`];
    for (const l of dia.kinds) {
      if (Z && l.endsWith('MV-algebra')) continue;
      const c = l.indexOf(': ');
      if (c > 0 && l.slice(0, c).split(', ').includes(o.name)) out.push(l + '.');
    }
    if (Z && o.ar === 1) {
      const R = E.range(B.n),
        J = E.op(B, '∨')?.t,
        le = (x, y) => Z.M(x, y) === x,
        at = R.filter((x) => x !== Z.lo && R.every((y) => !le(y, x) || y === x || y === Z.lo));
      if (J && o.t[Z.lo] === Z.lo && R.every((x) => R.every((y) => o.t[J[x * B.n + y]] === J[o.t[x] * B.n + o.t[y]]))) {
        const f = maps(B).find((m) => m.i === i),
          v = mapVars(B)[0];
        out.push(
          `${f.w(v)} is the join of all atoms that see some atom below ${v}. In modal logic the atoms are the worlds. Here ${at
            .map((p) => {
              const s = at.filter((q) => le(p, o.t[q])).map((q) => dl(B, q));
              return `${dl(B, p)} sees ${s.length ? s.join(', ') : 'nothing'}`;
            })
            .join('; ')}.`,
        );
      }
    }
    if (o.ar === 1 && o.t.every((y, x) => y === x)) out.push('It sends every element to itself.');
    if (!out.length) out.push('It is none of the standard kinds that this page recognises.');
    return out;
  };
  function drawDia() {
    const B = A(),
      n = B.n,
      box = $('g-panel');
    if (n > 64) {
      box.innerHTML = '<p>The diagram is available for up to 64 elements. The tables and both lattices still work.</p>';
      return;
    }
    setDia();
    const G = diaSvg(box.clientWidth || 340),
      m = curMap(),
      O = dia.O,
      vars = mapVars(B),
      L = (x) => esc(dl(B, x)),
      v = dia.view;
    let h = '<div class="set dset">';
    if (O.length)
      h += `<label for="d-ord">Order<select id="d-ord">${O.map((o, i) => `<option value="${i}" ${i === dia.ord ? 'selected' : ''}>${o.how === 'natural' ? 'natural, of ' : 'from '}${esc(o.names.join(', '))}</option>`).join('')}<option value="-1" ${dia.ord < 0 ? 'selected' : ''}>none: a circle</option></select></label>`;
    h += `<label for="d-map">Map<select id="d-map"><option value="">none</option>${dia.maps.map((k) => `<option value="${k.id}" ${k.id === dia.map ? 'selected' : ''}>${vars[0]} ↦ ${esc(k.w(vars[0]))}</option>`).join('')}</select></label>`;
    for (const k of m && m.s !== 'u' ? (m.s === 't' ? ['a', 'b'] : ['a']) : [])
      h += `<label for="d-${k}">Fixed element ${vars[k === 'a' ? 1 : 2]}<select id="d-${k}">${E.range(n)
        .map((x) => `<option value="${x}" ${x === dia[k] ? 'selected' : ''}>${L(x)}</option>`)
        .join('')}</select></label>`;
    if (m) h += `<button data-b="all" aria-pressed="${dia.all}">All arrows</button>`;
    h += '</div>';
    h += `<div class="lat dia scroll" tabindex="-1"><svg viewBox="0 0 ${G.W} ${G.H}" style="width:${G.W}px;height:${G.H}px" role="group" aria-label="Diagram of the algebra">${G.s}</svg></div>`;
    if (dl(B, 0) !== E.lab(B, 0) || G.dot)
      h += `<p class="sm" style="margin-top:8px">Selected: ${esc(E.lab(B, dia.sel))}</p>`;
    const o = O[dia.ord];
    if (o && HOW[o.how])
      h += `<p class="sm" style="margin:8px 0 0">Here ${esc(HOW[o.how].replaceAll('∘', o.names[0]))}.</p>`;
    if (m && n <= 40)
      h += `<p style="margin:12px 0 6px;font-weight:500">Value of ${esc(m.w(dl(B, dia.sel), dl(B, dia.a), dl(B, dia.b)))}</p><div class="vals" id="d-vals">${E.range(
        n,
      )
        .map((y) => `<button data-w="${y}" aria-pressed="${val(m, dia.sel) === y}">${L(y)}</button>`)
        .join('')}</div>`;
    if (m) {
      const l = about(B, m.i);
      h += `<h3>The operation ${esc(B.ops[m.i].name)}</h3><div class="opk">${l.map((x) => `<p class="sm" style="margin:0 0 6px">${esc(x)}</p>`).join('')}</div><p class="sm" style="margin:0">All its values are in the Tables tab.</p>`;
    }
    const chips = (t, D, N, names, skip) => {
      if (!D) return '<p class="sm">Computing…</p>';
      if (D.err) return `<p class="sm">${esc(D.err)}</p>`;
      const all = E.range(N).filter((i) => !skip(i)),
        l = all.slice(0, 24);
      if (v && v.t === t && !l.includes(v.i)) l.push(v.i);
      return `<div class="chips dch">${l.map((i) => `<button data-${t}="${i}" aria-pressed="${!!v && v.t === t && v.i === i}">${esc(names(i))}</button>`).join('')}</div>${all.length > l.length ? `<p class="sm" style="margin-top:6px">${l.length} of ${all.length}. The rest are in the ${t === 's' ? 'Subalgebras' : 'Congruences'} tab.</p>` : ''}`;
    };
    h +=
      '<h3>Subalgebras</h3>' +
      chips(
        's',
        sub,
        sub && sub.sets ? sub.sets.length : 0,
        (i) => (sub.sets[i].length === n ? '𝔄' : sub.names[i]),
        (i) => !sub.sets[i].length,
      ) +
      '<h3>Congruences</h3>' +
      chips(
        'c',
        con,
        con && con.parts ? con.parts.length : 0,
        (i) => con.lat.names[i],
        () => false,
      );
    h += `<p class="sm" style="margin-top:10px">${m ? `The line ↦ in a box shows the element that the map sends it to. ` : ''}${!v ? `Tap an element to select it${m && n <= 40 ? ', then tap a value to change the operation' : ''}. Tap a subalgebra or a congruence to see it here.` : v.t === 's' ? 'Yellow marks the elements of the subalgebra.' : 'Thick lines join congruent elements. Yellow marks the class of the selected element.'}</p>`;
    const old = box.querySelector('.dia'),
      sl = old ? old.scrollLeft : null;
    box.innerHTML = h;
    const sc = box.querySelector('.dia');
    sc.scrollLeft = sl === null ? (sc.scrollWidth - sc.clientWidth) / 2 : sl;
  }
  function diaClick(q, e) {
    let b;
    if ((b = q('[data-w]'))) {
      const m = curMap(),
        i = ix(m, dia.sel),
        y = +b.dataset.w;
      if (A().ops[m.i].t[i] !== y)
        edit((B) => {
          B.ops[m.i].t[i] = y;
        });
      $('d-vals')?.children[y]?.focus();
      return true;
    }
    if ((b = q('[data-i]'))) {
      if (dragged) {
        dragged = false;
        return true;
      }
      dia.sel = +b.dataset.i;
      if (dia.view && dia.view.t === 's') dia.view = null;
      drawPanel();
      if (e.detail === 0) document.querySelector(`.dia [data-i="${dia.sel}"]`)?.focus();
      return true;
    }
    for (const t of ['s', 'c'])
      if ((b = q(`.dch [data-${t}]`))) {
        const i = +b.dataset[t];
        dia.view = dia.view && dia.view.t === t && dia.view.i === i ? null : { t, i };
        drawPanel();
        document.querySelector(`.dch [data-${t}="${i}"]`)?.focus();
        return true;
      }
    if (q('[data-b]')) {
      dia.all = !dia.all;
      drawPanel();
      return true;
    }
    return false;
  }
  $('g-panel').addEventListener('change', (e) => {
    const t = e.target,
      v = t.value;
    if (t.id === 'd-ord') {
      dia.ord = +v;
      dia.all = dia.ord < 0;
      moved.dia.clear();
    } else if (t.id === 'd-map') dia.map = v;
    else if (t.id === 'd-a') dia.a = +v;
    else if (t.id === 'd-b') dia.b = +v;
    else return;
    drawPanel();
    $(t.id)?.focus();
  });

  /* ---------- facts ---------- */
  // facts fold by group; on a phone only the first group starts open
  const shut = new Set();
  $('g-info').addEventListener('click', (e) => {
    const s = e.target.closest('summary');
    if (!s) return;
    const all = [...$('g-info').querySelectorAll('.fg')];
    setTimeout(() => {
      shut.clear();
      shut.add('');
      for (const d of all) if (!d.open) shut.add(d.dataset.f);
    });
  });
  function drawInfo() {
    const B = A(),
      o = info;
    let h = `<div class="ver"><b style="overflow-wrap:anywhere">${esc(B.name)}</b><p>${B.n} element${B.n === 1 ? '' : 's'}; operations ${B.ops.map((p) => esc(p.name) + ' (' + p.ar + ')').join(', ') || 'none'}</p></div>`;
    if (!o) h += '<div class="ver"><p>Computing…</p></div>';
    else if (o.err) h += `<div class="ver"><p>${esc(o.err)}</p></div>`;
    else
      h += o.groups
        .map(
          (g, i) =>
            `<details class="fg" data-f="${g.h}" ${shut.has(g.h) || (!shut.size && i && innerWidth <= 820) ? '' : 'open'}><summary><h3 class="fh">${g.h}</h3></summary><dl class="facts">${g.rows.map(([k, v, w]) => `<div><dt>${esc(k)}</dt><dd>${esc(v)}${w ? `<p>${esc(w)}</p>` : ''}</dd></div>`).join('')}</dl></details>`,
        )
        .join('');
    $('g-info').innerHTML = h;
    drawLogic();
  }

  /* ---------- computations ---------- */
  const T = [
    [
      'Variety V(𝔄)',
      [
        ['vprofile', 'Profile of V(𝔄)'],
        ['subvar', 'Lattice of subvarieties'],
        ['si', 'Subdirectly irreducibles'],
        ['vcep', 'Congruence extension and amalgamation'],
        ['supap', 'Superamalgamation'],
        ['types', 'Omitted types'],
        ['spec', 'Free spectrum'],
        ['free', 'Free algebra on k generators'],
      ],
    ],
    [
      'Congruence conditions',
      [
        ['cd', 'Distributive', 'path'],
        ['cm', 'Modular', 'path'],
        ['perm', 'n-permutable', 'path'],
        ['sd', 'Semidistributive', 'path'],
        ['sdmeet', 'Meet-semidistributive'],
      ],
    ],
    [
      'Terms',
      [
        ['maltsev', 'Maltsev', 'term'],
        ['majority', 'Majority', 'term'],
        ['minority', 'Minority', 'term'],
        ['pixley', 'Pixley', 'term'],
        ['semilattice', 'Semilattice', 'term'],
        ['diff', 'Difference'],
        ['taylor', 'Taylor', 'term'],
        ['weak3', 'Weak 3-edge', 'term'],
      ],
    ],
    [
      'Terms of arity k',
      [
        ['nu', 'Near-unanimity', 'term'],
        ['wnu', 'Weak near-unanimity', 'term'],
        ['qwnu', 'Quasi weak near-unanimity', 'term'],
        ['edge', 'k-edge', 'term'],
        ['cyclic', 'Cyclic'],
      ],
    ],
    [
      'Structure of 𝔄',
      [
        ['decomp', 'Decompositions'],
        ['primality', 'Primality and relatives'],
        ['center', 'Center'],
        ['bases', 'Generating sets'],
        ['finv', 'Fully invariant congruences'],
        ['qcrit', 'Quasicritical'],
        ['qcong', 'Quasicritical congruences'],
        ['upoly', 'Unary polymorphisms'],
      ],
    ],
    [
      'Recognise 𝔄',
      [
        ['laws', 'What kind of algebra is it?'],
        ['slaws', 'Short laws'],
        ['latt', 'Lattice profile'],
        ['filters', 'Filters and ideals'],
        ['dual', 'Dual structure'],
        ['latin', 'Latin squares'],
        ['tmon', 'Translation monoid'],
        ['axioms', 'Cylindric and relation algebra axioms'],
      ],
    ],
    [
      'With 𝔅',
      [
        ['inV', '𝔅 in V(𝔄)', 'B'],
        ['inQ', '𝔅 in SP(𝔄)', 'B'],
        ['subdir', 'Subdirect products of 𝔄 and 𝔅', 'B'],
        ['homs', 'Homomorphisms 𝔄 → 𝔅', 'B'],
        ['clone', 'Operations of 𝔅 as terms of 𝔄', 'B'],
      ],
    ],
  ];
  const cap = () => +$('g-cap').value,
    K = () => +$('g-k').value;
  /* ---------- questions: what each one asks, and other words for it ---------- */
  const W = {
    vprofile: [
      'All main properties of V(𝔄), each with the theorem it rests on.',
      'cd cm cep ap es sap semisimple edpc discriminator arithmetical variety properties finitely based finite basis surjective epimorphisms strong amalgamation',
    ],
    subvar: [
      'Every subvariety when V(𝔄) is congruence distributive, with CEP, AP, ES, SAP and semisimplicity.',
      'birkhoff jonsson surjective epimorphisms strong amalgamation',
    ],
    si: ['Those in HS(𝔄). By Jónsson’s Lemma they are all of them when V(𝔄) is congruence distributive.', 'birkhoff'],
    vcep: [
      'The CEP and the AP for V(𝔄), with the algebras that break them.',
      'cep ap amalgamation property v-formation',
    ],
    supap: [
      'Whether V(𝔄) has amalgams where x ≤ y, for x and y from different sides, always gives a z in the common part with x ≤ z ≤ y.',
      'supap strong amalgamation order interpolation',
    ],
    types: [
      'Which tame congruence types never occur in finite members of V(𝔄), and what follows.',
      'tame congruence theory hobby mckenzie tct',
    ],
    spec: ['The sizes |F(1)|, |F(2)|, … of the free algebras in V(𝔄).', 'free algebra size number'],
    free: ['The free algebra in V(𝔄) on k generators, element by element as terms.', 'clone term operations'],
    cd: ['Jónsson terms for V(𝔄), or why there are none.', 'congruence distributive jonsson terms'],
    cm: ['Gumm terms for V(𝔄), or why there are none.', 'congruence modular gumm day terms'],
    perm: ['Whether congruences in V(𝔄) n-permute for some n, with terms.', 'permutable hagemann mitschke terms'],
    sd: ['Both semidistributive laws for the congruence lattices of V(𝔄), with terms.', 'congruence semidistributive'],
    sdmeet: [
      'The law SD(∧) for congruence lattices. For finite 𝔄 it holds exactly when V(𝔄) omits types 1 and 2.',
      'congruence meet semidistributive bounded width',
    ],
    maltsev: [
      't(x,y,y) = x and t(x,x,y) = y. It exists exactly when congruences in V(𝔄) permute.',
      'malcev mal’cev permutable',
    ],
    majority: ['t(x,x,y) = t(x,y,x) = t(y,x,x) = x. It makes V(𝔄) congruence distributive.', 'median'],
    minority: ['t(x,y,y) = t(y,x,y) = t(y,y,x) = x.', ''],
    pixley: [
      't(x,y,y) = t(x,y,x) = x and t(x,x,y) = y. It exists exactly when V(𝔄) is arithmetical.',
      'arithmetical 2/3-minority',
    ],
    semilattice: ['A binary term that is idempotent, commutative and associative.', ''],
    diff: ['t(x,x,y) = y, and t(x,y,y) = x up to the commutator [θ,θ] for θ = Cg(x,y).', 'commutator'],
    taylor: ['Tested with a 4-ary term. For finite 𝔄 it exists exactly when V(𝔄) omits type 1.', 'siggers csp'],
    weak3: ['An idempotent t with t(y,y,x,x) = t(y,x,y,x) = t(x,x,x,y).', 'weak edge'],
    nu: [
      'A k-ary term that returns x whenever at most one of its arguments differs from x.',
      'near unanimity nu baker pixley',
    ],
    wnu: ['An idempotent k-ary t with t(y,x,…,x) = t(x,y,…,x) = … = t(x,…,x,y).', 'weak near unanimity wnu csp'],
    qwnu: ['The equations of a weak near-unanimity term, but t need not be idempotent.', 'quasi weak near unanimity'],
    edge: ['For some k it exists exactly when 𝔄 has few subpowers.', 'edge term few subpowers'],
    cyclic: ['For idempotent 𝔄: an idempotent k-ary t with t(x₁,…,xₖ) = t(x₂,…,xₖ,x₁).', 'cyclic term csp'],
    decomp: [
      'Direct factors of 𝔄, and a subdirect decomposition into irreducible ones.',
      'direct product indecomposable subdirect birkhoff',
    ],
    primality: [
      'Primal, semiprimal, quasiprimal, functionally complete and related properties.',
      'discriminator primal functionally complete',
    ],
    center: ['The center of 𝔄, as a congruence.', 'centre commutator abelian'],
    bases: ['All generating sets from which no element can be dropped.', 'generators rank basis'],
    finv: ['The congruences that every endomorphism preserves.', 'fully invariant endomorphism'],
    qcrit: ['Whether 𝔄 lies outside the quasivariety generated by its proper subalgebras.', 'quasivariety'],
    qcong: ['The congruences whose quotient is quasicritical.', 'quasivariety'],
    upoly: [
      'The unary maps that preserve every congruence, and which of them are polynomials.',
      'affine complete polynomial',
    ],
    laws: [
      'What each operation makes of 𝔄: a group, a lattice, a Heyting algebra and so on.',
      'recognise recognize identify associative commutative',
    ],
    slaws: [
      'Short equations that hold in 𝔄, leaving out those the others were found to prove.',
      'identities axioms equations',
    ],
    latt: [
      'Length, width, atoms and irreducibles, and whether it is distributive, modular, complemented and more.',
      'lattice modular distributive complemented',
    ],
    filters: ['All filters and ideals of a lattice, with the prime and the maximal ones.', 'ultrafilter prime'],
    dual: [
      'The atom structure of a Boolean algebra with operators, or the join irreducibles of a distributive lattice.',
      'stone kripke frame birkhoff jonsson tarski atoms',
    ],
    latin: [
      'Whether an operation table is a Latin square, with its transversals and an orthogonal mate.',
      'quasigroup orthogonal',
    ],
    tmon: [
      'The monoid generated by all maps x ↦ f(c₁, …, x, …, cₘ), where the cᵢ are fixed elements.',
      'syntactic monoid multiplication semigroup',
    ],
    axioms: [
      'Tests the axioms of CAₙ or of relation algebras one by one, and representability in dimension 2.',
      'ca2 ca3 representable rca tarski',
    ],
    inV: [
      'Whether 𝔅 lies in the variety of 𝔄, or an equation that holds in 𝔄 and fails in 𝔅.',
      'membership variety equation',
    ],
    inQ: ['Whether 𝔅 embeds in a power of 𝔄, that is, lies in its quasivariety.', 'quasivariety membership isp'],
    subdir: [
      'All subalgebras of 𝔄 × 𝔅 that project onto both, and which of them are fibre products.',
      'fleischer pullback',
    ],
    homs: ['All homomorphisms from 𝔄 to 𝔅.', 'embeddings morphisms isomorphism isomorphic'],
    clone: ['Which operations of 𝔅 are terms of 𝔄, when both have the same elements.', 'term equivalent definable'],
  };
  const go = (f, t) => () => {
      reveal(f);
      if (t) {
        const e = $(t);
        e.focus({ preventScroll: true });
      }
    },
    form = (k) => () => {
      if ($('f-' + k).hidden) $('g-' + k).click();
      $('f-' + k).scrollIntoView({ block: 'nearest' });
    };
  const TOOLS = [
    [
      'Analyse the logic of 𝔄',
      'Algebraizability, completeness, deduction theorems, Beth properties and interpolation.',
      'semantics post hallden halldén structural local craig definability compact decidable hilbert designated',
      go('s-logic', 'l-run'),
    ],
    [
      'Test a consequence',
      'Whether premises entail a formula in the logic of 𝔄, as in p, p→q ⊨ q.',
      'entailment valid tautology logic',
      go('s-logic', 'l-q'),
    ],
    [
      'Leibniz congruence',
      'The largest congruence compatible with the designated elements.',
      'blok pigozzi syntactic logic',
      go('s-logic', 'l-leib'),
    ],
    [
      'Lindenbaum algebra of a theory',
      'The formulas up to equal value in all models of a theory, with its models and the theories above it.',
      'lindenbaum tarski formula algebra models consequence tautological',
      go('s-mean', 'me-src'),
    ],
    [
      'Meaning algebras of the models',
      'The subalgebras of 𝔄 formed by the values of all formulas in one model.',
      'algm alg concept algebra model semantics',
      go('s-mean', 'me-src'),
    ],
    [
      'A theory for a given algebra',
      'Finds axioms whose Lindenbaum algebra is a given algebra.',
      'lindenbaum inverse back axioms diagram presentation',
      go('s-mean', 'me-b'),
    ],
    [
      'Consequences as quasi-equations',
      'Translates p, p → q ⊨ q into a quasi-equation, and back.',
      'translate translation algebraization bridge blok pigozzi',
      go('s-mean', 'me-t'),
    ],
    [
      'Known logics',
      'Classical, S5, Gödel, inquisitive, Łukasiewicz, Kleene, LP, Belnap–Dunn, two-variable and arrow logic.',
      'propositional modal intuitionistic many-valued paraconsistent start example',
      go('s-logic', 'l-known'),
    ],
    [
      'Known results',
      'Published numbers and theorems that the page works out again and compares with their source.',
      'verify trust evidence literature sources benchmark check',
      go('s-known'),
    ],
    [
      'Structurally complete',
      'Whether every rule that preserves validity is derivable.',
      'admissible rules logic',
      go('s-logic', 'l-sc'),
    ],
    [
      'Prove or refute from axioms',
      'Whether an equation follows from a list of axioms, in all algebras.',
      'proof theory knuth bendix prover counterexample',
      go('s-theory', 'h-goal'),
    ],
    [
      'Generators and relations',
      'Works out the algebra given by generators and relations.',
      'finitely presented presentation todd coxeter word problem',
      go('s-theory', 'h-rel'),
    ],
    [
      'Free algebra with defining relations',
      'The terms in some generators, where equations such as x∧y = x hold for these generators.',
      'finitely presented presentation conditionally free generators quotient equations',
      go('s-rel', 'fr-s'),
    ],
    [
      'Search all small algebras',
      'Finds all algebras of a given kind and size with the equations and properties you set.',
      'modal boolean algebra with operators s4 cylindric mace4 enumerate find example counterexample',
      go('s-search', 's-pre'),
    ],
    [
      'Find an amalgam',
      'Amalgamates two algebras over a common subalgebra.',
      'v-formation amalgamation',
      go('s-amalg', 'v-b'),
    ],
    [
      'Pushout or coproduct',
      'The free way to put two algebras together in V(𝔄).',
      'free product amalgamated',
      go('s-amalg', 'v-cop'),
    ],
    [
      'Product, power or matrix power',
      '𝔄 × 𝔅, 𝔄ᵏ and 𝔄^[k] as new algebras.',
      'direct product',
      go('s-build', 'b-prod'),
    ],
    [
      'Ordinal sum',
      'Puts one bounded lattice or Heyting algebra on top of another.',
      'glued sum',
      go('s-build', 'b-sum'),
    ],
    ['Complex algebra', 'The algebra of all subsets of 𝔄.', 'power set subsets', go('s-build', 'b-cm')],
    ['Neat reduct', 'Lowers the dimension of a cylindric algebra.', 'cylindric dimension', go('s-build', 'b-nr')],
    [
      'Relativization',
      'Restricts a Boolean algebra with operators to the part below an element.',
      'relativize cylindric',
      go('s-build', 'b-el'),
    ],
    [
      'Reduct, or a new term operation',
      'Drops operations, or adds one defined by a term.',
      'expansion define operation',
      go('s-build', 'tm'),
    ],
    ['Generate a subalgebra', 'The subuniverse generated by some elements.', 'sg subuniverse', go('s-gen', 'ge')],
    [
      'Generate a congruence',
      'The congruence generated by some pairs, with a chain that explains it.',
      'cg principal maltsev chain theta',
      go('s-gen', 'ge'),
    ],
    [
      'Generate inside a power',
      'The subalgebra of a power of 𝔄 generated by tuples.',
      'subpower membership tuples',
      go('s-power', 'sp'),
    ],
    [
      'Quotient by a congruence',
      'Choose a congruence in its lattice, then open the quotient.',
      'factor',
      () => {
        panel = 'con';
        drawPanel();
        $('g-tabs').scrollIntoView({ block: 'start' });
      },
    ],
    [
      'Commutator [α, β]',
      'Choose two congruences in the lattice.',
      'abelian nilpotent solvable centrality',
      () => {
        panel = 'con';
        drawPanel();
        $('g-tabs').scrollIntoView({ block: 'start' });
      },
    ],
    [
      'Algebra from atoms',
      'Boolean algebras with any functions or operators, from their atoms.',
      'boolean function additive monotone cylindric relation kripke frame atom structure new',
      () => {
        form('new')();
        setMode('a');
      },
    ],
    [
      'Algebras from axioms',
      'Finds the algebras of a given size that satisfy your axioms.',
      'define axiomatize model theory equations new create',
      () => {
        form('new')();
        setMode('y');
      },
    ],
    [
      'Define a homomorphism',
      'Extends values on some elements to a homomorphism, or shows why there is none.',
      'map morphism embedding isomorphism kernel image extend',
      go('s-hom', 'm-v'),
    ],
    [
      'Algebra from relations',
      'Cylindric and relation set algebras generated by relations on a small base.',
      'cylindric set algebra new base',
      () => {
        form('new')();
        setMode('r');
      },
    ],
    [
      'Automorphisms, simplicity and other basics',
      'The overview next to the diagram: generators, automorphisms, endomorphisms, simplicity, commutator.',
      'facts simple indecomposable identities',
      () => $('g-info').scrollIntoView({ block: 'start' }),
    ],
    [
      'Check an equation or a sentence',
      'Equations, quasi-identities and first-order sentences in 𝔄.',
      'identity identities quasi-identity first order formula law',
      () => {
        $('s-compute').scrollIntoView({ block: 'start' });
        $('ask-d').open = true;
        $('ask-q').focus({ preventScroll: true });
      },
    ],
    ['Ultraproducts', 'Why there is no button for them.', 'ultrapower łoś los', go('s-how')],
    [
      'Example algebras',
      'Ninety-eight algebras to start from.',
      'library list boolean modal lattice cylindric relation heyting group ring semigroup',
      form('ex'),
    ],
    ['LaTeX', 'Tables, diagrams, lattices and results for a paper.', 'tikz export', form('tex')],
    ['Save or link', 'A .ua file for UACalc, or a link to this algebra.', 'share uacalc export url', form('save')],
  ];
  const NQ = T.reduce((s, g) => s + g[1].length, 0),
    LQ = T.flatMap(([g, l]) => l.map(([id, t, k]) => [id, t, k || '', g]));
  const card = ([id, t, k]) =>
    `<button type="button" data-t="${id}" data-k="${k}"><b>${t}</b><span>${W[id][0]}</span></button>`;
  // what sort of algebra it is, only to choose which questions to put first
  function sort(B) {
    const nm = B.ops.map((o) => o.name),
      un = B.ops.filter((o) => o.ar === 1).length;
    if (B.n > 64 || B.n < 2) return '';
    const bin = B.ops.filter((o) => o.ar === 2);
    if (E.boolRed(B)) {
      if (nm.some((x) => /^(c[₀₁₂₃0-3]|d[₀₁₂₃0-3]{2}|;|conv|Id)$/.test(x))) return 'cyl';
      return un > 1 || bin.length > 3 ? 'bao' : 'bool';
    }
    if (E.latRed(B)) return bin.some((o) => /→|⇒|->|imp/.test(o.name)) ? 'hey' : 'lat';
    const k = bin.map((o) => E.kindOf(B, o).k);
    if (k.some((x) => /group\b/.test(x) && !/semigroup|groupoid|quasigroup/.test(x)))
      return bin.length > 1 ? 'ring' : 'group';
    if (k.some((x) => /loop|quasigroup/.test(x))) return 'quasi';
    if (k.some((x) => /semilattice/.test(x))) return 'semil';
    if (k.some((x) => /semigroup|monoid|band/.test(x))) return 'semi';
    return '';
  }
  const SUG = {
    cyl: ['a Boolean algebra with operators', ['axioms', 'dual', 'subvar', 'vcep'], 1],
    bao: ['a Boolean algebra with operators', ['subvar', 'vcep', 'dual', 'slaws'], 1],
    bool: ['a Boolean algebra', ['primality', 'subvar', 'dual', 'free'], 1],
    hey: ['a lattice with an implication', ['subvar', 'vcep', 'dual', 'slaws'], 1],
    lat: ['a lattice-based algebra', ['latt', 'subvar', 'vcep', 'filters', 'spec']],
    group: ['a group', ['laws', 'decomp', 'types', 'slaws', 'spec']],
    ring: ['a ring-like algebra', ['laws', 'decomp', 'types', 'slaws', 'primality']],
    quasi: ['a quasigroup', ['latin', 'laws', 'slaws', 'center', 'types']],
    semil: ['an algebra with a semilattice operation', ['laws', 'vprofile', 'types', 'spec', 'slaws']],
    semi: ['an algebra with an associative operation', ['laws', 'tmon', 'slaws', 'types', 'spec']],
    '': ['this algebra', ['laws', 'primality', 'types', 'slaws', 'decomp']],
  };
  const tcard = (i) =>
    `<button type="button" data-go="${i}"><b>${esc(TOOLS[i][0])}</b><span>${esc(TOOLS[i][1])}</span></button>`;
  function drawSug() {
    const [w, l, lg] = SUG[sort(A())] || SUG[''];
    $('g-sug-h').textContent = 'Good questions for ' + w;
    $('g-sug').innerHTML =
      l.map((id) => card(LQ.find((q) => q[0] === id))).join('') + (lg && A().n <= 16 ? tcard(0) : '');
  }
  $('g-tasks').innerHTML = T.map(
    ([g, l]) =>
      `<div class="tg"><h3>${g}</h3><div class="chips">${l.map(([id, t, k]) => `<button data-t="${id}" data-k="${k || ''}" title="${esc(W[id][0])}">${t}</button>`).join('')}</div></div>`,
  ).join('');
  $('g-more-n').textContent = `All ${NQ} questions by topic`;
  /* one box: an equation is checked, anything else finds questions and tools */
  const flat = (s) =>
    s
      .normalize('NFKD')
      .replace(/[\u0300-\u036f’']/g, '')
      .toLowerCase();
  const isEq = (s) => /[=≈∀∃⇒≤≠⊨⊢]|=>|\|-|\b(forall|exists)\b/.test(s);
  let hits = [];
  function find(s) {
    const w = flat(s)
      .split(/[\s,]+/)
      .filter(Boolean);
    if (!w.length) return [];
    const at = (t, d, y) => {
      const a = flat(t),
        b = a + ' ' + flat(y),
        c = b + ' ' + flat(d);
      if (!w.every((x) => c.includes(x))) return 0;
      const st = (z, x) => z.split(/[\s(\[|]+/).some((q) => q.startsWith(x));
      return (
        (w.every((x) => st(a, x)) ? 8 : 0) +
        (a.startsWith(w[0]) ? 4 : 0) +
        (w.every((x) => st(b, x)) ? 3 : 0) +
        (w.every((x) => a.includes(x)) ? 2 : 0) +
        1
      );
    };
    return [
      ...LQ.map((q, i) => [at(q[1], W[q[0]][0], W[q[0]][1] + ' ' + q[3]), q, i]),
      ...TOOLS.map((q, i) => [at(q[0], q[1], q[2]), { tool: i }, 100 + i]),
    ]
      .filter((x) => x[0])
      .sort((a, b) => b[0] - a[0] || a[2] - b[2])
      .map((x) => x[1]);
  }
  // words are left alone; only something that looks like an equation is read as a formula
  const asked = () => {
    const s = $('ask-q').value.trim();
    return isEq(E.detex(s)) ? E.typed(A(), s).replace(/\s+/g, ' ').trim() : s;
  };
  function drawAsk() {
    const s = asked(),
      e = $('ask-l');
    $('g-sug-w').hidden = !!s;
    if (!s) {
      e.innerHTML = '';
      hits = [];
      return;
    }
    if (isEq(s)) {
      hits = [];
      const cons = /[⊨⊢]|\|-/.test(s);
      e.innerHTML = `<div class="qs"><button type="button" data-ck="${cons ? 'c' : 'e'}"><b>Check ${esc(s)}</b><span>${cons ? 'In the logic of 𝔄, with the designated elements chosen there.' : 'In 𝔄 itself: true for all values, or a counterexample.'}</span></button>${cons ? '' : `<button type="button" data-ck="p"><b>Does it follow from axioms?</b><span>Takes it to “Reason from axioms”, where you choose the axioms.</span></button>`}</div>`;
      return;
    }
    hits = find(s);
    e.innerHTML = hits.length
      ? `<div class="qs">${hits
          .slice(0, 8)
          .map((q) => (q.tool === undefined ? card(q) : tcard(q.tool)))
          .join(
            '',
          )}</div>${hits.length > 8 ? `<p class="sm">${hits.length - 8} more. Add a word to narrow it down.</p>` : ''}`
      : '<p class="sm">Nothing by that name. An equation needs an = sign, and every question is listed below.</p>';
  }
  $('ask-q').oninput = () => {
    $('ask-m').textContent = '';
    drawAsk();
  };
  const checkEq = (s, m) => {
    s = E.typed(A(), s).replace(/\s+/g, ' ').trim();
    const fo = /[∀∃⇒≤≠]|=>|<=|!=|\b(and|or|not|implies|iff|forall|exists)\b|,(?![^()]*\))/i.test(s);
    let plain = false;
    try {
      E.parseEq(A(), s);
      plain = true;
    } catch (x) {
      if (!fo) {
        try {
          E.sentence(A(), s);
        } catch {
          m.textContent = x.message;
          return;
        }
      }
    }
    if (!plain)
      try {
        E.sentence(A(), s);
      } catch (x) {
        m.textContent = x.message;
        return;
      }
    m.textContent = '';
    runTask(plain ? 'eq' : 'sentence', s, { src: s });
  };
  function askGo(b) {
    const s = asked(),
      m = $('ask-m');
    m.textContent = '';
    if (b.dataset.t) return void start(b.dataset.t, b.dataset.k);
    if (b.dataset.go) return TOOLS[+b.dataset.go][3]();
    if (b.dataset.ck === 'e') checkEq(s, m);
    else if (b.dataset.ck === 'p') {
      $('h-goal').value = s;
      go('s-theory', 'h-goal')();
    } else if (b.dataset.ck === 'c') {
      if (A().n > 16 || !des.length || des.length === A().n) {
        m.textContent =
          A().n > 16
            ? 'The logic is available for up to 16 elements.'
            : 'Choose at least one designated element, and not all, under “𝔄 as the semantics of a logic”.';
        return;
      }
      try {
        E.run('conseq', A(), { D: des, src: s, ...condP() });
      } catch (x) {
        m.textContent = x.message;
        return;
      }
      runTask('conseq', s, { D: des, src: s, ...condP() });
    }
  }
  $('qb').onsubmit = (e) => {
    e.preventDefault();
    const b = $('ask-l').querySelector('button');
    if (b) askGo(b);
  };
  $('g-ask').onclick = (e) => {
    const b = e.target.closest('[data-t],[data-go],[data-ck]');
    if (b) askGo(b);
  };
  const drawSet = () => {
    const B = lib[second];
    $('g-set-s').textContent =
      `Settings: number k = ${K()}, search limit ${cap().toLocaleString('en')}, second algebra 𝔅 = ${B ? B.name : 'none'}`;
  };
  $('g-set').onchange = () => {
    drawSet();
    save();
    WB.snap();
  };
  /* ---------- parts of the page that fold ---------- */
  const reveal = (id) => {
    const e = $(id),
      d = e.closest('details.fold');
    if (d) d.open = true;
    e.scrollIntoView({ block: 'start' });
  };
  for (const d of document.querySelectorAll('#v-any details[id]'))
    d.addEventListener('toggle', () => {
      if (ready) {
        save();
        WB.snap();
      }
    });

  const tag = (v, l) =>
    v === undefined
      ? ''
      : `<span class="tag ${v === null || v === 'na' ? 'q' : v ? '' : 'no'}">${l ? l + ' ' : ''}${v === 'na' ? 'not applicable' : v === null ? 'undecided' : v ? 'yes' : 'no'}</span>`;
  const rowH = (r, i, c) =>
    r.h
      ? `<h4>${esc(r.h)}</h4>`
      : `<details ${c.open && c.open.has(i) ? 'open' : ''} data-row="${i}"><summary><span>${esc(r.title)}</span>${tag(r.v)}</summary>${(r.lines || []).map((l) => `<p>${esc(l)}</p>`).join('')}${terms(r)}${btns(r, i)}</details>`;
  const MK = [
    ['cep', 'CEP'],
    ['ap', 'AP'],
    ['es', 'ES'],
    ['sap', 'SAP'],
    ['ss', 'Semisimple'],
  ];
  function varsH(c) {
    const r = c.r,
      m = c.mark || 'ap',
      L = r.lat,
      W = Math.max(260, Math.min(560, ($('g-res').clientWidth || 360) - 36)),
      G = latSvg(L, W, {
        sel: c.pick ?? null,
        nums: (i) => i + 1,
        key: 'v',
        fill: (i) => (r.vars[i][m] === true ? 'var(--ink)' : r.vars[i][m] === null ? 'var(--line)' : 'var(--bg)'),
      });
    return `<div class="lat scroll" style="margin-top:10px"><svg viewBox="0 0 ${G.W} ${G.H}" style="width:${G.W}px;height:${G.H}px">${G.s}</svg></div><p class="sm">Filled: ${MK.find((x) => x[0] === m)[1]} holds. Hollow: it fails. Grey: undecided. Tap a column to mark another property.</p><div class="scroll"><table class="sv"><thead><tr><th>#</th><th>Generated by</th>${MK.map(([k, t]) => `<th><button data-x="mark" data-m="${k}" aria-pressed="${m === k}">${t}</button></th>`).join('')}</tr></thead><tbody>${r.vars.map((o, i) => `<tr ${c.pick === i ? 'class="on"' : ''}><td>${i + 1}</td><td>${esc(o.gen)}</td>${MK.map(([k]) => `<td>${o[k] === null ? '?' : o[k] ? 'yes' : 'no'}</td>`).join('')}</tr>`).join('')}</tbody></table></div><p class="sm">ES: surjective epimorphisms. SAP: strong amalgamation, which is AP and ES together.</p>`;
  }
  /* models, formulas and theories of a logic */
  const cut60 = (s) => (s.length > 90 ? s.slice(0, 88) + '…' : s);
  function meanH(c) {
    const M = c.r.mean,
      { mt, el, th } = M,
      G = M.gamma ? ' of Γ' : '',
      big =
        mt.rows.reduce((s, x) => s + x.c, 0) < mt.all
          ? ` Of each kind that differs only by an automorphism, one is listed${mt.rows.length >= 40 ? ', and the list stops at 40' : ''}.`
          : '';
    let h = '';
    if (th && th.names) {
      const W = Math.max(260, Math.min(560, ($('g-res').clientWidth || 360) - 36)),
        g = latSvg(th, W, {
          sel: c.pickT ?? null,
          key: 'w',
          fill: (i) => (th.items[i].one ? 'var(--ink)' : 'var(--bg)'),
        }),
        x = c.pickT == null ? null : th.items[c.pickT];
      h += `<h4>Theories${M.gamma ? ' that contain Γ' : ''}</h4><div class="lat scroll" style="margin-top:10px"><svg viewBox="0 0 ${g.W} ${g.H}" style="width:${g.W}px;height:${g.H}px">${g.s}</svg></div><p class="sm">Larger theories are higher. Filled: all formulas true in one model. Tap a point to see its axioms.</p>`;
      if (x)
        h += `<p><b style="font-weight:500">${x.ax.length ? `Axioms${M.gamma ? ' added to Γ' : ''}: ${x.ax.map((s) => esc(cut60(s))).join(', ')}` : M.gamma ? 'The consequences of Γ' : 'The valid formulas'}</b><br>${x.mods ? `${x.mods} model${x.mods === 1 ? '' : 's'}. ` : 'No models. '}Its Lindenbaum algebra has ${x.size} element${x.size === 1 ? '' : 's'}.</p>${x.p && x.size > 1 && c.r.alg ? '<div class="row"><button data-x="thq">Open that algebra</button></div>' : ''}`;
    }
    const tb = (id, t, head, rows, note) =>
      `<details data-mt="${id}" ${c.openM && c.openM.has(id) ? 'open' : ''}><summary><span>${t}</span></summary>${note ? `<p class="sm">${note}</p>` : ''}<div class="scroll${rows.length > 14 ? ' long' : ''}"><table class="sv"><thead><tr>${head.map((x) => `<th>${x}</th>`).join('')}</tr></thead><tbody>${rows.map((r) => `<tr>${r.map((x) => `<td>${x}</td>`).join('')}</tr>`).join('')}</tbody></table></div></details>`;
    h +=
      '<div class="rows">' +
      tb(
        'm',
        `The models${G}`,
        [...mt.atoms.map(esc), 'Meaning algebra', ...(mt.rows.some((x) => x.c > 1) ? ['Alike'] : [])],
        mt.rows.map((x) => [...x.v.map(esc), esc(cut60(x.S)), ...(mt.rows.some((y) => y.c > 1) ? [x.c] : [])]),
        'Each row is a model, given by the values of the atoms.' + big,
      );
    const vals = el.rows.length && el.rows[0].v;
    h +=
      tb(
        'e',
        'The elements of F/∼',
        [
          'Formula',
          M.gamma ? 'From Γ' : 'Valid',
          ...(vals
            ? vals.map((_, i) => mt.atoms.map((p, j) => `${esc(p)} = ${esc(mt.rows[i].v[j])}`).join('<br>'))
            : []),
        ],
        el.rows.map((x) => [esc(cut60(x.f)), x.t ? 'yes' : 'no', ...(x.v || []).map(esc)]),
        `One formula from each class${vals ? ', with its value in the models above' : ''}.${el.all > el.rows.length ? ` The first ${el.rows.length} of ${el.all.toLocaleString('en')}.` : ''}`,
      ) + '</div>';
    return h;
  }
  function drawRes() {
    $('g-res').innerHTML =
      res
        .map(
          (c) =>
            `<article data-r="${c.id}"><header><h3>${esc(c.r ? c.r.title : c.title)} ${c.run ? '' : c.r ? (c.r.two ? tag(c.r.v, c.r.two[0]) + ' ' + tag(c.r.v2, c.r.two[1]) : tag(c.r.v)) : ''}</h3><span class="sm">${c.ctx ? esc(c.ctx) : '𝔄 = ' + esc(c.name)}</span>${c.run ? `<button data-x="stop">Stop</button>` : `${c.q ? `<button data-x="link" aria-expanded="${!!c.lk}">Link</button>` : ''}<button data-x="del" aria-label="Remove this result">Remove</button>`}</header>${c.lk ? lkH(c.lk) : ''}${c.run ? `<p class="prog" role="status">${esc(c.prog || 'Waiting…')}</p>` : ''}${c.err ? `<p>${esc(c.err)}</p>` : ''}` +
            (c.r ? c.r.lines.map((l) => `<p>${esc(l)}</p>`).join('') : '') +
            (c.r && c.r.vars && c.r.lat ? varsH(c) : '') +
            (c.r && c.r.mean ? meanH(c) : '') +
            (c.rows ? `<div class="rows">${c.rows.map((r, i) => rowH(r, i, c)).join('')}</div>` : '') +
            (c.r ? terms(c.r) + proofH(c) + btns(c.r) + more(c.r, c) : '') +
            '</article>',
        )
        .join('') ||
      '<p class="sm">Results appear here. Tap a word with a dotted line under it to see its definition.</p>';
  }
  const more = (r, c) =>
    r.atoms || r.laws || r.back || (r.mean && r.alg) || (r.gens && c.q)
      ? `<div class="row">${r.gens && c.q ? '<button data-x="rel">Add defining relations</button>' : ''}${r.back ? '<button data-x="fwd">Work out the algebras of Γ</button>' : ''}${r.mean && r.alg ? '<button data-x="back">Go back from this algebra to a theory</button>' : ''}${r.atoms ? '<button data-x="atoms">Edit the atoms</button>' : ''}${r.laws ? '<button data-x="ax">Use as axioms</button>' : ''}</div>`
      : '';
  const chainH = (m) =>
    `<div class="ch"><span>${esc(m.T[0])}</span>${m.by.map((b, i) => `<span>= ${esc(m.T[i + 1])}</span><i>${esc(b)}</i>`).join('')}</div>`;
  const proofH = (c) => {
    const p = c.r.proof;
    if (!p) return '';
    return `<details class="pf" ${c.pf ? 'open' : ''} data-pf><summary>Proof: ${p.lemmas.length ? `${p.lemmas.length} lemma${p.lemmas.length === 1 ? '' : 's'}` : 'no lemmas needed'}</summary><p class="sm">Axioms: ${p.axioms.map((a, i) => `${i + 1}. ${esc(a)}`).join('; ')}${p.premises.length ? `<br>Premises: ${p.premises.map((a, i) => `${i + 1}. ${esc(a)}`).join('; ')}` : ''}</p><div class="${p.lemmas.length > 15 ? 'tall' : ''}">${p.lemmas.map((m) => `<b>(${m.n}) ${esc(m.eq)}</b>${chainH(m)}`).join('')}${p.goals.map((m) => `<b>Goal: ${esc(m.eq)}</b>${chainH(m)}`).join('')}</div></details>`;
  };
  const terms = (r) =>
    r.terms && r.terms.length
      ? `${r.terms.length > 14 ? `<p class="sm">${r.terms.length} lines. Scroll inside the box to see them all.</p>` : ''}<div class="terms${r.terms.length > 14 ? ' long' : ''}">${r.terms.map((t) => `<div>${esc(t)}</div>`).join('')}${r.more ? `<div class="sm">and ${r.more.toLocaleString('en')} more</div>` : ''}</div>`
      : '';
  const btns = (r, row) => {
    const l = [...(r.alg ? [r.alg] : []), ...(r.algs || [])];
    return l.length
      ? `<div class="row">${l
          .slice(0, 30)
          .map(
            (a, i) =>
              `<button data-x="open" data-i="${i}" ${row === undefined ? '' : `data-in="${row}"`}>Open ${esc(a.name)} (${a.n})</button>`,
          )
          .join('')}</div>`
      : '';
  };
  const prog = (c) => (n) => {
    c.prog =
      typeof n === 'number'
        ? `Working… ${n.toLocaleString('en')}`
        : 'Working… ' +
          Object.entries(n)
            .map(
              ([k, v]) =>
                `${{ kept: 'equations kept', waiting: 'waiting', gen: 'overlaps', size: 'size', nodes: 'choices', elements: 'elements', named: 'named', laws: 'laws', tried: 'tried' }[k] || k} ${v.toLocaleString('en')}`,
            )
            .join(', ');
    const e = document.querySelector(`[data-r="${c.id}"] .prog`);
    if (e) e.textContent = c.prog;
  };
  const toRes = () => {
    const e = $('s-results'),
      y = e.getBoundingClientRect().top;
    if (y < 0 || y > innerHeight * 0.8)
      e.scrollIntoView({
        behavior: matchMedia('(prefers-reduced-motion:reduce)').matches ? 'auto' : 'smooth',
        block: 'start',
      });
  };
  $('jump').onclick = (e) => {
    const b = e.target.closest('[data-j]');
    if (b) reveal(b.dataset.j);
  };
  async function runTask(name, title, p, B = A(), stay = false, ex) {
    const c = { id: uid++, title, name: B.name, run: true, ...ask(B, { t: name, T: title, p, ...ex }) };
    res.unshift(c);
    if (res.length > 40) res.length = 40;
    drawRes();
    if (ready && !stay) toRes();
    try {
      c.r = await task.ask(name, B, p, prog(c), (x) => {
        if (x && x.title) {
          (c.rows = c.rows || []).push(x);
          drawRes();
        }
      });
      if (c.r.rows) {
        c.rows = c.r.rows;
        delete c.r.rows;
        if (c.r.open) c.open = new Set(c.rows.keys());
      }
    } catch (e) {
      c.err = e.message === 'stopped' ? 'Stopped.' : e.message;
    }
    c.run = false;
    drawRes();
    save();
    WB.snap();
    return c;
  }
  // the parameters of a listed question, at given settings
  function args(id, cap, k, B) {
    const kd = LQ.find((q) => q[0] === id)[2],
      p = { cap, k };
    if (kd === 'path' || kd === 'term') p.id = id;
    if (kd === 'B') p.B = B;
    if (id === 'wnu' || id === 'qwnu') p.k = Math.max(3, p.k);
    if (id === 'nu' || id === 'edge') p.k = Math.max(id === 'edge' ? 2 : 3, p.k);
    if (id === 'cyclic') p.k = Math.max(2, p.k);
    return { name: kd === 'path' || kd === 'term' ? kd : id, p };
  }
  function start(id, k, B = A(), std) {
    const label = LQ.find((t) => t[0] === id)[1];
    if (id === 'slaws') return shortLaws(B);
    const x = std ? args(id, 20000, 2) : args(id, cap(), K(), k === 'B' ? pure(lib[second]) : null);
    return runTask(x.name, label, x.p, B, false, {
      i: id,
      std: k !== 'B' && JSON.stringify(x.p) === JSON.stringify(args(id, 20000, 2).p),
    });
  }
  $('g-all').onclick = () => full();
  async function full(B = A()) {
    const c = { id: uid++, title: 'Full profile', name: B.name, run: true, rows: [], ...ask(B, { t: '*all' }) };
    res.unshift(c);
    drawRes();
    toRes();
    const one = async (name, p, part) => task.ask(name, B, { cap: cap(), ...p }, prog(c), part);
    try {
      c.rows.push({ h: 'Primality' });
      drawRes();
      c.rows.push(...((await one('primality', {})).rows || []));
      c.rows.push({ h: 'The variety V(𝔄)' });
      drawRes();
      await one('vprofile', {}, (x) => {
        if (x && x.title) {
          c.rows.push(x);
          drawRes();
        }
      });
      c.rows.push({ h: 'Further conditions' });
      for (const [name, p] of [
        ['path', { id: 'sd' }],
        ['sdmeet', {}],
        ['diff', {}],
        ['term', { id: 'taylor' }],
        ['term', { id: 'weak3' }],
        ['term', { id: 'edge', k: 3 }],
        ['term', { id: 'nu', k: 4 }],
        ['term', { id: 'wnu', k: 3 }],
        ['term', { id: 'semilattice' }],
        ['term', { id: 'minority' }],
        ['qcrit', {}],
      ]) {
        const r = await one(name, p);
        c.rows.push(r);
        drawRes();
      }
    } catch (e) {
      c.err = e.message === 'stopped' ? 'Stopped.' : e.message;
    }
    c.run = false;
    drawRes();
    save();
    WB.snap();
  }
  $('g-res').onclick = (e) => {
    const b = e.target.closest('[data-x]'),
      v = e.target.closest('g[data-v]');
    const w = e.target.closest('g[data-w]');
    const c = res.find((r) => r.id === +(b || v || w)?.closest('[data-r]').dataset.r);
    if (!c) return;
    if (w) {
      const l = w.closest('.lat'),
        x = l.scrollLeft;
      c.pickT = +w.dataset.w;
      drawRes();
      const n = $('g-res').querySelector(`[data-r="${c.id}"] .lat`);
      if (n) n.scrollLeft = x;
      return;
    }
    if (v) {
      c.pick = +v.dataset.v;
      drawRes();
      return;
    }
    const x = b.dataset.x;
    if (x === 'link') {
      if (c.lk) {
        c.lk = null;
        drawRes();
      } else
        mkLink(c.q).then((u) => {
          c.lk = u;
          drawRes();
        });
      return;
    }
    if (x === 'copy') {
      copy(b.previousElementSibling, b);
      return;
    }
    if (x === 'thq') {
      const t = c.r.mean.th.items[c.pickT],
        B = E.quot(c.r.alg, t.p),
        L = c.r.alg.labels;
      if (L)
        B.labels = E.range(c.r.alg.n)
          .filter((i) => t.p[i] === i)
          .map((i) => L[i]);
      B.name = 'Lindenbaum algebra of ' + cut60(t.ax.join(', ') || 'Γ');
      open(B);
      scrollTo({ top: 0 });
      return;
    }
    if (x === 'back' || x === 'fwd') {
      const p = c.q && c.q.p,
        B = c.q && c.q.A;
      if (!p || !B) return;
      if (x === 'back')
        runTask('theoryOf', 'A theory for ' + c.r.alg.name, { D: p.D, B: pure(c.r.alg), cap: p.cap }, B);
      else
        runTask(
          'mean',
          'Lindenbaum algebra of Γ',
          { D: p.D, k: Math.max(1, c.r.back.k), src: c.r.back.src, mode: 'all', cond: '', cap: p.cap },
          B,
        );
      return;
    }
    if (x === 'rel') {
      use(c.q.A);
      $('fr-k').value = c.r.gens;
      go('s-rel', 'fr-s')();
      return;
    }
    if (x === 'stop') {
      c.halt ? c.halt() : task.stop();
      return;
    }
    if (x === 'atoms') {
      show(null);
      setMode('a');
      $('a-at').value = c.r.atoms[0];
      $('a-ops').value = c.r.atoms[1];
      $('a-name').value = c.name + ' edited';
      if ($('f-new').hidden) show('new');
      $('f-new').scrollIntoView({ block: 'start' });
      return;
    }
    if (x === 'ax') {
      $('h-ax').value = c.r.laws.join('\n');
      $('h-pre').value = '';
      reveal('s-theory');
      WB.snap();
      return;
    }
    if (x === 'mark') {
      c.mark = b.dataset.m;
      drawRes();
      return;
    }
    if (x === 'del') {
      res = res.filter((r) => r !== c);
      drawRes();
      save();
      WB.snap();
      return;
    }
    const r = b.dataset.in === undefined ? c.r : c.rows[+b.dataset.in],
      l = [...(r.alg ? [r.alg] : []), ...(r.algs || [])];
    open(l[+b.dataset.i]);
    scrollTo({ top: 0 });
  };
  $('g-res').addEventListener(
    'toggle',
    (e) => {
      const mt = e.target.closest('[data-mt]');
      if (mt) {
        const c = res.find((r) => r.id === +mt.closest('[data-r]').dataset.r);
        if (c) {
          c.openM = c.openM || new Set();
          mt.open ? c.openM.add(mt.dataset.mt) : c.openM.delete(mt.dataset.mt);
        }
        return;
      }
      const pf = e.target.closest('[data-pf]');
      if (pf) {
        const c = res.find((r) => r.id === +pf.closest('[data-r]').dataset.r);
        if (c) c.pf = pf.open;
        return;
      }
      const d = e.target.closest('[data-row]');
      if (!d) return;
      const c = res.find((r) => r.id === +d.closest('[data-r]').dataset.r);
      if (!c) return;
      c.open = c.open || new Set();
      d.open ? c.open.add(+d.dataset.row) : c.open.delete(+d.dataset.row);
    },
    true,
  );
  $('g-clear').onclick = () => {
    res = res.filter((r) => r.run);
    drawRes();
    save();
    WB.snap();
  };
  $('g-second').onchange = (e) => {
    second = +e.target.value;
    drawSet();
    WB.snap();
  };

  const alertP = (t) => {
    const p = document.createElement('p');
    p.setAttribute('role', 'alert');
    p.textContent = t;
    $('g-panel').append(p);
  };
  /* ---------- amalgams ---------- */
  function drawV() {
    const n = lib.length;
    if (vf.b === null || vf.b >= n) vf.b = cur;
    if (vf.c === null || vf.c >= n) vf.c = cur;
    if (!E.similar(lib[vf.b], A())) {
      vf.b = cur;
      vf.s = vf.q = 0;
    }
    if (!E.similar(lib[vf.c], A())) {
      vf.c = cur;
      vf.q = 0;
    }
    $('v-b').innerHTML = opts(vf.b);
    $('v-c').innerHTML = opts(vf.c);
    partsV();
  }
  function partsV() {
    const B = lib[vf.b],
      C = lib[vf.c],
      m = $('v-msg');
    vf.S = [];
    vf.Q = [];
    m.textContent = '';
    if (!E.similar(B, C) || !E.similar(B, A())) {
      m.textContent = '𝔄, 𝔅₁ and 𝔅₂ need operations of the same arities, in the same order.';
    } else if (B.n > 12 || C.n > 16) m.textContent = 'Choose algebras with at most 12 and 16 elements here.';
    else
      try {
        vf.S = E.subs(B, 300).filter((s) => s.length);
      } catch {
        m.textContent = '𝔅₁ has too many subalgebras to list.';
      }
    if (vf.s >= vf.S.length) vf.s = 0;
    $('v-s').innerHTML = vf.S.map(
      (s, i) => `<option value="${i}" ${i === vf.s ? 'selected' : ''}>${esc(E.setL(B, s))}</option>`,
    ).join('');
    if (vf.S.length) {
      const R = E.subAlg(B, vf.S[vf.s]);
      try {
        vf.Q = E.homs(R, C, { inj: true, cap: 2e5 }).map((q) => ({
          q,
          t: q.map((y, x) => E.lab(R, x) + ' ↦ ' + E.lab(C, y)).join(', '),
        }));
      } catch {
        m.textContent = 'Too many maps to list.';
      }
      if (!vf.Q.length && !m.textContent) m.textContent = 'This subalgebra does not embed in 𝔅₂.';
    }
    if (vf.q >= vf.Q.length) vf.q = 0;
    $('v-q').innerHTML = vf.Q.map(
      (q, i) => `<option value="${i}" ${i === vf.q ? 'selected' : ''}>${esc(q.t)}</option>`,
    ).join('');
    $('v-run').disabled = $('v-push').disabled = !vf.Q.length;
  }
  for (const [i, k] of [
    ['v-b', 'b'],
    ['v-c', 'c'],
    ['v-s', 's'],
    ['v-q', 'q'],
  ])
    $(i).onchange = (e) => {
      vf[k] = +e.target.value;
      if (k === 'b') {
        vf.s = vf.q = 0;
      }
      if (k === 'c' || k === 's') vf.q = 0;
      if (k !== 'q') partsV();
      WB.snap();
    };
  $('v-run').onclick = () =>
    runTask('amalg', 'Amalgam', {
      B: pure(lib[vf.b]),
      C: pure(lib[vf.c]),
      S: vf.S[vf.s],
      q: vf.Q[vf.q].q,
      cap: cap(),
    }).then(() => {});

  $('v-push').onclick = () =>
    runTask('coprod', 'Pushout', {
      B: pure(lib[vf.b]),
      C: pure(lib[vf.c]),
      S: vf.S[vf.s],
      q: vf.Q[vf.q].q,
      cap: cap(),
    });
  $('v-cop').onclick = () => runTask('coprod', 'Coproduct', { B: pure(lib[vf.b]), C: pure(lib[vf.c]), cap: cap() });
  /* ---------- equations, subpowers, constructions ---------- */
  $('sp-form').onsubmit = (e) => {
    e.preventDefault();
    const B = A(),
      m = $('sp-msg');
    const el = (t) => {
      const i = B.labels ? B.labels.indexOf(t) : -1;
      return i >= 0 ? i : /^\d+$/.test(t) && +t < B.n ? +t : -1;
    };
    const vec = (s) =>
      s
        .trim()
        .replace(/^\(|\)$/g, '')
        .split(/[\s,]+/)
        .filter(Boolean)
        .map(el);
    const g = $('sp')
        .value.split(/[;\n]/)
        .map(vec)
        .filter((v) => v.length),
      t = $('sp-t').value.trim() ? vec($('sp-t').value) : null;
    if (!g.length || g.some((v) => v.length !== g[0].length) || (t && t.length !== g[0].length)) {
      m.textContent = 'Write tuples of the same length, separated by semicolons.';
      return;
    }
    if ([...g, t || []].some((v) => v.includes(-1))) {
      m.textContent = 'Every entry must be an element of 𝔄.';
      return;
    }
    m.textContent = '';
    runTask('subpower', 'Subpower', { gens: g, target: t, cap: cap() });
  };
  // an element by its label, however its index is written (p1, p_1, p₁), or by its number
  const plainL = (s) => s.replace(/[₀-₉]/g, (c) => '₀₁₂₃₄₅₆₇₈₉'.indexOf(c)).replace(/[\s_]/g, ''),
    elOf = (B, t, nm = '𝔄') => {
      t = t.trim();
      const l = B.labels || [];
      let i = l.indexOf(t);
      if (i < 0) {
        const p = plainL(E.detex(t)),
          h = l.map((x, k) => (plainL(x) === p ? k : -1)).filter((k) => k >= 0);
        if (h.length === 1) i = h[0];
      }
      if (i >= 0) return i;
      if (/^\d+$/.test(t) && +t < B.n) return +t;
      throw new Error(`${t || 'An empty entry'} is not an element of ${nm}.`);
    };
  const split = (s) => {
    const r = [];
    let d = 0,
      c = '';
    for (const x of s) {
      if (/[({\[⟨]/.test(x)) d++;
      if (/[)}\]⟩]/.test(x)) d--;
      if (/[,;\n]/.test(x) && d <= 0) {
        r.push(c);
        c = '';
        d = 0;
      } else c += x;
    }
    r.push(c);
    return r.map((x) => x.trim()).filter(Boolean);
  };
  $('m-form').onsubmit = (e) => {
    e.preventDefault();
    const m = $('m-msg');
    try {
      const B = A(),
        D = lib[+$('m-b').value] || B,
        vals = split(
          E.detex($('m-v').value.replace(/\\[{}]/g, (c) => (c === '\\{' ? '⦃' : '⦄')))
            .replace(/⦃/g, '{')
            .replace(/⦄/g, '}'),
        ).map((s) => {
          const q = /^[^\s(=↦→]+\s*\((.*)\)\s*=\s*(.+)$/.exec(s) || /^(.+?)\s*(?:↦|→|\|?->)\s*(.+)$/.exec(s);
          if (!q) throw new Error(`Write values as h(a) = b or a ↦ b, not “${s}”.`);
          return [elOf(B, q[1]), elOf(D, q[2], D === B ? '𝔄' : D.name)];
        });
      if (!vals.length) throw new Error('Give at least one value.');
      m.textContent = '';
      runTask('hom', 'Homomorphism', { B: pure(D), vals });
    } catch (x) {
      m.textContent = x.message;
    }
  };
  $('fr-form').onsubmit = (e) => {
    e.preventDefault();
    const m = $('fr-msg'),
      k = +$('fr-k').value,
      src = E.detex($('fr-s').value).trim();
    try {
      E.relations(A(), src, E.genNames(A(), k));
      m.textContent = '';
      runTask('freeRel', 'Free algebra with defining relations', { k, src, cap: cap() });
    } catch (x) {
      m.textContent = x.message;
    }
  };
  $('ge-form').onsubmit = (e) => {
    e.preventDefault();
    const B = A(),
      m = $('ge-msg'),
      el = (t) => elOf(B, t);
    const prs = (s) =>
      [...s.matchAll(/\(([^()]*)\)/g)].map((x) => {
        const v = x[1].split(',');
        if (v.length !== 2) throw new Error('Write pairs as (a, b).');
        return v.map(el);
      });
    try {
      const s = $('ge').value.trim(),
        w = $('ge-w').value.trim();
      if (!s) throw new Error('Write some elements, or pairs in brackets.');
      if (/^\(/.test(s) && !(B.labels || []).includes(s)) {
        const p = prs(s),
          y = w ? prs(/^\(/.test(w) ? w : `(${w})`)[0] : null;
        if (!p.length) throw new Error('Write pairs as (a, b).');
        m.textContent = '';
        runTask('gen', 'Congruence', { pairs: p, why: y });
      } else {
        const l = s
          .split(/[\s,;]+/)
          .filter(Boolean)
          .map(el);
        m.textContent = '';
        runTask('gen', 'Subalgebra', { els: l });
      }
    } catch (x) {
      m.textContent = x.message;
    }
  };
  $('b-sum').onclick = () =>
    build(() => {
      const r = E.ordinalSum(A(), lib[second], $('b-glue').checked);
      if (r.drop.length)
        setTimeout(() => {
          $('b-msg').textContent =
            `${r.drop.join(', ')} could not be extended to the sum and ${r.drop.length === 1 ? 'was' : 'were'} left out.`;
        }, 0);
      return r.A;
    });
  $('b-cm').onclick = () =>
    build(() => {
      const C = E.complexAlg(A());
      const k = C.key;
      delete C.key;
      if (k)
        setTimeout(() => {
          $('b-msg').textContent = 'Atoms: ' + k + '.';
        }, 0);
      return C;
    });
  $('b-nr').onclick = () => build(() => E.neatReduct(A(), K()));
  $('b-rl').onclick = () => build(() => E.relativize(A(), +$('b-el').value));
  $('b-term').onclick = () => {
    const m = $('b-msg');
    try {
      const o = E.addTerm(A(), $('tm').value);
      m.textContent = '';
      edit((B) => {
        B.ops.push(o);
      });
      scrollTo({ top: 0 });
    } catch (x) {
      m.textContent = x.message;
    }
  };
  $('b-prod').onclick = () =>
    build(() => {
      const B = lib[second];
      if (!E.similar(A(), B)) throw new Error('𝔄 and 𝔅 need operations of the same arities, in the same order.');
      return E.product([A(), B]);
    });
  $('b-pow').onclick = () =>
    build(() => {
      const k = K();
      if (A().n ** k > 400) throw new Error('That power has more than 400 elements.');
      return E.product(Array(k).fill(A()), `${A().name}^${k}`);
    });
  $('b-mat').onclick = () =>
    build(() => {
      const k = K();
      if (A().n ** k > 100) throw new Error('That matrix power has more than 100 elements.');
      return E.matrixPower(A(), k);
    });
  $('b-red').onclick = () =>
    build(() => {
      const l = $('red')
          .value.split(/[\s,]+/)
          .filter(Boolean),
        B = A(),
        o = l.map((n) => B.ops.find((p) => p.name === n));
      if (!l.length || o.includes(undefined))
        throw new Error('Name operations of 𝔄, separated by spaces: ' + B.ops.map((p) => p.name).join(' '));
      return { ...B, name: B.name + ' reduct', ops: o };
    });
  $('b-rand').onclick = () =>
    build(() => {
      const n = +$('rn').value,
        ar = $('ra')
          .value.split(/[\s,]+/)
          .filter(Boolean)
          .map(Number);
      if (!(n >= 1 && n <= 30) || !ar.length || ar.some((a) => !(a >= 0 && a <= 4) || n ** a > 3e5))
        throw new Error('Give a size from 1 to 30 and arities from 0 to 4.');
      return E.random(n, ar, $('ri').checked);
    });
  const build = (f) => {
    const m = $('b-msg');
    try {
      const B = f();
      m.textContent = '';
      open(B);
      scrollTo({ top: 0 });
    } catch (x) {
      m.textContent = x.message;
    }
  };

  /* ---------- toolbar ---------- */
  const forms = ['new', 'open', 'ex', 'save', 'tex'];
  const show = (f) => {
    for (const k of forms) {
      const on = k === f && $('f-' + k).hidden;
      $('f-' + k).hidden = !on;
      $('g-' + k).setAttribute('aria-expanded', on);
    }
  };
  $('g-new').onclick = () => show('new');
  $('g-open').onclick = () => show('open');
  $('g-save').onclick = () => {
    $('s-text').value = E.toUA(A());
    $('s-msg').textContent = '';
    show('save');
    drawLink();
  };
  $('g-lib').onchange = (e) => {
    cur = +e.target.value;
    unlink();
    reset();
  };
  let exg = Object.keys(E.EXL)[0];
  const nEx = Object.values(E.EXL).reduce((s, l) => s + l.length, 0);
  function drawEx() {
    $('x-g').innerHTML = Object.entries(E.EXL)
      .map(
        ([g, l]) =>
          `<button type="button" data-g="${g}" aria-pressed="${g === exg}">${g}<span class="sm"> ${l.length}</span></button>`,
      )
      .join('');
    $('x-l').innerHTML = E.EXL[exg]
      .map(
        ([k, n, w], i) =>
          `<button type="button" data-e="${i}"><b>${esc(k)}</b><i>${n}</i><span>${esc(w)}</span></button>`,
      )
      .join('');
  }
  $('g-ex').onclick = () => {
    drawEx();
    show('ex');
  };
  $('x-g').onclick = (e) => {
    const b = e.target.closest('[data-g]');
    if (b) {
      exg = b.dataset.g;
      drawEx();
      $('x-g').querySelector('[aria-pressed=true]').focus();
    }
  };
  $('x-l').onclick = (e) => {
    const b = e.target.closest('[data-e]');
    if (!b) return;
    const [k, , , f] = E.EXL[exg][+b.dataset.e];
    show();
    const X = { ...f(), name: k },
      key = LK.body(X),
      had = lib.findIndex((B) => LK.body(B) === key);
    if (had >= 0) {
      cur = had;
      unlink();
      reset();
    } else open(X);
    $('g-ex').focus({ preventScroll: true });
  };
  $('x-n').textContent = nEx;
  $('g-del').onclick = () => {
    if (lib.length < 2) return;
    lib.splice(cur, 1);
    cur = Math.min(cur, lib.length - 1);
    second = null;
    vf = { b: null, c: null, s: 0, q: 0, S: [], Q: [] };
    reset();
  };
  $('n-form').onsubmit = (e) => {
    e.preventDefault();
    try {
      const n = +$('n-n').value;
      if (!(n >= 1 && n <= 200)) throw new Error('Choose a size from 1 to 200.');
      const ops = E.tableOps(n, $('n-ops').value);
      if (!ops.length) throw new Error('Add at least one operation.');
      open({ name: $('n-name').value.trim() || 'untitled', n, ops });
      $('n-msg').textContent = '';
      show();
    } catch (x) {
      $('n-msg').textContent = x.message;
    }
  };
  const FA = {
    'Boolean algebra with f': ['ab', 'f(0) = 0\nf(a) = b\nf(b) = 1\nf(1) = 1'],
    'f with conditions': ['ab', 'f(a) = b\nf(f(x)) = f(x)\nx ≤ y ⇒ f(x) ≤ f(y)'],
    'Closure operator': ['abc', 'f(a) = ab\nf is a closure operator'],
    'Cylindric, n = 2': ['abcd', 'c0: ac|bd\nc1: ab|cd\nd01 = ad'],
    'Cylindric, not representable': ['eabcf', 'c0: ec|abf\nc1: eab|cf\nd01 = ef'],
    'Cylindric, n = 3 (equality patterns)': [
      'abcde',
      'c0: ad|bce\nc1: ac|bde\nc2: ab|cde\nd01 = ab\nd02 = ac\nd12 = ad',
    ],
    'Modal frame': ['abc', '◇: a→abc, b→bc, c→c'],
    'Tense frame': ['ab', 'F: a→b\nP: b→a'],
    'Relation algebra (McKenzie)': [
      'eaăb',
      '; : ee=e, ea=a, eă=ă, eb=b, ae=a, aa=a, aă=1, ab=ab, ăe=ă, ăa=1, ăă=ă, ăb=ăb, be=b, ba=ab, bă=ăb, bb=eaă\nconv: e→e, a→ă, ă→a, b→b\nId = e',
    ],
    Blank: ['ab', ''],
  };
  let nmode = 'n';
  const setMode = (m) => {
    nmode = m;
    for (const k of ['n', 'a', 'r', 'y']) $(k + '-form').hidden = k !== m;
    for (const b of $('n-mode').children) b.setAttribute('aria-pressed', b.dataset.m === m);
  };
  setMode('n');
  $('n-mode').onclick = (e) => {
    const b = e.target.closest('[data-m]');
    if (b) setMode(b.dataset.m);
  };
  $('a-pre').innerHTML = Object.keys(FA)
    .map((k) => `<option>${k}</option>`)
    .join('');
  const fillA = () => {
    [$('a-at').value, $('a-ops').value] = FA[$('a-pre').value];
  };
  $('a-pre').onchange = fillA;
  fillA();
  const known = (B) =>
    B.ops.some((o) => /^c[₀-₉]$/.test(o.name)) ||
    (B.ops.some((o) => o.name === ';') && B.ops.some((o) => o.name === 'conv') && B.ops.some((o) => o.name === 'Id'));
  /* values and conditions: without conditions the algebra is ready, otherwise all ways to fill in the rest are searched for */
  let aNo = 0,
    aRun = false,
    aHits = [],
    aList = null;
  const aShow = () => {
      $('a-hits').innerHTML = aHits
        .map((B, i) => `<button type="button" data-h="${i}">${esc(B.desc)}</button>`)
        .join('');
    },
    aEnd = () => {
      aRun = false;
      $('a-stop').hidden = true;
    };
  const made = (B, ext) => {
    show();
    const N = open(B);
    if (known(N)) runTask('axioms', 'Axioms', {}, N, true);
    if (ext) runTask('conds', 'Do the conditions hold in V(𝔄)?', ext, N, true);
    $('g-new').focus({ preventScroll: true });
  };
  $('a-stop').onclick = () => hunt.stop();
  $('a-form').onsubmit = async (e) => {
    e.preventDefault();
    const m = $('a-msg'),
      st = $('a-stat'),
      N = (x) => x.toLocaleString('en');
    if (aRun) hunt.stop();
    const my = ++aNo;
    m.textContent = st.textContent = '';
    aHits = [];
    aShow();
    $('a-ord').textContent = '';
    const name = $('a-name').value.trim() || 'From atoms',
      atoms = $('a-at').value;
    let P;
    try {
      P = E.atomPlan(name, atoms, $('a-ops').value);
      if (P.alg) {
        made(P.alg);
        return;
      }
    } catch (x) {
      m.textContent = x.message;
      return;
    }
    hunt.stop();
    aRun = true;
    $('a-stop').hidden = false;
    st.textContent = 'Searching…';
    const list = P.plan.conds;
    let seen = null;
    try {
      const r = await hunt.ask(
        'search',
        null,
        { base: 'atoms', name, atoms, plan: P.plan, stop: 100, ms: 60000 },
        null,
        (d) => {
          if (my !== aNo) return;
          seen = d;
          aHits.push(...d.out);
          aShow();
          if (!d.done) st.textContent = `Searching… ${N(d.ways)} way${d.ways === 1 ? '' : 's'} found so far.`;
        },
      );
      if (my !== aNo) return;
      aEnd();
      if (!r.ways) {
        st.textContent = '';
        m.textContent = !r.complete
          ? 'Nothing was found in one minute, but not everything has been tried, so there may still be such an algebra.'
          : r.clash && r.clash.length > 1
            ? `There is no such algebra. These exclude each other: ${r.clash.join('; ')}.`
            : r.clash && r.clash.length
              ? `There is no such algebra: ${r.clash[0]} is impossible with these atoms.`
              : 'There is no such algebra.';
        return;
      }
      if (r.complete && r.types === 1) {
        st.textContent = '';
        const B = aHits[0];
        aHits = [];
        aShow();
        made(B, { list, ways: r.ways, types: 1 });
        return;
      }
      aHits.sort((x, y) => x.w - y.w);
      aShow();
      aList = { list, ways: r.ways, types: r.complete ? r.types : 0 };
      $('a-ord').textContent = r.ops.length
        ? `Values are listed for ${r.order.length < 1 << [...atoms.replace(/[\s,]+/g, '')].length ? r.order.slice(0, 8).join(', ') + ', …' : r.order.join(', ')}, in this order. The smallest values come first.`
        : '';
      st.textContent =
        (r.complete
          ? !r.iso
            ? `${N(r.ways)} ways to fill in the rest.`
            : r.types === r.ways
              ? `${N(r.ways)} ways to fill in the rest, no two of them isomorphic.`
              : `${N(r.ways)} ways to fill in the rest, ${N(r.types)} up to isomorphism.`
          : `At least ${N(r.ways)} ways to fill in the rest. Not all have been tried.`) +
        (aHits.length < r.types || !r.complete
          ? ` ${N(aHits.length)} are listed; another value or condition narrows them down.`
          : '') +
        ' Tap one to open it.';
    } catch (x) {
      if (my !== aNo) return;
      aEnd();
      if (x.message === 'stopped') {
        st.textContent = seen && seen.ways ? `Stopped after ${N(seen.ways)} ways. Tap one to open it.` : 'Stopped.';
        aList = { list, ways: 0, types: 0 };
      } else {
        st.textContent = '';
        m.textContent = x.message;
      }
    }
  };
  $('a-hits').onclick = (e) => {
    const b = e.target.closest('[data-h]');
    if (b) {
      made(aHits[+b.dataset.h], aList);
      scrollTo({ top: 0 });
    }
  };
  /* algebras from axioms: the axioms are handed to the search */
  $('y-pre').innerHTML =
    '<option value="">Your own axioms</option>' +
    Object.keys(Q.THEORY)
      .map((k) => `<option>${k}</option>`)
      .join('');
  $('y-n').innerHTML = [2, 3, 4, 5, 6, 7, 8].map((k) => `<option ${k === 4 ? 'selected' : ''}>${k}</option>`).join('');
  $('y-pre').onchange = (e) => {
    const T = Q.THEORY[e.target.value];
    if (T) $('y-ax').value = T[0];
  };
  $('y-ax').oninput = () => {
    $('y-pre').value = '';
  };
  $('y-form').onsubmit = (e) => {
    e.preventDefault();
    const m = $('y-msg');
    try {
      const ax = $('y-ax').value;
      if (!ax.trim()) throw new Error('Write at least one axiom.');
      const S = Q.parse(E.words(E.detex(ax)).replace(/⇒/g, ',').replace(/≠/g, '='), null).sig;
      if (!S.size) throw new Error('The axioms contain no operation.');
      const ops = [...S].map(([o, n]) => `${o === '⁻¹' ? 'inv' : o}/${n}`);
      if ([...S.values()].some((k) => k > 3)) throw new Error('The search takes operations with at most 3 arguments.');
      m.textContent = '';
      show();
      $('s-pre').value = '';
      drawP(+$('y-n').value);
      $('s-ops').value = ops.join(', ');
      $('s-eq').value = ax;
      $('s-idem').checked = $('s-comm').checked = false;
      sc = {};
      fillS();
      $('s-stop').value = '100';
      reveal('s-search');
      runS();
      $('s-run').scrollIntoView({ block: 'start' });
    } catch (x) {
      m.textContent = x.message;
    }
  };
  $('y-gen').onclick = () => {
    $('h-pre').value = '';
    if ($('y-ax').value.trim()) $('h-ax').value = $('y-ax').value;
    show();
    go('s-theory', 'h-rel')();
  };
  const kindR = () => {
    const r = $('r-k').value === 'rel';
    if (r) $('r-n').value = '2';
    $('r-n').disabled = r;
  };
  $('r-k').onchange = kindR;
  $('r-form').onsubmit = (e) => {
    e.preventDefault();
    const m = $('r-msg');
    try {
      const S = E.setAlg({
        n: +$('r-n').value,
        m: +$('r-m').value,
        kind: $('r-k').value,
        rels: $('r-rel').value,
        name: $('r-name').value.trim(),
      });
      m.textContent = '';
      show();
      const N = open(S.A);
      const c = {
        id: uid++,
        title: 'Atoms',
        name: N.name,
        run: false,
        r: {
          title: 'How the algebra was built',
          lines: [
            `Base {0, …, ${+$('r-m').value - 1}}, dimension ${$('r-n').value}. It is representable by construction.`,
            ...(S.rels.length ? ['Generators: ' + S.rels.join('; ')] : []),
            ...S.atoms,
          ],
        },
      };
      res.unshift(c);
      drawRes();
      save();
      WB.snap();
      $('g-new').focus({ preventScroll: true });
    } catch (x) {
      m.textContent = x.message;
    }
  };
  const take = async (t) => {
    const lk = /#([a-z0-9-]+)\s*$/i.exec(t.trim()) || /^(w-[zr][a-z0-9]+)$/i.exec(t.trim());
    if (lk) {
      $('o-msg').textContent = '';
      seen = '';
      if (await openLink(lk[1])) show();
      else $('o-msg').textContent = 'This link could not be read.';
      return;
    }
    try {
      const l = E.readFile(t).slice(0, 30);
      l.forEach((B, i) => open(B, i < l.length - 1));
      $('o-msg').textContent = '';
      show();
    } catch (x) {
      $('o-msg').textContent = x instanceof SyntaxError ? 'This is not a .ua, Mace4 or JSON file.' : x.message;
    }
  };
  $('o-file').onchange = async (e) => {
    for (const f of e.target.files) take(await f.text());
    e.target.value = '';
  };
  $('o-paste').onclick = () => take($('o-text').value);
  $('s-copy').onclick = async () => {
    try {
      await navigator.clipboard.writeText($('s-text').value);
      $('s-msg').textContent = 'Copied.';
    } catch {
      $('s-text').select();
      $('s-msg').textContent = 'Select the text and copy it.';
    }
  };
  const canSave = (d) => {
    if (!d) return;
    $('s-dl').hidden = false;
    $('t-dl').hidden = false;
    $('t-dl').onclick = async () => {
      try {
        await d.save({ filename: 'workbench.tex', data: new Blob([$('t-text').value], { type: 'text/plain' }) });
        $('t-msg').textContent = '';
      } catch {
        $('t-msg').textContent = 'The file was not saved. You can copy the text instead.';
      }
    };
    $('s-dl').onclick = async () => {
      try {
        await d.save({
          filename:
            (A()
              .name.normalize('NFKD')
              .replace(/[^A-Za-z0-9_-]+/g, '_')
              .replace(/^_+|_+$/g, '') || 'algebra') + '.ua',
          data: new Blob([$('s-text').value], { type: 'text/xml' }),
        });
        $('s-msg').textContent = '';
      } catch {
        $('s-msg').textContent = 'The file was not saved. You can copy the text instead.';
      }
    };
  };
  if (window.claude && claude.use)
    claude
      .use('downloads')
      .then(canSave)
      .catch(() => {});
  else
    canSave({
      save: async ({ filename, data }) => {
        const l = document.createElement('a');
        l.href = URL.createObjectURL(data);
        l.download = filename;
        document.body.append(l);
        l.click();
        l.remove();
        setTimeout(() => URL.revokeObjectURL(l.href), 5000);
      },
    });
  $('g-tabs').onclick = (e) => {
    const b = e.target.closest('[data-p]');
    if (b) {
      panel = b.dataset.p;
      drawPanel();
      WB.snap();
    }
  };
  const edit = (f) => {
    const was = JSON.stringify(A());
    undo.push(was);
    if (undo.length > 60) undo.shift();
    lib[cur] = JSON.parse(was);
    f(lib[cur]);
    keepDia = true;
    const keep = [opi, cell];
    pickC = pickS = null;
    ab = [null, null];
    [opi, cell] = keep;
    refresh();
    keepDia = false;
  };
  $('g-undo').onclick = () => {
    if (undo.length) {
      lib[cur] = JSON.parse(undo.pop());
      pickC = pickS = null;
      ab = [null, null];
      refresh();
    }
  };
  $('g-panel').onclick = (e) => {
    const q = (s) => e.target.closest(s);
    let b;
    if (panel === 'dia') {
      diaClick(q, e);
      return;
    }
    if ((b = q('[data-o]'))) {
      opi = +b.dataset.o;
      cell = null;
      drawPanel();
    } else if ((b = q('[data-c]'))) {
      cell = +b.dataset.c;
      drawPanel();
    } else if ((b = q('[data-y]'))) {
      const y = +b.dataset.y;
      edit((B) => {
        const o = B.ops[opi];
        o.t[cell] = y;
      });
      $('g-vals')?.children[y]?.focus();
    } else if ((b = q('[data-i]'))) {
      if (dragged) {
        dragged = false;
        return;
      }
      const i = +b.dataset.i,
        sc = document.querySelector('.lat')?.scrollLeft;
      if (panel === 'con') pickC = i;
      else pickS = i;
      drawPanel();
      const l = document.querySelector('.lat');
      if (l) {
        l.scrollLeft = sc;
        if (e.detail === 0) l.querySelector(`[data-i="${i}"]`)?.focus();
      }
    } else if ((b = q('[data-a]'))) {
      const a = b.dataset.a,
        B = A();
      if (a === 'cong') {
        try {
          open(E.congAlg(B, con.parts[pickC]));
        } catch (x) {
          alertP(x.message);
        }
      } else if (a === 'quot') open(E.quot(B, con.parts[pickC], B.name + ' quotient'));
      else if (a === 'sub') open(E.subAlg(B, sub.sets[pickS], B.name + ' subalgebra'));
      else if (a === 'show') {
        dia.view = { t: panel === 'con' ? 'c' : 's', i: panel === 'con' ? pickC : pickS };
        panel = 'dia';
        drawPanel();
        WB.snap();
      } else if (a === 'a') {
        ab[0] = pickC;
        drawPanel();
      } else if (a === 'b') {
        ab[1] = pickC;
        drawPanel();
      } else if (a === 'comm') {
        $('g-comm').textContent = 'Computing…';
        lat.ask('rect', B, { a: con.parts[ab[0]], b: con.parts[ab[1]] }).then(
          (r) => {
            const e = $('g-comm');
            if (e)
              e.innerHTML = `[α, β] = ${esc(r.c)}<br>Weak commutator: ${esc(r.w)}<br>Strong rectangular commutator: ${esc(r.s)}`;
          },
          (x) => {
            const e = $('g-comm');
            if (e && x.message !== 'stopped') e.textContent = x.message;
          },
        );
      }
    }
  };
  $('g-panel').onkeydown = (e) => {
    if ((e.key === 'Enter' || e.key === ' ') && e.target.matches('g[data-i]')) {
      e.preventDefault();
      e.target.dispatchEvent(new MouseEvent('click', { bubbles: true }));
    }
  };

  /* ---------- 𝔄 as a logic ---------- */
  let des = null,
    desFor = null;
  function drawLogic() {
    const B = A(),
      k = B.name + '|' + B.n;
    if (desFor !== k) {
      if (desFor !== null) offKnown();
      desFor = k;
      const one = B.ops.find((o) => o.ar === 0 && /^(1|⊤|top|one|true|T)$/.test(o.name));
      des = [one ? one.t[0] : B.n - 1];
    }
    des = des.filter((x) => x < B.n);
    $('b-el').innerHTML = E.range(Math.min(B.n, 200))
      .map((x) => `<option value="${x}">${esc(lb(B, x))}</option>`)
      .join('');
    for (const d of document.querySelectorAll('[data-des]'))
      d.innerHTML =
        B.n > 16
          ? '<p class="sm">Available for up to 16 elements.</p>'
          : E.range(B.n)
              .map((x) => `<button data-d="${x}" aria-pressed="${des.includes(x)}">${esc(lb(B, x))}</button>`)
              .join('');
    const bin = B.ops.filter((o) => o.ar === 2),
      pref = bin.find((o) => /→|imp|->|=>/.test(o.name)),
      was = $('l-c').value;
    $('l-c').innerHTML =
      '<option value="∇">the deduction term, if there is one</option>' +
      bin.map((o) => `<option value="${esc(o.name)}">${esc(o.name)}</option>`).join('');
    {
      const h = E.hints(B),
        at = E.atomsOf(B),
        ph = (i, s) => {
          $(i).placeholder = s;
        };
      ph('ask-q', h.eq + ', or amalgamation');
      ph('l-eq', h.des);
      const imp = pref && !/^[A-Za-z]/.test(pref.name),
        box = B.ops.find((o) => o.ar === 1 && o.name === '□');
      ph(
        'l-own',
        imp
          ? box
            ? `□(x ${pref.name} y)`
            : `x ${pref.name} (x ${pref.name} y)`
          : bin.some((o) => o.name === '∨') && B.ops.some((o) => o.name === '¬')
            ? '¬x ∨ y'
            : '',
      );
      ph('me-src', h.theory);
      ph('fr-s', h.rel);
      ph('me-cond', h.cond);
      ph('me-t', `${h.cons}   or   ${h.quasi}`);
      $('l-eg').textContent = h.cons;
      [...$('me-k').options].forEach((o, i) => {
        o.textContent = at.slice(0, i + 1).join(', ');
      });
      [...$('fr-k').options].forEach((o, i) => {
        o.textContent = E.genNames(B, i + 1).join(', ');
      });
    }
    $('l-c').value = [...$('l-c').options].some((o) => o.value === was) && was !== '∇' ? was : pref ? pref.name : '∇';
  }
  const setDes = (d) => {
    des = d.slice().sort((a, b) => a - b);
    desFor = A().name + '|' + A().n;
    for (const b of document.querySelectorAll('[data-des] [data-d]'))
      b.setAttribute('aria-pressed', des.includes(+b.dataset.d));
  };
  for (const d of document.querySelectorAll('[data-des]'))
    d.onclick = (e) => {
      const b = e.target.closest('[data-d]');
      if (!b) return;
      const x = +b.dataset.d;
      setDes(des.includes(x) ? des.filter((y) => y !== x) : [...des, x]);
      offKnown();
    };
  $('l-eqf').onsubmit = (e) => {
    e.preventDefault();
    const m = $('l-em');
    try {
      const d = E.solutions(A(), $('l-eq').value);
      if (A().n > 16) throw new Error('Available for up to 16 elements.');
      if (!d.length) throw new Error('No element of 𝔄 satisfies it.');
      setDes(d);
      offKnown();
      m.textContent = d.length === A().n ? 'Every element satisfies it, so every formula would be true.' : '';
    } catch (x) {
      m.textContent = x.message;
    }
  };
  /* known logics: an algebra, the designated elements, and sometimes a condition on the atoms */
  $('l-known').innerHTML =
    '<option value="">Choose a logic</option>' +
    E.LOGICS.map(
      ([g, l]) => `<optgroup label="${g}">${l.map((x) => `<option>${x[0]}</option>`).join('')}</optgroup>`,
    ).join('');
  const offKnown = () => {
      $('l-known').value = '';
      $('l-note').hidden = true;
    },
    condP = () => {
      const x = E.LOGICS.flatMap((g) => g[1]).find((x) => x[0] === $('l-known').value);
      return x && x[4] && x[4].cond ? { cond: x[4].cond } : {};
    };
  function known1(name) {
    const x = E.LOGICS.flatMap((g) => g[1]).find((x) => x[0] === name);
    if (!x) return;
    const [, ex, d, note, o = {}] = x,
      B = pure({
        ...Object.values(E.EXL)
          .flat()
          .find((y) => y[0] === ex)[3](),
        name: ex,
      }),
      k = LK.body(B),
      i = lib.findIndex((X) => LK.body(X) === k);
    if (i < 0) open(B);
    else if (i !== cur) {
      unlink();
      cur = i;
      reset();
    }
    const L = A().labels || E.range(A().n).map(String);
    setDes(d.map((s) => L.indexOf(s)));
    $('me-mode').value = o.cond ? 'cond' : 'all';
    $('me-cond').value = o.cond || '';
    $('me-src').value = '';
    condOn();
    if (o.conn && [...$('l-c').options].some((q) => q.value === o.conn)) $('l-c').value = o.conn;
    $('l-known').value = name;
    $('l-note').textContent =
      note +
      (o.cond
        ? ' “Test a consequence” keeps this condition on the atoms, and so does the section on meaning algebras. “Analyse the logic” drops it and takes all valuations as models.'
        : '');
    $('l-note').hidden = false;
  }
  $('l-known').onchange = (e) => {
    if (e.target.value) known1(e.target.value);
    else $('l-note').hidden = true;
  };
  const condOn = () => {
    $('me-cw').hidden = $('me-mode').value !== 'cond';
  };
  $('me-mode').onchange = () => {
    condOn();
    if (!$('me-cw').hidden) $('me-cond').focus();
  };
  $('l-run').onclick = () => {
    const own = $('l-own').value.trim();
    $('l-om').textContent = '';
    if (own)
      try {
        const p = E.parseTerm(A(), own),
          vars = (t) => (t.v !== undefined ? [t.v] : t.a.flatMap(vars));
        if (p.rest) throw new Error(`Cannot read “${p.rest.slice(0, 8)}”.`);
        const w = vars(p.t).find((v) => v !== 'x' && v !== 'y');
        if (w) throw new Error(`Use only the variables x and y, not ${w}.`);
      } catch (x) {
        $('l-ip').open = true;
        $('l-om').textContent = x.message;
        $('l-own').focus();
        return;
      }
    runTask('logic', 'The logic of 𝔄', {
      D: des,
      conn: $('l-c').value,
      ...(own ? { own } : {}),
      cap: cap(),
      k: +$('l-k').value,
      s: +$('l-s').value,
    });
  };

  const needD = () => {
    if (A().n > 16 || !des.length || des.length === A().n) {
      $('l-msg').textContent =
        A().n > 16
          ? 'Available for up to 16 elements.'
          : 'Choose at least one designated element, and not all of them.';
      return false;
    }
    $('l-msg').textContent = '';
    return true;
  };
  $('l-form').onsubmit = (e) => {
    e.preventDefault();
    if (!needD()) return;
    const s = E.typed(A(), $('l-q').value).replace(/\s+/g, ' ').trim();
    if (!s) return;
    try {
      E.run('conseq', A(), { D: des, src: s, ...condP() });
    } catch (x) {
      $('l-msg').textContent = x.message;
      return;
    }
    runTask('conseq', s, { D: des, src: s, ...condP() });
  };
  const needM = (m) => {
    const n = A().n,
      t =
        n > 16
          ? 'Available for up to 16 elements.'
          : !des.length
            ? 'Choose at least one designated element above.'
            : '';
    m.textContent = t;
    return !t;
  };
  $('me-form').onsubmit = (e) => {
    e.preventDefault();
    const m = $('me-msg');
    if (!needM(m)) return;
    const mode = $('me-mode').value,
      cond = mode === 'cond' ? E.detex($('me-cond').value).trim() : '',
      src = E.detex($('me-src').value).trim();
    try {
      const G = E.theory(A(), src);
      E.allowed(A(), mode, cond);
      m.textContent = '';
      runTask(
        'mean',
        G.length ? `Lindenbaum algebra of {${G.map((g) => g.s).join(', ')}}` : 'Lindenbaum algebra of the logic',
        { D: des, k: +$('me-k').value, src, mode, cond, cap: cap() },
      );
    } catch (x) {
      m.textContent = x.message;
    }
  };
  $('me-back').onsubmit = (e) => {
    e.preventDefault();
    if (!needM($('me-msg'))) return $('me-msg').scrollIntoView({ block: 'center' });
    const B = lib[+$('me-b').value] || A();
    runTask('theoryOf', 'A theory for ' + B.name, { D: des, B: pure(B), cap: cap() });
  };
  $('me-tr').onsubmit = (e) => {
    e.preventDefault();
    const m = $('me-tm');
    if (!needM(m)) return;
    const s = $('me-t').value.trim();
    if (!s) return;
    try {
      E.run('transl', A(), { D: des, src: s, cap: 400 });
    } catch (x) {
      if (!(x instanceof E.Cap)) {
        m.textContent = x.message;
        return;
      }
    }
    runTask('transl', 'Translation of ' + E.typed(A(), s), { D: des, src: s, cap: cap() });
  };
  $('l-leib').onclick = () => {
    if (needD()) runTask('leib', 'Leibniz congruence', { D: des });
  };
  $('l-sc').onclick = () => runTask('sc', 'Structurally complete', { cap: cap() });

  /* ---------- reasoning from axioms ---------- */
  $('h-pre').innerHTML =
    '<option value="">Your own axioms</option>' +
    Object.keys(Q.THEORY)
      .map((k) => `<option>${k}</option>`)
      .join('');
  const loadT = (k) => {
    const t = Q.THEORY[k];
    if (t) {
      $('h-ax').value = t[0];
      $('h-goal').value = t[1];
    }
  };
  $('h-pre').onchange = (e) => {
    loadT(e.target.value);
    $('h-msg').textContent = '';
    WB.snap();
  };
  $('h-ax').oninput = () => {
    $('h-pre').value = '';
  };
  const axN = (s) => s.split('\n').filter((l) => l.replace(/[%#].*$/, '').trim()).length;
  $('h-form').onsubmit = async (e) => {
    e.preventDefault();
    const m = $('h-msg'),
      ax = E.detex($('h-ax').value),
      goal = E.detex($('h-goal').value).trim(),
      ms = +$('h-ms').value * 1000;
    try {
      if (!goal) throw new Error('Write an equation to test.');
      Q.parse(ax, goal);
    } catch (x) {
      m.textContent = x.message;
      return;
    }
    m.textContent = '';
    eqP.stop();
    eqM.stop();
    const th = $('h-pre').value,
      k = axN(ax),
      c = {
        id: uid++,
        title: goal,
        name: '',
        ctx: th || `${k} axiom${k === 1 ? '' : 's'}`,
        run: true,
        q: { ax, goal, ms, th },
      };
    let clear = 1,
      over = false,
      A1 = '',
      A2 = '';
    const say = () => {
      c.prog = [A1, A2].filter(Boolean).join(' ') || 'Working…';
      const el = document.querySelector(`[data-r="${c.id}"] .prog`);
      if (el) el.textContent = c.prog;
    };
    c.halt = () => {
      over = true;
      eqP.stop();
      eqM.stop();
    };
    res.unshift(c);
    if (res.length > 40) res.length = 40;
    drawRes();
    toRes();
    const done = (r) => {
      if (c.r) return;
      c.r = r;
      eqP.stop();
      eqM.stop();
    };
    const pr = eqP
      .ask('q.prove', null, { ax, goal, ms }, (n) => {
        A1 = `Proof search: ${n.kept.toLocaleString('en')} equations kept.`;
        say();
      })
      .then(
        (r) => {
          if (r.v === true)
            done({
              v: true,
              title: goal,
              lines: [
                `It follows from the axioms, so it holds in every algebra that satisfies them, finite or infinite. Found in ${tsec(r.ms)}.`,
                `A separate checker has gone through all ${r.steps} steps.`,
              ],
              proof: { axioms: r.axioms, premises: r.premises, lemmas: r.lemmas, goals: r.goals },
            });
          else if (r.v === false)
            done({
              v: false,
              title: goal,
              lines: [
                `It does not follow. The axioms have a finished rewriting system, and the two sides end in different normal forms: ${r.nf[0]} and ${r.nf[1]}, with the variables read as constants.`,
                `The system was checked separately: every rule makes terms smaller and all ${r.cps} critical pairs join.`,
              ],
              terms: r.rules,
            });
        },
        (x) => {
          if (x.message !== 'stopped') c.err = x.message;
        },
      );
    const md = eqM
      .ask('q.find', null, { ax, goal, ms, to: 12 }, (n) => {
        A2 = `Counterexamples: trying ${n.size} elements.`;
        say();
      })
      .then(
        (r) => {
          clear = r.clear;
          if (r.v === false)
            done({
              v: false,
              title: goal,
              lines: [
                `It does not follow. It fails in an algebra with ${r.size} elements that satisfies the axioms${r.at.length ? `, at ${r.at.join(', ')}` : ''}.`,
                ...(r.clear > 1
                  ? [`No algebra with ${r.clear === 2 ? '2' : `2 to ${r.clear}`} elements is a counterexample.`]
                  : []),
              ],
              alg: r.alg,
            });
        },
        (x) => {
          if (x.message !== 'stopped') c.err = x.message;
        },
      );
    await Promise.all([pr, md]);
    delete c.halt;
    c.run = false;
    if (!c.r && !c.err) {
      if (over) c.err = 'Stopped.';
      else
        c.r = {
          v: null,
          title: goal,
          lines: [
            'Unknown. No proof was found in the time allowed' +
              (clear > 1
                ? `, and no algebra with up to ${clear} elements is a counterexample.`
                : ', and no small counterexample.'),
            'More time may help. No method settles every such question.',
          ],
        };
    }
    if (c.r) delete c.err;
    drawRes();
    save();
    WB.snap();
  };
  const tsec = (ms) => (ms < 1000 ? `${Math.max(1, Math.round(ms))} ms` : `${(ms / 1000).toFixed(1)} s`);
  async function eqTask(name, title, p, B, ctx, f, qu) {
    const c = {
      id: uid++,
      title,
      name: B ? B.name : '',
      ...(ctx ? { ctx } : {}),
      run: true,
      halt: () => eqP.stop(),
      ...qu,
    };
    eqP.stop();
    eqM.stop();
    res.unshift(c);
    if (res.length > 40) res.length = 40;
    drawRes();
    toRes();
    try {
      c.r = f(await eqP.ask(name, B || null, p, prog(c)));
    } catch (e) {
      c.err = e.message === 'stopped' ? 'Stopped.' : e.message;
    }
    delete c.halt;
    c.run = false;
    drawRes();
    save();
    WB.snap();
  }
  $('p-form').onsubmit = (e) => {
    e.preventDefault();
    const m = $('p-msg'),
      ax = E.detex($('h-ax').value),
      rel = E.detex($('h-rel').value);
    try {
      const q = Q.parse(ax, null, rel);
      if (![...q.sig.values()].includes(0))
        throw new Error('Name at least one generator. Letters t to z are variables, so use a, b, c, … for generators.');
    } catch (x) {
      m.textContent = x.message;
      return;
    }
    m.textContent = '';
    const th = $('h-pre').value;
    eqTask(
      'q.present',
      'Generators and relations',
      { ax, rel, ms: +$('h-ms').value * 1000 },
      null,
      th || `${axN(ax)} axioms`,
      (r) => {
        const title = `Generators and relations`;
        if (r.v)
          return {
            title,
            lines: [
              `The algebra has ${r.n} element${r.n === 1 ? '' : 's'}. Every term equals one of them by the axioms and relations, and the finished tables satisfy all of these, so no two are equal.`,
              `Elements: ${r.elements.slice(0, 60).join(', ')}${r.n > 60 ? ', …' : ''}`,
            ],
            ...(r.n <= 200 ? { alg: r.alg } : {}),
          };
        if (r.rules)
          return {
            title,
            lines: [
              r.more
                ? `It has at least ${r.more} elements, and it may be infinite. The rewriting system below is finished, so it decides which terms are equal: rewrite both and compare.`
                : `It has ${r.count} elements.`,
              `The first normal forms: ${r.sample.join(', ')}, …`,
            ],
            terms: r.rules,
          };
        return { v: null, title, lines: ['Undecided in the time allowed. The algebra may be infinite or just large.'] };
      },
      { q: { ax, rel, ms: +$('h-ms').value * 1000, th } },
    );
  };
  const shortLaws = (B = A()) => {
    if (B.n > 12)
      return runTask('laws', 'What kind of algebra is it?', { cap: 20000, k: 2 }, B, false, { i: 'laws', std: true });
    const v = B.n <= 4 ? 3 : B.n <= 6 ? 2 : 2;
    return eqTask(
      'q.laws',
      'Short laws',
      { vars: v, size: B.ops.some((o) => o.ar === 3) ? 7 : 7, ms: 20000 },
      B,
      null,
      (r) => ({
        title: 'Short laws',
        lines: [
          `These hold in 𝔄, with ${v} variables and up to ${r.size || 'about 5 to 7'} symbols on each side. ${r.cut ? 'The list was cut off at the limit. ' : ''}Laws that the others were found to prove are left out.`,
          'They need not be enough to prove every law of 𝔄.',
        ],
        terms: r.laws,
        laws: r.laws,
      }),
      ask(B, { t: '*slaws', i: 'slaws', std: true }),
    );
  };

  /* ---------- known results ---------- */
  const KN = published(E),
    knP = new Pool(),
    knR = new Map(),
    knA = (x) => {
      const A = x.A
        ? x.A()
        : Object.values(E.EXL)
            .flat()
            .find((y) => y[0] === x.a)[3]();
      return pure({
        ...A,
        name: x.A ? A.name : x.a + (x.o ? ', ' + x.o.join(' ') : ''),
        ops: x.o ? x.o.map((s) => A.ops.find((o) => o.name === s)) : A.ops,
      });
    };
  const knRow = (i, j) => {
    const x = KN[i][1][j],
      r = knR.get(i + '.' + j);
    return `<p>${esc(x.s)}</p><div class="row">${r && r.ok !== undefined ? `<span class="tag ${r.ok ? '' : 'no'}">${r.ok ? 'agrees' : 'differs'}</span>` : `<button data-kc="${i}.${j}" ${r && r.run ? 'disabled' : ''}>${r && r.run ? 'Checking…' : 'Check'}</button>`}${x.t === 'search' ? '' : `<button data-ko="${i}.${j}">Open 𝔄</button>`}</div><p class="sm">Source: ${x.src[1] ? `<a href="${esc(x.src[1])}" target="_blank" rel="noopener">${esc(x.src[0])}</a>` : esc(x.src[0])}.${r && r.ok !== undefined ? ` Computed here: ${esc(r.v)}, in ${tsec(r.ms)}.${r.ok ? '' : ` The source says ${esc(x.want)}.`}` : ''}${r && r.err ? ` ${esc(r.err)}` : ''}</p>`;
  };
  const drawKn = () => {
      $('kn-l').innerHTML = KN.map(
        ([g, l], i) =>
          `<h3>${esc(g)}</h3>${l.map((_, j) => `<div class="kn" data-kn="${i}.${j}">${knRow(i, j)}</div>`).join('')}`,
      ).join('');
      knN();
    },
    knN = () => {
      const n = KN.reduce((s, g) => s + g[1].length, 0),
        d = [...knR.values()].filter((r) => r.ok !== undefined),
        k = d.filter((r) => r.ok).length;
      $('kn-n').textContent = d.length
        ? `${k} of ${d.length} checked agree with the source${d.length < n ? `, ${n - d.length} still to check` : ''}.`
        : `${n} results`;
    };
  async function knCheck(k) {
    const [i, j] = k.split('.').map(Number),
      x = KN[i][1][j],
      put = (r) => {
        knR.set(k, r);
        const e = document.querySelector(`[data-kn="${k}"]`);
        if (e) e.innerHTML = knRow(i, j);
        knN();
      };
    put({ run: true });
    const t = performance.now();
    try {
      let v;
      if (x.t === 'search') {
        const l = [];
        for (const p of x.p) l.push(await knP.ask('search', null, p));
        v = x.get(l);
      } else v = x.get(await knP.ask(x.t, knA(x), x.p));
      put({ ok: v === x.want, v, ms: performance.now() - t });
    } catch (e) {
      put({ err: e.message === 'stopped' ? 'Stopped.' : e.message });
    }
  }
  $('kn-l').onclick = (e) => {
    const b = e.target.closest('button');
    if (!b) return;
    if (b.dataset.kc) return void knCheck(b.dataset.kc);
    const [i, j] = b.dataset.ko.split('.').map(Number),
      B = knA(KN[i][1][j]),
      q = LK.body(B),
      h = lib.findIndex((X) => LK.body(X) === q);
    if (h < 0) open(B);
    else if (h !== cur) {
      unlink();
      cur = h;
      reset();
    }
    scrollTo({ top: 0 });
  };
  $('kn-all').onclick = async () => {
    $('kn-all').disabled = true;
    for (let i = 0; i < KN.length; i++)
      for (let j = 0; j < KN[i][1].length; j++) {
        const r = knR.get(i + '.' + j);
        if (!r || r.ok === undefined) await knCheck(i + '.' + j);
      }
    $('kn-all').disabled = false;
  };
  drawKn();

  /* ---------- search ---------- */
  const SC = [
    ['simple', 'Simple'],
    ['si', 'Subdirectly irreducible'],
    ['indec', 'Directly indecomposable'],
    ['rigid', 'No proper automorphism'],
    ['abelian', 'Abelian'],
    ['uniform', 'Congruence uniform'],
    ['cep', 'CEP of 𝔄'],
    ['mal', 'Maltsev term'],
    ['maj', 'Majority term'],
    ['arith', 'Arithmetical variety'],
    ['cd', 'Congruence distributive variety'],
    ['cm', 'Congruence modular variety'],
    ['taylor', 'Taylor term'],
    ['quasi', 'Quasiprimal'],
    ['primal', 'Primal'],
    ['ss', 'V(𝔄) semisimple'],
    ['disc', 'Discriminator variety'],
    ['vcep', 'CEP of V(𝔄)'],
    ['ap', 'Amalgamation in V(𝔄)'],
    ['es', 'Surjective epimorphisms'],
    ['sap', 'Strong amalgamation'],
  ];
  let sc = { ap: 'n' },
    hitsA = [];
  $('s-conds').innerHTML = SC.map(
    ([k, l]) =>
      `<label for="sc-${k}">${l}<select id="sc-${k}" data-k="${k}"><option value="">Any</option><option value="y">Yes</option><option value="n">No</option></select></label>`,
  ).join('');
  const drawC = () => {
    const l = SC.filter(([k]) => sc[k]);
    $('s-cs').textContent =
      'Properties: ' + (l.length ? l.map(([k, t]) => `${t}: ${sc[k] === 'y' ? 'yes' : 'no'}`).join(', ') : 'any');
  };
  const fillS = () => {
    for (const [k] of SC) $('sc-' + k).value = sc[k] || '';
    drawC();
  };
  $('s-conds').onchange = (e) => {
    sc[e.target.dataset.k] = e.target.value;
    drawC();
    save();
    WB.snap();
  };
  /* what to start a search from: Boolean algebras with operators have their Boolean part fixed, the rest are the theories of “Reason from axioms” */
  const BOO = new Set(Q.THEORY['Boolean algebras'][0].split('\n')),
    beyond = (k) =>
      Q.THEORY[k][0]
        .split('\n')
        .filter((l) => !BOO.has(l))
        .join('\n');
  const SB = {
    'Boolean algebra with f': ['f/1', 'any', 8, '', { cep: 'y', ap: 'n' }],
    'Modal algebras': ['◇/1', 'normal', 8, ''],
    'S4 algebras': ['◇/1', 'normal', 16, 'x ≤ ◇x\n◇◇x = ◇x'],
    'S5 algebras (CA₁)': ['◇/1', 'normal', 16, 'x ≤ ◇x\n◇(x∧◇y) = ◇x∧◇y'],
    'GL algebras': ['◇/1', 'normal', 16, '◇◇x ≤ ◇x\n◇x ≤ ◇(x∧¬◇x)'],
    'Tense algebras': ['F/1, P/1', 'normal', 8, 'x∧F(¬P(x)) = 0\nx∧P(¬F(x)) = 0'],
    'Two operators': ['f/1, g/1', 'normal', 4, ''],
    'Cylindric algebras CA₂': ['c₀/1, c₁/1, d₀₁/0', 'normal', 16, beyond('Cylindric algebras CA₂')],
    'Relation algebras': [';/2, conv/1, Id/0', 'normal', 4, beyond('Relation algebras')],
  };
  const SZ = {
    Lattices: 6,
    'Modular lattices': 7,
    'Distributive lattices': 7,
    Ortholattices: 8,
    'Orthomodular lattices': 8,
    'Heyting algebras': 6,
    'De Morgan algebras': 6,
    'MV-algebras': 6,
    Groups: 8,
    'Groups with x² = e': 8,
    'Abelian groups': 8,
    Semigroups: 4,
    Bands: 4,
    Semilattices: 6,
    Quasigroups: 4,
    Loops: 5,
    'Steiner quasigroups': 7,
    Rings: 4,
    'Rings with x² = x': 4,
    'Rings with x³ = x': 4,
  };
  const SO = Object.fromEntries(
    Object.keys(SZ).map((k) => [
      k,
      [
        [...Q.parse(Q.THEORY[k][0], null).sig].map(([o, n]) => `${o === '⁻¹' ? 'inv' : o}/${n}`).join(', '),
        '',
        SZ[k],
        Q.THEORY[k][0],
      ],
    ]),
  );
  $('s-pre').innerHTML =
    `<option value="">Your own operations</option><optgroup label="Boolean algebras with operators">${Object.keys(SB)
      .map((k) => `<option>${k}</option>`)
      .join('')}</optgroup><optgroup label="Other algebras">${Object.keys(SO)
      .map((k) => `<option>${k}</option>`)
      .join('')}</optgroup>`;
  const isB = () => $('s-pre').value in SB;
  const drawP = (n) => {
    const B = isB();
    $('s-n').innerHTML = (B ? [2, 4, 8, 16] : [2, 3, 4, 5, 6, 7, 8])
      .map((k) => `<option ${k === n ? 'selected' : ''}>${k}</option>`)
      .join('');
    $('s-kw').hidden = $('s-bn').hidden = !B;
    $('s-ck').hidden = B;
    $('s-eq').placeholder = B ? '◇◇x ≤ ◇x' : 'x*(y*z) = (x*y)*z';
    document.querySelector('label[for=s-ops]').textContent = B
      ? 'Extra operations, as name/arity'
      : 'Operations, as name/arity';
  };
  const setP = (k, keep) => {
    $('s-pre').value = k;
    const p = SB[k] || SO[k];
    if (!p) {
      drawP(+$('s-n').value || 3);
      return;
    }
    drawP(p[2]);
    $('s-ops').value = p[0];
    if (p[1]) $('s-kind').value = p[1];
    $('s-eq').value = p[3];
    $('s-idem').checked = $('s-comm').checked = false;
    if (!keep) {
      sc = { ...(p[4] || {}) };
      fillS();
    }
  };
  $('s-pre').onchange = (e) => {
    setP(e.target.value);
    save();
    WB.snap();
  };
  for (const i of ['s-n', 's-kind', 's-ops', 's-eq', 's-idem', 's-comm', 's-stop'])
    $(i).addEventListener('change', () => {
      save();
      WB.snap();
    });
  const line = (B) =>
    B.ops
      .map(
        (o) =>
          o.name +
          ': ' +
          (o.ar === 2
            ? E.range(B.n)
                .map((i) => o.t.slice(i * B.n, (i + 1) * B.n).join(''))
                .join(' ')
            : o.t.join('')),
      )
      .join('   ');
  const showA = () => {
    $('s-hits').innerHTML = hitsA.map((B, i) => `<button data-h="${i}">${esc(B.desc || line(B))}</button>`).join('');
  };
  $('s-hits').onclick = (e) => {
    const b = e.target.closest('[data-h]');
    if (b) {
      const N = open({ ...hitsA[+b.dataset.h], name: 'Search result' }),
        l = eqsA.filter((s) => /⇒/.test(E.words(s)));
      if (l.length)
        runTask('conds', 'Do the conditions hold in V(𝔄)?', { list: l.map((s) => ({ title: s, src: [s] })) }, N, true);
      scrollTo({ top: 0 });
    }
  };
  let eqsA = [];
  let runNo = 0;
  const runS = () => {
    const m = $('s-stat'),
      my = ++runNo;
    hunt.stop();
    let p;
    try {
      const n = +$('s-n').value,
        ops = E.detex($('s-ops').value)
          .split(/[,\n]/)
          .map((s) => s.trim())
          .filter(Boolean)
          .map((s) => {
            const x = /^(\S+?)\s*\/\s*([0-3])$/.exec(s);
            if (!x) throw new Error('Write the operations as name/arity, such as */2, g/1. Arities go up to 3.');
            return { name: x[1], ar: +x[2] };
          });
      if (!ops.length) throw new Error('Add at least one operation.');
      if (new Set(ops.map((o) => o.name)).size < ops.length) throw new Error('Two operations have the same name.');
      const B = isB(),
        fixed = B
          ? [
              ['∨', 2],
              ['∧', 2],
              ['¬', 1],
              ['0', 0],
              ['1', 0],
            ].map(([name, ar]) => ({ name, ar }))
          : [];
      if (ops.some((o) => fixed.some((p) => p.name === o.name)))
        throw new Error('∨, ∧, ¬, 0 and 1 are already there. Name only the extra operations.');
      if (ops.reduce((s, o) => s + n ** o.ar, 0) > 2e4)
        throw new Error('These tables are too large. Choose fewer elements or a smaller arity.');
      const probe = { name: '', n, ops: [...fixed, ...ops].map((o) => ({ ...o, t: Array(n ** o.ar).fill(0) })) },
        eqs = E.detex($('s-eq').value)
          .split('\n')
          .map((s) => s.replace(/%.*$/, '').trim())
          .filter(Boolean);
      eqs.forEach((s) => E.searchEq(probe, s));
      p = {
        n,
        ops,
        eqs,
        ...(B ? { base: 'bool', kind: $('s-kind').value } : { idem: $('s-idem').checked, comm: $('s-comm').checked }),
        cond: Object.fromEntries(Object.entries(sc).filter((x) => x[1])),
        stop: +$('s-stop').value,
        cap: 1500,
      };
    } catch (x) {
      m.textContent = x.message;
      return;
    }
    hitsA = [];
    eqsA = p.eqs;
    showA();
    $('s-run').disabled = true;
    $('s-halt').disabled = false;
    m.textContent = 'Searching…';
    let lastS = null;
    const say = (d) => {
      lastS = d;
      if (!d.finder) $('s-bar').firstChild.style.width = (d.complete ? (100 * d.i) / d.total : 0) + '%';
      if (d.out.length) {
        hitsA.push(...d.out);
        showA();
      }
      const N = (x) => x.toLocaleString('en');
      const u = d.und ? ` ${N(d.und)} could not be decided and are left out.` : '';
      if (d.finder) {
        $('s-bar').firstChild.style.width = 100 * (d.done && d.complete ? 1 : d.part || 0) + '%';
        m.textContent =
          (d.done && d.complete
            ? `Complete: ${N(d.found)} isomorphism type${d.found === 1 ? '' : 's'}, out of ${N(d.classes)} that satisfy the conditions.`
            : `${N(d.found)} found among ${N(d.classes)} isomorphism types so far.`) +
          u +
          (d.found > hitsA.length ? ` The first ${hitsA.length} are listed.` : '');
        return;
      }
      const all = d.done && d.complete && d.i >= d.total;
      m.textContent =
        (all
          ? `Complete: ${N(d.found)} isomorphism type${d.found === 1 ? '' : 's'}, out of ${N(d.classes)} that satisfy the conditions.`
          : d.complete
            ? `${N(d.found)} found after ${N(d.i)} of ${N(d.total)} tables.`
            : `${N(d.found)} found in a random sample of ${N(d.i)} tables. There are too many to try them all.`) +
        u +
        (d.found > hitsA.length ? ` The first ${hitsA.length} are listed.` : '');
    };
    hunt
      .ask('search', null, p, null, (d) => {
        if (my === runNo) say(d);
      })
      .then(
        () => {},
        (x) => {
          if (my !== runNo) return;
          if (x.message === 'stopped') m.textContent += ' Stopped.';
          else m.textContent = x.message;
        },
      )
      .then(() => {
        if (my !== runNo) return;
        $('s-run').disabled = false;
        $('s-halt').disabled = true;
        WB.snap();
      });
  };
  $('s-run').onclick = runS;
  $('s-halt').onclick = () => hunt.stop();

  /* ---------- LaTeX ---------- */
  const TX = {
    '∈': '\\in',
    '↔': '\\leftrightarrow',
    '∼': '\\sim',
    Γ: '\\Gamma',
    '⇒': '\\Rightarrow',
    '∀': '\\forall',
    '∃': '\\exists',
    '⟨': '\\langle',
    '⟩': '\\rangle',
    Ω: '\\Omega',
    Θ: '\\Theta',
    '∘': '\\circ',
    '≥': '\\geq',
    '≠': '\\neq',
    '½': '\\tfrac{1}{2}',
    '⅓': '\\tfrac{1}{3}',
    '⅔': '\\tfrac{2}{3}',
    ă: '\\breve{a}',
    ω: '\\omega',
    '⊗': '\\otimes',
    '𝐁': '\\mathbf{B}',
    '∨': '\\vee',
    '∧': '\\wedge',
    '¬': '\\neg',
    '→': '\\to',
    '←': '\\leftarrow',
    '↦': '\\mapsto',
    '⇝': '\\rightsquigarrow',
    '∇': '\\nabla',
    Δ: '\\Delta',
    '≤': '\\leq',
    '⊨': '\\models',
    '⊆': '\\subseteq',
    '∅': '\\emptyset',
    '·': '\\cdot',
    '×': '\\times',
    '⊕': '\\oplus',
    '◇': '\\Diamond',
    '□': '\\Box',
    '−': '-',
    φ: '\\varphi',
    ψ: '\\psi',
    ε: '\\varepsilon',
    δ: '\\delta',
    θ: '\\theta',
    α: '\\alpha',
    β: '\\beta',
    Σ: '\\Sigma',
    '∪': '\\cup',
    '∩': '\\cap',
    '⁻¹': '^{-1}',
    '𝔄': '\\mathfrak{A}',
    '𝔅': '\\mathfrak{B}',
    ℭ: '\\mathfrak{C}',
    '…': '\\ldots',
    '≈': '\\approx',
    '′': "'",
    ₘ: '_{m}',
    ᵢ: '_{i}',
    ₖ: '_{k}',
    ᵏ: '^{k}',
  };
  const texC = (s) =>
    [...String(s)]
      .map((c) =>
        TX[c]
          ? `\\ensuremath{${TX[c]}}`
          : /[{}#%&$_]/.test(c)
            ? '\\' + c
            : c === '~'
              ? '\\textasciitilde{}'
              : c === '^'
                ? '\\textasciicircum{}'
                : c === '\\'
                  ? '\\textbackslash{}'
                  : /[‘’]/.test(c)
                    ? "'"
                    : c,
      )
      .join('');
  const texS = (v) =>
      [...v]
        .map((c) => (c === '−' ? '-' : TX[c] ? TX[c] + (/[a-zA-Z]$/.test(TX[c]) ? ' ' : '') : c))
        .join('')
        .trim(),
    texI = ([k, v]) =>
      k === 'v'
        ? texS(v)
        : `${k === 'd' ? '_' : '^'}{${/^[a-z]$/.test(v) && /[ms]/.test(v) && k === 'd' ? `\\mathrm{${v}}` : texS(v)}}`;
  const texM = (s) =>
    math(s, true)
      .map((x) =>
        x[0] !== 't' && x[0] !== 'c' && x[0] !== 'o'
          ? texI(x) + (x[0] === 'v' && /\\[a-z]+$/.test(texI(x)) ? ' ' : '')
          : [...x[1]]
              .map((c) =>
                TX[c]
                  ? TX[c] + (/[a-zA-Z]$/.test(TX[c]) ? ' ' : '')
                  : /[{}#%&$_]/.test(c)
                    ? '\\' + c
                    : c === '~'
                      ? '\\sim '
                      : c,
              )
              .join('')
              .replace(/[A-Za-z]{2,}/g, (w, i, t) => (t[i - 1] === '\\' ? w : `\\mathrm{${w}}`)),
      )
      .join('');
  const texT = (s) => {
    const T = math(s);
    let o = '',
      m = '';
    const end = () => {
      if (m) o += `\\ensuremath{${m}}`;
      m = '';
    };
    for (const x of T) {
      if ('tco'.includes(x[0])) {
        end();
        o += texC(x[1]);
      } else m += texI(x);
    }
    end();
    return o;
  };
  const TEX = {
    tables() {
      const B = A(),
        n = B.n,
        L = (x) => texM(lb(B, x));
      return (
        `% ${B.name}: ${n} elements\n` +
        B.ops
          .filter((o) => o.t.length <= 1300)
          .map((o) => {
            const nm = texM(o.name),
              head = E.range(n).map(L).join(' & ');
            if (o.ar === 0) return `\\[ ${nm} = ${L(o.t[0])} \\]`;
            if (o.ar === 1)
              return `\\[\\begin{array}{c|${'c'.repeat(n)}}\n & ${head} \\\\ \\hline\n${nm} & ${o.t.map(L).join(' & ')}\n\\end{array}\\]`;
            const r = [];
            for (let s = 0; s < n ** (o.ar - 2); s++) {
              const pre = [];
              let v = s;
              for (let j = 0; j < o.ar - 2; j++) {
                pre.unshift(v % n);
                v = (v / n) | 0;
              }
              r.push(
                `\\[\\begin{array}{c|${'c'.repeat(n)}}\n${o.ar === 2 ? nm : nm + '(' + pre.map(L).join(',') + ',\\cdot,\\cdot)'} & ${head} \\\\ \\hline\n${E.range(
                  n,
                )
                  .map(
                    (x) =>
                      L(x) +
                      ' & ' +
                      E.range(n)
                        .map((y) => L(o.t[(s * n + x) * n + y]))
                        .join(' & '),
                  )
                  .join(' \\\\\n')}\n\\end{array}\\]`,
              );
            }
            return r.join('\n');
          })
          .join('\n')
      );
    },
    lat(kind) {
      const D = kind === 'con' ? con : sub;
      if (!D || !D.lat) return '% Not computed yet.';
      const L = D.lat,
        cov = kind === 'con' && D.cov ? new Map(D.cov.map(([a, b, t]) => [a + '>' + b, t])) : null,
        G = latSvg(L, 360, { shift: panel === kind ? moved[kind] : null }),
        c = (v, m) => ((v - m) / 52).toFixed(2);
      return `% \\usepackage{tikz}\n% ${kind === 'con' ? 'Congruence' : 'Subalgebra'} lattice of ${A().name}\n\\begin{tikzpicture}[every node/.style={circle,draw,inner sep=1.5pt}]\n${L.names.map((x, i) => `\\node${kind === 'con' && (x === 'Δ' || x === '∇') ? `[label={${x === 'Δ' ? 'below' : 'above'}:$${TX[x]}$}]` : ''} (n${i}) at (${c(G.P[i][0], G.W / 2)},${c(G.H - 28, G.P[i][1])}) {}; % ${x}`).join('\n')}\n${L.up.flatMap((u, i) => u.map((j) => `\\draw (n${i}) -- (n${j})${cov ? ` node[midway,draw=none,fill=white,inner sep=1pt,font=\\scriptsize] {${cov.get(i + '>' + j) || '?'}}` : ''};`)).join('\n')}\n\\end{tikzpicture}`;
    },
    dia() {
      if (A().n > 64) return '% Too many elements to draw.';
      setDia();
      const B = A(),
        G = diaSvg(360),
        m = curMap(),
        L = dia.ord >= 0 ? dia.O[dia.ord].L : null,
        c = (v, z) => ((v - z) / 46).toFixed(2),
        t = (x) => texM(lb(B, x));
      return `% \\usepackage{tikz}\n% Diagram of ${B.name}${m ? ', with the map ' + mapVars(B)[0] + ' -> ' + m.w(mapVars(B)[0], lb(B, dia.a), lb(B, dia.b)) : ''}\n\\begin{tikzpicture}[every node/.style={draw,fill=white,inner sep=3pt,font=\\small}]\n${E.range(
        B.n,
      )
        .map((x) => `\\node (e${x}) at (${c(G.P[x][0], G.W / 2)},${c(G.H / 2, G.P[x][1])}) {$${t(x)}$};`)
        .join('\n')}\n${L ? L.up.flatMap((u, x) => u.map((y) => `\\draw (e${x}) -- (e${y});`)).join('\n') + '\n' : ''}${
        m && dia.all
          ? E.range(B.n)
              .filter((x) => val(m, x) !== x)
              .map((x) => `\\draw[->${L ? ',dashed' : ''}] (e${x}) to[bend left=15] (e${val(m, x)});`)
              .join('\n') + '\n'
          : ''
      }\\end{tikzpicture}`;
    },
    con() {
      return TEX.lat('con');
    },
    sub() {
      return TEX.lat('sub');
    },
    facts() {
      if (!info || !info.groups) return '% Not computed yet.';
      return `\\begin{tabular}{ll}\n\\multicolumn{2}{l}{\\textbf{${texT(A().name)}}, ${A().n} elements} \\\\\n${info.groups.map((g) => `\\hline\n\\multicolumn{2}{l}{\\emph{${g.h}}} \\\\\n` + g.rows.map(([k, v]) => `{}${texT(k)} & ${texT(v)} \\\\`).join('\n')).join('\n')}\n\\end{tabular}`;
    },
    results() {
      const v = (x) =>
          x === undefined ? '' : x === null ? 'undecided' : x === 'na' ? 'not applicable' : x ? 'yes' : 'no',
        tl = (r) =>
          (r.terms || [])
            .slice(0, 40)
            .map((t) => `\\[ ${texM(t)} \\]`)
            .join('\n');
      return (
        res
          .filter((c) => !c.run)
          .map(
            (c) =>
              `\\paragraph{${texT(c.r ? c.r.title : c.title)}} (${c.ctx ? texT(c.ctx) : '\\ensuremath{\\mathfrak{A}} = ' + texT(c.name)})${c.r && v(c.r.v) ? ' \\textbf{' + v(c.r.v) + '}' : ''}\n${c.r ? c.r.lines.map(texT).join('\n') : ''}\n${c.r ? tl(c.r) : ''}${c.r && c.r.proof ? texP(c.r.proof) : ''}${c.r && c.r.mean ? texL(c.r.mean) : ''}${c.r && c.r.vars ? `\n\\begin{tabular}{rlccccc}\n\\# & generated by & CEP & AP & ES & SAP & semisimple \\\\ \\hline\n${c.r.vars.map((o, i) => `${i + 1} & ${texT(o.gen)} & ${MK.map(([k]) => v(o[k])).join(' & ')} \\\\`).join('\n')}\n\\end{tabular}` : ''}${
                c.rows
                  ? `\n\\begin{description}\n${c.rows
                      .map((r) =>
                        r.h
                          ? `\\item[] \\textbf{${texT(r.h)}}`
                          : `\\item[{${texT(r.title)}${v(r.v) ? ': ' + v(r.v) : ''}}] ${(r.lines || []).map(texT).join(' ')}${(
                              r.terms || []
                            )
                              .slice(0, 6)
                              .map((t) => ` \\ensuremath{${texM(t)}}`)
                              .join(';')}`,
                      )
                      .join('\n')}\n\\end{description}`
                  : ''
              }`,
          )
          .join('\n\n') || '% No results yet.'
      );
    },
  };
  const texL = ({ mt, el, th, gamma }) => {
    const v = el.rows.length && el.rows[0].v,
      row = (l) => l.map((x) => `$${x}$`).join(' & ') + ' \\\\';
    let s = `\n\n\\medskip\\noindent\\begin{tabular}{${'c'.repeat(mt.atoms.length)}l}\n${mt.atoms.map((p) => `$${texM(p)}$`).join(' & ')} & meaning algebra \\\\ \\hline\n${mt.rows
      .map((x) =>
        row([
          ...x.v.map(texM),
          texM(x.S)
            .replace(/^\{/, '\\{')
            .replace(/\}$/, '\\}')
            .replace(/\\\\([{}])/g, '\\$1'),
        ]),
      )
      .join('\n')}\n\\end{tabular}\n`;
    if (v && el.rows.length <= 40)
      s += `\n\\par\\medskip\\noindent\\begin{tabular}{l|${'c'.repeat(v.length)}}\nformula & \\multicolumn{${v.length}}{c}{values in these models} \\\\ \\hline\n${el.rows.map((x) => row([texM(x.f), ...x.v.map(texM)])).join('\n')}\n\\end{tabular}\n`;
    if (th && th.names && th.N <= 40) {
      const G = latSvg(th, 360),
        c = (v, m) => ((v - m) / 46).toFixed(2);
      s += `\n% ${gamma ? 'theories that contain Gamma' : 'theories'}, filled when they are the theory of one model\n\\par\\medskip\\noindent\\begin{tikzpicture}[every node/.style={circle,draw,inner sep=1.5pt}]\n${th.names.map((x, i) => `\\node${th.items[i].one ? '[fill]' : ''} (n${i}) at (${c(G.P[i][0], G.W / 2)},${c(G.H - 28, G.P[i][1])}) {}; % ${x}`).join('\n')}\n${th.up.flatMap((u, i) => u.map((j) => `\\draw (n${i}) -- (n${j});`)).join('\n')}\n\\end{tikzpicture}\n`;
    }
    return s + '\n\\par\\medskip\n';
  };
  const texP = (p) => {
    const ch = (m) =>
      `\\begin{align*}\n${texM(m.T[0])} ${m.by.map((b, i) => `&= ${texM(m.T[i + 1])} && \\text{${texT(b)}}`).join(' \\\\\n') || '&'}\n\\end{align*}`;
    return `\nAxioms: ${p.axioms.map((a, i) => `${i + 1}.~$${texM(a)}$`).join('; ')}.${p.premises.length ? ` Premises: ${p.premises.map((a, i) => `${i + 1}.~$${texM(a)}$`).join('; ')}.` : ''}\n\n${p.lemmas.map((m) => `\\noindent(${m.n}) $${texM(m.eq)}$\n${ch(m)}`).join('\n')}\n\\noindent\\textbf{Goal.} ${p.goals.map((m) => `$${texM(m.eq)}$\n${ch(m)}`).join('\n')}\n`;
  };
  const drawTex = () => {
    $('t-text').value = TEX[$('t-what').value]();
    $('t-msg').textContent = '';
  };
  $('t-what').onchange = drawTex;
  $('g-tex').onclick = () => {
    drawTex();
    show('tex');
  };
  $('t-copy').onclick = async () => {
    try {
      await navigator.clipboard.writeText($('t-text').value);
      $('t-msg').textContent = 'Copied.';
    } catch {
      $('t-text').select();
      $('t-msg').textContent = 'Select the text and copy it.';
    }
  };

  /* ---------- links ---------- */
  const PAGE = location.href.split('#')[0],
    LK = linker(
      E,
      LQ.map((q) => [q[0], q[1]]),
      Q.THEORY,
    );
  const ask = (B, q) =>
    cells(B) + (q.p && q.p.B ? cells(q.p.B) : 0) + (q.p && q.p.C ? cells(q.p.C) : 0) <= 6000
      ? { q: { A: pure(B), ...q } }
      : {};
  const mkLink = (q) => LK.pack(q).then((h) => (h.length > 7000 ? { long: true } : { u: PAGE + '#' + h }));
  const lkH = (l) =>
    l.long
      ? '<p>This is too large for a link. Save the algebra as a file instead.</p>'
      : `<div class="lk"><input readonly value="${esc(l.u)}" aria-label="Link to this result"><button data-x="copy">Copy</button></div><p class="sm">It opens this algebra with the question answered, for anyone who can open this page. If it opens the page alone, paste the link under Open file.</p>`;
  async function copy(e, b) {
    try {
      await navigator.clipboard.writeText(e.value);
      b.textContent = 'Copied';
    } catch {
      e.focus();
      e.select();
      b.textContent = 'Copy it now';
    }
    setTimeout(() => {
      b.textContent = 'Copy';
    }, 2500);
  }
  // makes B the algebra 𝔄, and adds it to the list only when it is not there
  const use = (B) => {
    const b = LK.body(B),
      i = lib.findIndex((D) => LK.body(D) === b);
    if (i < 0) open(B);
    else if (i !== cur) {
      cur = i;
      unlink();
      reset();
    }
  };
  const keyOf = (q) =>
    q.ax !== undefined
      ? JSON.stringify([q.ax, q.goal ?? null, q.rel ?? null])
      : JSON.stringify([LK.body(q.A), q.t, q.t[0] === '*' ? 0 : q.p]);
  let linking = false,
    seen = '';
  async function openLink(h) {
    if (!h || h === seen) return true;
    let q;
    try {
      q = await LK.unpack(h);
    } catch (x) {
      q = null;
      var why = x.message;
    }
    const m = $('ln-msg');
    if (!q) {
      m.textContent = `This link could not be read${why && /browser/.test(why) ? ': ' + why : '. It may be cut off.'}`;
      m.hidden = false;
      return false;
    }
    seen = h;
    m.hidden = true;
    linking = true;
    try {
      if (q.ax !== undefined) {
        reveal('s-theory');
        $('h-pre').value = q.th || '';
        $('h-ax').value = q.ax;
        const ms = [...$('h-ms').options].find((o) => +o.value * 1000 >= q.ms) || $('h-ms').options[1];
        $('h-ms').value = ms.value;
        if (q.goal !== undefined) $('h-goal').value = q.goal;
        else $('h-rel').value = q.rel;
        const old = res.find((c) => c.q && !c.err && keyOf(c.q) === keyOf(q));
        if (old) toRes();
        else $(q.goal !== undefined ? 'h-form' : 'p-form').requestSubmit();
        return true;
      }
      use(q.A);
      if (q.i && !q.t) {
        const k = LQ.find((x) => x[0] === q.i)[2],
          std =
            q.i === 'slaws' ? { A: A(), t: '*slaws' } : ((x) => ({ A: A(), t: x.name, p: x.p }))(args(q.i, 20000, 2));
        const old = res.find((c) => c.q && !c.err && c.q.t === std.t && keyOf(c.q) === keyOf(std));
        if (old) first(old);
        else start(q.i, k, A(), true);
      } else if (q.t) {
        const old = res.find((c) => c.q && !c.err && c.q.t && keyOf(c.q) === keyOf({ ...q, A: A() }));
        if (old) first(old);
        else if (q.t === '*all') full();
        else if (q.t === '*slaws') shortLaws();
        else if (typeof E.RUN[q.t] === 'function' && q.t !== 'search') {
          const p = q.p && typeof q.p === 'object' ? q.p : {};
          if ('cap' in p) p.cap = Math.min(400000, Math.max(100, +p.cap || 20000));
          if ([p.B, p.C].some((X) => X && !okA(X))) throw new Error('bad');
          runTask(q.t, String(q.T || 'Result').slice(0, 300), p, A(), false, { i: q.i });
        }
      } else scrollTo({ top: 0 });
      return true;
    } catch {
      m.textContent = 'This link could not be read.';
      m.hidden = false;
      return false;
    } finally {
      linking = false;
    }
  }
  const first = (c) => {
    res = [c, ...res.filter((r) => r !== c)];
    drawRes();
    toRes();
  };
  const unlink = () => {
    if (!linking && location.hash) {
      seen = '';
      location.hash = '';
    }
  };
  $('k-copy').onclick = () => copy($('k-url'), $('k-copy'));
  const drawLink = () => {
    $('k-url').value = '';
    mkLink({ A: pure(A()) }).then((l) => {
      $('k-url').value = l.u || '';
      $('k-m').textContent = l.u
        ? 'It opens this algebra for anyone who can open this page.'
        : 'This algebra is too large for a link. Save the file instead.';
      $('k-copy').disabled = !l.u;
    });
  };

  /* ---------- state ---------- */
  const state = () => ({
    fo: [...document.querySelectorAll('#v-any details[id][open]')].map((d) => d.id),
    set: [$('g-k').value, $('g-cap').value],
    ss: ['s-pre', 's-n', 's-ops', 's-kind', 's-eq', 's-stop']
      .map((i) => $(i).value)
      .concat([$('s-idem').checked, $('s-comm').checked]),
    mg: 2,
    lib: lib.filter((B) => cells(B) <= 60000),
    v: 4,
    cur,
    panel,
    second,
    res: res
      .filter((r) => !r.run)
      .slice(0, 20)
      .map(({ open, openM, halt, lk, ...r }) => r),
    sc,
    th: [$('h-pre').value, $('h-ax').value, $('h-goal').value, $('h-rel').value],
  });
  function save() {
    try {
      localStorage.setItem('fawb1', JSON.stringify(state()));
    } catch {}
  }
  WB.parts.any = {
    get: state,
    show: () => drawPanel(),
    link: (h) => {
      if (h === 'boolean') {
        setP('Boolean algebra with f');
        reveal('s-search');
        return;
      }
      return openLink(h);
    },
    start: (d) => {
      if (!d)
        try {
          d = JSON.parse(localStorage.getItem('fawb1'));
        } catch {}
      let first = true;
      if (d && Array.isArray(d.lib) && d.lib.filter(okA).length) {
        first = false;
        lib = d.lib.filter(okA);
        cur = Math.min(Math.max(0, d.cur | 0), lib.length - 1);
        panel = ['table', 'dia', 'con', 'sub'].includes(d.panel) && d.v === 4 ? d.panel : 'dia';
        second = d.second ?? null;
        res = (Array.isArray(d.res) ? d.res : [])
          .filter((r) => r && (r.r || r.rows || r.err))
          .map((r) => ({ ...r, id: uid++, run: false }));
      } else {
        const x = E.EX;
        for (const [g, k] of [
          ['Boolean and modal', 'S4, fork'],
          ['Lattices', 'N₅'],
          ['Heyting', 'Heyting chain of 4'],
          ['Groups, rings', 'S₃'],
        ])
          lib.push(pure({ ...x[g][k](), name: k }));
        cur = 0;
        panel = 'dia';
      }
      if (d && d.sc && typeof d.sc === 'object') sc = d.sc;
      if (d && Array.isArray(d.th) && d.th.every((x) => typeof x === 'string'))
        [$('h-pre').value, $('h-ax').value, $('h-goal').value, $('h-rel').value] = d.th;
      else {
        $('h-pre').value = 'Groups';
        loadT('Groups');
        $('h-rel').value = 'a·a = e\nb·(b·b) = e\n(a·b)·(a·b) = e';
      }
      if (d && Array.isArray(d.fo))
        for (const x of document.querySelectorAll('#v-any details[id]'))
          x.open =
            d.fo.includes(x.id) || (x.id === 'f-elem' && ['f-gen', 'f-hom', 'f-power'].some((k) => d.fo.includes(k)));
      if (d && Array.isArray(d.set) && d.set.length === 2)
        for (const [i, v] of [
          ['g-k', d.set[0]],
          ['g-cap', d.set[1]],
        ])
          if ([...$(i).options].some((o) => o.value === v)) $(i).value = v;
      if (d && Array.isArray(d.ss) && d.ss.length === 8) {
        setP(d.ss[0], true);
        for (const [i, v] of ['s-n', 's-ops', 's-kind', 's-eq', 's-stop'].map((x, j) => [x, d.ss[j + 1]]))
          if (typeof v === 'string') $(i).value = v;
        $('s-idem').checked = !!d.ss[6];
        $('s-comm').checked = !!d.ss[7];
      } else {
        sc = {};
        setP('Modal algebras');
        sc = { ap: 'n' };
      }
      // an algebra saved in the former tab for Boolean algebras joins the list
      if (!(d && d.mg > 1))
        try {
          const o = JSON.parse(localStorage.getItem('bawb1')),
            n = o && o.A && o.A.n;
          if (n >= 1 && n <= 4 && o.A.f.length === 1 << n) {
            const at = 'abcd'.slice(0, n),
              nm = (m) => (m === 0 ? '0' : m === (1 << n) - 1 ? '1' : [...at].filter((_, i) => (m >> i) & 1).join('')),
              B = pure(E.fromAtoms('Boolean algebra with f', at, 'f = ' + o.A.f.map(nm).join(' ')));
            const k = JSON.stringify(B.ops.map((o) => [o.ar, o.t]));
            if (
              ![...lib, ...E.EXL['Boolean and modal'].map((x) => x[3]())].some(
                (X) => JSON.stringify(X.ops.map((o) => [o.ar, Array.from(o.t)])) === k,
              )
            ) {
              B.name = fresh(B.name);
              lib.push(B);
            }
          }
        } catch {}
      fillS();
      drawRes();
      refresh();
      if (first && !(location.hash.length > 1)) start('subvar', '', A(), true);
      ready = true;
    },
  };
  const gro = new ResizeObserver(() => {
    if (panel !== 'table' && $('g-panel').clientWidth && Math.abs($('g-panel').clientWidth - gro.w) > 4) {
      gro.w = $('g-panel').clientWidth;
      drawPanel();
    }
  });
  gro.w = 0;
  gro.observe($('g-panel'));
}
