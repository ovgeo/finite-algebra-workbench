// General engine for finite algebras of any finite signature.
// An algebra is {name, n, ops:[{name, ar, t}]}; t lists the values with the first argument most significant.
// Everything lives in one function so that the page can also run it inside a worker.
function engine() {
  const lown = (n) => [...String(n)].map((d) => '₀₁₂₃₄₅₆₇₈₉'[d]).join(''),
    an = (n, cap) => (cap ? 'A' : 'a') + (/^(8|11$|18$|11\d{3}$|18\d{3}$)/.test(String(n)) ? 'n ' : ' ') + n;
  let tick = () => {}; // progress callback, set by the worker
  class Cap extends Error {
    constructor(n, C, late) {
      super('cap');
      this.cap = C ? C.size : n;
      this.C = C;
      this.late = !!late;
    }
  } // late: stopped by the work limit, so there may be nothing more to find
  const range = (n) => Array.from({ length: n }, (_, i) => i);
  const op = (A, s) => A.ops.find((o) => o.name === s);
  const ev = (A, o, args) => {
    let i = 0;
    for (const a of args) i = i * A.n + a;
    return o.t[i];
  };
  const mk = (name, n, ops) => ({
    name,
    n,
    ops: ops.map(([nm, ar, g]) => {
      const t = [];
      const a = Array(ar).fill(0),
        N = n ** ar;
      for (let i = 0; i < N; i++) {
        let r = i;
        for (let k = ar - 1; k >= 0; k--) {
          a[k] = r % n;
          r = (r - a[k]) / n;
        }
        t.push(typeof g === 'function' ? g(...a) : g[i]);
      }
      return { name: nm, ar, t };
    }),
  });
  const sig = (A) => A.ops.map((o) => o.name + '/' + o.ar).join(' ');
  const similar = (A, B) => A.ops.length === B.ops.length && A.ops.every((o, i) => o.ar === B.ops[i].ar);
  const check = (A) => {
    if (!(A && Number.isInteger(A.n) && A.n >= 1 && Array.isArray(A.ops))) return 'Not an algebra.';
    for (const o of A.ops) {
      if (!(o.ar >= 0) || o.t.length !== A.n ** o.ar) return `${o.name}: expected ${A.n ** o.ar} values.`;
      for (const v of o.t)
        if (!Number.isInteger(v) || v < 0 || v >= A.n) return `${o.name}: values must lie in 0 to ${A.n - 1}.`;
    }
    return null;
  };

  /* ---------- subalgebras of products, with terms ---------- */
  // algs: one algebra per coordinate. gens: vectors. stop(index,data,k) ends the closure early when it returns true.
  /* Laws of the basic operations, used to skip products that cannot give anything new. as: the associative ones.
     rd[g][p][h]: the associative f with g(…, h(x,y), …) = f(g(…,x,…), g(…,y,…)) or f(g(…,y,…), g(…,x,…)), at place p, as 2f or 2f+1.
     The two orders are kept apart: in a product the same one has to hold in every factor. */
  const LAWS = new WeakMap();
  function lawsOf(A) {
    let L = LAWS.get(A);
    if (L) return L;
    const n = A.n,
      O = A.ops,
      as = [];
    O.forEach((o, i) => {
      if (o.ar !== 2 || n > 140) return;
      const t = o.t;
      for (let x = 0; x < n; x++)
        for (let y = 0; y < n; y++) {
          const u = t[x * n + y] * n;
          for (let z = 0; z < n; z++) if (t[u + z] !== t[x * n + t[y * n + z]]) return;
        }
      as.push(i);
    });
    const rd = O.map((o, g) =>
      range(o.ar).map((p) => {
        const m = {};
        if (!o.ar || n ** (o.ar + 1) > 3e6) return m;
        const hi = n ** p,
          lo = n ** (o.ar - 1 - p);
        for (const h of as) {
          const H = O[h].t,
            ok = [];
          for (const f of as) {
            const F = O[f].t;
            for (const rev of [false, true]) {
              let good = true;
              out: for (let a = 0; a < hi; a++)
                for (let b = 0; b < lo; b++)
                  for (let x = 0; x < n; x++)
                    for (let y = 0; y < n; y++) {
                      const at = (x) => o.t[(a * n + x) * lo + b],
                        l = at(H[x * n + y]),
                        u = at(x),
                        v = at(y);
                      if (l !== (rev ? F[v * n + u] : F[u * n + v])) {
                        good = false;
                        break out;
                      }
                    }
              if (good) ok.push(2 * f + rev);
            }
          }
          if (ok.length) m[h] = ok;
        }
        return m;
      }),
    );
    L = { as, rd };
    LAWS.set(A, L);
    return L;
  }
  // If S = ⟨G⟩ under an associative h, S is closed under h as soon as S·G ⊆ S. If moreover g distributes over h into an f under which S is
  // closed, then g needs to be tried only on G at that place. Base operations use their own G; the others are reduced to them.
  function shortcut(algs) {
    const D = [...new Set(algs)];
    if (D.length > 8) return null;
    const Ls = D.map(lawsOf),
      O = algs[0].ops,
      as = Ls[0].as.filter((i) => Ls.every((L) => L.as.includes(i)));
    if (!as.length) return null;
    const rd = O.map((o, g) =>
      range(o.ar).map((p) => {
        const m = {};
        for (const h of as) {
          const l = (Ls[0].rd[g][p][h] || []).filter(
            (f) => as.includes(f >> 1) && Ls.every((L) => (L.rd[g][p][h] || []).includes(f)),
          );
          if (l.length) m[h] = [...new Set(l.map((f) => f >> 1))];
        }
        return m;
      }),
    );
    const cnt = Object.fromEntries(
        as.map((h) => [h, rd.reduce((s, r, g) => s + (g === h ? 0 : r.filter((m) => m[h]).length), 0)]),
      ),
      base = new Set(as),
      lock = new Set(),
      red = {};
    for (const f of [...as].sort((a, b) => cnt[a] - cnt[b])) {
      if (lock.has(f)) continue;
      const hs = [0, 1].map((p) => {
        for (const h of [...base].sort((a, b) => cnt[b] - cnt[a]))
          if (h !== f && rd[f][p][h]) {
            const e = rd[f][p][h].find((e) => e !== f && base.has(e));
            if (e !== undefined) return [h, e];
          }
        return null;
      });
      if (hs[0] && hs[1]) {
        base.delete(f);
        hs.flat().forEach((h) => lock.add(h));
        red[f] = hs.map((h) => h[0]);
      }
    }
    const need = new Set(base),
      rest = [];
    O.forEach((o, g) => {
      if (!o.ar || base.has(g)) return;
      if (red[g]) {
        rest.push([g, red[g]]);
        return;
      }
      rest.push([
        g,
        range(o.ar).map((p) => {
          const l = Object.keys(rd[g][p]).map(Number);
          if (!l.length) return null;
          const h = l.find((h) => base.has(h)) ?? l[0];
          need.add(h);
          return h;
        }),
      ]);
    });
    return { gens: [...need], rest };
  }
  function closure(
    algs,
    gens,
    { cap = 20000, stop = null, quiet = false, pure = false, fast = true, work: budget = cap * 1e5 } = {},
  ) {
    const k = algs.length,
      O = algs[0] ? algs[0].ops : [],
      big = algs.some((a) => a.n > 256),
      Arr = big ? Uint16Array : Uint8Array;
    const uniform = algs.every((a) => a === algs[0]),
      ns = algs.map((a) => a.n);
    let room = 256,
      data = new Arr(room * k),
      from = new Int32Array(room),
      argp = [],
      size = 0;
    const args = [];
    let hs = 1024,
      tab = new Int32Array(hs).fill(-1),
      hit = -1,
      last = -1;
    const T = O.map((o, i) => algs.map((a) => a.ops[i].t));
    const buf = new Arr(k);
    const hash = (d, o) => {
      let h = 2166136261;
      for (let i = 0; i < k; i++) h = Math.imul(h ^ d[o + i], 16777619);
      h ^= h >>> 15;
      return h >>> 0;
    };
    const add = (opi, ar) => {
      let h = hash(buf, 0) & (hs - 1);
      for (;;) {
        const e = tab[h];
        if (e < 0) break;
        let i = 0,
          o = e * k;
        while (i < k && data[o + i] === buf[i]) i++;
        if (i === k) {
          last = e;
          return false;
        }
        h = (h + 1) & (hs - 1);
      }
      if (size >= cap) throw new Cap(cap, fin());
      if (size === room) {
        room *= 2;
        const d = new Arr(room * k);
        d.set(data);
        data = d;
        const f = new Int32Array(room);
        f.set(from);
        from = f;
      }
      data.set(buf, size * k);
      from[size] = opi;
      args.push(ar);
      tab[h] = last = size;
      size++;
      if (size * 2 > hs) {
        hs *= 2;
        tab = new Int32Array(hs).fill(-1);
        for (let e = 0; e < size; e++) {
          let q = hash(data, e * k) & (hs - 1);
          while (tab[q] >= 0) q = (q + 1) & (hs - 1);
          tab[q] = e;
        }
      }
      if ((size & 511) === 0 && !quiet) tick(size);
      if (stop && stop(size - 1, data, k)) {
        hit = size - 1;
        return true;
      }
      return false;
    };
    const fin = () => ({
      size,
      k,
      hit,
      at: (i) => Array.from(data.subarray(i * k, i * k + k)),
      data,
      from,
      args,
      find: (v) => {
        for (let c = 0; c < k; c++) buf[c] = v[c];
        let h = hash(buf, 0) & (hs - 1);
        for (;;) {
          const e = tab[h];
          if (e < 0) return -1;
          let i = 0,
            o = e * k;
          while (i < k && data[o + i] === buf[i]) i++;
          if (i === k) return e;
          h = (h + 1) & (hs - 1);
        }
      },
    });
    for (let g = 0; g < gens.length; g++) {
      buf.set(gens[g]);
      if (add(-1 - g, null)) return fin();
    }
    O.forEach((o, i) => {
      if (o.ar === 0 && hit < 0) {
        for (let c = 0; c < k; c++) buf[c] = T[i][c][0];
        add(i, []);
      }
    });
    if (hit >= 0) return fin();
    const comm = O.map(
      (o, i) =>
        o.ar === 2 &&
        (uniform ? [algs[0]] : algs).every((a, c) => {
          const t = a.ops[i].t,
            n = a.n;
          for (let x = 0; x < n; x++) for (let y = 0; y < x; y++) if (t[x * n + y] !== t[y * n + x]) return false;
          return true;
        }),
    );
    let lo = 0,
      work = 0,
      quick = fast && (!stop || pure),
      most = budget,
      tries = 0;
    const step = Math.max(64, Math.min(262144, (16e6 / k) | 0));
    const count = () => {
      if (++work % step === 0) {
        if (!quiet) tick(size);
        if (work * k > most) throw new Cap(cap, fin(), true);
      }
    };
    const short = (S) => {
      const n0 = ns[0],
        mul = (oi, a, b) => {
          const t = T[oi],
            t0 = t[0],
            oa = a * k,
            ob = b * k;
          if (uniform) for (let c = 0; c < k; c++) buf[c] = t0[data[oa + c] * n0 + data[ob + c]];
          else for (let c = 0; c < k; c++) buf[c] = t[c][data[oa + c] * ns[c] + data[ob + c]];
          count();
          return add(oi, [a, b]);
        };
      const Gs = new Map(S.gens.map((f) => [f, { G: [], T: [], used: [], seen: new Uint8Array(1024), p: 0 }])),
        R = S.rest.map(([g, hs]) => ({
          g,
          ar: O[g].ar,
          dom: hs.map((h) => (h === null ? null : Gs.get(h).G)),
          done: hs.map(() => 0),
        }));
      const mark = (q, x) => {
        if (x >= q.seen.length) {
          const m = new Uint8Array(Math.max(x + 1, q.seen.length * 2));
          m.set(q.seen);
          q.seen = m;
        }
        if (q.seen[x]) return false;
        q.seen[x] = 1;
        q.T.push(x);
        q.used.push(0);
        return true;
      };
      for (let on = true; on;) {
        on = false;
        for (const [f, q] of Gs)
          for (; q.p < size; q.p++) {
            on = true;
            if (q.seen[q.p]) continue;
            q.G.push(q.p);
            mark(q, q.p);
            for (let i = 0; i < q.T.length; i++)
              while (q.used[i] < q.G.length) {
                if (mul(f, q.T[i], q.G[q.used[i]++])) return true;
                mark(q, last);
              }
          }
        for (const r of R) {
          const N = r.dom.map((d) => (d ? d.length : size));
          if (N.every((m, p) => m === r.done[p])) continue;
          on = true;
          const ix = Array(r.ar),
            t = T[r.g];
          for (let pv = 0; pv < r.ar; pv++) {
            const a0 = (p) => (p === pv ? r.done[p] : 0),
              a1 = (p) => (p < pv ? r.done[p] : N[p]);
            let any = true;
            for (let p = 0; p < r.ar; p++) {
              ix[p] = a0(p);
              if (a0(p) >= a1(p)) any = false;
            }
            while (any) {
              if (r.ar === 2) {
                if (mul(r.g, r.dom[0] ? r.dom[0][ix[0]] : ix[0], r.dom[1] ? r.dom[1][ix[1]] : ix[1])) return true;
              } else {
                const e = ix.map((x, p) => (r.dom[p] ? r.dom[p][x] : x));
                for (let c = 0; c < k; c++) {
                  let v = 0;
                  for (let j = 0; j < r.ar; j++) v = v * ns[c] + data[e[j] * k + c];
                  buf[c] = t[c][v];
                }
                count();
                if (add(r.g, e)) return true;
              }
              let p = r.ar - 1;
              while (p >= 0 && ++ix[p] >= a1(p)) {
                ix[p] = a0(p);
                p--;
              }
              if (p < 0) any = false;
            }
          }
          r.done = N;
        }
      }
      return false;
    };
    try {
      while (lo < size) {
        const hi = size;
        if (quick) {
          let est = 0;
          for (let i = 0; i < O.length; i++)
            if (O[i].ar > 1) est += (hi ** O[i].ar - lo ** O[i].ar) / (comm[i] ? 2 : 1);
          if (est * k > 6e7) {
            const S = shortcut(algs);
            quick = !!stop && !!S;
            if (S) {
              const n0 = size,
                w0 = work;
              work = 0;
              most = stop ? Math.min(est * k, 6e7 * 4 ** tries++) : budget;
              try {
                short(S);
                return fin();
              } catch (e) {
                if (!(e instanceof Cap) || !stop) throw e;
                // a search for a particular element goes on breadth first, which finds short terms before it fills up; this is tried again each round
                size = n0;
                args.length = n0;
                work = w0;
                most = budget;
                tab.fill(-1);
                for (let e = 0; e < size; e++) {
                  let q = hash(data, e * k) & (hs - 1);
                  while (tab[q] >= 0) q = (q + 1) & (hs - 1);
                  tab[q] = e;
                }
              }
            }
          }
        }
        for (let oi = 0; oi < O.length; oi++) {
          const ar = O[oi].ar,
            t = T[oi],
            t0 = t[0],
            n0 = ns[0];
          if (ar === 1) {
            for (let a = lo; a < hi; a++) {
              const oa = a * k;
              for (let c = 0; c < k; c++) buf[c] = t[c][data[oa + c]];
              if (add(oi, [a])) return fin();
            }
          } else if (ar === 2) {
            for (let a = 0; a < hi; a++) {
              const bs = a < lo ? lo : 0,
                be = hi;
              for (let b = comm[oi] ? Math.max(bs, a) : bs; b < be; b++) {
                if (++work % step === 0) {
                  if (!quiet) tick(size);
                  if (work * k > budget) throw new Cap(cap, fin(), true);
                }
                const oa = a * k,
                  ob = b * k;
                if (uniform) for (let c = 0; c < k; c++) buf[c] = t0[data[oa + c] * n0 + data[ob + c]];
                else for (let c = 0; c < k; c++) buf[c] = t[c][data[oa + c] * ns[c] + data[ob + c]];
                if (add(oi, [a, b])) return fin();
              }
            }
          } else if (ar > 2) {
            const ix = Array(ar).fill(0);
            outer: for (;;) {
              let fresh = false;
              for (let j = 0; j < ar; j++)
                if (ix[j] >= lo) {
                  fresh = true;
                  break;
                }
              if (fresh) {
                if (++work % step === 0) {
                  if (!quiet) tick(size);
                  if (work * k > budget) throw new Cap(cap, fin(), true);
                }
                for (let c = 0; c < k; c++) {
                  let q = 0;
                  for (let j = 0; j < ar; j++) q = q * ns[c] + data[ix[j] * k + c];
                  buf[c] = t[c][q];
                }
                if (add(oi, ix.slice())) return fin();
                let j = ar - 1;
                while (j >= 0 && ++ix[j] === hi) ix[j--] = 0;
                if (j < 0) break outer;
              } else {
                // no fresh argument: jump the last one to the fresh range
                ix[ar - 1] = lo;
              }
            }
          }
        }
        lo = hi;
      }
    } catch (e) {
      if (!(e instanceof Cap) || !e.late || !stop || !quick) throw e;
      const S = shortcut(algs);
      if (!S) throw e;
      work = 0;
      short(S);
    }
    return fin();
  }
  const infix = (s) => !/[A-Za-z0-9_₀-₉]/.test(s);
  function term(C, O, i, vars, limit = 1500) {
    let len = 0;
    const go = (e) => {
      if (len > limit) return '…';
      const f = C.from[e];
      if (f < 0) {
        len += 1;
        return vars[-1 - f];
      }
      const o = O[f],
        a = C.args[e];
      if (o.ar === 0) {
        len += 1;
        return o.name;
      }
      if (o.ar === 2 && infix(o.name)) {
        const l = go(a[0]),
          r = go(a[1]);
        len += 3;
        return `(${l} ${o.name} ${r})`;
      }
      if (o.ar === 1 && infix(o.name)) {
        len += 1;
        const x = go(a[0]);
        return o.name === '′'
          ? C.from[a[0]] >= 0 && O[C.from[a[0]]].ar === 1 && O[C.from[a[0]]].name !== '′'
            ? `(${x})′`
            : x + '′'
          : o.name + x;
      }
      len += 2 + o.name.length;
      return `${o.name}(${a.map(go).join(', ')})`;
    };
    let s = go(i);
    if (s[0] === '(' && s.endsWith(')') && O[C.from[i]]?.ar === 2) s = s.slice(1, -1);
    return s;
  }

  /* ---------- subuniverses, congruences ---------- */
  function sg(A, gens) {
    const seen = new Uint8Array(A.n),
      l = [];
    const add = (x) => {
      if (!seen[x]) {
        seen[x] = 1;
        l.push(x);
      }
    };
    gens.forEach(add);
    for (const o of A.ops) if (!o.ar) add(o.t[0]);
    let lo = 0;
    while (lo < l.length) {
      const hi = l.length;
      for (const o of A.ops) {
        const r = o.ar,
          t = o.t,
          n = A.n;
        if (!r) continue;
        if (r === 1) for (let i = lo; i < hi; i++) add(t[l[i]]);
        else if (r === 2)
          for (let i = 0; i < hi; i++) for (let j = i < lo ? lo : 0; j < hi; j++) add(t[l[i] * n + l[j]]);
        else {
          const ix = Array(r).fill(0);
          for (;;) {
            if (ix.some((i) => i >= lo)) {
              let q = 0;
              for (let j = 0; j < r; j++) q = q * n + l[ix[j]];
              add(t[q]);
              let j = r - 1;
              while (j >= 0 && ++ix[j] === hi) ix[j--] = 0;
              if (j < 0) break;
            } else ix[r - 1] = lo;
          }
        }
        if (l.length === n) return l.sort((a, b) => a - b);
      }
      lo = hi;
    }
    return l.sort((a, b) => a - b);
  }
  let deadline = Infinity;
  const late = () => {
    if (Date.now() > deadline) throw new Cap(0);
  };
  function subs(A, cap = 4000) {
    const m = new Map(),
      q = [];
    const add = (s) => {
      const k = s.join();
      if (!m.has(k)) {
        if (m.size >= cap) throw new Cap(cap);
        m.set(k, s);
        q.push(s);
      }
    };
    add(sg(A, []));
    const one = [];
    const seen = new Set();
    for (let x = 0; x < A.n; x++) {
      const s = sg(A, [x]);
      if (!seen.has(s.join())) {
        seen.add(s.join());
        one.push(s);
      }
      add(s);
    }
    for (let i = 0; i < q.length; i++)
      for (const s of one) {
        late();
        const inQ = new Set(q[i]);
        if (s.every((x) => inQ.has(x))) continue;
        add(sg(A, [...q[i], ...s]));
      }
    return [...m.values()].sort((a, b) => a.length - b.length || (a.join() < b.join() ? -1 : 1));
  }
  function genset(A) {
    // a small generating set: greedy, then exhaustive for small sizes
    const all = A.n;
    for (let r = 0; r <= 2; r++) {
      const c = [];
      const go = (s, g) => {
        if (g.length === r) return sg(A, g).length === all ? g.slice() : null;
        for (let x = s; x < A.n; x++) {
          g.push(x);
          const u = go(x + 1, g);
          g.pop();
          if (u) return u;
        }
        return null;
      };
      if (r === 2 && A.n > 24) break;
      const u = go(0, c);
      if (u) return u;
    }
    const g = [];
    let s = sg(A, []);
    while (s.length < all) {
      let best = -1,
        bs = null;
      for (let x = 0; x < A.n; x++)
        if (!s.includes(x)) {
          const t = sg(A, [...g, x]);
          if (!bs || t.length > bs.length) {
            bs = t;
            best = x;
          }
        }
      g.push(best);
      s = bs;
    }
    return g;
  }
  const subAlg = (A, S, name) => {
    const ix = new Map(S.map((x, i) => [x, i])),
      m = S.length;
    return {
      name: name || A.name + ' sub',
      n: m,
      labels: S.map((x) => lab(A, x)),
      ops: A.ops.map((o) => {
        const N = m ** o.ar,
          t = new Array(N);
        for (let i = 0; i < N; i++) {
          let r = i,
            q = 0,
            p = 1;
          for (let j = 0; j < o.ar; j++) {
            q += S[r % m] * p;
            p *= A.n;
            r = (r / m) | 0;
          }
          t[i] = ix.get(o.t[q]);
        }
        return { name: o.name, ar: o.ar, t };
      }),
    };
  };
  const lab = (A, x) => (A.labels ? A.labels[x] : String(x));
  // basic translations: the unary maps obtained by fixing all but one argument
  function trans(A) {
    if (A._tr) return A._tr;
    const seen = new Set(),
      r = [];
    for (const o of A.ops)
      if (o.ar)
        for (let p = 0; p < o.ar; p++) {
          const w = A.n ** (o.ar - 1 - p),
            N = A.n ** (o.ar - 1);
          for (let c = 0; c < N; c++) {
            const lo = c % w,
              hi = (c - lo) / w;
            const m = [];
            for (let x = 0; x < A.n; x++) m.push(o.t[(hi * A.n + x) * w + lo]);
            const k = m.join();
            if (!seen.has(k)) {
              seen.add(k);
              let id = true;
              for (let x = 0; x < A.n; x++)
                if (m[x] !== x) {
                  id = false;
                  break;
                }
              if (!id && !m.every((v) => v === m[0])) r.push(m);
            }
          }
        }
    Object.defineProperty(A, '_tr', { value: r, enumerable: false });
    return r;
  }
  const norm = (p) => {
    const n = p.length,
      r = Array(n);
    for (let i = 0; i < n; i++) {
      let x = i;
      while (p[x] !== x) x = p[x];
      r[i] = x;
    }
    return r;
  };
  function cg(A, pairs, base) {
    const n = A.n,
      p = base ? base.slice() : range(n),
      T = trans(A),
      q = [];
    const find = (x) => {
      while (p[x] !== x) x = p[x] = p[p[x]];
      return x;
    };
    const un = (a, b) => {
      a = find(a);
      b = find(b);
      if (a === b) return;
      if (a < b) p[b] = a;
      else p[a] = b;
      q.push(a, b);
    };
    for (const [a, b] of pairs) un(a, b);
    while (q.length) {
      const b = q.pop(),
        a = q.pop();
      for (const m of T) if (m[a] !== m[b]) un(m[a], m[b]);
    }
    return norm(p);
  }
  const joinP = (a, b) => {
    const p = a.slice();
    const find = (x) => {
      while (p[x] !== x) x = p[x];
      return x;
    };
    for (let i = 0; i < p.length; i++) {
      const u = find(i),
        v = find(b[i]);
      if (u < v) p[v] = u;
      else if (v < u) p[u] = v;
    }
    return norm(p);
  };
  const meetP = (a, b) => {
    const m = new Map();
    return a.map((x, i) => {
      const k = x * a.length + b[i];
      if (!m.has(k)) m.set(k, i);
      return m.get(k);
    });
  };
  const leqP = (a, b) => {
    for (let i = 0; i < a.length; i++) if (b[i] !== b[a[i]]) return false;
    return true;
  };
  const eqP = (a, b) => {
    for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
    return true;
  };
  const blocks = (p) => {
    const m = new Map();
    p.forEach((r, i) => {
      if (!m.has(r)) m.set(r, []);
      m.get(r).push(i);
    });
    return [...m.values()];
  };
  const nbl = (p) => p.reduce((s, r, i) => s + (r === i), 0);
  function principals(A) {
    const m = new Map();
    const zero = A.n > 8 ? boolZero(A) : -1;
    for (let a = zero < 0 ? 0 : zero; a < (zero < 0 ? A.n : zero + 1); a++)
      for (let b = zero < 0 ? a + 1 : 0; b < A.n; b++) {
        if (a === b) continue;
        const c = cg(A, [[a, b]]),
          k = c.join();
        if (!m.has(k)) m.set(k, { p: c, pair: [a, b] });
      }
    return [...m.values()];
  }
  function cons(A, cap = 4000) {
    const P = principals(A).map((x) => x.p),
      m = new Map(),
      q = [];
    const add = (c) => {
      const k = c.join();
      if (!m.has(k)) {
        if (m.size >= cap) throw new Cap(cap);
        m.set(k, c);
        q.push(c);
      }
    };
    add(range(A.n));
    P.forEach(add);
    for (let i = 1; i < q.length; i++) for (const p of P) if (!leqP(p, q[i])) add(joinP(q[i], p));
    return [...m.values()].sort((a, b) => nbl(b) - nbl(a) || (a.join() < b.join() ? -1 : 1));
  }
  const quot = (A, p, name) => {
    const reps = range(A.n).filter((i) => p[i] === i),
      ix = new Map(reps.map((r, i) => [r, i])),
      m = reps.length;
    const B = subAlgRep(A, reps, (x) => ix.get(p[x]));
    B.name = name || A.name + ' quot';
    B.labels = blocks(p)
      .sort((a, b) => a[0] - b[0])
      .map((b) => (b.length > 1 ? '{' + b.map((x) => lab(A, x)).join(',') + '}' : lab(A, b[0])));
    return B;
  };
  const subAlgRep = (A, S, f) => {
    const m = S.length;
    return {
      n: m,
      ops: A.ops.map((o) => {
        const N = m ** o.ar,
          t = new Array(N);
        for (let i = 0; i < N; i++) {
          let r = i,
            q = 0,
            p = 1;
          for (let j = 0; j < o.ar; j++) {
            q += S[r % m] * p;
            p *= A.n;
            r = (r / m) | 0;
          }
          t[i] = f(o.t[q]);
        }
        return { name: o.name, ar: o.ar, t };
      }),
    };
  };
  const isSimple = (A) => A.n > 1 && principals(A).every((x) => nbl(x.p) === 1);
  // subdirectly irreducible and nontrivial
  const isSI = (A) => {
    if (A.n < 2) return false;
    let m = null;
    for (const { p } of principals(A)) {
      m = m ? meetP(m, p) : p;
      if (nbl(m) === A.n) return false;
    }
    return true;
  };

  /* ---------- finite lattices given by a list and an order ---------- */
  function lattice(L, leq) {
    const N = L.length,
      up = L.map((_, i) => []),
      le = L.map((a, i) => L.map((b, j) => i === j || leq(a, b)));
    for (let i = 0; i < N; i++) {
      const ab = [];
      for (let j = 0; j < N; j++) if (j !== i && le[i][j]) ab.push(j);
      for (const j of ab) if (!ab.some((k) => k !== j && le[k][j])) up[i].push(j);
    }
    const down = L.map(() => []);
    up.forEach((u, i) => u.forEach((j) => down[j].push(i)));
    const rank = Array(N).fill(0),
      ord = range(N).sort((a, b) => (le[a].filter(Boolean).length > le[b].filter(Boolean).length ? -1 : 1));
    for (const i of ord) for (const j of up[i]) rank[j] = Math.max(rank[j], rank[i] + 1);
    const ji = range(N).filter((i) => down[i].length === 1),
      mi = range(N).filter((i) => up[i].length === 1);
    const distributive = ji.every((j) => {
      // j is join prime iff the elements not above j have a greatest one
      const no = range(N).filter((x) => !le[j][x]);
      return no.some((m) => no.every((x) => le[x][m]));
    });
    let modular = distributive;
    if (!modular) {
      modular = true;
      const semi = (U, D) => {
        for (let c = 0; c < N && modular; c++)
          for (const a of U[c])
            for (const b of U[c])
              if (a < b && !U[a].some((x) => U[b].includes(x))) {
                modular = false;
                return;
              }
      };
      semi(up);
      if (modular) semi(down);
    }
    return { N, up, down, rank, ji, mi, distributive, modular, le, height: Math.max(...rank) };
  }
  function permLevel(L) {
    let best = 1,
      w = null;
    if (L.length > 120) return null;
    for (let i = 0; i < L.length; i++)
      for (let j = i + 1; j < L.length; j++) {
        const a = L[i],
          b = L[j];
        if (leqP(a, b) || leqP(b, a)) {
          best = Math.max(best, 1);
          continue;
        }
        const J = joinP(a, b),
          n = a.length;
        let need = 2;
        for (const [f, g] of [
          [a, b],
          [b, a],
        ])
          for (let x = 0; x < n; x++) {
            let cur = new Set([x]),
              k = 0;
            const tgt = J.filter((v) => v === J[x]).length;
            while (cur.size < tgt || k < 2) {
              const p = k % 2 ? g : f,
                cl = new Set([...cur].map((y) => p[y]));
              const nx = new Set(cur);
              for (let y = 0; y < n; y++) if (cl.has(p[y])) nx.add(y);
              cur = nx;
              k++;
              if (cur.size === tgt) break;
              if (k > 2 * n + 2) break;
            }
            need = Math.max(need, Math.max(k, 2));
          }
        if (need > best) {
          best = need;
          w = [i, j];
        }
      }
    return { level: best, w };
  }

  /* ---------- tame congruence theory: type of a prime quotient whose top is an atom of Con(B) ---------- */
  function atomType(B, al, cap = 60000) {
    const pr = [];
    for (let i = 0; i < B.n; i++)
      if (al[i] !== i) {
        pr.push([al[i], i]);
        break;
      }
    const diag = (k) => range(B.n).map((x) => Array(k).fill(x));
    let [a, b] = pr[0],
      T;
    // move to a pair {a,b} that every pair it generates can generate back: a subtrace
    for (let moved = true; moved;) {
      moved = false;
      T = closure([B, B], [[a, b], ...diag(2)], { cap, quiet: true });
      for (let i = 0; i < T.size; i++) {
        const [c, d] = T.at(i);
        if (c === d || (c === a && d === b) || (c === b && d === a)) continue;
        const U = closure([B, B], [[c, d], ...diag(2)], { cap, quiet: true });
        if (U.find([a, b]) < 0 && U.find([b, a]) < 0) {
          a = c;
          b = d;
          moved = true;
          break;
        }
      }
    }
    const inv = T.find([b, a]) >= 0;
    let meet = false,
      join = false,
      skew = false;
    closure([B, B, B, B], [[a, a, b, b], [a, b, a, b], ...diag(4)], {
      cap,
      stop: (i, d) => {
        const o = i * 4,
          p = d[o],
          q = d[o + 1],
          r = d[o + 2],
          s = d[o + 3];
        if (p === s && p !== q) skew = true;
        if (p === a && q === a && r === a && s === b) meet = true;
        if (p === a && q === b && r === b && s === b) join = true;
        return inv ? meet || join : meet && join;
      },
    });
    const t = meet || join ? (inv ? 3 : meet && join ? 4 : 5) : skew ? 2 : 1;
    return { t, pair: [a, b] };
  }
  // types of all covers; every cover is perspective to the one below a join irreducible congruence
  function conTypes(A, L, lat, cap) {
    const ty = new Map();
    const br = boolRed(A);
    for (const j of lat.ji) {
      if (br) {
        ty.set(j, 3);
        continue;
      }
      const lo = lat.down[j][0];
      try {
        const B = quot(A, L[lo]),
          reps = range(A.n).filter((i) => L[lo][i] === i);
        const raw = reps.map((r) => L[j][r]);
        const first = new Map();
        const al2 = raw.map((v, i) => {
          if (!first.has(v)) first.set(v, i);
          return first.get(v);
        });
        ty.set(j, atomType(B, al2, cap).t);
      } catch (e) {
        if (!(e instanceof Cap)) throw e;
        ty.set(j, 0);
      }
    }
    const cov = [];
    for (let i = 0; i < lat.N; i++)
      for (const u of lat.up[i]) {
        let g = null;
        for (const j of lat.ji)
          if (lat.le[j][u] && !lat.le[j][i] && lat.le[lat.down[j][0]][i]) {
            g = j;
            break;
          }
        cov.push([i, u, g === null ? 0 : ty.get(g)]);
      }
    return {
      ji: ty,
      cov,
      set: [...new Set(ty.values())].filter(Boolean).sort(),
      complete: ![...ty.values()].includes(0),
    };
  }

  /* ---------- reducts that settle things at once ---------- */
  // two semilattice operations that absorb each other: a lattice reduct, so V(A) is congruence distributive
  const latRed = (A) =>
    memo(A, 'lred', () => {
      const n = A.n;
      if (n > 200) return null;
      const O = ordOps(A);
      for (const i of O)
        for (const j of O) {
          if (i === j) continue;
          const s = A.ops[i].t,
            t = A.ops[j].t;
          let ok = true;
          for (let x = 0; x < n && ok; x++)
            for (let y = 0; y < n; y++)
              if (s[x * n + t[x * n + y]] !== x || t[x * n + s[x * n + y]] !== x) {
                ok = false;
                break;
              }
          if (ok) return [i, j];
        }
      return null;
    });
  // a Boolean reduct: a distributive lattice reduct with a unary complement
  const boolRed = (A) =>
    memo(A, 'bred', () => {
      const L = latRed(A),
        n = A.n;
      if (!L || n < 2) return false;
      const s = A.ops[L[0]].t,
        t = A.ops[L[1]].t;
      for (let x = 0; x < n; x++)
        for (let y = 0; y < n; y++)
          for (let z = 0; z < n; z++) if (s[x * n + t[y * n + z]] !== t[s[x * n + y] * n + s[x * n + z]]) return false;
      let lo = 0,
        hi = 0;
      for (let x = 1; x < n; x++) {
        lo = t[lo * n + x];
        hi = s[hi * n + x];
      }
      const join = s[lo * n + hi] === hi && range(n).every((x) => s[lo * n + x] === x);
      const [J, M, b, e] = join ? [s, t, lo, hi] : [t, s, hi, lo];
      return A.ops.some((o) => o.ar === 1 && o.t.every((y, x) => J[x * n + y] === e && M[x * n + y] === b));
    });
  const boolZero = (A) => {
    if (!boolRed(A)) return -1;
    const L = latRed(A),
      M = A.ops.find((o, i) => L.includes(i) && /∧|meet|and/i.test(o.name)) || A.ops[L[1]];
    let z = 0;
    for (let x = 1; x < A.n; x++) z = M.t[z * A.n + x];
    return z;
  };
  // products of generators are enough when the only operation of arity 2 or more is associative
  const oneAssoc = (A) =>
    memo(A, 'assoc', () => {
      const b = A.ops.filter((o) => o.ar > 1);
      if (b.length !== 1 || b[0].ar !== 2 || A.n > 40) return null;
      const t = b[0].t,
        n = A.n;
      for (let x = 0; x < n; x++)
        for (let y = 0; y < n; y++)
          for (let z = 0; z < n; z++) if (t[t[x * n + y] * n + z] !== t[x * n + t[y * n + z]]) return null;
      return t;
    });
  function assocClosure(A, k, gens, cap) {
    const t = oneAssoc(A),
      n = A.n,
      un = A.ops.filter((o) => o.ar === 1),
      seen = new Uint8Array(n ** k),
      E = [],
      G = [];
    const code = (v) => {
        let c = 0;
        for (let i = 0; i < k; i++) c = c * n + v[i];
        return c;
      },
      put = (v) => {
        const c = code(v);
        if (seen[c]) return false;
        if (E.length >= cap) throw new Cap(cap);
        seen[c] = 1;
        E.push(v);
        return true;
      },
      mul = (a, b) => a.map((x, i) => t[x * n + b[i]]);
    const addG = (g) => {
      if (seen[code(g)]) return;
      let i = E.length;
      const old = i;
      G.push(g);
      put(g);
      for (let j = 0; j < old; j++) put(mul(E[j], g));
      for (; i < E.length; i++) {
        if ((i & 1023) === 0) tick(E.length);
        for (const h of G) put(mul(E[i], h));
      }
    };
    for (const g of gens) addG(g);
    for (const o of A.ops) if (o.ar === 0) addG(Array(k).fill(o.t[0]));
    for (let i = 0; i < E.length; i++) for (const o of un) addG(E[i].map((x) => o.t[x]));
    const D = new Uint16Array(E.length * k);
    E.forEach((v, i) => D.set(v, i * k));
    return { size: E.length, data: D };
  }

  /* ---------- partial orders that the operations define ---------- */
  // each one: the names of the operations that give it, and le[x*n+y] = 1 when x ≤ y
  function orders(A) {
    const n = A.n,
      R = range(n),
      out = [];
    if (n > 64 || n < 2) return out;
    const JOIN = /^(∨|\+|⊕|⊔|⋁|\\\/|\||v|or|join|max|sup|lub)$/i;
    const isOrd = (le) => {
      let any = false;
      for (let x = 0; x < n; x++) {
        if (!le[x * n + x]) return false;
        for (let y = 0; y < n; y++)
          if (x !== y && le[x * n + y]) {
            if (le[y * n + x]) return false;
            any = true;
            for (let z = 0; z < n; z++) if (le[y * n + z] && !le[x * n + z]) return false;
          }
      }
      return any;
    };
    const put = (name, f, how) => {
      const le = new Uint8Array(n * n);
      for (const x of R) for (const y of R) le[x * n + y] = f(x, y) ? 1 : 0;
      if (!isOrd(le)) return;
      const k = le.join(''),
        o = out.find((p) => p.k === k);
      if (o) {
        if (!o.names.includes(name)) o.names.push(name);
      } else out.push({ k, le, names: [name], how });
    };
    const S = ordOps(A),
      T = (i) => A.ops[i].t,
      N = (i) => A.ops[i].name,
      done = new Set();
    for (const i of S)
      for (const j of S)
        if (i < j) {
          const s = T(i),
            t = T(j);
          if (R.every((x) => R.every((y) => s[x * n + t[x * n + y]] === x && t[x * n + s[x * n + y]] === x))) {
            const [J, M] = JOIN.test(N(j)) && !JOIN.test(N(i)) ? [j, i] : [i, j];
            put(N(J), (x, y) => T(J)[x * n + y] === y, 'lattice');
            put(N(M), (x, y) => T(M)[x * n + y] === x, 'lattice');
            done.add(i);
            done.add(j);
          }
        }
    for (const i of S)
      if (!done.has(i)) {
        const t = T(i);
        JOIN.test(N(i))
          ? put(N(i), (x, y) => t[x * n + y] === y, 'join')
          : put(N(i), (x, y) => t[x * n + y] === x, 'meet');
      }
    A.ops.forEach((o, i) => {
      if (o.ar !== 2 || S.includes(i)) return;
      const t = o.t,
        c = t[0];
      if (R.every((x) => t[x * n + x] === c)) {
        put(o.name, (x, y) => t[x * n + y] === c, 'implication');
        return;
      }
      if (out.some((p) => p.how === 'lattice')) return;
      const as = R.every((x) => R.every((y) => R.every((z) => t[t[x * n + y] * n + z] === t[x * n + t[y * n + z]])));
      if (!as) {
        if (R.every((x) => t[x * n + x] === x))
          put(o.name, (x, y) => t[x * n + y] === x && t[y * n + x] === x, 'natural');
        return;
      }
      if (JOIN.test(o.name) && R.every((x) => R.every((y) => t[x * n + y] === t[y * n + x])))
        put(o.name, (x, y) => x === y || R.some((z) => t[x * n + z] === y), 'sum');
      else
        put(
          o.name,
          (x, y) =>
            x === y || (R.some((a) => t[a * n + y] === x && t[a * n + x] === x) && R.some((b) => t[y * n + b] === x)),
          'natural',
        );
    });
    return out.map(({ k, ...o }) => o);
  }

  /* ---------- commutator and centrality ---------- */
  const pairsOf = (p) => {
    const r = [];
    p.forEach((a, i) => {
      if (a !== i) r.push([a, i]);
    });
    return r;
  };
  function matrices(A, al, be, cap = 60000) {
    const g = [];
    for (let x = 0; x < A.n; x++) g.push([x, x, x, x]);
    for (const b of blocks(al)) for (const x of b) for (const y of b) if (x !== y) g.push([x, x, y, y]);
    for (const b of blocks(be)) for (const x of b) for (const y of b) if (x !== y) g.push([x, y, x, y]);
    return A.n <= 40 && oneAssoc(A) ? assocClosure(A, 4, g, cap) : closure([A, A, A, A], g, { cap });
  }
  // least d with C(al,be;d)
  function commutator(A, al, be, cap) {
    if (latRed(A)) return meetP(al, be);
    const M = matrices(A, al, be, cap);
    let d = range(A.n);
    for (;;) {
      const add = [];
      for (let i = 0; i < M.size; i++) {
        const o = i * 4,
          D = M.data;
        if (d[D[o]] === d[D[o + 1]] && d[D[o + 2]] !== d[D[o + 3]]) add.push([D[o + 2], D[o + 3]]);
      }
      if (!add.length) return d;
      d = cg(A, add, d);
    }
  }

  /* ---------- homomorphisms ---------- */
  const PLANS = new WeakMap();
  // level 0 holds the constants and what they generate; each further level adds one generator and what it brings in.
  // make: how each new element arises. test: every table entry inside the subalgebra so far that uses a new element.
  function plan(B) {
    const old = PLANS.get(B);
    if (old) return old;
    const g = genset(B).reverse(),
      n = B.n,
      O = B.ops,
      have = new Uint8Array(n),
      L = [],
      lev = [];
    for (let j = -1; j < g.length; j++) {
      const s0 = L.length,
        make = [],
        put = (x, oi, a) => {
          if (!have[x]) {
            have[x] = 1;
            L.push(x);
            make.push([x, oi, a]);
          }
        };
      if (j >= 0) {
        if (have[g[j]]) {
          lev.push({ make, test: [], g: -1 });
          continue;
        }
        put(g[j], -1, null);
      } else
        O.forEach((o, oi) => {
          if (!o.ar) put(o.t[0], oi, []);
        });
      const test = O.map(() => []);
      let lo = s0;
      while (lo < L.length) {
        const hi = L.length;
        O.forEach((o, oi) => {
          const r = o.ar;
          if (!r) return;
          const ix = Array(r).fill(0);
          for (let pv = 0; pv < r; pv++) {
            const a0 = (p) => (p === pv ? lo : 0),
              a1 = (p) => (p < pv ? lo : hi);
            let any = true;
            for (let p = 0; p < r; p++) {
              ix[p] = a0(p);
              if (a0(p) >= a1(p)) any = false;
            }
            while (any) {
              const a = ix.map((p) => L[p]);
              let q = 0;
              for (const x of a) q = q * n + x;
              put(o.t[q], oi, a);
              test[oi].push(o.t[q], ...a);
              let p = r - 1;
              while (p >= 0 && ++ix[p] >= a1(p)) {
                ix[p] = a0(p);
                p--;
              }
              if (p < 0) any = false;
            }
          }
        });
        lo = hi;
      }
      O.forEach((o, oi) => {
        if (!o.ar && j < 0) test[oi].push(o.t[0]);
      });
      lev.push({ make, test: test.map((t) => Int32Array.from(t)), g: j < 0 ? -1 : g[j], isGen: j >= 0 });
    }
    const P = { g, lev };
    if (L.length !== n) throw new Error('genset');
    PLANS.set(B, P);
    return P;
  }
  function homs(B, D, { inj = false, first = false, accept = null, cap = 2e6 } = {}) {
    const P = plan(B),
      r = [],
      O = D.ops,
      d = D.n,
      h = Array(B.n).fill(0),
      used = new Uint8Array(d);
    let steps = 0;
    if (inj && d < B.n) return r;
    const level = (j) => {
      const l = P.lev[j];
      if (!l) {
        if (!accept || accept(h)) r.push(h.slice());
        return first && r.length > 0;
      }
      const own = l.isGen && l.make.length;
      for (let v = 0; v < (own ? d : 1); v++) {
        if (++steps > cap) throw new Cap(cap);
        const done = [];
        let ok = true;
        for (const [x, oi, a] of l.make) {
          let y;
          if (oi < 0) y = v;
          else {
            let q = 0;
            for (const e of a) q = q * d + h[e];
            y = O[oi].t[q];
          }
          h[x] = y;
          if (inj) {
            if (used[y]) {
              ok = false;
              break;
            }
            used[y] = 1;
            done.push(y);
          }
        }
        for (let oi = 0; oi < O.length && ok; oi++) {
          const T = l.test[oi];
          if (!T || !T.length) continue;
          const w = O[oi].ar + 1,
            t = O[oi].t,
            K = T.length;
          if (w === 3) {
            for (let i = 0; i < K; i += 3)
              if (h[T[i]] !== t[h[T[i + 1]] * d + h[T[i + 2]]]) {
                ok = false;
                break;
              }
          } else
            for (let i = 0; i < K; i += w) {
              let q = 0;
              for (let c = 1; c < w; c++) q = q * d + h[T[i + c]];
              if (h[T[i]] !== t[q]) {
                ok = false;
                break;
              }
            }
        }
        const stop = ok && level(j + 1);
        for (const y of done) used[y] = 0;
        if (stop) return true;
      }
      return false;
    };
    level(0);
    return r;
  }
  const inv0 = (A) =>
    A.n +
    '|' +
    A.ops
      .map((o) => {
        const c = Array(A.n).fill(0);
        o.t.forEach((v) => c[v]++);
        let d = '';
        if (o.ar) {
          let f = 0;
          for (let x = 0; x < A.n; x++) {
            let q = 0;
            for (let j = 0; j < o.ar; j++) q = q * A.n + x;
            if (o.t[q] === x) f++;
          }
          d = f;
        }
        return c.sort((a, b) => a - b).join('.') + ':' + d;
      })
      .join('|');
  const iso = (A, B) =>
    A.n === B.n && similar(A, B) && inv0(A) === inv0(B) && homs(A, B, { inj: true, first: true }).length > 0;

  /* ---------- free algebras ---------- */
  function valuations(n, k) {
    const r = [];
    for (let i = 0; i < n ** k; i++) {
      const v = [];
      let x = i;
      for (let j = 0; j < k; j++) {
        v.unshift(x % n);
        x = (x / n) | 0;
      }
      r.push(v);
    }
    return r;
  }
  // drop valuations v for which some kept w satisfies w -> v (a homomorphism Sg(w) -> Sg(v)): they add nothing to the kernel
  function thin(A, k, V = valuations(A.n, k)) {
    if (V.length > 700) return V;
    V.sort((a, b) => sg(A, b).length - sg(A, a).length);
    const keep = [];
    for (const v of V) {
      let red = false;
      for (const w of keep) {
        const seen = new Map();
        let bad = false;
        closure(
          [A, A],
          v.map((x, i) => [w[i], x]),
          {
            cap: 1e6,
            quiet: true,
            stop: (i, d) => {
              const a = d[2 * i],
                b = d[2 * i + 1];
              if (seen.has(a) && seen.get(a) !== b) return (bad = true);
              seen.set(a, b);
              return false;
            },
          },
        );
        if (!bad) {
          red = true;
          break;
        }
      }
      if (!red) keep.push(v);
    }
    return keep;
  }
  const VN = ['x', 'y', 'z', 'u', 'v', 'w'],
    vars = (k) => (k <= 6 ? VN.slice(0, k) : range(k).map((i) => 'x' + (i + 1)));
  function free(A, k, cap, work) {
    const V = thin(A, k);
    return {
      V,
      C: closure(
        V.map(() => A),
        range(k).map((j) => V.map((v) => v[j])),
        work ? { cap, work } : { cap },
      ),
    };
  }
  function closureAlg(A, C, name, labels) {
    const n = C.size;
    return {
      name,
      n,
      labels,
      ops: A.ops.map((o, oi) => {
        const N = n ** o.ar,
          t = new Array(N),
          algs = C.algs;
        const ix = Array(o.ar).fill(0),
          v = Array(C.k);
        for (let i = 0; i < N; i++) {
          let r = i;
          for (let j = o.ar - 1; j >= 0; j--) {
            ix[j] = r % n;
            r = (r / n) | 0;
          }
          for (let c = 0; c < C.k; c++) {
            const G = algs ? algs[c] : A;
            let q = 0;
            for (let j = 0; j < o.ar; j++) q = q * G.n + C.data[ix[j] * C.k + c];
            v[c] = G.ops[oi].t[q];
          }
          t[i] = C.find(v);
        }
        return { name: o.name, ar: o.ar, t };
      }),
    };
  }

  /* ---------- term conditions ---------- */
  // pats: argument patterns; eq: [pattern, 'x'|'y'|other pattern]
  const rep = (k, i, a = 'y', b = 'x') =>
    range(k)
      .map((j) => (j === i ? a : b))
      .join('');
  const COND = {
    maltsev: () => ({
      m: 3,
      pats: ['xyy', 'xxy'],
      eq: [
        [0, 'x'],
        [1, 'y'],
      ],
      id: 't(x,y,y) = x, t(x,x,y) = y',
      local: true,
    }),
    majority: () => ({
      m: 3,
      pats: ['xxy', 'xyx', 'yxx'],
      eq: [
        [0, 'x'],
        [1, 'x'],
        [2, 'x'],
      ],
      id: 't(x,x,y) = t(x,y,x) = t(y,x,x) = x',
      local: true,
    }),
    minority: () => ({
      m: 3,
      pats: ['xxy', 'xyx', 'yxx'],
      eq: [
        [0, 'y'],
        [1, 'y'],
        [2, 'y'],
      ],
      id: 't(x,x,y) = t(x,y,x) = t(y,x,x) = y',
    }),
    pixley: () => ({
      m: 3,
      pats: ['xyy', 'xyx', 'xxy'],
      eq: [
        [0, 'x'],
        [1, 'x'],
        [2, 'y'],
      ],
      id: 't(x,y,y) = x, t(x,y,x) = x, t(x,x,y) = y',
    }),
    nu: (k) => ({
      m: k,
      pats: range(k).map((i) => rep(k, i)),
      eq: range(k).map((i) => [i, 'x']),
      id: 't(y,x,…,x) = t(x,y,x,…,x) = … = t(x,…,x,y) = x',
      local: true,
    }),
    edge: (k) => ({
      m: k + 1,
      pats: range(k).map((i) =>
        i < 2
          ? range(k + 1)
              .map((j) => (j === 0 || j === i + 1 ? 'y' : 'x'))
              .join('')
          : rep(k + 1, i + 1),
      ),
      eq: range(k).map((i) => [i, 'x']),
      id: 't(y,y,x,…,x) = x, t(y,x,y,x,…,x) = x, and t(x,…,y,…,x) = x with y in each place from the fourth on',
      local: true,
    }),
    wnu: (k) => ({
      m: k,
      pats: [...range(k).map((i) => rep(k, i)), 'x'.repeat(k)],
      eq: [...range(k - 1).map((i) => [i, i + 1]), [k, 'x']],
      id: 't(x,…,x) = x, t(y,x,…,x) = t(x,y,x,…,x) = … = t(x,…,x,y)',
    }),
    qwnu: (k) => ({
      m: k,
      pats: range(k).map((i) => rep(k, i)),
      eq: range(k - 1).map((i) => [i, i + 1]),
      id: 't(y,x,…,x) = t(x,y,x,…,x) = … = t(x,…,x,y)',
    }),
    taylor: () => ({
      m: 4,
      pats: ['yxxx', 'xxyy', 'xxyx', 'xyxx', 'xxxx'],
      eq: [
        [0, 1],
        [2, 3],
        [4, 'x'],
      ],
      id: 't(x,x,x,x) = x, t(y,x,x,x) = t(x,x,y,y), t(x,x,y,x) = t(x,y,x,x)',
    }),
    weak3: () => ({
      m: 4,
      pats: ['yyxx', 'yxyx', 'xxxy', 'xxxx'],
      eq: [
        [0, 1],
        [1, 2],
        [3, 'x'],
      ],
      id: 't(x,x,x,x) = x, t(y,y,x,x) = t(y,x,y,x) = t(x,x,x,y)',
    }),
    semilattice: () => ({
      m: 2,
      pats: ['xy', 'yx', 'xx'],
      eq: [
        [0, 1],
        [2, 'x'],
      ],
      assoc: true,
      id: 't is idempotent, commutative and associative',
    }),
  };
  const tv = (m) => (m === 2 ? ['x', 'y'] : m === 3 ? ['x', 'y', 'z'] : range(m).map((i) => 'x' + (i + 1)));
  const idem = (A) =>
    A.ops.every((o) => {
      for (let x = 0; x < A.n; x++) {
        let q = 0;
        for (let j = 0; j < o.ar; j++) q = q * A.n + x;
        if (o.t[q] !== x) return false;
      }
      return true;
    });
  const memo = (A, k, f) => {
    if (!A._m) Object.defineProperty(A, '_m', { value: new Map(), enumerable: false });
    if (!A._m.has(k)) A._m.set(k, f());
    return A._m.get(k);
  };
  // Baker and Pixley: with a majority term, a tuple lies in a generated subalgebra of a power as soon as every projection to two coordinates does
  function pairFail(A, gens, tg) {
    const seen = new Set(),
      F = [];
    tg.forEach((t, c) => {
      const g = gens.map((v) => v[c]),
        q = g.join() + '>' + t;
      if (!seen.has(q)) {
        seen.add(q);
        F.push({ g, t, c });
      }
    });
    if (F.length > 300) return undefined;
    for (let a = 0; a < F.length; a++) {
      tick(a);
      for (let b = a; b < F.length; b++) {
        const C = closure(
          [A, A],
          gens.map((_, j) => [F[a].g[j], F[b].g[j]]),
          { cap: 1e6, quiet: true, pure: true, stop: (i, d) => d[2 * i] === F[a].t && d[2 * i + 1] === F[b].t },
        );
        if (C.hit < 0) return a === b ? [F[a]] : [F[a], F[b]];
      }
    }
    return null;
  }
  // Fixed-target conditions such as Maltsev, near-unanimity and edge terms hold iff they hold for every choice of one valuation per pattern,
  // where only idempotent terms are allowed (Freese-Valeriote, Horowitz). Idempotence is enforced by extra coordinates.
  // Every term found is tried on all choices, so a few dozen searches usually cover everything.
  function evalAll(A, C, i, G) {
    const O = A.ops,
      n = A.n,
      memo = new Map();
    const go = (e) => {
      const f = C.from[e];
      if (f < 0) return G[-1 - f];
      if (memo.has(e)) return memo.get(e);
      const t = O[f].t,
        a = C.args[e].map(go),
        L = G[0].length,
        r = new Uint8Array(L);
      for (let c = 0; c < L; c++) {
        let q = 0;
        for (const v of a) q = q * n + v[c];
        r[c] = t[q];
      }
      memo.set(e, r);
      return r;
    };
    return go(i);
  }
  function local(A, s, ms) {
    const n = A.n,
      p = s.pats.length,
      ex = idem(A) ? [] : thin(A, 1).map((v) => v[0]),
      tgt = new Map(s.eq),
      V = valuations(n, 2).filter((v) => v[0] !== v[1]),
      w = V.length;
    if (w ** p > 3e7 || n > 16) return { ok: null };
    const all = range(p).map((i) =>
      V.map((v) => ({ g: s.pats[i].split('').map((c) => v[c === 'x' ? 0 : 1]), t: v[tgt.get(i) === 'x' ? 0 : 1] })),
    );
    const flat = all.flat(),
      G = range(s.m).map((j) => Uint8Array.from(flat, (u) => u.g[j])),
      goal = flat.map((u) => u.t);
    const end = Date.now() + ms,
      ix = Array(p).fill(0),
      pow = Array(p + ex.length).fill(A),
      sym = s.pats.every((q, i) => q === rep(s.m, i)),
      pool = [];
    let c = 0,
      hot = 0;
    for (;;) {
      let hit = -1;
      for (let k = 0; k < pool.length; k++) {
        const q = pool[(k + hot) % pool.length];
        let ok = true;
        for (let i = 0; i < p; i++)
          if (!q[i * w + ix[i]]) {
            ok = false;
            break;
          }
        if (ok) {
          hit = (k + hot) % pool.length;
          break;
        }
      }
      if (hit >= 0) hot = hit;
      else {
        const f = ix.map((x, i) => all[i][x]),
          tg = [...f.map((u) => u.t), ...ex];
        let C;
        try {
          C = closure(
            pow,
            range(s.m).map((j) => [...f.map((u) => u.g[j]), ...ex]),
            {
              cap: 70000,
              quiet: true,
              pure: true,
              work: 4e9,
              stop: (i, d, k) => {
                for (let q = 0; q < k; q++) if (d[i * k + q] !== tg[q]) return false;
                return true;
              },
            },
          );
        } catch (e) {
          if (e instanceof Cap) return { ok: null };
          throw e;
        }
        if (C.hit < 0)
          return {
            ok: false,
            why: `No ${ex.length ? 'idempotent ' : ''}term satisfies ${f.map((u) => `t(${u.g.map((x) => lab(A, x)).join(',')}) = ${lab(A, u.t)}`).join(' and ')} together.`,
          };
        const v = evalAll(A, C, C.hit, G),
          good = Uint8Array.from(v, (x, i) => (x === goal[i] ? 1 : 0));
        if (good.every(Boolean)) return { ok: true, term: term(C, A.ops, C.hit, tv(s.m)) };
        pool.push(good);
        hot = pool.length - 1;
        tick(pool.length);
        if (Date.now() > end) return { ok: null };
      }
      if ((++c & 0xffff) === 0) {
        tick(c);
        if (Date.now() > end) return { ok: null };
      }
      let j = p - 1;
      for (; j >= 0; j--) {
        if (++ix[j] < w) break;
        ix[j] = 0;
      }
      if (j < 0) return { ok: true };
      if (sym) for (let q = j + 1; q < p; q++) ix[q] = ix[j];
    }
  }
  let fast = false;
  const hasMaj = (A) => !!latRed(A) || memo(A, 'maj', () => cond(A, 'majority', 0, fast ? 1500 : 20000).ok);
  // larger algebras with a lattice or Boolean reduct: the textbook term, without a search
  function known(A, id) {
    if (A.n < 7) return null;
    const L = latRed(A);
    if (!L) return null;
    const [J, M] = L.map((i) => A.ops[i].name),
      t = (o, a, b) => (infix(o) ? `(${a} ${o} ${b})` : `${o}(${a},${b})`),
      med = t(J, t(J, t(M, 'x', 'y'), t(M, 'y', 'z')), t(M, 'x', 'z'));
    if (id === 'majority') return med;
    if ((id === 'pixley' || id === 'maltsev' || id === 'minority') && boolRed(A)) {
      const n = A.n,
        s = A.ops[L[0]].t,
        m = A.ops[L[1]].t,
        c = A.ops.find(
          (o) =>
            o.ar === 1 && o.t.every((y, x) => s[x * n + y] === s[0 * n + o.t[0]] && m[x * n + y] === m[0 * n + o.t[0]]),
        ),
        no = (v) => (infix(c.name) ? c.name + v : `${c.name}(${v})`),
        ny = no('y');
      if (id === 'minority') {
        const x3 = (a, b, d) => t(M, t(M, a, b), d);
        return t(
          J,
          t(J, x3('x', 'y', 'z'), x3('x', ny, no('z'))),
          t(J, x3(no('x'), 'y', no('z')), x3(no('x'), ny, 'z')),
        );
      }
      return t(J, t(J, t(M, 'x', 'z'), t(M, 'x', ny)), t(M, ny, 'z'));
    }
    return null;
  }
  function cond(A, id, k, cap = 20000) {
    const kn = known(A, id);
    if (kn) return { ok: true, s: COND[id](k), term: 't(x,y,z) = ' + kn };
    const s = COND[id](k),
      V = s.assoc ? valuations(A.n, 2) : thin(A, 2),
      w = V.length,
      p = s.pats.length;
    const co = [];
    for (let i = 0; i < p; i++) for (const v of V) co.push(s.pats[i].split('').map((c) => v[c === 'x' ? 0 : 1]));
    const G = range(s.m).map((j) => co.map((g) => g[j]));
    const tgt = new Map(s.eq.filter((e) => typeof e[1] === 'string').map(([i, x]) => [i, x === 'x' ? 0 : 1])),
      allFixed = tgt.size === p && !s.assoc;
    const fx = [];
    for (const [i, x] of tgt) V.forEach((v, j) => fx.push(i * w + j, v[x]));
    let pairs;
    if (fx.length) {
      const at = [],
        tv = [];
      for (let i = 0; i < fx.length; i += 2) {
        at.push(fx[i]);
        tv.push(fx[i + 1]);
      }
      pairs = pairFail(
        A,
        G.map((g) => at.map((c) => g[c])),
        tv,
      );
      if (pairs)
        return {
          ok: false,
          s,
          why: `No term satisfies ${pairs.map((u) => `t(${u.g.map((x) => lab(A, x)).join(',')}) = ${lab(A, u.t)}`).join(' and ')}${pairs.length > 1 ? ' together' : ''}.`,
        };
    }
    const eq = s.eq.map(([i, x]) => (typeof x === 'string' ? null : [i * w, x * w])).filter(Boolean);
    const test = (e, d, k) => {
      const o = e * k;
      for (let i = 0; i < fx.length; i += 2) if (d[o + fx[i]] !== fx[i + 1]) return false;
      for (const [a, b] of eq) for (let j = 0; j < w; j++) if (d[o + a + j] !== d[o + b + j]) return false;
      if (s.assoc) {
        const n = A.n,
          T = (x, y) => d[o + x * n + y];
        for (let x = 0; x < n; x++)
          for (let y = 0; y < n; y++) for (let z = 0; z < n; z++) if (T(T(x, y), z) !== T(x, T(y, z))) return false;
      }
      return true;
    };
    const search = (cap) => {
      let C;
      try {
        C = closure(
          co.map(() => A),
          G,
          { cap, pure: true, stop: test },
        );
      } catch (e) {
        if (!(e instanceof Cap)) throw e;
        return { ok: null, s, cap: e.cap };
      }
      if (C.hit >= 0) {
        const vs = tv(s.m);
        return { ok: true, s, term: `t(${vs.join(',')}) = ${term(C, A.ops, C.hit, vs)}`, seen: C.size };
      }
      return {
        ok: false,
        s,
        why: `The search is complete: none of the ${C.size.toLocaleString('en')} candidate terms works.`,
        seen: C.size,
      };
    };
    const small = search(Math.min(cap, 1500));
    if (small.ok !== null) return small;
    let sure = null;
    if (s.local) {
      const l = local(A, s, fast ? 700 : cap <= 5000 ? 5000 : cap <= 20000 ? 15000 : 90000);
      if (l.ok === false) return { ok: false, s, why: l.why };
      if (l.term) {
        const vs = tv(s.m);
        return { ok: true, s, term: `t(${vs.join(',')}) = ${l.term}` };
      }
      if (l.ok)
        sure =
          'It exists: the condition holds for every choice of one pair of values per equation, which is enough for conditions of this kind (Freese–Valeriote, Horowitz).';
    }
    if (!sure && allFixed && pairs === null && id !== 'majority' && hasMaj(A))
      sure =
        'It exists: 𝔄 has a majority term and the condition holds on every two coordinates, so the Baker–Pixley theorem applies.';
    if (cap > 1500) {
      const f = search(sure && cap <= 20000 ? Math.min(cap, 8000) : cap);
      if (f.ok !== null) return f;
      if (sure)
        return {
          ok: true,
          s,
          term: null,
          why: sure + ` The search for the term itself stopped at ${f.cap.toLocaleString('en')} elements.`,
        };
      return f;
    }
    return sure ? { ok: true, s, term: null, why: sure } : small;
  }

  // one closure answers four questions: S = {(t(x,x,y), t(x,y,x), t(x,y,y))} inside F(2)^3
  const PATH = {
    cd: {
      title: 'Congruence distributive',
      names: 'Jónsson terms',
      res: 'mid',
      edge: ['xxy', 'xyy'],
      ids: 'd(x,y,x) = x for every term; neighbours agree at (x,x,y) or at (x,y,y)',
    },
    cm: { title: 'Congruence modular', names: 'Gumm terms' },
    perm: { title: 'Congruence n-permutable for some n', names: 'Hagemann–Mitschke terms' },
    sd: {
      title: 'Congruence semidistributive',
      names: 'Semidistributivity terms',
      ids: 'neighbours agree at two of (x,x,y), (x,y,x), (x,y,y)',
    },
  };
  function paths(A, what, cap) {
    const V = thin(A, 2),
      w = V.length,
      co = [];
    for (const p of ['xxy', 'xyx', 'xyy']) for (const v of V) co.push(p.split('').map((c) => v[c === 'x' ? 0 : 1]));
    let C = null,
      next = 8,
      capped = null;
    const X = V.map((v) => v[0]).join(),
      Y = V.map((v) => v[1]).join();
    let ans = null;
    const st = { size: 0, data: null, k: 3 * w };
    const key = (i, b) => {
      let s = '';
      const o = i * st.k + b * w;
      for (let j = 0; j < w; j++) s += (j ? ',' : '') + st.data[o + j];
      return s;
    };
    const bfs = (src, dst, nb) => {
      const par = new Map([[src, -1]]);
      let q = [src];
      while (q.length) {
        const nq = [];
        for (const u of q) {
          if (u === dst) {
            const r = [];
            for (let x = dst; x !== -1; x = par.get(x)) r.unshift(x);
            return r;
          }
          for (const v of nb(u))
            if (!par.has(v)) {
              par.set(v, u);
              nq.push(v);
            }
        }
        q = nq;
      }
      return null;
    };
    const attempt = (N) => {
      const K = range(N).map((i) => [key(i, 0), key(i, 1), key(i, 2)]);
      const grp = (idx, f) => {
        const m = new Map();
        for (const i of idx) {
          const k = f(K[i]);
          if (!m.has(k)) m.set(k, []);
          m.get(k).push(i);
        }
        return m;
      };
      const all = range(N);
      if (what === 'cd' || what === 'cm') {
        const mid = all.filter((i) => K[i][1] === X),
          a = grp(mid, (k) => k[0]),
          b = grp(mid, (k) => k[2]),
          used = new Set();
        const nb = (u) => {
          const r = [];
          for (const [m, f] of [
            [a, 0],
            [b, 2],
          ]) {
            const q = f + K[u][f];
            if (!used.has(q)) {
              used.add(q);
              r.push(...m.get(K[u][f]));
            }
          }
          return r;
        };
        if (what === 'cd') return bfs(0, 2, nb);
        const ps = new Map();
        for (const i of all) if (K[i][0] === Y && !ps.has(K[i][2])) ps.set(K[i][2], i);
        const par = new Map([[0, -1]]);
        let q = [0];
        while (q.length) {
          const nq = [];
          for (const u of q) {
            if (ps.has(K[u][2])) {
              const r = [];
              for (let x = u; x !== -1; x = par.get(x)) r.unshift(x);
              return [...r, ps.get(K[u][2])];
            }
            for (const v of nb(u))
              if (!par.has(v)) {
                par.set(v, u);
                nq.push(v);
              }
          }
          q = nq;
        }
        return null;
      }
      if (what === 'perm') {
        const b = grp(all, (k) => k[2]),
          used = new Set();
        return bfs(0, 2, (u) => {
          const q = K[u][0];
          if (used.has(q)) return [];
          used.add(q);
          return b.get(q) || [];
        });
      }
      const g = [
          [0, 1],
          [0, 2],
          [1, 2],
        ].map(([i, j]) => [i, j, grp(all, (k) => k[i] + '|' + k[j])]),
        used = new Set();
      return bfs(0, 2, (u) => {
        const r = [];
        for (const [i, j, m] of g) {
          const q = i + '' + j + K[u][i] + '|' + K[u][j];
          if (!used.has(q)) {
            used.add(q);
            r.push(...m.get(K[u][i] + '|' + K[u][j]));
          }
        }
        return r;
      });
    };
    try {
      C = closure(
        co.map(() => A),
        [0, 1, 2].map((j) => co.map((g) => g[j])),
        {
          cap,
          stop: (i, d) => {
            st.data = d;
            if (i + 1 >= next && i > 2) {
              next = Math.ceil(next * 1.7);
              ans = attempt(i + 1);
              return !!ans && (what !== 'perm' || ans.length <= 3);
            }
            return false;
          },
        },
      );
    } catch (e) {
      if (!(e instanceof Cap)) throw e;
      capped = e.cap;
      C = e.C;
      st.data = C.data;
      ans = attempt(C.size);
    }
    if (C && !capped && (!ans || (what === 'perm' && C.hit < 0))) {
      st.data = C.data;
      ans = attempt(C.size);
    }
    if (!ans)
      return capped
        ? { ok: null, cap: capped }
        : {
            ok: false,
            why: `The search is complete: no chain of terms exists among ${C.size.toLocaleString('en')} candidates.`,
          };
    return {
      ok: true,
      exact: (!capped && C.hit < 0) || (what === 'perm' && ans.length <= 3),
      terms: ans.map((i) => term(C, A.ops, i, ['x', 'y', 'z'])),
    };
  }

  /* ---------- fast tests for idempotent algebras (Freese and Valeriote 2009; Valeriote and Willard 2014) ---------- */
  const pairAlg = (A, g) => {
    const C = closure([A, A], g, { cap: 1e6, quiet: true });
    const S = closureAlg(A, C, '');
    return { S, ix: g.map((v) => C.find(v)) };
  };
  function idemCM(A) {
    const n = A.n;
    for (let x0 = 0; x0 < n; x0++)
      for (let y0 = 0; y0 < n; y0++) {
        tick(x0 * n + y0);
        for (let x1 = 0; x1 < n; x1++)
          for (let y1 = x1 + 1; y1 < n; y1++) {
            if (x0 === y0) continue;
            const {
              S,
              ix: [a, b, c, d],
            } = pairAlg(A, [
              [x0, x1],
              [x0, y1],
              [y0, x1],
              [y0, y1],
            ]);
            const g = cg(S, [[c, d]]),
              p = cg(S, [
                [a, b],
                [c, d],
              ]),
              q = cg(S, [
                [a, c],
                [b, d],
              ]);
            const j = joinP(g, meetP(p, q));
            if (j[a] !== j[b]) return [x0, x1, y0, y1];
          }
      }
    return null;
  }
  function idemSD(A, meet) {
    const n = A.n;
    for (let x = 0; x < n; x++)
      for (let y = 0; y < n; y++) {
        if (x === y) continue;
        tick(x * n + y);
        const {
          S,
          ix: [a, b, c],
        } = pairAlg(A, [
          [x, x],
          [x, y],
          [y, x],
        ]);
        const al = cg(S, [[a, c]]),
          be = cg(S, [[a, b]]),
          ga = cg(S, [[b, c]]);
        let r = joinP(meetP(al, be), ga);
        if (meet) r = joinP(meetP(r, al), be);
        if (r[a] !== r[c]) return [x, y];
      }
    return null;
  }
  function idemPerm(A, k) {
    // A_i, B_i local test, as a reachability game over pairs
    const n = A.n,
      m = k - 1,
      rel = new Map();
    const R = (a, b, c) => {
      const q = (a * n + b) * n + c;
      return rel.get(q);
    };
    // S(p,q,r) = Sg{(a,a'),(b,a'),(b,b')}: relation used at each step
    const S = new Map();
    const get = (a, a2, b, b2) => {
      const q = ((a * n + a2) * n + b) * n + b2;
      if (!S.has(q)) {
        const C = closure(
          [A, A],
          [
            [a, a2],
            [b, a2],
            [b, b2],
          ],
          { cap: 1e6, quiet: true },
        );
        const f = Array.from({ length: n }, () => []);
        for (let i = 0; i < C.size; i++) f[C.data[2 * i]].push(C.data[2 * i + 1]);
        S.set(q, f);
      }
      return S.get(q);
    };
    let cur = new Map();
    for (let a = 0; a < n; a++)
      for (let b = 0; b < n; b++) cur.set(a + ',' + b, [{ set: 1n << BigInt(a), seq: [[a, b]] }]);
    for (let i = 0; i < m; i++) {
      const nx = new Map();
      for (const [q, l] of cur) {
        const [a, b] = q.split(',').map(Number);
        for (let a2 = 0; a2 < n; a2++)
          for (let b2 = 0; b2 < n; b2++) {
            const f = get(a, a2, b, b2),
              K = a2 + ',' + b2;
            if (!nx.has(K)) nx.set(K, []);
            const L = nx.get(K);
            for (const s of l) {
              let u = 0n;
              for (let x = 0; x < n; x++) if ((s.set >> BigInt(x)) & 1n) for (const y of f[x]) u |= 1n << BigInt(y);
              if (!L.some((t) => (t.set & u) === t.set)) {
                for (let j = L.length - 1; j >= 0; j--) if ((L[j].set & u) === u) L.splice(j, 1);
                L.push({ set: u, seq: [...s.seq, [a2, b2]] });
              }
            }
          }
        tick(i);
      }
      cur = nx;
    }
    for (const [q, l] of cur) {
      const b = +q.split(',')[1];
      for (const s of l) if (!((s.set >> BigInt(b)) & 1n)) return s.seq;
    }
    return null;
  }
  function idemCyclic(A, k) {
    for (const v of valuations(A.n, k)) {
      let min = true;
      for (let s = 1; s < k && min; s++) {
        const w = [...v.slice(s), ...v.slice(0, s)];
        if (w.join() < v.join()) min = false;
      }
      if (!min || v.every((x) => x === v[0])) continue;
      const g = range(k).map((s) => [...v.slice(s), ...v.slice(0, s)]);
      const C = closure(
        g.map(() => A),
        g,
        {
          cap: 1e6,
          quiet: true,
          stop: (i, d) => {
            for (let j = 1; j < k; j++) if (d[i * k + j] !== d[i * k]) return false;
            return true;
          },
        },
      );
      if (C.hit < 0) return v;
    }
    return null;
  }

  /* ---------- structure questions ---------- */
  function cepFail(A, { S = null, cap = 4000 } = {}) {
    for (const s of S || subs(A)) {
      if (s.length < 2 || s.length === A.n) continue;
      const B = subAlg(A, s);
      for (const th of cons(B, cap)) {
        const p = pairsOf(th);
        if (!p.length) continue;
        const c = cg(
          A,
          p.map(([a, b]) => [s[a], s[b]]),
        );
        for (let i = 0; i < s.length; i++)
          for (let j = 0; j < i; j++)
            if (c[s[i]] === c[s[j]] && th[i] !== th[j])
              return { s, th: blocks(th).map((b) => b.map((i) => s[i])), x: s[j], y: s[i] };
      }
    }
    return null;
  }
  // in V(B in SP) test: maps B -> A separating all pairs
  function separate(B, maps) {
    const n = B.n;
    for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) if (!maps.some((h) => h[a] !== h[b])) return [a, b];
    return null;
  }
  function siMembers(A) {
    const out = [];
    if (A.n > 1 && latRed(A) && !isSI(A)) {
      /* Jónsson: the factors of a subdirect decomposition give the same subdirectly irreducibles */ for (const p of subdirect(
        A,
      ))
        for (const D of siMembers(quot(A, p))) if (!out.some((x) => iso(x, D))) out.push(D);
      return out.sort((a, b) => a.n - b.n);
    }
    const Ss = subs(A, 1500);
    let c = 0;
    for (const s of Ss) {
      if (!s.length) continue;
      const S = subAlg(A, s);
      for (const th of cons(S, 1500)) {
        tick(++c);
        const m = nbl(th);
        if (m < 2) continue;
        const Q = quot(S, th);
        if (!isSI(Q)) continue;
        if (!out.some((D) => iso(D, Q))) {
          Q.name = 'SI';
          out.push(Q);
        }
      }
    }
    return out.sort((a, b) => a.n - b.n);
  }
  // amalgamation inside V(A), assuming V(A) is congruence distributive (so its SI members lie in HS(A))
  const trivOf = (A) => {
      const t = quot(A, Array(A.n).fill(0));
      t.name = '1';
      return t;
    },
    variety = (A) => varietyOf(siMembers(A), trivOf(A));
  function varietyOf(si, triv) {
    const L = [triv, ...si];
    let cepBad = null,
      closed = true,
      open = null;
    const base = L.slice();
    for (const D of si) {
      const Ss = subs(D);
      if (!cepBad) {
        const c = cepFail(D, { S: Ss });
        if (c) cepBad = { D, c };
      }
      for (const s of Ss) {
        if (!s.length) continue;
        const S = subAlg(D, s);
        if (!base.some((X) => iso(X, S))) {
          base.push(S);
          closed = false;
          open = open || { D, s };
        }
      }
    }
    const out = { si, cep: !cepBad, cepBad, closed, open, ap: null, bad: null, tested: 0 };
    if (cepBad) {
      out.ap = false;
      return out;
    }
    const memo = new Map(),
      H = (i, j) => {
        const k = i * 1000 + j;
        if (!memo.has(k))
          memo.set(
            k,
            homs(L[i], L[j]).map((h) => ({ h, inj: new Set(h).size === h.length })),
          );
        return memo.get(k);
      };
    for (const R of base.sort((a, b) => a.n - b.n)) {
      const em = L.map((B) => (B.n < R.n ? [] : homs(R, B, { inj: true })));
      for (let b = 0; b < L.length; b++)
        for (let c = 0; c < L.length; c++)
          for (const p of em[b])
            for (const q of em[c]) {
              out.tested++;
              if ((out.tested & 63) === 0) tick(out.tested);
              let ok = false;
              for (let d = 0; d < L.length && !ok; d++) {
                const hb = H(b, d);
                if (!hb.length) continue;
                for (const v of H(c, d)) {
                  if (!v.inj) continue;
                  if (hb.some((u) => p.every((y, x) => u.h[y] === v.h[q[x]]))) {
                    ok = true;
                    break;
                  }
                }
              }
              if (!ok) {
                out.ap = false;
                out.bad = { A: R, B: L[b], C: L[c], p, q };
                return out;
              }
            }
    }
    out.ap = closed ? true : null;
    return out;
  }
  // one given V-formation R -p-> B, R -q-> C: exact, because an amalgam in V embeds in a product of SI members
  function amalgam(si, B, C, p, q) {
    const parts = [];
    const all = [];
    si.forEach((D, di) => {
      const hb = homs(B, D),
        hc = homs(C, D);
      for (const u of hb) for (const v of hc) if (p.every((y, x) => u[y] === v[q[x]])) all.push({ di, u, v });
    });
    const need = [];
    for (let a = 0; a < B.n; a++) for (let b = 0; b < a; b++) need.push(['u', a, 'u', b]);
    for (let a = 0; a < C.n; a++) for (let b = 0; b < a; b++) need.push(['v', a, 'v', b]);
    const sep = (m, [f, a, g, b]) => m[f][a] !== m[g][b];
    const run = (list) => {
      const use = [];
      for (const t of list) {
        if (use.some((m) => sep(m, t))) continue;
        const m = all.find((m) => sep(m, t));
        if (!m) return { fail: t };
        use.push(m);
      }
      return { use };
    };
    const r = run(need);
    if (r.fail) return { ok: false, fail: r.fail, maps: all.length };
    const ip = new Set(p),
      iq = new Set(q),
      extra = [];
    for (let a = 0; a < B.n; a++)
      if (!ip.has(a)) for (let c = 0; c < C.n; c++) if (!iq.has(c)) extra.push(['u', a, 'v', c]);
    const s = run([...need, ...extra]);
    return { ok: true, use: r.use, strong: !s.fail, sfail: s.fail || null, suse: s.use || null, maps: all.length };
  }

  /* ---------- reading LaTeX and keyboard input ---------- */
  const TEXIN = {
    mapsto: '↦',
    longmapsto: '↦',
    wedge: '∧',
    land: '∧',
    sqcap: '∧',
    vee: '∨',
    lor: '∨',
    sqcup: '∨',
    cdot: '·',
    ast: '*',
    star: '*',
    times: '×',
    neg: '¬',
    lnot: '¬',
    sim: '~',
    to: '→',
    rightarrow: '→',
    longrightarrow: '→',
    supset: '→',
    rightsquigarrow: '→',
    multimap: '→',
    leftrightarrow: '↔',
    longleftrightarrow: '↔',
    Rightarrow: '⇒',
    Longrightarrow: '⇒',
    implies: '⇒',
    Leftrightarrow: '<=>',
    Longleftrightarrow: '<=>',
    iff: '<=>',
    forall: '∀',
    exists: '∃',
    leq: '≤',
    leqslant: '≤',
    le: '≤',
    geq: '≥',
    geqslant: '≥',
    ge: '≥',
    neq: '≠',
    ne: '≠',
    approx: '≈',
    models: '⊨',
    vDash: '⊨',
    Vdash: '⊨',
    vdash: '⊢',
    top: '⊤',
    bot: '⊥',
    oplus: '⊕',
    otimes: '⊗',
    odot: '⊗',
    circ: '∘',
    Diamond: '◇',
    diamond: '◇',
    lozenge: '◇',
    Box: '□',
    square: '□',
    backslash: '\\',
    setminus: '\\',
    prime: '′',
    mid: '|',
    uparrow: '|',
    varepsilon: 'ε',
    epsilon: 'ε',
    varphi: 'φ',
    phi: 'φ',
    psi: 'ψ',
    chi: 'χ',
    alpha: 'α',
    beta: 'β',
    gamma: 'γ',
    delta: 'δ',
    theta: 'θ',
    sigma: 'σ',
    tau: 'τ',
  };
  const LOW = '₀₁₂₃₄₅₆₇₈₉',
    low = (s) => s.replace(/[\s,]/g, '').replace(/[0-9]/g, (d) => LOW[d]);
  // LaTeX to the symbols used on the page. Doing it twice changes nothing, and text without LaTeX stays as it is.
  function detex(s) {
    if (!/[\\$_^{}]/.test(s)) return s;
    if (/\\\(/.test(s) && /\\\)/.test(s)) s = s.replace(/\\[()]/g, ' ');
    if (/\\\[/.test(s) && /\\\]/.test(s)) s = s.replace(/\\[[\]]/g, ' ');
    s = s
      .replace(/\$/g, ' ')
      .replace(/\\(begin|end)\{[a-z]+\*?\}/g, ' ')
      .replace(/&\s*(=|\\approx|\\leq?\b|≈|≤)/g, ' $1')
      .replace(/\\\\[ \t]*$/gm, '')
      .replace(/\\(left|right|bigl?|bigr?|Bigl?|Bigr?|displaystyle|quad|qquad)(?![A-Za-z])/g, ' ')
      .replace(/\\[,!:](?!\))/g, ' ')
      .replace(/\\breve\s*\{([^{}]*)\}/g, 'conv($1)');
    for (let k = 0; k < 4; k++)
      s = s.replace(
        /\\(mathrm|mathbf|mathsf|mathit|mathtt|mathop|operatorname|text|textrm|textbf|textsf|textit)\s*\{([^{}]*)\}/g,
        (_, c, x) => (/^text/.test(c) ? ` ${x} ` : x),
      );
    s = s.replace(/\\([A-Za-z]{2,})(?![A-Za-z])/g, (m, c) => (TEXIN[c] === undefined ? m : TEXIN[c]));
    s = s
      .replace(/\^\s*\{?\s*[-−]\s*1\s*\}?/g, '⁻¹')
      .replace(/\^\s*\{?\s*′\s*\}?/g, '′')
      .replace(/_\s*\{([0-9,\s]+)\}/g, (_, x) => low(x))
      .replace(/([A-Za-z)])_([0-9])/g, (_, a, x) => a + low(x))
      .replace(/([₀-₉])(?=[A-Za-z])/g, '$1 ')
      .replace(/\\([{}])/g, '$1');
    return /\\[A-Za-z]{2,}/.test(s) ? s : s.replace(/[{}]/g, '');
  }
  // other ways to write an operation, by class: if 𝔄 has exactly one operation of the class, all of them mean that one
  const WAYS = [
    [2, ['∧', '/\\', '&', '⊓']],
    [2, ['∨', '\\/', '|', '⊔']],
    [2, ['→', '->', '⊃', '⊸']],
    [2, ['·', '*', '∙', '⋅', '×', '∘', ';']],
    [2, ['⊕', '(+)']],
    [1, ['¬', '~', '!']],
    [1, ['◇', '<>', '♢', '⋄']],
    [1, ['□', '[]']],
    [0, ['1', '⊤']],
    [0, ['0', '⊥']],
  ];
  const wayRe = (x) =>
    x === '&'
      ? /(?<!&)&(?!&)/g
      : x === '|'
        ? /(?<![|⊢])\|(?![|=-])/g
        : x === '!'
          ? /!(?!=)/g
          : x === '<>'
            ? /<>(?!=)/g
            : x === '1' || x === '0'
              ? new RegExp('(?<![A-Za-z0-9_₀-₉⁻])' + x + '(?![0-9])', 'g')
              : new RegExp(x.replace(/[.*+?^${}()|[\]\\/]/g, '\\$&'), 'g');
  function typed(A, src) {
    let s = detex(String(src));
    const has = (n) => A.ops.some((o) => o.name === n);
    for (const [ar, w] of WAYS) {
      const mine = w.filter((x) => A.ops.some((o) => o.name === x && o.ar === ar));
      if (mine.length !== 1) continue;
      for (const x of w) if (x !== mine[0] && !has(x)) s = s.replace(wayRe(x), mine[0]);
    }
    {
      const m = macros(A);
      if (m[2]['↔']) s = s.replace(/<->/g, '↔');
      if (m[2]['→']) s = s.replace(/(?<![|<])->|⊃/g, '→');
      if (m[1]['¬']) s = s.replace(/[~!](?!=)/g, '¬');
      if (m[1]['□']) s = s.replace(/\[\]/g, '□');
      if (m[1]['◇']) s = s.replace(/<>(?!=)/g, '◇');
      if (m[0]['1']) s = s.replace(/⊤/g, '1');
    }
    if (!has('-') && !has('−') && has('neg') && A.ops.find((o) => o.name === 'neg').ar === 1)
      s = s
        .replace(/(?<=[A-Za-z0-9)₀-₉⁻¹])(\s*)[-−](?![>|1¹])/g, (m, a, i) => (has('+') ? ' + neg ' : m))
        .replace(/(?<![|⁻^])[-−](?![>|1¹])/g, 'neg ');
    return s.replace(/([∀∃¬◇□])[ \t]+/g, '$1').replace(/[.,;]\s*$/, (m) => (has(m.trim()) ? m : ''));
  }

  /* ---------- parsing ---------- */
  // →, ↔, □, ◇ and ¬ can be used as abbreviations where they have one usual meaning: in Boolean algebras, and ¬ and ↔ in Heyting algebras
  const macros = (A) =>
    memo(A, 'mac', () => {
      const has = (n, ar) => A.ops.some((o) => o.name === n && o.ar === ar),
        T = (n, ...a) => ({ o: op(A, n), a }),
        m = { 0: {}, 1: {}, 2: {} },
        free = (n) => !A.ops.some((o) => o.name === n),
        B = has('¬', 1) && has('∨', 2) && has('∧', 2) && A.n <= 64 && !!boolRed(A);
      let imp = has('→', 2) ? (x, y) => T('→', x, y) : null;
      if (!imp && B && free('→')) imp = m[2]['→'] = (x, y) => T('∨', T('¬', x), y);
      if (imp && has('∧', 2) && free('↔')) m[2]['↔'] = (x, y) => T('∧', imp(x, y), imp(y, x));
      if (has('→', 2) && has('0', 0) && free('¬') && A.n <= 64 && latRed(A)) m[1]['¬'] = (x) => T('→', x, T('0'));
      if (B && has('◇', 1) && free('□')) m[1]['□'] = (x) => T('¬', T('◇', T('¬', x)));
      if (B && has('□', 1) && free('◇')) m[1]['◇'] = (x) => T('¬', T('□', T('¬', x)));
      const mv = has('⊕', 2) && has('¬', 1) && has('0', 0) && A.n <= 64 && isMV(A);
      if (mv && !imp && free('→')) m[2]['→'] = (x, y) => T('⊕', T('¬', x), y);
      // 1 is the top element, unless some other element is called 1
      const one =
        !free('1') || !has('0', 0)
          ? null
          : has('→', 2) && A.n <= 64 && latRed(A)
            ? T('→', T('0'), T('0'))
            : mv
              ? T('¬', T('0'))
              : null;
      if (one) {
        const t = evalT(A, one, {}),
          i = (A.labels || range(A.n).map(String)).indexOf('1');
        if (i < 0 || i === t) m[0]['1'] = () => one;
      }
      return m;
    });
  const isMV = (A) => {
    const s = op(A, '⊕').t,
      c = op(A, '¬').t,
      z = op(A, '0').t[0],
      n = A.n,
      S = (x, y) => s[x * n + y];
    for (let x = 0; x < n; x++) {
      if (c[c[x]] !== x || S(x, z) !== x || S(x, c[z]) !== c[z]) return false;
      for (let y = 0; y < n; y++) {
        if (S(x, y) !== S(y, x) || S(c[S(c[x], y)], y) !== S(c[S(c[y], x)], x)) return false;
        for (let w = 0; w < n; w++) if (S(S(x, y), w) !== S(x, S(y, w))) return false;
      }
    }
    return true;
  };
  // x → x, when that has the same value for all x
  const selfImp = (A) => {
    const o = op(A, '→');
    if (!o || o.ar !== 2) return false;
    for (let x = 1; x < A.n; x++) if (o.t[x * A.n + x] !== o.t[0]) return false;
    return true;
  };
  // formulas to suggest: only ones that can be read in 𝔄
  const hints = (A) =>
    memo(A, 'hint', () => {
      const P = atomsOf(A)[0],
        Q = atomsOf(A)[1],
        ok = (...l) =>
          l.find((s) => {
            try {
              for (const p of pieces(s.replace(/[⊨⇒]/g, ','))) /=/.test(p) ? parseEq(A, p) : formula1(A, p);
              return true;
            } catch {
              return false;
            }
          }),
        o2 = A.ops.find((o) => o.ar === 2),
        o1 = A.ops.find((o) => o.ar === 1),
        o3 = A.ops.find((o) => o.ar === 3),
        w2 = (x, y) => o2 && (infix(o2.name) ? `${x} ${o2.name} ${y}` : `${o2.name}(${x}, ${y})`),
        w1 = (x) => o1 && (o1.name === '′' ? x + '′' : infix(o1.name) ? o1.name + x : `${o1.name}(${x})`),
        L = A.labels || range(A.n).map(String),
        not = ok('¬¬x = x');
      const some = (l) => l.filter(Boolean),
        [g, h] = genNames(A, 2),
        com = o2 && range(A.n * A.n).every((i) => o2.t[i] === o2.t[(i % A.n) * A.n + ((i / A.n) | 0)]),
        eq =
          ok(
            ...some([
              'x ∧ y = y ∧ x',
              o2 && `${w2('x', 'y')} = ${w2('y', 'x')}`,
              o3 && `${o3.name}(x, y, y) = x`,
              o1 && `${w1(w1('x'))} = x`,
            ]),
          ) || 'x = x';
      return {
        eq,
        rel:
          ok(
            ...some([
              `${g} ∧ ${h} = ${g}`,
              o2 && (com ? `${w2(g, g)} = ${w2(h, h)}` : `${w2(g, h)} = ${w2(h, g)}`),
              o1 && `${w1(w1(g))} = ${w1(h)}`,
            ]),
          ) || `${g} = ${h}`,
        theory: ok(...some(['p → q', '¬p ∨ q', 'p ∧ q', o2 && w2(P, Q), o1 && w1(P)])) || P,
        cons:
          ok(
            ...some([
              'p, p → q ⊨ q',
              'p, ¬p ∨ q ⊨ q',
              'p ∧ q ⊨ p',
              o2 && `${w2(P, Q)} ⊨ ${P}`,
              o1 && `${P} ⊨ ${w1(P)}`,
            ]),
          ) || `${P} ⊨ ${P}`,
        quasi:
          ok(
            ...some([
              'x ∧ y = x ⇒ x → y = 1',
              selfImp(A) && 'x ∧ y = x ⇒ x → y = x → x',
              'x ∧ y = x ⇒ x ∨ y = y',
              o2 && `${w2('x', 'y')} = ${w2('x', 'z')} ⇒ y = z`,
              o1 && `${w1('x')} = ${w1('y')} ⇒ x = y`,
            ]),
          ) || 'x = y ⇒ y = x',
        cond: `${
          not
            ? '¬¬x = x, or '
            : some([o1 && `${w1('x')} = x`, o2 && `${w2('x', 'x')} = x`])
                .filter((s) => {
                  try {
                    return allowed(A, 'cond', s).length;
                  } catch {
                    return false;
                  }
                })
                .slice(0, 1)
                .map((s) => s + ', or ')
                .join('')
        }x ∈ {${[...new Set([L[0], L[A.n - 1]])].join(', ')}}`,
        des:
          ok(
            ...some([
              'x = 1',
              selfImp(A) && 'x = x → x',
              'x ∨ ¬x = x',
              o2 && `${w2('x', 'x')} = x`,
              o1 && `${w1('x')} = x`,
            ]),
          ) || 'x = x',
      };
    });
  const INV = (A) => A.ops.find((o) => o.ar === 1 && /^(⁻¹|inv|neg|-|−)$/.test(o.name));
  function parseTerm(A, src) {
    let i = 0;
    const s = typed(A, src);
    const ws = () => {
      while (/\s/.test(s[i] || '')) i++;
    };
    const names = A.ops.map((o) => o.name).sort((a, b) => b.length - a.length);
    const eat = (c) => {
      ws();
      if (s[i] === c) {
        i++;
        return true;
      }
      return false;
    };
    const err = (m) => {
        throw new Error(m);
      },
      mac = (ar) => {
        ws();
        return macros(A)[ar][s[i]] || null;
      };
    const sym = (ar) => {
      ws();
      for (const n of names) if (infix(n) && s.startsWith(n, i) && op(A, n).ar === ar) return n;
      return null;
    };
    // after an argument: x⁻¹ and x′
    const MUL = ((l) => (l.length === 1 ? l[0] : null))(A.ops.filter((o) => o.ar === 2 && /^[·*∘]$/.test(o.name)));
    // xy and x(y·z) are products when 𝔄 has one multiplication
    const prim = () => {
      let t = factor();
      for (;;) {
        ws();
        if (!MUL || !/^[A-Za-z(]/.test(s.slice(i))) return t;
        t = { o: MUL, a: [t, factor()] };
      }
    };
    const factor = () => {
      let t = prim0();
      for (;;) {
        if (s.startsWith('⁻¹', i) && INV(A)) {
          i += 2;
          t = { o: INV(A), a: [t] };
          continue;
        }
        const k = ['′', "'"].includes(s[i]) && A.ops.find((o) => o.ar === 1 && (o.name === '′' || o.name === "'"));
        if (k) {
          i++;
          t = { o: k, a: [t] };
          continue;
        }
        return t;
      }
    };
    const prim0 = () => {
      ws();
      const u = sym(1);
      if (u) {
        i += u.length;
        return { o: op(A, u), a: [factor()] };
      }
      const ab = mac(1);
      if (ab) {
        i++;
        return ab(factor());
      }
      if (eat('(')) {
        const t = expr();
        if (!eat(')')) err('Missing a closing bracket.');
        return t;
      }
      const m = /^[A-Za-z_][A-Za-z0-9_₀-₉]*/.exec(s.slice(i)) || /^[0-9]+/.exec(s.slice(i));
      const z = !m && sym(0);
      if (z) {
        i += z.length;
        return { o: op(A, z), a: [] };
      }
      if (!m) {
        const c = [...s.slice(i)][0] || '',
          tx = /^\\[A-Za-z]{2,}/.exec(s.slice(i));
        if (tx) err(`This page does not read the LaTeX command ${tx[0]}.`);
        if (c === '^') err('Powers are not read. Write them out, such as x·x.');
        err(
          c && !/[\s()=≈≤,]/.test(c)
            ? `“${c}” is not an operation of this algebra.`
            : c
              ? `Cannot read “${s.slice(i, i + 8)}”.`
              : 'Something is missing at the end.',
        );
      }
      let nm = m[0];
      if (/^[a-z][₀-₉]*[a-z]/.test(nm) && !op(A, nm) && !op(A, subn(nm))) {
        const h = /^[a-z][₀-₉]*/.exec(nm)[0],
          u = op(A, h) || op(A, subn(h));
        /* fx is f(x) */ if (!MUL && !(u && u.ar === 1))
          err(
            `“${nm}” is not an operation or an element here. Variables are single letters, and an operation goes between them.`,
          );
        nm = h;
      }
      i += nm.length;
      m[0] = nm;
      const o = op(A, m[0]) || op(A, subn(m[0]));
      if (o) {
        if (o.ar === 0) return { o, a: [] };
        if (o.ar === 1) {
          ws();
          if (s[i] !== '(' && i < s.length && !/[)=≈≤,]/.test(s[i])) return { o, a: [factor()] };
        }
        if (!eat('(')) err(`${o.name} needs ${o.ar} arguments in brackets.`);
        const a = [expr()];
        while (eat(',')) a.push(expr());
        if (!eat(')')) err('Missing a closing bracket.');
        if (a.length !== o.ar) err(`${o.name} takes ${o.ar} arguments.`);
        return { o, a };
      }
      ws();
      if (s[i] === '(' && !MUL) err(`There is no operation ${m[0]}.`);
      if (macros(A)[0][m[0]]) return macros(A)[0][m[0]]();
      if (/^[0-9]/.test(m[0]))
        err(
          m[0] === '1' && selfImp(A)
            ? 'There is no constant 1 here. You can write x → x instead, which has the same value for every x.'
            : `There is no constant ${m[0]}.`,
        );
      return { v: m[0] };
    };
    const expr = () => {
      let l = prim(),
        last = null;
      for (;;) {
        const b0 = sym(2),
          ab = b0 ? null : mac(2),
          b = b0 || (ab && s[i]);
        if (!b) return l;
        if (last && last !== b) err(`Add brackets where ${last} and ${b} meet.`);
        last = b;
        i += b.length;
        const r = prim();
        l = ab ? ab(l, r) : { o: op(A, b), a: [l, r] };
      }
    };
    const t = expr();
    ws();
    return { t, rest: s.slice(i) };
  }
  function parseEq(A, src) {
    const p = parseTerm(A, src);
    if (/^\^/.test(p.rest)) throw new Error('Powers are not read. Write them out, such as x·x.');
    if (!/^(=|≈)/.test(p.rest))
      throw new Error(
        p.rest && !/^[≤≠⇒⊨]/.test(p.rest)
          ? `Cannot read “${p.rest.slice(0, 8)}”. Is it an operation of this algebra?`
          : 'Write an equation with one = sign.',
      );
    const q = parseTerm(A, p.rest.slice(1));
    if (q.rest)
      throw new Error(
        /^\^/.test(q.rest)
          ? 'Powers are not read. Write them out, such as x·x.'
          : `Cannot read “${q.rest.slice(0, 8)}”.`,
      );
    const vs = [];
    const go = (t) => {
      if (t.v !== undefined) {
        if (!vs.includes(t.v)) vs.push(t.v);
      } else t.a.forEach(go);
    };
    go(p.t);
    go(q.t);
    return { l: p.t, r: q.t, vs };
  }
  const evalT = (A, t, e) =>
    t.v !== undefined
      ? e[t.v]
      : ev(
          A,
          t.o,
          t.a.map((a) => evalT(A, a, e)),
        );
  function holds(A, src) {
    const { l, r, vs } = parseEq(A, src);
    if (A.n ** vs.length > 5e6) throw new Error('Too many variables for this algebra.');
    for (let i = 0; i < A.n ** vs.length; i++) {
      const e = {};
      let x = i;
      for (const v of vs) {
        e[v] = x % A.n;
        x = (x / A.n) | 0;
      }
      const a = evalT(A, l, e),
        b = evalT(A, r, e);
      if (a !== b) return { ok: false, e, a, b };
    }
    return { ok: true };
  }

  /* ---------- files ---------- */
  const unx = (s) =>
    s
      .replace(/&lt;/g, '<')
      .replace(/&gt;/g, '>')
      .replace(/&quot;/g, '"')
      .replace(/&apos;/g, "'")
      .replace(/&#(\d+);/g, (_, d) => String.fromCodePoint(d))
      .replace(/&amp;/g, '&');
  function readFile(text) {
    text = text.trim();
    const out = [];
    if (text[0] === '<') {
      if (!/<basicAlgebra>/.test(text))
        throw new Error(
          'Only .ua files that hold a basic algebra can be read. In UACalc, choose “Make into Basic Alg” first.',
        );
      const g = (t, s) => {
        const m = new RegExp(`<${t}>([\\s\\S]*?)</${t}>`).exec(s);
        return m ? unx(m[1].trim()) : null;
      };
      const A = { name: g('algName', text) || 'untitled', n: +g('cardinality', text), ops: [] };
      for (const m of text.matchAll(/<op>([\s\S]*?)<\/op>/g)) {
        const ar = +g('arity', m[1]),
          b = /<opTable>([\s\S]*?)<\/opTable>/.exec(m[1]);
        if (!b) throw new Error('An operation has no table.');
        const t = [...b[1].matchAll(/<row[^>]*>([^<]*)<\/row>/g)].flatMap((r) => r[1].split(',').map(Number));
        A.ops.push({
          name: g('opName', m[1]) || 'f',
          ar,
          t: t.length ? t : (b[1].replace(/<[^>]*>/g, ' ').match(/\d+/g) || []).map(Number),
        });
      }
      out.push(A);
    } else if (/interpretation\s*\(/.test(text)) {
      let c = 0;
      for (const m of text.matchAll(/interpretation\s*\(\s*(\d+)\s*,\s*\[[^\]]*\]\s*,\s*\[([\s\S]*?)\]\s*\)\s*\./g)) {
        const A = { name: 'mace4 ' + ++c, n: +m[1], ops: [] };
        for (const f of m[2].matchAll(/function\s*\(\s*([^\s(,]+|\S)\s*(\(([_,\s]*)\))?\s*,\s*\[([^\]]*)\]\s*\)/g))
          A.ops.push({
            name: f[1],
            ar: f[3] === undefined ? 0 : f[3].split(',').length,
            t: f[4].split(',').map(Number),
          });
        out.push(A);
      }
    } else {
      const j = JSON.parse(text);
      out.push(...(Array.isArray(j) ? j : [j]));
    }
    if (!out.length) throw new Error('No algebra found in this file.');
    for (const A of out) {
      const e = check(A);
      if (e) throw new Error(e);
    }
    return out;
  }
  const SAFE = {
    '∨': 'join',
    '∧': 'meet',
    '¬': 'neg',
    '·': 'mult',
    '*': 'mult',
    '+': 'plus',
    '−': 'minus',
    '-': 'minus',
    '→': 'imp',
    '⁻¹': 'inv',
    '◇': 'dia',
    '□': 'box',
    0: 'zero',
    1: 'one',
    '⊕': 'oplus',
    '⊗': 'otimes',
    ';': 'comp',
    '′': 'next',
    '|': 'nand',
  };
  function toUA(A) {
    const x = (s) => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
    const used = new Set();
    const safe = (s) => {
      let r = SAFE[s] || s.replace(/[₀-₉]/g, (c) => '₀₁₂₃₄₅₆₇₈₉'.indexOf(c)).replace(/[^A-Za-z0-9_]/g, '') || 'op';
      if (!/^[A-Za-z]/.test(r)) r = 'op' + r;
      let q = r,
        i = 2;
      while (used.has(q)) q = r + i++;
      used.add(q);
      return q;
    };
    const rows = (o) => {
      const n = A.n;
      if (o.ar < 2) return `            <row>${o.t.join(',')}</row>`;
      const r = [];
      for (let i = 0; i < o.t.length; i += n) {
        const ix = [];
        let v = i / n;
        for (let j = 0; j < o.ar - 1; j++) {
          ix.unshift(v % n);
          v = (v / n) | 0;
        }
        r.push(`            <row r="[${ix.join(',')}]">${o.t.slice(i, i + n).join(',')}</row>`);
      }
      return r.join('\n');
    };
    return `<?xml version="1.0"?>\n<algebra>\n  <basicAlgebra>\n    <algName>${x(A.name)}</algName>\n    <cardinality>${A.n}</cardinality>\n    <operations>\n${A.ops.map((o) => `      <op>\n        <opSymbol>\n          <opName>${safe(o.name)}</opName>\n          <arity>${o.ar}</arity>\n        </opSymbol>\n        <opTable>\n          <intArray>\n${rows(o)}\n          </intArray>\n        </opTable>\n      </op>`).join('\n')}\n    </operations>\n  </basicAlgebra>\n</algebra>\n`;
  }

  /* ---------- constructions ---------- */
  function product(As, name) {
    const n = As.reduce((s, a) => s * a.n, 1),
      dec = (x) => {
        const r = [];
        for (let i = As.length - 1; i >= 0; i--) {
          r.unshift(x % As[i].n);
          x = (x / As[i].n) | 0;
        }
        return r;
      },
      enc = (v) => v.reduce((s, a, i) => s * As[i].n + a, 0),
      D = range(n).map(dec);
    return {
      name: name || As.map((a) => a.name).join(' × '),
      n,
      labels: D.map((v) => '(' + v.map((x, i) => lab(As[i], x)).join(',') + ')'),
      ops: As[0].ops.map((o, oi) => {
        const N = n ** o.ar;
        if (N > 4e6) throw new Error('The product is too large.');
        const t = new Array(N);
        for (let i = 0; i < N; i++) {
          const ix = [];
          let r = i;
          for (let j = 0; j < o.ar; j++) {
            ix.unshift(r % n);
            r = (r / n) | 0;
          }
          t[i] = enc(
            As.map((a, c) =>
              ev(
                a,
                a.ops[oi],
                ix.map((x) => D[x][c]),
              ),
            ),
          );
        }
        return { name: o.name, ar: o.ar, t };
      }),
    };
  }
  function matrixPower(A, k) {
    const P = product(Array(k).fill(A), `${A.name}^[${k}]`),
      n = P.n,
      V = valuations(A.n, k),
      enc = (v) => v.reduce((s, a) => s * A.n + a, 0);
    P.ops.push({ name: 'shift', ar: 1, t: V.map((v) => enc([...v.slice(1), v[0]])) });
    const N = n ** k;
    if (N > 2e6) throw new Error('The matrix power is too large.');
    const t = [];
    for (let i = 0; i < N; i++) {
      const ix = [];
      let r = i;
      for (let j = 0; j < k; j++) {
        ix.unshift(r % n);
        r = (r / n) | 0;
      }
      t.push(enc(ix.map((x, j) => V[x][j])));
    }
    P.ops.push({ name: 'diag', ar: k, t });
    return P;
  }

  /* ---------- examples ---------- */
  const latOps = (n, le) => {
    const j = (x, y) => {
        for (let z = 0; z < n; z++)
          if (le(x, z) && le(y, z)) {
            let ok = true;
            for (let w = 0; w < n; w++)
              if (le(x, w) && le(y, w) && !le(z, w)) {
                ok = false;
                break;
              }
            if (ok) return z;
          }
      },
      m = (x, y) => {
        for (let z = 0; z < n; z++)
          if (le(z, x) && le(z, y)) {
            let ok = true;
            for (let w = 0; w < n; w++)
              if (le(w, x) && le(w, y) && !le(w, z)) {
                ok = false;
                break;
              }
            if (ok) return z;
          }
      };
    return [
      ['∨', 2, j],
      ['∧', 2, m],
    ];
  };
  const perm3 = [
      [0, 1, 2],
      [1, 2, 0],
      [2, 0, 1],
      [1, 0, 2],
      [0, 2, 1],
      [2, 1, 0],
    ],
    cp = (P, x, y) => {
      const r = P[x].map((_, i) => P[x][P[y][i]]).join();
      return P.findIndex((p) => p.join() === r);
    };
  const grp = (name, P) =>
    mk(name, P.length, [
      ['·', 2, (x, y) => cp(P, x, y)],
      ['inv', 1, (x) => P.findIndex((_, y) => cp(P, x, y) === 0)],
      ['e', 0, () => 0],
    ]);
  const gen = (gs) => {
    const id = gs[0].map((_, i) => i),
      l = [id],
      s = new Set([id.join()]);
    for (let i = 0; i < l.length; i++)
      for (const g of gs) {
        const q = l[i].map((_, k) => l[i][g[k]]);
        if (!s.has(q.join())) {
          s.add(q.join());
          l.push(q);
        }
      }
    return l;
  };
  const lbl = (A, labels) => ({ ...A, labels });
  // Boolean algebra with operators on named atoms; ops get and return bit masks
  const setN = (at, extra = {}) =>
    range(1 << at.length).map(
      (x) =>
        extra[x] ?? (x === 0 ? '0' : x === (1 << at.length) - 1 ? '1' : at.filter((_, i) => (x >> i) & 1).join('')),
    );
  const bao = (name, at, ops = [], extra) => {
    const N = 1 << at.length;
    return lbl(
      mk(name, N, [
        ['∨', 2, (x, y) => x | y],
        ['∧', 2, (x, y) => x & y],
        ['¬', 1, (x) => N - 1 - x],
        ['0', 0, () => 0],
        ['1', 0, () => N - 1],
        ...ops,
      ]),
      setN(at, extra),
    );
  };
  // R[i] lists the points that i sees
  const dia = (R) => (x) => R.reduce((s, r, i) => s | (r.some((j) => (x >> j) & 1) ? 1 << i : 0), 0),
    ABC = ['a', 'b', 'c', 'd'];
  const modal = (name, R) => bao(name, ABC.slice(0, R.length), [['◇', 1, dia(R)]]);
  // relation algebra from the products of its atoms (masks), its converse on atoms and its identity
  const rel = (name, at, cmp, cnv, id, extra) => {
    const k = at.length,
      bits = (x) => range(k).filter((i) => (x >> i) & 1);
    return bao(
      name,
      at,
      [
        [';', 2, (x, y) => bits(x).reduce((s, i) => bits(y).reduce((r, j) => r | cmp[i][j], s), 0)],
        ['conv', 1, (x) => bits(x).reduce((s, i) => s | (1 << cnv[i]), 0)],
        ['Id', 0, () => id],
      ],
      extra,
    );
  };
  const poset = (name, labels, cov) => {
    const n = labels.length,
      L = range(n).map((i) => range(n).map((j) => i === j));
    for (const [a, b] of cov) L[labels.indexOf(a)][labels.indexOf(b)] = true;
    for (let k = 0; k < n; k++)
      for (let i = 0; i < n; i++) if (L[i][k]) for (let j = 0; j < n; j++) if (L[k][j]) L[i][j] = true;
    return { n, labels, le: (x, y) => L[x][y] };
  };
  const latt = (name, labels, cov, ops = () => []) => {
    const P = poset(name, labels, cov),
      o = latOps(P.n, P.le);
    return lbl(mk(name, P.n, [...o, ...ops(P, o[0][2], o[1][2])]), labels);
  };
  const sup = (P, f) => {
    const s = range(P.n).filter(f);
    return s.find((z) => s.every((w) => P.le(w, z)));
  };
  const heyt = (P, j, m) => [
    ['→', 2, (x, y) => sup(P, (z) => P.le(m(x, z), y))],
    ['0', 0, () => 0],
  ];
  const pseu = (P, j, m) => [
    ['¬', 1, (x) => sup(P, (z) => m(x, z) === 0)],
    ['0', 0, () => 0],
    ['1', 0, () => P.n - 1],
  ];
  const topped = (k) => {
    const l = range(1 << k).map((x) => (x === 0 ? '0' : ABC.filter((_, i) => (x >> i) & 1).join('')));
    const c = [];
    for (let x = 0; x < 1 << k; x++) for (let i = 0; i < k; i++) if (!((x >> i) & 1)) c.push([l[x], l[x | (1 << i)]]);
    return [
      [...l, '1'],
      [...c, [l[(1 << k) - 1], '1']],
    ];
  };
  const cyc = (p) => {
    const s = new Set(),
      r = [];
    p.forEach((_, i) => {
      if (s.has(i) || p[i] === i) return;
      let c = '',
        j = i;
      while (!s.has(j)) {
        s.add(j);
        c += j + 1;
        j = p[j];
      }
      r.push(c);
    });
    return r.join('·') || 'e';
  };
  const pg = (name, P) => lbl(grp(name, P), P.map(cyc)),
    ring = (name, n, add, mul, labels) => {
      const A = mk(name, n, [
        ['+', 2, add],
        ['neg', 1, (x) => range(n).find((y) => add(x, y) === 0)],
        ['·', 2, mul],
        ['0', 0, () => 0],
      ]);
      return labels ? lbl(A, labels) : A;
    };
  const matR = (name, L, labels) => {
    const e = L.map((m) => m.join());
    return ring(
      name,
      L.length,
      (x, y) => e.indexOf(L[x].map((v, i) => v ^ L[y][i]).join()),
      (x, y) => {
        const [a, b, c, d] = L[x],
          [p, q, r, s] = L[y];
        return e.indexOf([(a & p) ^ (b & r), (a & q) ^ (b & s), (c & p) ^ (d & r), (c & q) ^ (d & s)].join());
      },
      labels,
    );
  };
  const f4 = (x, y) => (!x || !y ? 0 : ((x - 1 + y - 1) % 3) + 1);
  const steiner = (n, tr) => (x, y) =>
      x === y ? x : tr.find((t) => t.includes(x) && t.includes(y)).find((z) => z !== x && z !== y),
    fano = range(7).map((i) => [i, (i + 1) % 7, (i + 3) % 7]);
  const partsOf = (n) => {
    const r = [];
    const go = (p, k) => {
      if (p.length === n) {
        r.push(p);
        return;
      }
      for (let j = 0; j <= k; j++) go([...p, j], Math.max(k, j + 1));
    };
    go([], 0);
    return r.sort((a, b) => Math.max(...b) - Math.max(...a));
  };
  const byLe = (name, L, le, labels) =>
    lbl(
      mk(
        name,
        L.length,
        latOps(L.length, (x, y) => le(L[x], L[y])),
      ),
      labels,
    );
  const subsp = () => {
      const S = new Set();
      for (let a = 0; a < 8; a++)
        for (let b = 0; b < 8; b++)
          for (let c = 0; c < 8; c++) {
            const s = [0];
            for (const g of [a, b, c]) for (const v of s.slice()) if (!s.includes(v ^ g)) s.push(v ^ g);
            S.add(s.reduce((m, v) => m | (1 << v), 0));
          }
      return [...S].sort((a, b) => a - b).sort((a, b) => pc(a) - pc(b));
    },
    pc = (x) => {
      let c = 0;
      for (; x; x &= x - 1) c++;
      return c;
    };
  const maps = (n) => valuations(n, n),
    tm = (name, L) =>
      lbl(
        mk(name, L.length, [
          [
            '·',
            2,
            (x, y) => {
              const r = L[x].map((i) => L[y][i]).join();
              return L.findIndex((m) => m.join() === r);
            },
          ],
        ]),
        L.map((m) => m.map((i) => i + 1).join('')),
      );
  const chain = (name, labels, ops) =>
    lbl(mk(name, labels.length, [['∨', 2, Math.max], ['∧', 2, Math.min], ...ops]), labels);
  const zn = (n) =>
    mk('Z' + n, n, [
      ['+', 2, (x, y) => (x + y) % n],
      ['neg', 1, (x) => (n - x) % n],
      ['0', 0, () => 0],
    ]);
  // [name, size, what it is good for, constructor]
  const EXL = {
    Lattices: [
      [
        '2-element lattice',
        2,
        'Generates all distributive lattices',
        () =>
          mk(
            '2',
            2,
            latOps(2, (x, y) => x <= y),
          ),
      ],
      [
        'Chain of 4',
        4,
        'Every subset is a sublattice',
        () =>
          mk(
            'C4',
            4,
            latOps(4, (x, y) => x <= y),
          ),
      ],
      [
        'M₃',
        5,
        'Simple; the forbidden sublattice for distributivity in modular lattices',
        () =>
          latt(
            'M3',
            ['0', 'a', 'b', 'c', '1'],
            [
              ['0', 'a'],
              ['0', 'b'],
              ['0', 'c'],
              ['a', '1'],
              ['b', '1'],
              ['c', '1'],
            ],
          ),
      ],
      [
        'N₅',
        5,
        'The forbidden sublattice for modularity',
        () =>
          latt(
            'N5',
            ['0', 'a', 'b', 'c', '1'],
            [
              ['0', 'a'],
              ['a', 'b'],
              ['b', '1'],
              ['0', 'c'],
              ['c', '1'],
            ],
          ),
      ],
      [
        'Cube 2³',
        8,
        'Three pairs of complementary factor congruences',
        () => byLe('2^3', range(8), (x, y) => (x & y) === x, setN(['a', 'b', 'c'])),
      ],
      [
        'Divisors of 12',
        6,
        'Distributive, a product of chains',
        () => {
          const d = [1, 2, 3, 4, 6, 12];
          return byLe('D12', d, (x, y) => y % x === 0, d.map(String));
        },
      ],
      [
        'M₃,₃',
        8,
        'Two copies of M₃ sharing an edge; still simple',
        () =>
          latt(
            'M33',
            ['0', 'a', 'b', 'c', 'd', 'e', 'f', '1'],
            [
              ['0', 'a'],
              ['0', 'b'],
              ['0', 'c'],
              ['a', 'd'],
              ['b', 'd'],
              ['c', 'd'],
              ['c', 'e'],
              ['c', 'f'],
              ['d', '1'],
              ['e', '1'],
              ['f', '1'],
            ],
          ),
      ],
      [
        'Fano plane',
        16,
        'Subspaces of Z₂³: points, lines and incidence',
        () => {
          const L = subsp();
          return byLe(
            'Fano',
            L,
            (x, y) => (x & y) === x,
            L.map((s) =>
              s === 1
                ? '0'
                : s === 255
                  ? '1'
                  : pc(s) === 2
                    ? 'p' + range(8).find((i) => i && (s >> i) & 1)
                    : 'l' +
                      range(8).find((v) => v && range(8).every((i) => (pc(v & i) % 2 === 0) === !!((s >> i) & 1))),
            ),
          );
        },
      ],
      [
        'Partitions of 4 points',
        15,
        'Simple and not modular',
        () => {
          const L = partsOf(4),
            le = (p, q) => p.every((_, i) => p.every((_, j) => p[i] !== p[j] || q[i] === q[j]));
          return byLe(
            'Pi4',
            L,
            le,
            L.map((p) => {
              const b = [];
              p.forEach((k, i) => (b[k] = b[k] || []).push(i + 1));
              const t = b.filter((x) => x.length > 1).map((x) => x.join(''));
              return t.length ? (t.length === 1 && t[0].length === 4 ? '1' : t.join('·')) : '0';
            }),
          );
        },
      ],
      [
        'Free distributive lattice on 3',
        18,
        'Every distributive lattice with 3 generators is a quotient',
        () => {
          const V = range(8),
            up = new Set(),
            g = [0, 1, 2].map((i) => V.reduce((s, v) => s | (((v >> i) & 1) << v), 0)),
            q = [...g];
          for (let i = 0; i < q.length; i++) {
            if (up.has(q[i])) continue;
            up.add(q[i]);
            for (const y of [...up]) q.push(q[i] | y, q[i] & y);
          }
          const L = [...up].sort((a, b) => pc(a) - pc(b) || a - b);
          return byLe(
            'FD3',
            L,
            (x, y) => (x & y) === x,
            L.map((s) => {
              const t = V.filter((v) => (s >> v) & 1 && !V.some((w) => w !== v && (w & v) === w && (s >> w) & 1)).map(
                (v) => ['x', 'y', 'z'].filter((_, i) => (v >> i) & 1).join(''),
              );
              return t.join('∨');
            }),
          );
        },
      ],
      [
        'Ortholattice O₆',
        6,
        'Not orthomodular: a ≤ b, but b ≠ a ∨ (a′ ∧ b)',
        () =>
          latt(
            'O6',
            ['0', 'a', 'b', 'b′', 'a′', '1'],
            [
              ['0', 'a'],
              ['a', 'b'],
              ['b', '1'],
              ['0', 'b′'],
              ['b′', 'a′'],
              ['a′', '1'],
            ],
            (P) => [
              ['¬', 1, [5, 4, 3, 2, 1, 0]],
              ['0', 0, () => 0],
              ['1', 0, () => 5],
            ],
          ),
      ],
      [
        'Orthomodular lattice MO₂',
        6,
        'The smallest orthomodular lattice that is not Boolean',
        () =>
          latt(
            'MO2',
            ['0', 'a', 'a′', 'b', 'b′', '1'],
            [
              ['0', 'a'],
              ['0', 'b'],
              ['0', 'a′'],
              ['0', 'b′'],
              ['a', '1'],
              ['b', '1'],
              ['a′', '1'],
              ['b′', '1'],
            ],
            (P) => [
              ['¬', 1, [5, 2, 1, 4, 3, 0]],
              ['0', 0, () => 0],
              ['1', 0, () => 5],
            ],
          ),
      ],
    ],
    'Boolean and modal': [
      [
        'Boolean algebra, 2 elements',
        2,
        'The two truth values; generates all Boolean algebras',
        () => bao('B2', ['a']),
      ],
      ['Boolean algebra, 4 elements', 4, 'The subsets of a 2-element set', () => bao('B4', ['a', 'b'])],
      ['Boolean algebra, 8 elements', 8, 'The subsets of a 3-element set', () => bao('B8', ['a', 'b', 'c'])],
      ['Boolean algebra, 16 elements', 16, 'The subsets of a 4-element set', () => bao('B16', ['a', 'b', 'c', 'd'])],
      [
        'S5, cluster of 2',
        4,
        'Simple; V(𝔄) has the AP',
        () =>
          modal('S5_2', [
            [0, 1],
            [0, 1],
          ]),
      ],
      [
        'S5, cluster of 3',
        8,
        'CEP without the AP',
        () =>
          modal('S5_3', [
            [0, 1, 2],
            [0, 1, 2],
            [0, 1, 2],
          ]),
      ],
      ['S4, chain of 2', 4, 'Two points, the first sees the second', () => modal('S4_2', [[0, 1], [1]])],
      ['S4, chain of 3', 8, 'The next chain: the AP is lost', () => modal('S4_3', [[0, 1, 2], [1, 2], [2]])],
      ['S4, fork', 8, 'One root with two leaves', () => modal('S4f', [[0, 1, 2], [1], [2]])],
      ['GL, chain of 3', 8, 'Provability logic: the same chain without loops', () => modal('GL3', [[1, 2], [2], []])],
      ['K, one arrow', 4, 'A dead end: ◇1 is not 1', () => modal('K2', [[1], []])],
      ['Difference logic, 2 points', 4, '◇ means “at another point”', () => modal('D2', [[1], [0]])],
      [
        'Difference logic, 3 points',
        8,
        '◇ means “at another point”',
        () =>
          modal('D3', [
            [1, 2],
            [0, 2],
            [0, 1],
          ]),
      ],
      [
        'Tense algebra, chain of 2',
        4,
        'Future F and past P on one arrow',
        () =>
          bao(
            'T2',
            ['a', 'b'],
            [
              ['F', 1, dia([[1], []])],
              ['P', 1, dia([[], [0]])],
            ],
          ),
      ],
      [
        'S4, chain of 4',
        16,
        'Reflexive and transitive frame with four points in a chain',
        () => bao('S4c4', ['a', 'b', 'c', 'd'], [['◇', 1, dia([[0, 1, 2, 3], [1, 2, 3], [2, 3], [3]])]]),
      ],
      [
        'Closure operator, no CEP',
        8,
        'Not additive, and the CEP fails',
        () => bao('Cl', ['a', 'b', 'c'], [['◇', 1, [0, 1, 2, 3, 4, 7, 7, 7]]]),
      ],
    ],
    'Cylindric, relational': [
      [
        'Minimal CA₂',
        4,
        'Generated by d₀₁ alone; the base has 2 or more points',
        () => setAlg({ n: 2, m: 2, kind: 'cyl', rels: '' }).A,
      ],
      [
        'Cylindric set algebra, n = 2',
        16,
        'All binary relations on 2 points, with c₀, c₁, d₀₁',
        () =>
          bao('Cs2', ABC, [
            [
              'c₀',
              1,
              dia([
                [0, 2],
                [1, 3],
                [0, 2],
                [1, 3],
              ]),
            ],
            [
              'c₁',
              1,
              dia([
                [0, 1],
                [0, 1],
                [2, 3],
                [2, 3],
              ]),
            ],
            ['d₀₁', 0, () => 9],
          ]),
      ],
      [
        'Set algebra of a 3-cycle',
        8,
        'Generated by R = {01, 12, 20} on a base of 3',
        () => setAlg({ n: 2, m: 3, kind: 'cyl', rels: 'R: 01 12 20' }).A,
      ],
      [
        'Non-representable CA₂',
        32,
        'The smallest one: a and b share a cell, e has no room',
        () => fromAtoms('CA2n', 'eabcf', 'c0: ec|abf\nc1: eab|cf\nd01 = ef'),
      ],
      [
        'Minimal CA₃, base 2',
        16,
        'Three variables over 2 points; atoms are the patterns of equality',
        () => setAlg({ n: 3, m: 2, kind: 'cyl', rels: '' }).A,
      ],
      [
        'Minimal CA₃',
        32,
        'The same over 3 or more points: one more atom, all different',
        () => setAlg({ n: 3, m: 3, kind: 'cyl', rels: '' }).A,
      ],
      [
        'Diagonal-free, n = 2',
        16,
        'The same without the diagonal: two commuting S5 operators',
        () =>
          bao('Df2', ABC, [
            [
              'c₀',
              1,
              dia([
                [0, 2],
                [1, 3],
                [0, 2],
                [1, 3],
              ]),
            ],
            [
              'c₁',
              1,
              dia([
                [0, 1],
                [0, 1],
                [2, 3],
                [2, 3],
              ]),
            ],
          ]),
      ],
      [
        'All relations on 2 points',
        16,
        'Arrow logic on the square; atoms are the four pairs',
        () =>
          rel(
            'Re2',
            ABC,
            [
              [1, 2, 0, 0],
              [0, 0, 1, 2],
              [4, 8, 0, 0],
              [0, 0, 4, 8],
            ],
            [0, 2, 1, 3],
            9,
          ),
      ],
      [
        'Point algebra',
        8,
        '=, < and > on a dense order; no finite representation',
        () =>
          rel(
            'Point',
            ['=', '<', '>'],
            [
              [1, 2, 4],
              [2, 2, 7],
              [4, 7, 4],
            ],
            [0, 2, 1],
            1,
            { 3: '≤', 5: '≥', 6: '≠' },
          ),
      ],
      [
        'Pentagon relation algebra',
        8,
        'Edges and non-edges of the 5-cycle',
        () =>
          rel(
            'Pent',
            ['e', 'r', 'n'],
            [
              [1, 2, 4],
              [2, 5, 6],
              [4, 6, 3],
            ],
            [0, 1, 2],
            1,
          ),
      ],
      [
        'Subsets of Z₃',
        8,
        'The complex algebra of a group',
        () =>
          rel(
            'CmZ3',
            ['e', 'a', 'b'],
            [
              [1, 2, 4],
              [2, 4, 1],
              [4, 1, 2],
            ],
            [0, 2, 1],
            1,
          ),
      ],
      [
        'McKenzie’s relation algebra',
        16,
        'A relation algebra that is not representable',
        () =>
          rel(
            'McK',
            ['e', 'a', 'ă', 'b'],
            [
              [1, 2, 4, 8],
              [2, 2, 15, 10],
              [4, 15, 4, 12],
              [8, 10, 12, 7],
            ],
            [0, 2, 1, 3],
            1,
          ),
      ],
    ],
    Heyting: [
      [
        'Heyting chain of 3',
        3,
        'Gödel’s G₃: AP and Beth hold',
        () =>
          mk('H3', 3, [
            ['∨', 2, Math.max],
            ['∧', 2, Math.min],
            ['→', 2, (x, y) => (x <= y ? 2 : y)],
            ['0', 0, () => 0],
          ]),
      ],
      [
        'Heyting chain of 4',
        4,
        'Beth holds, interpolation fails',
        () =>
          mk('H4', 4, [
            ['∨', 2, Math.max],
            ['∧', 2, Math.min],
            ['→', 2, (x, y) => (x <= y ? 3 : y)],
            ['0', 0, () => 0],
          ]),
      ],
      ['Heyting algebra 2² ⊕ 1', 5, 'The fork as a Kripke frame; the AP holds', () => latt('H5', ...topped(2), heyt)],
      [
        'Heyting algebra 2³ ⊕ 1',
        9,
        'Three leaves instead of two: the AP is lost',
        () => latt('H9', ...topped(3), heyt),
      ],
      [
        'Hilbert algebra, chain of 3',
        3,
        '→ alone, from the Heyting chain',
        () =>
          mk('Hil3', 3, [
            ['→', 2, (x, y) => (x <= y ? 2 : y)],
            ['1', 0, () => 2],
          ]),
      ],
      ['Implication algebra', 2, 'Classical → alone', () => mk('I2', 2, [['→', 2, (x, y) => (x <= y ? 1 : 0)]])],
      [
        'p-algebra 𝐁₁',
        3,
        'Pseudocomplement for ¬; generates the Stone algebras',
        () =>
          latt(
            'B1',
            ['0', 'a', '1'],
            [
              ['0', 'a'],
              ['a', '1'],
            ],
            pseu,
          ),
      ],
      ['p-algebra 𝐁₂', 5, '2² ⊕ 1; the last in this series with the AP', () => latt('B2', ...topped(2), pseu)],
      ['p-algebra 𝐁₃', 9, '2³ ⊕ 1; the AP fails (Grätzer and Lakser)', () => latt('B3', ...topped(3), pseu)],
    ],
    'Many-valued': [
      [
        'Kleene algebra K₃',
        3,
        'Strong Kleene tables',
        () =>
          chain(
            'K3',
            ['0', '½', '1'],
            [
              ['¬', 1, (x) => 2 - x],
              ['0', 0, () => 0],
              ['1', 0, () => 2],
            ],
          ),
      ],
      [
        'De Morgan algebra, 4 elements',
        4,
        'Belnap’s truth order',
        () =>
          latt(
            'DM4',
            ['0', 'n', 'b', '1'],
            [
              ['0', 'n'],
              ['0', 'b'],
              ['n', '1'],
              ['b', '1'],
            ],
            () => [
              ['¬', 1, [3, 1, 2, 0]],
              ['0', 0, () => 0],
              ['1', 0, () => 3],
            ],
          ),
      ],
      [
        'Belnap bilattice FOUR',
        4,
        'Truth order and knowledge order together',
        () =>
          latt(
            'FOUR',
            ['f', 'n', 'b', 't'],
            [
              ['f', 'n'],
              ['f', 'b'],
              ['n', 't'],
              ['b', 't'],
            ],
            () => [
              ['⊕', 2, [0, 0, 2, 2, 0, 1, 2, 3, 2, 2, 2, 2, 2, 3, 2, 3]],
              ['⊗', 2, [0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 2, 3, 1, 1, 3, 3]],
              ['¬', 1, [3, 1, 2, 0]],
            ],
          ),
      ],
      [
        'Weak Kleene WK₃',
        3,
        'The third value u is contagious; ∨ and ∧ give two orders',
        () =>
          lbl(
            mk('WK3', 3, [
              ['∨', 2, (x, y) => (x === 1 || y === 1 ? 1 : Math.max(x, y))],
              ['∧', 2, (x, y) => (x === 1 || y === 1 ? 1 : Math.min(x, y))],
              ['¬', 1, (x) => 2 - x],
            ]),
            ['0', 'u', '1'],
          ),
      ],
      [
        'MV-chain Ł₃',
        3,
        'With ⊕ and ¬; Beth fails',
        () =>
          lbl(
            mk('L3', 3, [
              ['⊕', 2, (x, y) => Math.min(2, x + y)],
              ['¬', 1, (x) => 2 - x],
              ['0', 0, () => 0],
            ]),
            ['0', '½', '1'],
          ),
      ],
      [
        'MV-chain Ł₄',
        4,
        'Values 0, ⅓, ⅔, 1',
        () =>
          lbl(
            mk('L4', 4, [
              ['⊕', 2, (x, y) => Math.min(3, x + y)],
              ['¬', 1, (x) => 3 - x],
              ['0', 0, () => 0],
            ]),
            ['0', '⅓', '⅔', '1'],
          ),
      ],
      [
        'Łukasiewicz logic Ł₃',
        3,
        'With ∨, ∧, → and ¬',
        () =>
          chain(
            'Luk3',
            ['0', '½', '1'],
            [
              ['→', 2, (x, y) => Math.min(2, 2 - x + y)],
              ['¬', 1, (x) => 2 - x],
            ],
          ),
      ],
      [
        'Sugihara chain S₃',
        3,
        'The logic RM₃',
        () =>
          chain(
            'S3u',
            ['−1', '0', '1'],
            [
              ['→', 2, (x, y) => (x <= y ? Math.max(2 - x, y) : Math.min(2 - x, y))],
              ['¬', 1, (x) => 2 - x],
            ],
          ),
      ],
      [
        'Sugihara chain S₄',
        4,
        'The next one, without 0',
        () =>
          chain(
            'S4u',
            ['−2', '−1', '1', '2'],
            [
              ['→', 2, (x, y) => (x <= y ? Math.max(3 - x, y) : Math.min(3 - x, y))],
              ['¬', 1, (x) => 3 - x],
            ],
          ),
      ],
      [
        'Nelson algebra N₃',
        3,
        'Constructive logic with strong negation',
        () =>
          chain(
            'N3',
            ['−1', '0', '1'],
            [
              ['→', 2, (x, y) => (x <= 1 ? 2 : y)],
              ['¬', 1, (x) => 2 - x],
            ],
          ),
      ],
      [
        'Post algebra P₃',
        3,
        'Primal: every operation is a term',
        () => chain('P3', ['0', '1', '2'], [['′', 1, (x) => (x + 1) % 3]]),
      ],
    ],
    'Groups, rings': [
      ['Z₃', 3, 'Simple and abelian', () => zn(3)],
      ['Z₄', 4, 'Subdirectly irreducible, not simple', () => zn(4)],
      ['Z₆', 6, 'Z₂ × Z₃', () => zn(6)],
      [
        'Klein four-group',
        4,
        'Its congruence lattice is M₃',
        () =>
          lbl(
            mk('V4', 4, [
              ['+', 2, (x, y) => x ^ y],
              ['0', 0, () => 0],
            ]),
            ['0', 'a', 'b', 'c'],
          ),
      ],
      ['S₃', 6, 'Solvable, not nilpotent', () => pg('S3', perm3)],
      [
        'D₄',
        8,
        'Nilpotent of class 2; symmetries of a square',
        () =>
          pg(
            'D4',
            gen([
              [1, 2, 3, 0],
              [1, 0, 3, 2],
            ]),
          ),
      ],
      [
        'Quaternion group Q₈',
        8,
        'Every subgroup is normal, but it is not abelian',
        () => {
          const q = [
              [0, 0],
              [0, 1],
              [1, 0],
              [1, 1],
              [2, 0],
              [2, 1],
              [3, 0],
              [3, 1],
            ],
            S = [
              [0, 0, 0, 0],
              [0, 1, 0, 1],
              [0, 1, 1, 0],
              [0, 0, 1, 1],
            ],
            T = [
              [0, 1, 2, 3],
              [1, 0, 3, 2],
              [2, 3, 0, 1],
              [3, 2, 1, 0],
            ],
            m = (x, y) => {
              const [a, s] = q[x],
                [b, t] = q[y];
              return 2 * T[a][b] + ((s + t + S[a][b]) % 2);
            };
          return lbl(
            mk('Q8', 8, [
              ['·', 2, m],
              ['inv', 1, (x) => range(8).find((y) => m(x, y) === 0)],
              ['e', 0, () => 0],
            ]),
            ['1', '−1', 'i', '−i', 'j', '−j', 'k', '−k'],
          );
        },
      ],
      [
        'A₄',
        12,
        'No subgroup of order 6',
        () =>
          pg(
            'A4',
            gen([
              [1, 2, 0, 3],
              [1, 0, 3, 2],
            ]),
          ),
      ],
      ['Affine Z₂: x + y + z', 2, 'The idempotent reduct', () => mk('Aff2', 2, [['p', 3, (x, y, z) => x ^ y ^ z]])],
      [
        'Affine Z₃: x − y + z',
        3,
        'A Maltsev operation, and abelian',
        () => mk('Aff3', 3, [['p', 3, (x, y, z) => (x - y + z + 3) % 3]]),
      ],
      [
        'Ring Z₄',
        4,
        'Not semisimple: 2 · 2 = 0',
        () =>
          ring(
            'RZ4',
            4,
            (x, y) => (x + y) % 4,
            (x, y) => (x * y) % 4,
          ),
      ],
      [
        'Field F₄',
        4,
        'Quasiprimal, with one nontrivial automorphism',
        () => ring('F4', 4, (x, y) => x ^ y, f4, ['0', '1', 'ω', 'ω²']),
      ],
      [
        'Triangular 2 × 2 matrices',
        8,
        'Over Z₂; a noncommutative ring',
        () => {
          const L = range(8).map((v) => [v & 1, (v >> 1) & 1, 0, v >> 2]);
          return matR(
            'T2',
            L,
            L.map((m) => `${m[0]}${m[1]}${m[3]}`),
          );
        },
      ],
      [
        'All 2 × 2 matrices',
        16,
        'Over Z₂; a simple ring',
        () => {
          const L = range(16).map((v) => [v & 1, (v >> 1) & 1, (v >> 2) & 1, v >> 3]);
          return matR(
            'M2',
            L,
            L.map((m) => m.join('')),
          );
        },
      ],
    ],
    'Semigroups, quasigroups': [
      ['2-element semilattice', 2, 'Type 5 only', () => mk('SL2', 2, [['∧', 2, (x, y) => x & y]])],
      ['Left zero band', 2, 'x · y = x; the only terms are projections', () => mk('LZ2', 2, [['·', 2, (x) => x]])],
      [
        'Rectangular band 2 × 2',
        4,
        'Left zero times right zero',
        () => lbl(mk('RB', 4, [['·', 2, (x, y) => (x & 2) | (y & 1)]]), ['11', '12', '21', '22']),
      ],
      [
        'Flip-flop monoid',
        3,
        'An identity and two left zeros',
        () => lbl(mk('FF', 3, [['·', 2, (x, y) => (x === 0 ? y : x)]]), ['1', 'a', 'b']),
      ],
      [
        'Brandt semigroup B₂',
        5,
        '2 × 2 matrix units and 0',
        () =>
          lbl(
            mk('Br2', 5, [
              [
                '·',
                2,
                (x, y) => {
                  if (!x || !y) return 0;
                  const [a, b] = [(x - 1) >> 1, (x - 1) & 1],
                    [c, d] = [(y - 1) >> 1, (y - 1) & 1];
                  return b === c ? 1 + 2 * a + d : 0;
                },
              ],
            ]),
            ['0', '11', '12', '21', '22'],
          ),
      ],
      [
        'Perkins’ semigroup',
        6,
        'B₂ with an identity; not finitely based',
        () =>
          lbl(
            mk('Per', 6, [
              [
                '·',
                2,
                (x, y) => {
                  if (x === 5) return y;
                  if (y === 5) return x;
                  if (!x || !y) return 0;
                  const [a, b] = [(x - 1) >> 1, (x - 1) & 1],
                    [c, d] = [(y - 1) >> 1, (y - 1) & 1];
                  return b === c ? 1 + 2 * a + d : 0;
                },
              ],
            ]),
            ['0', '11', '12', '21', '22', '1'],
          ),
      ],
      ['Maps on 2 points', 4, 'The full transformation monoid T₂', () => tm('Tr2', maps(2))],
      ['Maps on 3 points', 27, 'The full transformation monoid T₃', () => tm('Tr3', maps(3))],
      [
        'Steiner quasigroup of order 3',
        3,
        'x · y completes the line; affine',
        () => mk('SQ3', 3, [['·', 2, (x, y) => (2 * x + 2 * y) % 3]]),
      ],
      [
        'Steiner quasigroup of order 7',
        7,
        'Lines of the Fano plane; not affine',
        () => mk('SQ7', 7, [['·', 2, steiner(7, fano)]]),
      ],
      [
        'Quandle of order 4',
        4,
        'x · y = ωx + ω²y over the field F₄',
        () => lbl(mk('Qd4', 4, [['·', 2, (x, y) => f4(2, x) ^ f4(3, y)]]), ['0', '1', 'ω', 'ω²']),
      ],
      [
        'Loop of order 5',
        5,
        'The smallest loops that are not groups have order 5',
        () =>
          lbl(
            mk('Lp5', 5, [
              ['·', 2, [0, 1, 2, 3, 4, 1, 0, 3, 4, 2, 2, 4, 0, 1, 3, 3, 2, 4, 0, 1, 4, 3, 1, 2, 0]],
              ['e', 0, () => 0],
            ]),
            ['e', 'a', 'b', 'c', 'd'],
          ),
      ],
    ],
    Classics: [
      ['Polin’s algebra', 4, 'Congruence identities without modularity', () => polin()],
      ['Lyndon’s groupoid', 7, 'Not finitely based', () => lyndon()],
      [
        'Murskiĭ’s groupoid',
        3,
        'Not finitely based, with only 3 elements',
        () => mk('Murskii', 3, [['·', 2, [0, 0, 0, 0, 0, 1, 0, 2, 2]]]),
      ],
      [
        'Rock, paper, scissors',
        3,
        'Idempotent and commutative, not associative',
        () => lbl(mk('RPS', 3, [['·', 2, [0, 1, 0, 1, 1, 2, 0, 2, 2]]]), ['R', 'P', 'S']),
      ],
      ['Discriminator on 3', 3, 'Quasiprimal', () => mk('Disc3', 3, [['d', 3, (x, y, z) => (x === y ? z : x)]])],
      [
        'Dual discriminator on 3',
        3,
        'A majority term, but no Maltsev term',
        () => mk('Dual3', 3, [['q', 3, (x, y, z) => (x === y ? x : z)]]),
      ],
      [
        'Median on a chain of 3',
        3,
        'The middle of three elements',
        () => mk('Med3', 3, [['m', 3, (x, y, z) => x + y + z - Math.max(x, y, z) - Math.min(x, y, z)]]),
      ],
      [
        '2-element majority algebra',
        2,
        'Type 4, from one self-dual operation',
        () => mk('Maj2', 2, [['m', 3, (x, y, z) => (x + y + z > 1 ? 1 : 0)]]),
      ],
      [
        'Baker’s algebra x∧(y∨z)',
        2,
        'Congruence distributive, with no majority term',
        () => mk('Baker2', 2, [['b', 3, (x, y, z) => x & (y | z)]]),
      ],
      ['Sheffer stroke', 2, 'NAND alone is primal', () => mk('NAND', 2, [['|', 2, (x, y) => 1 - x * y]])],
      [
        'Cycle of 6',
        6,
        'One unary operation; its congruences are the divisors of 6',
        () => mk('C6', 6, [['s', 1, (x) => (x + 1) % 6]]),
      ],
      ['Z₂ acting on 4 points', 4, 'Type 1 only: two swapped pairs', () => mk('G4', 4, [['g', 1, [1, 0, 3, 2]]])],
    ],
  };
  const EX = Object.fromEntries(
    Object.entries(EXL).map(([g, l]) => [g, Object.fromEntries(l.map((e) => [e[0], e[3]]))]),
  );
  function polin() {
    return mk('Polin', 4, [
      ['·', 2, [0, 0, 0, 0, 0, 1, 2, 3, 0, 2, 2, 0, 0, 3, 0, 3]],
      ['u', 1, [2, 3, 0, 1]],
      ['v', 1, [1, 2, 1, 2]],
      ['0', 0, [0]],
      ['1', 0, [1]],
    ]);
  }
  function lyndon() {
    const t = Array(49).fill(0);
    [
      [29, 4],
      [30, 5],
      [31, 6],
      [36, 5],
      [37, 5],
      [38, 5],
      [43, 6],
      [44, 6],
      [45, 6],
    ].forEach(([i, v]) => (t[i] = v));
    return mk('Lyndon', 7, [['·', 2, t]]);
  }
  function random(n, ars, idemp) {
    return {
      name: `random ${n}`,
      n,
      ops: ars.map((ar, i) => {
        const t = range(n ** ar).map(() => (Math.random() * n) | 0);
        if (idemp && ar)
          for (let x = 0; x < n; x++) {
            let q = 0;
            for (let j = 0; j < ar; j++) q = q * n + x;
            t[q] = x;
          }
        return { name: 'fghkpq'[i] || 'f' + i, ar, t };
      }),
    };
  }

  /* ---------- tasks: everything the page can compute, by name ---------- */
  const N0 = (x) => x.toLocaleString('en');
  const guard = (f, d = null) => {
    try {
      return f();
    } catch (e) {
      if (e instanceof Cap) return d;
      throw e;
    }
  };
  const setL = (A, s) => (s.length ? '{' + s.map((x) => lab(A, x)).join(', ') + '}' : '∅');
  const part = (A, p) => {
    const b = blocks(p).filter((b) => b.length > 1);
    return b.length ? (b.length === 1 && b[0].length === A.n ? '∇' : b.map((b) => setL(A, b)).join(' ')) : 'Δ';
  };
  const map = (A, B, h) => h.map((y, x) => lab(A, x) + ' ↦ ' + lab(B, y)).join(', ');
  // types occurring in subalgebras of A, and in A² when it is small; used to refute conditions that would omit them
  function typesNear(A, square = true) {
    const m = new Map();
    const look = (S, where) => {
      const L = guard(() => cons(S, 400));
      if (!L || L.length < 2) return;
      const la = lattice(L, leqP);
      for (const t of conTypes(S, L, la, 20000).set) if (!m.has(t)) m.set(t, where);
    };
    const Ss = guard(() => subs(A, 400), [range(A.n)]).filter((s) => s.length > 1 && s.length <= 40);
    for (const s of Ss.slice(0, 120))
      look(
        s.length === A.n ? A : subAlg(A, s),
        s.length === A.n ? 'the algebra itself' : 'the subalgebra ' + setL(A, s),
      );
    if (square && A.n * A.n <= 16 && m.size < 5) {
      const S = guard(() => product([A, A]));
      if (S) look(S, 'the square of the algebra');
    }
    return m;
  }
  const BAD = {
    maltsev: [1, 4, 5],
    majority: [1, 2, 5],
    minority: [1, 4, 5],
    pixley: [1, 2, 4, 5],
    nu: [1, 2, 5],
    edge: [1, 5],
    wnu: [1],
    taylor: [1],
    weak3: [1],
    semilattice: [1, 2],
    difference: [1],
    cd: [1, 2, 5],
    cm: [1, 5],
    perm: [1, 4, 5],
    sd: [1, 2, 5],
    sdmeet: [1, 2],
    cyclic: [1],
  };
  const refute = (A, id) => {
    const b = BAD[id];
    if (!b || A.n < 2) return null;
    const m = typesNear(A);
    for (const t of b)
      if (m.has(t))
        return `Type ${t} occurs in ${m.get(t)}, and this condition rules out type${b.length > 1 ? 's ' + b.slice(0, -1).join(', ') + ' and ' + b[b.length - 1] : ' ' + b[0]} throughout the variety.`;
    return null;
  };
  const capped = (n) => `Undecided: the search was stopped at ${N0(n)} elements. Raise the search limit to go further.`;
  function diffTerm(A, cap) {
    const F = guard(() => free(A, 2, Math.min(cap, 160)));
    if (!F)
      return {
        ok: null,
        why: 'Undecided: the free algebra on two generators has more than 160 elements, which is the limit for computing commutators in it.',
      };
    const V = F.V,
      w = V.length,
      G = closureAlg(A, F.C, 'F');
    if (F.C.size < 2) return { ok: true, term: 't(x,y,z) = x' };
    const th = cg(G, [[0, 1]]),
      d = commutator(G, th, th, 60000);
    const co = [];
    for (const p of ['xxy', 'xyy']) for (const v of V) co.push(p.split('').map((c) => v[c === 'x' ? 0 : 1]));
    const Y = V.map((v) => v[1]);
    let C;
    try {
      C = closure(
        co.map(() => A),
        [0, 1, 2].map((j) => co.map((g) => g[j])),
        {
          cap,
          pure: true,
          stop: (i, D, k) => {
            for (let j = 0; j < w; j++) if (D[i * k + j] !== Y[j]) return false;
            const e = F.C.find(Array.from(D.subarray(i * k + w, i * k + k)));
            return d[e] === d[0];
          },
        },
      );
    } catch (e) {
      if (!(e instanceof Cap)) throw e;
      return { ok: null, why: capped(e.cap) };
    }
    return C.hit >= 0
      ? { ok: true, term: 't(x,y,z) = ' + term(C, A.ops, C.hit, ['x', 'y', 'z']) }
      : { ok: false, why: `The search is complete: none of the ${N0(C.size)} candidate terms works.` };
  }
  function sdMeet(A, cap) {
    const V = valuations(A.n, 2),
      w = V.length,
      n = A.n,
      co = [];
    for (const p of ['xxy', 'xyx', 'yxx', 'xxx'])
      for (const v of V) co.push(p.split('').map((c) => v[c === 'x' ? 0 : 1]));
    const X = V.map((v) => v[0]);
    const kk = (D, i, k, b) => {
        let s = '';
        for (let j = 0; j < w; j++) s += D[i * k + b * w + j] + ',';
        return s;
      },
      sw = (s) => {
        const a = s.split(',');
        let r = '';
        for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) r += a[y * n + x] + ',';
        return r;
      };
    const s3 = new Map(),
      aab = new Map(),
      caa = new Map();
    let ans = null;
    const test = (i, D, k) => {
      for (let j = 0; j < w; j++) if (D[i * k + 3 * w + j] !== X[j]) return false;
      const p = kk(D, i, k, 0),
        q = kk(D, i, k, 1),
        r = kk(D, i, k, 2);
      if (p === q) {
        if (!aab.has(p)) aab.set(p, new Map());
        aab.get(p).set(r, i);
        if (q === r) s3.set(p, i);
      }
      if (q === r) {
        if (!caa.has(q)) caa.set(q, new Map());
        caa.get(q).set(p, i);
      }
      for (const a of p === q || q === r ? [q] : []) {
        if (!s3.has(a) || !aab.has(a) || !caa.has(a)) continue;
        if (q === r && p === q && sw(p) === p) {
          ans = [i, i, i];
          return true;
        }
        for (const [b, ri] of aab.get(a)) {
          const t = caa.get(a).get(sw(b));
          if (t !== undefined) {
            ans = [ri, s3.get(a), t];
            return true;
          }
        }
      }
      return false;
    };
    let C;
    try {
      C = closure(
        co.map(() => A),
        [0, 1, 2].map((j) => co.map((g) => g[j])),
        { cap, stop: test },
      );
    } catch (e) {
      if (!(e instanceof Cap)) throw e;
      return { ok: null, why: capped(e.cap) };
    }
    if (ans)
      return { ok: true, terms: ans.map((i, j) => 'rst'[j] + '(x,y,z) = ' + term(C, A.ops, i, ['x', 'y', 'z'])) };
    return { ok: false, why: `The search is complete: no suitable terms exist among ${N0(C.size)} candidates.` };
  }
  // up to eight proper subalgebras and quotients, smallest first, one of each isomorphism type
  function smaller(A) {
    const out = [];
    const add = (S, w) => {
      if (S.n > 1 && S.n < A.n && out.length < 8 && !out.some(([X]) => X.n === S.n && guard(() => iso(X, S), false)))
        out.push([S, w]);
    };
    for (const s of guard(() => subs(A, 300), []))
      if (s.length > 1 && s.length < A.n && out.length < 5) add(subAlg(A, s), 'the subalgebra ' + setL(A, s));
    for (const { p } of principals(A)) if (nbl(p) > 1) add(quot(A, p), 'the quotient by ' + part(A, p));
    return out.sort((a, b) => a[0].n - b[0].n);
  }
  const PIX = (A, cap) => {
    const w = refute(A, 'pixley');
    return w ? { ok: false, why: w } : cond(A, 'pixley', 0, cap);
  };
  // ideals of types omitted by V(A) for idempotent A: V(A) omits a down-set of types iff S(A) does
  function idemTypes(A) {
    const m = new Map();
    for (const s of subs(A)) {
      if (s.length < 2) continue;
      const S = s.length === A.n ? A : subAlg(A, s);
      const L = cons(S),
        la = lattice(L, leqP),
        t = conTypes(S, L, la);
      if (!t.complete) throw new Cap(60000);
      for (const x of t.set) if (!m.has(x)) m.set(x, s);
    }
    return m;
  }
  const strip = (B) => ({ name: B.name, n: B.n, labels: B.labels, ops: B.ops });
  const TERMC = {
    maltsev: 'Maltsev term',
    majority: 'Majority term',
    minority: 'Minority term',
    pixley: 'Pixley term',
    nu: 'Near-unanimity term',
    edge: 'Edge term',
    wnu: 'Weak near-unanimity term',
    qwnu: 'Quasi weak near-unanimity term',
    taylor: 'Taylor term',
    weak3: 'Weak 3-edge term',
    semilattice: 'Semilattice term',
  };
  function latticeOut(A, L, lat, names) {
    return { N: lat.N, up: lat.up, rank: lat.rank, ji: lat.ji, mi: lat.mi, names };
  }

  // What a further operation does to the order of 𝔄, and the first basic law that it fails. Without an order: involutions and permutations.
  function orderLaws(A, o) {
    const n = A.n,
      R = range(n),
      f = o.t,
      r = [];
    if (!o.ar || o.ar > 2 || n < 2) return r;
    const L = n <= 128 ? lattOf(A) : null,
      w = (x) => (o.name === '′' || o.name === '⁻¹' ? x + o.name : infix(o.name) ? o.name + x : `${o.name}(${x})`),
      ww = o.name === '′' || o.name === '⁻¹' ? `(x${o.name})${o.name}` : w(w('x'));
    if (o.ar === 1) {
      if (R.every((x) => f[x] === x)) return ['the identity map'];
      const inv = R.every((x) => f[f[x]] === x),
        id = R.every((x) => f[f[x]] === f[x]);
      if (L) {
        const { J, M, le, lo, hi } = L,
          all = (g) => R.every((x) => R.every((y) => g(x, y)));
        if (R.every((x) => J[x * n + f[x]] === hi && M[x * n + f[x]] === lo)) {
          r.push('complement');
          if (inv) r.push(`${ww} = x`);
          if (all((x, y) => !le(x, y) || le(f[y], f[x]))) r.push('antitone');
          return r;
        }
        const add = all((x, y) => f[J[x * n + y]] === J[f[x] * n + f[y]]),
          mul = all((x, y) => f[M[x * n + y]] === M[f[x] * n + f[y]]),
          mon = add || mul || all((x, y) => !le(x, y) || le(f[x], f[y])),
          ant = !mon && all((x, y) => !le(x, y) || le(f[y], f[x]));
        if (new Set(f).size === 1) r.push('constant');
        if (f[lo] === lo) r.push(`${w(lab(A, lo))} = ${lab(A, lo)}`);
        if (f[hi] === hi) r.push(`${w(lab(A, hi))} = ${lab(A, hi)}`);
        if (add) r.push('additive');
        if (mul) r.push('multiplicative');
        if (mon && !add && !mul) r.push('monotone');
        if (ant) r.push('antitone');
        if (R.every((x) => le(x, f[x]))) r.push(`x ≤ ${w('x')}`);
        if (R.every((x) => le(f[x], x))) r.push(`${w('x')} ≤ x`);
        if (id) r.push(`${ww} = ${w('x')}`);
        if (inv) r.push(`${ww} = x`);
        if (!mon && !ant) r.push('not monotone');
        else if (mon && !add) r.push('not additive');
        return r;
      }
      if (inv) r.push(`${ww} = x`);
      else if (id) r.push(`${ww} = ${w('x')}`);
      else if (new Set(f).size === n) r.push('a permutation');
      return r;
    }
    if (!L || o === A.ops[L.j] || o === A.ops[L.m] || n > 64) return r;
    const { J, le, lo } = L,
      g = (x, y) => f[x * n + y],
      all = (h) => R.every((x) => R.every((y) => R.every((z) => h(x, y, z))));
    if (
      all(
        (x, y, z) => g(J[x * n + z], y) === J[g(x, y) * n + g(z, y)] && g(y, J[x * n + z]) === J[g(y, x) * n + g(y, z)],
      )
    )
      r.push('additive in each place');
    else if (all((x, y, z) => !le(x, z) || (le(g(x, y), g(z, y)) && le(g(y, x), g(y, z)))))
      r.push('monotone in each place');
    if (R.every((x) => g(x, lo) === lo && g(lo, x) === lo)) r.push(`${lab(A, lo)} in either place gives ${lab(A, lo)}`);
    return r;
  }

  const RUN = {
    // extends values on some elements to a homomorphism, by generating the graph inside 𝔄 × 𝔅
    hom(A, { B, vals }) {
      const title = `Homomorphism from 𝔄 to ${B.name}`;
      if (!similar(A, B))
        return {
          v: null,
          title,
          lines: ['The two algebras must have operations of the same arities, in the same order.'],
        };
      const L = (x) => lab(A, x),
        K = (y) => lab(B, y),
        n = A.n,
        G = [...new Map(vals.map(([x, y]) => [x * B.n + y, [x, y]])).values()],
        given = G.map(([x, y]) => `h(${L(x)}) = ${K(y)}`).join(', '),
        lines = [`Given: ${given || 'nothing'}.`];
      const C = closure([A, B], G, { cap: n * B.n + 1, quiet: false }),
        h = Array(n).fill(-1),
        by = Array(n).fill(-1),
        vs = G.map(([x]) => L(x));
      for (let i = 0; i < C.size; i++) {
        const [x, y] = C.at(i);
        if (h[x] >= 0 && h[x] !== y) {
          const s = (k) => term(C, A.ops, k, vs, 200),
            im = (k) =>
              term(
                C,
                B.ops,
                k,
                G.map(([, b]) => K(b)),
                200,
              );
          return {
            v: false,
            title,
            lines: [
              ...lines,
              G.length > 1 && C.from[i] < 0 && C.from[by[x]] < 0
                ? `h(${L(x)}) would have two values.`
                : `In 𝔄, ${s(by[x])} and ${s(i)} are the same element ${L(x)}. Their images ${im(by[x])} and ${im(i)} are ${K(h[x])} and ${K(y)}, which differ.`,
            ],
          };
        }
        if (h[x] < 0) {
          h[x] = y;
          by[x] = i;
        }
      }
      const D = range(n).filter((x) => h[x] >= 0);
      const tell = (g) => {
        const im = [...new Set(g)].sort((a, b) => a - b),
          inj = im.length === n,
          sur = im.length === B.n,
          ker = range(n).map((x) => g.indexOf(g[x]));
        lines.push(
          inj && sur
            ? 'It is an isomorphism.'
            : inj
              ? 'It is an embedding.'
              : sur
                ? 'It is onto.'
                : 'It is neither injective nor onto.',
        );
        lines.push(`Kernel: ${part(A, ker)}. Image: ${setL(B, im)}.`);
        return im;
      };
      if (D.length === n) {
        lines.push(D.length === G.length ? 'The given map is a homomorphism.' : 'It extends to 𝔄 in exactly one way.');
        const im = tell(h);
        return {
          v: true,
          title,
          lines,
          terms: [map(A, B, h)],
          ...(im.length < B.n && im.length ? { alg: subAlg(B, im, `Image of ${A.name}`) } : {}),
        };
      }
      lines.push(
        D.length ? `These values determine h on the subalgebra ${setL(A, D)}.` : 'These values determine nothing.',
      );
      let H;
      try {
        H = homs(A, B, { accept: (g) => D.every((x) => g[x] === h[x]) });
      } catch (e) {
        if (!(e instanceof Cap)) throw e;
        return {
          v: null,
          title,
          lines: [...lines, 'There are too many maps to look through for an extension to all of 𝔄.'],
        };
      }
      if (!H.length) {
        lines.push('No homomorphism from the whole of 𝔄 agrees with them there.');
        return { v: false, title, lines };
      }
      lines.push(
        `${H.length === 1 ? 'Exactly one homomorphism' : `${H.length} homomorphisms`} from the whole of 𝔄 agree${H.length === 1 ? 's' : ''} with them there.`,
      );
      if (H.length === 1) tell(H[0]);
      return {
        v: true,
        title,
        lines,
        terms: H.slice(0, 100).map((g) => map(A, B, g)),
        more: Math.max(0, H.length - 100),
      };
    },
    overview(A) {
      const o = {
        n: A.n,
        sig: sig(A),
        idem: idem(A),
        gens: genset(A).map((x) => lab(A, x)),
        ops: A.ops.map((p) => {
          const n = A.n,
            r = [];
          if (p.ar === 2) {
            let c = true,
              a = true;
            for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) if (p.t[x * n + y] !== p.t[y * n + x]) c = false;
            for (let x = 0; x < n && a; x++)
              for (let y = 0; y < n && a; y++)
                for (let z = 0; z < n; z++)
                  if (p.t[p.t[x * n + y] * n + z] !== p.t[x * n + p.t[y * n + z]]) {
                    a = false;
                    break;
                  }
            if (c) r.push('commutative');
            if (a) r.push('associative');
          }
          if (p.ar > 1) {
            let i = true;
            for (let x = 0; x < n; x++) {
              let q = 0;
              for (let j = 0; j < p.ar; j++) q = q * n + x;
              if (p.t[q] !== x) i = false;
            }
            if (i) r.push('idempotent');
          }
          if (!p.ar) r.push('constant');
          r.push(...orderLaws(A, p));
          return { name: p.name, ar: p.ar, is: r };
        }),
      };
      const Ss = guard(() => subs(A)),
        L = guard(() => cons(A));
      o.subs = Ss && Ss.length;
      o.cons = L && L.length;
      if (L) {
        const la = L.length <= 600 ? lattice(L, leqP) : null;
        o.simple = A.n > 1 && L.length === 2;
        o.si = isSI(A);
        if (la) {
          o.dist = la.distributive;
          o.mod = la.modular;
          o.perm = permLevel(L);
          const t = conTypes(A, L, la);
          o.types = t.set;
          o.typesAll = t.complete;
        }
        const one = Array(A.n).fill(0);
        const c = A.n > 1 ? guard(() => commutator(A, one, one, 30000)) : null;
        if (c && nbl(c) === 1 && A.n > 1) {
          o.abelian = false;
          o.nil = o.sol = 0;
          o.com = part(A, c);
        } else if (c) {
          o.abelian = nbl(c) === A.n;
          let g = c,
            k = 1,
            cut = false;
          while (nbl(g) < A.n) {
            const h = guard(() => commutator(A, one, g, 30000));
            if (!h) {
              cut = true;
              break;
            }
            if (eqP(h, g)) break;
            g = h;
            k++;
          }
          o.nil = cut ? null : nbl(g) === A.n ? k : 0;
          let d = c,
            m = 1;
          cut = false;
          while (nbl(d) < A.n) {
            const h = guard(() => commutator(A, d, d, 30000));
            if (!h) {
              cut = true;
              break;
            }
            if (eqP(h, d)) break;
            d = h;
            m++;
          }
          o.sol = cut ? null : nbl(d) === A.n ? m : 0;
          o.com = part(A, c);
        }
      }
      o.aut = guard(() => homs(A, A, { inj: true, cap: 3e5 }).length);
      if (Ss && Ss.length <= 400) {
        const c = guard(() => cepFail(A, { S: Ss, cap: 800 }), undefined);
        o.cep = c === undefined ? null : !c;
        if (c)
          o.cepWhy = `On the subalgebra ${setL(A, c.s)}, the congruence with block${c.th.filter((b) => b.length > 1).length > 1 ? 's' : ''} ${c.th
            .filter((b) => b.length > 1)
            .map((b) => setL(A, b))
            .join(' ')} does not extend: in 𝔄 it also identifies ${lab(A, c.x)} with ${lab(A, c.y)}.`;
      }
      return o;
    },
    con(A) {
      const L = cons(A),
        la = lattice(L, leqP),
        big = L.length > 250,
        ty = big ? null : conTypes(A, L, la),
        pr = new Map(principals(A).map((x) => [x.p.join(), x.pair]));
      return {
        lat: latticeOut(
          A,
          L,
          la,
          L.map((p, i) => part(A, p)),
        ),
        parts: L,
        pair: L.map((p) => {
          const q = pr.get(p.join());
          return q ? q.map((x) => lab(A, x)) : null;
        }),
        cov: ty ? ty.cov : null,
        types: ty ? ty.set : null,
        complete: ty ? ty.complete : false,
        dist: la.distributive,
        mod: la.modular,
        height: la.height,
      };
    },
    sub(A) {
      const S = subs(A),
        cv = S.length <= 600,
        la = cv
          ? lattice(S, (a, b) => {
              const s = new Set(b);
              return a.every((x) => s.has(x));
            })
          : null;
      return {
        lat: la
          ? latticeOut(
              A,
              S,
              la,
              S.map((s) => setL(A, s)),
            )
          : null,
        sets: S,
        names: S.map((s) => setL(A, s)),
        dist: la && la.distributive,
        mod: la && la.modular,
        gens: genset(A).map((x) => lab(A, x)),
      };
    },
    comm(A, { a, b }) {
      const c = commutator(A, a, b, 200000);
      return { p: c, name: part(A, c) };
    },

    term(A, { id, k, cap }) {
      const kk = ['nu', 'edge', 'wnu', 'qwnu'].includes(id),
        head = (kk ? k + '-ary '.replace('ary', id === 'edge' ? '' : 'ary') : '') + TERMC[id];
      const title = id === 'edge' ? `${k}-edge term` : kk ? `${k}-ary ${TERMC[id].toLowerCase()}` : TERMC[id];
      if (A.n === 1) return { v: true, title, lines: ['Every projection works in a one-element algebra.'] };
      const w = refute(A, id);
      if (w) return { v: false, title, lines: [COND[id](k).id, w] };
      const sm = smaller(A);
      for (const [S, w] of sm) {
        const q = cond(S, id, k, Math.min(cap, 3000));
        if (q.ok === false) return { v: false, title, lines: [COND[id](k).id, `It already fails in ${w}. ${q.why}`] };
      }
      const cheap = ['taylor', 'weak3', 'wnu', 'qwnu', 'semilattice'].includes(id);
      let r = cond(A, id, k, cheap ? Math.min(cap, 3000) : cap);
      if (
        r.ok === null &&
        (id === 'taylor' || id === 'weak3') &&
        (cond(A, 'maltsev', 0, Math.max(3000, cap)).ok || hasMaj(A))
      )
        return {
          v: true,
          title,
          lines: [
            COND[id](k).id,
            'It exists: 𝔄 has a Maltsev or a majority term, so V(𝔄) omits type 1, and that is equivalent (Kearnes, Marković and McKenzie).',
          ],
        };
      if (r.ok === null && (id === 'wnu' || id === 'qwnu') && hasMaj(A))
        return {
          v: true,
          title,
          lines: [
            COND[id](k).id,
            'It exists: a majority term yields near-unanimity terms of every larger arity, and those satisfy this condition.',
          ],
        };
      if (r.ok === null && id === 'edge' && ((k >= 3 && hasMaj(A)) || cond(A, 'maltsev', 0, Math.max(3000, cap)).ok))
        return {
          v: true,
          title,
          lines: [
            COND[id](k).id,
            'It exists: a Maltsev term is a 2-edge term, a majority term gives a 3-edge term, and an edge term gives edge terms of every larger arity (Berman, Idziak, Marković, McKenzie, Valeriote and Willard).',
          ],
        };
      if (r.ok === null && cheap && cap > 3000) r = cond(A, id, k, cap);
      return {
        v: r.ok,
        title,
        lines: [r.s.id, ...(r.ok === null ? [capped(r.cap)] : r.why ? [r.why] : [])],
        terms: r.term ? [r.term] : [],
      };
    },
    path(A, { id, cap }) {
      const P = PATH[id],
        title = id === 'sd' ? P.title : P.title,
        V = 'V(𝔄)';
      if (A.n === 1) return { v: true, title, lines: ['Trivial variety.'] };
      const w = refute(A, id);
      if (w) return { v: false, title, lines: [w] };
      let known = null,
        how = '';
      if (idem(A) && A.n <= 9) {
        if (id === 'cm' || id === 'cd') {
          const q = idemCM(A);
          if (q)
            return {
              v: false,
              title,
              lines: [
                `𝔄 is idempotent, so the local test of Freese and Valeriote decides it. It fails in the subalgebra of 𝔄² generated by (${lab(A, q[0])},${lab(A, q[1])}), (${lab(A, q[0])},${lab(A, q[3])}), (${lab(A, q[2])},${lab(A, q[1])}), (${lab(A, q[2])},${lab(A, q[3])}), whose congruence lattice is not modular.`,
              ],
            };
          if (id === 'cd') {
            const s = idemSD(A, true);
            if (s)
              return {
                v: false,
                title,
                lines: [
                  `𝔄 is idempotent, and the local test fails at the pair ${lab(A, s[0])}, ${lab(A, s[1])}: V(𝔄) is not congruence meet-semidistributive.`,
                ],
              };
          }
          known = true;
        }
        if (id === 'sd') {
          const s = idemSD(A, false);
          if (s)
            return {
              v: false,
              title,
              lines: [
                `𝔄 is idempotent, and the local test of Freese and Valeriote fails at the pair ${lab(A, s[0])}, ${lab(A, s[1])}.`,
              ],
            };
          known = true;
        }
        if (id === 'perm') {
          const t = idemTypes(A);
          for (const x of [1, 4, 5])
            if (t.has(x))
              return {
                v: false,
                title,
                lines: [
                  `Type ${x} occurs in the subalgebra ${setL(A, t.get(x))}. A locally finite variety is n-permutable for some n only when types 1, 4 and 5 are omitted.`,
                ],
              };
          let lv = null;
          for (let k = 2; k <= 5 && A.n <= 5; k++) {
            tick(k);
            if (!idemPerm(A, k)) {
              lv = k;
              break;
            }
          }
          known = true;
          how = lv
            ? `V(𝔄) is ${lv}-permutable${lv > 2 ? ` and not ${lv - 1}-permutable` : ''}, by the local test of Valeriote and Willard.`
            : 'Types 1, 4 and 5 are omitted, so some n exists.';
        }
      }
      const mal = id === 'perm' ? cond(A, 'maltsev', 0, Math.max(3000, cap)) : null;
      if (mal && mal.ok)
        return {
          v: true,
          title,
          lines: [
            'V(𝔄) is 2-permutable: 𝔄 has a Maltsev term.' +
              (mal.term ? '' : ' The term itself was not found within the limit.'),
          ],
          terms: mal.term ? [mal.term] : [],
        };
      let r = paths(A, id, Math.min(cap, 2000));
      if (r.ok === null && !known) {
        if (id !== 'perm' && hasMaj(A))
          return {
            v: true,
            title,
            lines: [
              '𝔄 has a majority term, and that makes V(𝔄) congruence distributive' +
                (id === 'cd' ? '.' : ', which is stronger.'),
            ],
            terms: cond(A, 'majority', 0, 3000).term ? [cond(A, 'majority', 0, 3000).term] : [],
          };
        if (id === 'cm') {
          const m = cond(A, 'maltsev', 0, Math.max(3000, cap));
          if (m.ok)
            return {
              v: true,
              title,
              lines: ['𝔄 has a Maltsev term, so V(𝔄) is 2-permutable and hence congruence modular.'],
              terms: m.term ? [m.term] : [],
            };
        }
      }
      if (r.ok === null && cap > 2000) r = paths(A, id, cap);
      if (r.ok === null)
        return known
          ? {
              v: true,
              title,
              lines: [
                how || '𝔄 is idempotent, so the local test of Freese and Valeriote decides it: it holds.',
                `The search for the terms themselves stopped at ${N0(r.cap)} elements.`,
              ],
            }
          : { v: null, title, lines: [capped(r.cap)] };
      if (!r.ok) return { v: false, title, lines: [r.why] };
      const m = r.terms.length,
        L = [];
      const nm = (i, l) => `${l}${sub(i)}(x,y,z) = `;
      let terms;
      if (id === 'perm') {
        L.push(
          how ||
            `V(𝔄) is ${m - 1}-permutable${m === 3 ? '' : r.exact ? `, and not ${m - 2}-permutable` : '; a smaller n was not ruled out'}.`,
        );
        L.push(`${P.names}: p₀ = x, p${sub(m - 1)} = z, and pᵢ(x,x,y) = pᵢ₊₁(x,y,y).`);
        terms = r.terms.map((t, i) => nm(i, 'p') + t);
      } else if (id === 'cm') {
        L.push(
          `${P.names}: q₀ = x, qᵢ(x,y,x) = x, neighbouring q agree at (x,y,y) or at (x,x,y), the last q agrees with p at (x,y,y), and p(x,x,y) = y.`,
        );
        terms = r.terms.map((t, i) => (i === m - 1 ? 'p(x,y,z) = ' : nm(i, 'q')) + t);
      } else {
        L.push(`${P.names}: d₀ = x, d${sub(m - 1)} = z; ${P.ids}.`);
        terms = r.terms.map((t, i) => nm(i, 'd') + t);
      }
      return { v: true, title, lines: L, terms };
    },
    sdmeet(A, { cap }) {
      const title = 'Congruence meet-semidistributive';
      if (A.n === 1) return { v: true, title, lines: ['Trivial variety.'] };
      const w = refute(A, 'sdmeet');
      if (w) return { v: false, title, lines: [w] };
      let sure = false;
      if (idem(A) && A.n <= 9) {
        const s = idemSD(A, true);
        if (s)
          return {
            v: false,
            title,
            lines: [
              `𝔄 is idempotent, and the local test of Freese and Valeriote fails at the pair ${lab(A, s[0])}, ${lab(A, s[1])}.`,
            ],
          };
        sure = true;
      }
      let r = sdMeet(A, Math.min(cap, 2000));
      if (r.ok === null && !sure && hasMaj(A))
        return {
          v: true,
          title,
          lines: ['𝔄 has a majority term, so V(𝔄) is congruence distributive, which is stronger.'],
        };
      if (r.ok === null && cap > 2000) r = sdMeet(A, cap);
      if (r.ok === null && sure)
        return {
          v: true,
          title,
          lines: [
            '𝔄 is idempotent, so the local test of Freese and Valeriote decides it: it holds.',
            'The search for the terms themselves hit the limit.',
          ],
        };
      return {
        v: r.ok,
        title,
        lines: r.ok
          ? [
              'Idempotent terms with r(x,x,y) = r(x,y,x) = t(x,y,x) = t(y,x,x) = s(x,x,y) = s(x,y,x) = s(y,x,x) and r(y,x,x) = t(y,y,x). No module has such terms.',
            ]
          : [r.why],
        terms: r.terms,
      };
    },
    diff(A, { cap }) {
      const title = 'Difference term',
        id = 't(x,x,y) = y, and t(x,y,y) is [θ,θ]-related to x for θ = Cg(x,y)';
      const w = refute(A, 'difference');
      if (w) return { v: false, title, lines: [id, w] };
      const q = Math.min(cap, 3000);
      const nt = RUN.sdmeet(A, { cap: q });
      if (nt.v)
        return {
          v: true,
          title,
          lines: [
            id,
            'V(𝔄) is congruence meet-semidistributive, so [θ,θ] = θ for every congruence and the third projection works.',
          ],
          terms: ['t(x,y,z) = z'],
        };
      const m = cond(A, 'maltsev', 0, q);
      if (m.ok)
        return {
          v: true,
          title,
          lines: [
            id,
            'A Maltsev term is a difference term.' + (m.term ? '' : ' It exists, but was not found within the limit.'),
          ],
          terms: m.term ? [m.term] : [],
        };
      let r;
      try {
        r = diffTerm(A, cap);
      } catch (e) {
        if (!(e instanceof Cap)) throw e;
        r = {
          ok: null,
          why: 'Undecided: the commutator in the free algebra on two generators was too large to compute.',
        };
      }
      if (r.ok === null) {
        const g = RUN.path(A, { id: 'cm', cap });
        if (g.v)
          return {
            v: true,
            title,
            lines: [id, 'V(𝔄) is congruence modular, and every congruence modular variety has one.'],
          };
      }
      return { v: r.ok, title, lines: [id, ...(r.why ? [r.why] : [])], terms: r.term ? [r.term] : [] };
    },
    cyclic(A, { k }) {
      const title = `Cyclic term of arity ${k}`,
        id = 't(x,…,x) = x and t(x₁,x₂,…,xₖ) = t(x₂,…,xₖ,x₁)';
      if (!idem(A))
        return {
          v: 'na',
          title,
          lines: [id, 'This test applies to idempotent algebras only, and 𝔄 is not idempotent.'],
        };
      if (A.n ** k > 2e5) return { v: null, title, lines: ['Too large for this arity.'] };
      const v = idemCyclic(A, k);
      return {
        v: !v,
        title,
        lines: [
          id,
          v
            ? `The subalgebra of 𝔄^${k} generated by the cyclic shifts of (${v.map((x) => lab(A, x)).join(',')}) contains no constant tuple.`
            : '𝔄 is idempotent, and every cyclic orbit generates a constant tuple.',
        ],
      };
    },
    types(A) {
      const title = 'Types omitted by V(𝔄)';
      if (!idem(A)) {
        const m = typesNear(A);
        return {
          v: undefined,
          title,
          lines: [
            `Found: ${
              [...m]
                .sort()
                .map(([t, w]) => `type ${t} in ${w}`)
                .join('; ') || 'none'
            }.`,
            '𝔄 is not idempotent, so its subalgebras do not settle which types V(𝔄) omits.',
          ],
        };
      }
      const m = idemTypes(A),
        id = [[1], [1, 2], [1, 5], [1, 2, 5], [1, 4, 5], [1, 2, 4, 5]].filter((I) => I.every((t) => !m.has(t)));
      const say = {
        1: 'it has a Taylor term',
        '1,2': 'it is congruence meet-semidistributive',
        '1,5': 'it satisfies a nontrivial congruence identity',
        '1,2,5': 'it is congruence semidistributive',
        '1,4,5': 'it is n-permutable for some n',
        '1,2,4,5': 'it is n-permutable and congruence semidistributive',
      };
      return {
        v: undefined,
        title,
        lines: [
          `Types in subalgebras of 𝔄: ${[...m.keys()].sort().join(', ') || 'none'}.`,
          ...(id.length
            ? id.map((I) => `V(𝔄) omits ${I.join(', ')}: ${say[I.join()]}.`)
            : ['V(𝔄) admits type 1, so it has no Taylor term.']),
        ],
      };
    },

    free(A, { k, cap }) {
      const title = `Free algebra on ${k} generator${k > 1 ? 's' : ''} in V(𝔄)`;
      let F;
      try {
        F = free(A, k, cap);
      } catch (e) {
        if (!(e instanceof Cap)) throw e;
        return {
          v: null,
          title,
          lines: [`It has ${e.late ? 'at least' : 'more than'} ${N0(e.cap)} elements; the search stopped there.`],
        };
      }
      const vs = vars(k),
        C = F.C,
        T = range(Math.min(C.size, 300)).map((i) => term(C, A.ops, i, vs, 200));
      const small = C.size <= 200 && A.ops.every((o) => C.size ** o.ar <= 3e5);
      return {
        v: undefined,
        title,
        lines: [`${N0(C.size)} element${C.size === 1 ? '' : 's'}, found as a subalgebra of 𝔄^${F.V.length}.`],
        terms: T,
        more: C.size > 300 ? C.size - 300 : 0,
        gens: k,
        alg: small ? { ...strip(closureAlg(A, C, `F(${k}) ${A.name}`)), labels: C.size <= 60 ? T : undefined } : null,
      };
    },
    inV(A, { B, cap }) {
      const title = `${B.name} in V(𝔄)`;
      if (!similar(A, B))
        return {
          v: null,
          title,
          lines: ['The two algebras must have operations of the same arities, in the same order.'],
        };
      const g = genset(B),
        k = g.length,
        vs = vars(k);
      const hs = guard(() => siMembers(A)),
        CB = guard(() => cons(B, 600));
      let miss = null;
      if (hs && CB) {
        const lb = lattice(CB, leqP);
        for (const m of lb.mi) {
          const Q = quot(B, CB[m]);
          if (!hs.some((D) => iso(D, Q))) {
            miss = Q;
            break;
          }
        }
        if (B.n === 1 || !miss)
          return {
            v: true,
            title,
            lines: [
              `Every subdirectly irreducible quotient of ${B.name} is isomorphic to a member of HS(𝔄), so ${B.name} lies in SPHS(𝔄).`,
            ],
          };
      }
      const bySI = () => {
        if (!miss) return null;
        const cd = RUN.path(A, { id: 'cd', cap });
        return cd.v
          ? {
              v: false,
              title,
              lines: [
                `${B.name} has a subdirectly irreducible quotient with ${miss.n} elements that is not in HS(𝔄). V(𝔄) is congruence distributive, so by Jónsson’s Lemma ${B.name} is not in it. The search for a failing equation stopped at the limit.`,
              ],
            }
          : null;
      };
      if (A.n ** k > 4000)
        return bySI() || { v: null, title, lines: [`${B.name} needs ${k} generators, which is too many here.`] };
      const V = thin(A, k),
        w = V.length,
        seen = new Map();
      let clash = null;
      let C;
      try {
        C = closure(
          [...V.map(() => A), B],
          range(k).map((j) => [...V.map((v) => v[j]), g[j]]),
          {
            cap,
            stop: (i, D, K) => {
              let s = '';
              for (let c = 0; c < w; c++) s += String.fromCharCode(D[i * K + c] + 48);
              const b = D[i * K + w];
              if (seen.has(s)) {
                const [j, x] = seen.get(s);
                if (x !== b) {
                  clash = [j, i];
                  return true;
                }
              } else seen.set(s, [i, b]);
              return false;
            },
          },
        );
      } catch (e) {
        if (!(e instanceof Cap)) throw e;
        return bySI() || { v: null, title, lines: [capped(e.cap)] };
      }
      if (clash)
        return {
          v: false,
          title,
          lines: [
            'This equation holds in 𝔄 and fails in ' +
              B.name +
              (k ? ` at ${vs.map((v, i) => v + ' = ' + lab(B, g[i])).join(', ')}` : '') +
              '.',
          ],
          terms: [term(C, A.ops, clash[0], vs) + ' = ' + term(C, A.ops, clash[1], vs)],
        };
      return {
        v: true,
        title,
        lines: [
          `${B.name} is a quotient of the free algebra on ${k} generator${k === 1 ? '' : 's'}, which has ${N0(C.size)} elements.`,
        ],
      };
    },
    inQ(A, { B }) {
      const title = `${B.name} in SP(𝔄), the quasivariety of 𝔄`;
      if (!similar(A, B))
        return {
          v: null,
          title,
          lines: ['The two algebras must have operations of the same arities, in the same order.'],
        };
      const H = homs(B, A),
        s = separate(B, H);
      if (s)
        return {
          v: false,
          title,
          lines: [
            `${H.length} homomorphism${H.length === 1 ? '' : 's'} from ${B.name} to 𝔄. None separates ${lab(B, s[0])} from ${lab(B, s[1])}.`,
          ],
        };
      const use = [];
      for (let a = 0; a < B.n; a++)
        for (let b = a + 1; b < B.n; b++) if (!use.some((h) => h[a] !== h[b])) use.push(H.find((h) => h[a] !== h[b]));
      return {
        v: true,
        title,
        lines: [
          use.length === 1
            ? `One homomorphism separates the elements of ${B.name}, so it embeds in 𝔄.`
            : use.length
              ? `${use.length} homomorphisms together separate the elements of ${B.name}.`
              : `${B.name} has one element.`,
        ],
        terms: use.map((h) => map(B, A, h)),
      };
    },
    qcrit(A) {
      const H = homs(A, A).filter((h) => new Set(h).size < A.n),
        s = separate(A, H),
        title = 'Quasicritical';
      return {
        v: !!s,
        title,
        lines: [
          s
            ? `No homomorphism from 𝔄 to a proper subalgebra separates ${lab(A, s[0])} from ${lab(A, s[1])}.`
            : '𝔄 lies in the quasivariety generated by its proper subalgebras.',
        ],
      };
    },
    homs(A, { B }) {
      const title = `Homomorphisms from 𝔄 to ${B.name}`;
      if (!similar(A, B))
        return {
          v: null,
          title,
          lines: ['The two algebras must have operations of the same arities, in the same order.'],
        };
      const H = homs(A, B),
        inj = H.filter((h) => new Set(h).size === A.n).length,
        sur = H.filter((h) => new Set(h).size === B.n).length;
      return {
        v: undefined,
        title,
        lines: [
          `${H.length} in all: ${inj} injective, ${sur} surjective${inj && A.n === B.n ? '. The algebras are isomorphic' : ''}.`,
        ],
        terms: H.slice(0, 100).map((h) => map(A, B, h)),
        more: Math.max(0, H.length - 100),
      };
    },
    primal(A, { cap }) {
      const title = 'Primal';
      const s = subs(A).filter((s) => s.length && s.length < A.n),
        lines = [];
      if (A.n < 2) return { v: null, title, lines: ['Only algebras with at least two elements can be primal.'] };
      const p = PIX(A, cap);
      const simp = isSimple(A),
        hs = subs(A).every((S) => S.length < 2 || isSimple(S.length === A.n ? A : subAlg(A, S)));
      const au = homs(A, A, { inj: true }).length;
      if (!simp) lines.push('𝔄 is not simple.');
      if (s.length) lines.push(`𝔄 has the proper subalgebra ${setL(A, s[0])}.`);
      if (au > 1) lines.push(`𝔄 has ${au} automorphisms.`);
      if (p.ok === false) lines.push('V(𝔄) has no Pixley term. ' + (p.why || ''));
      const no = !simp || s.length || au > 1;
      if (p.ok === null && !no) lines.push('Whether a Pixley term exists is undecided at this limit.');
      const q = p.ok && hs;
      const v = !simp || s.length || au > 1 || p.ok === false ? false : p.ok;
      if (!v && q) lines.push('𝔄 is quasiprimal: it has a Pixley term and every subalgebra is simple.');
      if (v)
        lines.push(
          '𝔄 is simple and rigid, has no proper subalgebra, and has a Pixley term. By the Foster–Pixley theorem every function on it is a term operation.',
        );
      return { v, title, lines, terms: p.term ? [p.term] : [] };
    },
    clone(A, { B, cap }) {
      const title = `Operations of ${B.name} as terms of 𝔄`;
      if (A.n !== B.n) return { v: 'na', title, lines: ['The two algebras must have the same number of elements.'] };
      const terms = [];
      let v = true;
      const lines = [];
      for (const o of B.ops) {
        const m = Math.max(1, o.ar),
          V = valuations(A.n, m);
        if (V.length > 1300) return { v: null, title, lines: [`${o.name} has too many arguments.`] };
        const vs = vars(m),
          tg = V.map((x) => (o.ar ? ev(B, o, x) : o.t[0])),
          pg = range(m).map((j) => V.map((x) => x[j]));
        const pf = pairFail(A, pg, tg);
        if (pf) {
          v = false;
          lines.push(
            `${o.name} is not a term operation of 𝔄: no term takes ${pf.map((u) => `(${u.g.map((x) => lab(A, x)).join(',')}) to ${lab(A, u.t)}`).join(' and ')}.`,
          );
          continue;
        }
        try {
          const C = closure(
            V.map(() => A),
            range(m).map((j) => V.map((x) => x[j])),
            {
              cap,
              pure: true,
              stop: (i, D, k) => {
                for (let c = 0; c < k; c++) if (D[i * k + c] !== tg[c]) return false;
                return true;
              },
            },
          );
          if (C.hit < 0) {
            v = false;
            lines.push(`${o.name} is not a term operation of 𝔄.`);
          } else terms.push(`${o.ar ? `${o.name}(${vs.join(',')})` : o.name} = ${term(C, A.ops, C.hit, vs)}`);
        } catch (e) {
          if (!(e instanceof Cap)) throw e;
          if (pf === null && hasMaj(A)) {
            lines.push(
              `${o.name} is a term operation by the Baker–Pixley theorem; the term itself was not found within the limit.`,
            );
            continue;
          }
          if (v) v = null;
          lines.push(`${o.name}: ${capped(e.cap)}`);
        }
      }
      if (v) lines.push('Every one is a term operation.');
      return { v, title, lines, terms };
    },
    subpower(A, { gens, target, cap }) {
      const k = gens[0].length,
        title = `Subalgebra of 𝔄^${k}`;
      let C;
      const vs = range(gens.length).map((i) => 'g' + (i + 1));
      try {
        C = closure(Array(k).fill(A), gens, {
          cap,
          pure: true,
          stop: target
            ? (i, D) => {
                for (let c = 0; c < k; c++) if (D[i * k + c] !== target[c]) return false;
                return true;
              }
            : null,
        });
      } catch (e) {
        if (!(e instanceof Cap)) throw e;
        return { v: null, title, lines: [capped(e.cap)] };
      }
      const tu = (v) => '(' + v.map((x) => lab(A, x)).join(',') + ')';
      if (target)
        return C.hit >= 0
          ? {
              v: true,
              title: `${tu(target)} is generated`,
              lines: [],
              terms: [tu(target) + ' = ' + term(C, A.ops, C.hit, vs)],
            }
          : {
              v: false,
              title: `${tu(target)} is not generated`,
              lines: [`The generated subalgebra has ${N0(C.size)} elements.`],
            };
      const small = C.size <= 200 && A.ops.every((o) => C.size ** o.ar <= 3e5);
      return {
        v: undefined,
        title,
        lines: [`${N0(C.size)} elements from ${gens.length} generator${gens.length === 1 ? '' : 's'}.`],
        terms: range(Math.min(C.size, 200)).map((i) => tu(C.at(i)) + ' = ' + term(C, A.ops, i, vs, 200)),
        more: Math.max(0, C.size - 200),
        alg: small
          ? { ...strip(closureAlg(A, C, `Sub(${A.name}^${k})`)), labels: range(C.size).map((i) => tu(C.at(i))) }
          : null,
      };
    },
    eq(A, { src }) {
      const r = holds(A, src);
      return {
        v: r.ok,
        title: src,
        lines: [
          r.ok
            ? 'It holds for all values.'
            : `At ${Object.entries(r.e)
                .map(([v, x]) => v + ' = ' + lab(A, x))
                .join(', ')} the left side is ${lab(A, r.a)} and the right side is ${lab(A, r.b)}.`,
        ],
      };
    },
    si(A, { cap }) {
      const cd = RUN.path(A, { id: 'cd', cap }),
        S = siMembers(A);
      return {
        v: undefined,
        title: 'Subdirectly irreducibles in HS(𝔄)',
        lines: [
          `${S.length} up to isomorphism.`,
          cd.v
            ? 'V(𝔄) is congruence distributive, so by Jónsson’s Lemma these are all its nontrivial subdirectly irreducible members.'
            : cd.v === false
              ? 'V(𝔄) is not congruence distributive, so it may have others.'
              : 'Congruence distributivity is undecided at this limit, so there may be others.',
        ],
        algs: S.map((D, i) => ({ ...strip(D), name: `${A.name} SI${lown(i + 1)}` })),
      };
    },
    vcep(A, { cap }) {
      const title = 'CEP and AP of V(𝔄)',
        cd = RUN.path(A, { id: 'cd', cap });
      if (affinev(A, cap))
        return {
          v: true,
          v2: true,
          title,
          two: ['CEP', 'AP'],
          lines: [
            AFF,
            'A congruence of a subalgebra is given by a submodule, so it extends, and V(𝔄) has the CEP.',
            'With a common element as zero, the pushout of modules is a strong amalgam, so V(𝔄) has the AP.',
            AREF,
          ],
        };
      if (!cd.v) {
        const own = guard(() => cepFail(A)),
          kf = !own && malv(A, cap) ? kissFail(A) : null;
        if (kf)
          return {
            v: false,
            title,
            lines: [
              `With the CEP, [1,1] in 𝔄 would restrict to [1,1] in every subalgebra. It does not for ${setL(A, kf.s)}, so the CEP fails in the square of 𝔄.`,
              'V(𝔄) is not congruence distributive, so the AP is not decided here.',
              'C. Bergman, Exercise 7.52.7 (Kiss)',
            ],
          };
        return {
          v: own ? false : null,
          title,
          lines: [
            own
              ? `𝔄 itself fails the CEP on the subalgebra ${setL(A, own.s)}, so V(𝔄) does too. ${cd.v === false ? 'V(𝔄) is not congruence distributive, so the AP is not decided here.' : ''}`
              : cd.v === false
                ? 'V(𝔄) is not congruence distributive. The method used here needs that.'
                : 'Congruence distributivity is undecided at this limit, and the method needs it.',
          ],
        };
      }
      const V = variety(A),
        L = [
          `${V.si.length} nontrivial subdirectly irreducible member${V.si.length === 1 ? '' : 's'}, with ${V.si.map((x) => x.n).join(', ') || 'no'} elements.`,
        ];
      if (V.cepBad)
        L.push(
          `The CEP fails in the ${V.cepBad.D.n}-element one, on its subalgebra ${setL(V.cepBad.D, V.cepBad.c.s)}.`,
        );
      else L.push('Each of them has the CEP, so V(𝔄) has it.');
      const out = { v: V.cep, v2: V.ap, title, lines: L, two: ['CEP', 'AP'] };
      if (V.cepBad)
        L.push('A finitely generated congruence distributive variety with the AP has the CEP, so the AP fails too.');
      else if (V.ap)
        L.push(
          `They are closed under subalgebras, and all ${N0(V.tested)} V-formations pass the one-sided test, so the AP holds.`,
        );
      else if (V.ap === null)
        L.push(
          `No failing V-formation among ${N0(V.tested)}, but they are not closed under subalgebras, so the AP is undecided.`,
        );
      else {
        const b = V.bad;
        L.push(
          `The AP fails: the V-formation below, from ${b.A.n} elements to ${b.B.n} and ${b.C.n}, has no amalgam in V(𝔄).`,
        );
        out.terms = ['𝔅₀ → 𝔅₁: ' + map(b.A, b.B, b.p), '𝔅₀ → 𝔅₂: ' + map(b.A, b.C, b.q)];
        out.algs = [
          { ...strip(b.A), name: '𝔅₀' },
          { ...strip(b.B), name: '𝔅₁' },
          { ...strip(b.C), name: '𝔅₂' },
        ];
      }
      return out;
    },
    vform(A, { B, C, S }) {
      const R = subAlg(B, S);
      return { E: homs(R, C, { inj: true }).map((q) => ({ q, s: map(R, C, q) })) };
    },
    amalg(A, { B, C, S, q, cap }) {
      const title = 'Amalgam in V(𝔄)',
        who = `𝔅₁ = ${B.name}, 𝔅₂ = ${C.name}, common part ${setL(B, S)}, embedded by ${map(subAlg(B, S), C, q)}.`;
      if (!similar(A, B) || !similar(A, C))
        return {
          v: 'na',
          title,
          lines: ['All three algebras must have operations of the same arities, in the same order.'],
        };
      const cd = RUN.path(A, { id: 'cd', cap });
      if (!cd.v)
        return {
          v: null,
          title,
          lines: [
            cd.v === false
              ? 'V(𝔄) is not congruence distributive, and the method needs that.'
              : 'Congruence distributivity of V(𝔄) is undecided at this limit, and the method needs it.',
          ],
        };
      const si = siMembers(A);
      for (const [X, xn] of [
        [B, '𝔅₁'],
        [C, '𝔅₂'],
      ]) {
        const H = si.flatMap((D) => homs(X, D));
        const s = separate(X, H);
        if (s)
          return {
            v: 'na',
            title,
            lines: [
              who,
              `${xn} is not in V(𝔄): no homomorphism to a subdirectly irreducible member separates ${lab(X, s[0])} from ${lab(X, s[1])}.`,
            ],
          };
      }
      const r = amalgam(si, B, C, S, q);
      if (!r.ok) {
        const f = r.fail,
          X = f[0] === 'u' ? B : C;
        return {
          v: false,
          title,
          lines: [
            who,
            `No pair of homomorphisms into a subdirectly irreducible member that agrees on the common part separates ${lab(X, f[1])} from ${lab(X, f[3])} in ${f[0] === 'u' ? '𝔅₁' : '𝔅₂'}. So there is no amalgam in V(𝔄), of any size.`,
          ],
        };
      }
      const L = [
        who,
        `They embed over the common part in a product of ${r.use.length} subdirectly irreducible member${r.use.length === 1 ? '' : 's'}, with ${r.use.map((m) => si[m.di].n).join(' × ')} elements.`,
      ];
      L.push(
        r.strong
          ? `A strong amalgam exists as well, in a product of ${r.suse.length}.`
          : `No amalgam is strong: ${lab(B, r.sfail[1])} in 𝔅₁ and ${lab(C, r.sfail[3])} in 𝔅₂ are identified in every one.`,
      );
      return {
        v: true,
        v2: r.strong,
        two: ['Amalgam', 'Strong amalgam'],
        title,
        lines: L,
        terms: r.use.flatMap((m, i) => [
          `𝔅₁ → factor ${i + 1}: ${map(B, si[m.di], m.u)}`,
          `𝔅₂ → factor ${i + 1}: ${map(C, si[m.di], m.v)}`,
        ]),
        algs: [...new Set(r.use.map((m) => m.di))].map((d) => ({ ...strip(si[d]), name: `factor ${si[d].n}` })),
      };
    },
  };
  const sub = (i) =>
    String(i)
      .split('')
      .map((c) => '₀₁₂₃₄₅₆₇₈₉'[c])
      .join('');
  const run = (name, A, p = {}) => RUN[name](A, p);

  /* ==================== second part: structure, varieties, logic, search ==================== */
  let emit = () => {};
  const isTriv = (A) => A.n === 1,
    meetAll = (l) => l.reduce(meetP),
    delta = (A) => range(A.n),
    nabla = (A) => Array(A.n).fill(0);
  const plural = (k, s) => `${N0(k)} ${s}${k === 1 ? '' : 's'}`;

  /* ---------- decompositions, center, congruence shapes ---------- */
  function factorPairs(A, L) {
    const r = [],
      nt = L.filter((p) => {
        const b = nbl(p);
        return b > 1 && b < A.n;
      });
    for (let i = 0; i < nt.length; i++)
      for (let j = i + 1; j < nt.length; j++)
        if (nbl(nt[i]) * nbl(nt[j]) === A.n && nbl(meetP(nt[i], nt[j])) === A.n) r.push([nt[i], nt[j]]);
    return r;
  }
  function decompose(A) {
    const f = factorPairs(A, cons(A))[0];
    return f ? [...decompose(quot(A, f[0])), ...decompose(quot(A, f[1]))] : [A];
  }
  // an irredundant family of meet irreducible congruences with meet 0
  function subdirect(A) {
    const L = cons(A),
      la = lattice(L, leqP);
    let use = la.mi.map((i) => L[i]).sort((a, b) => nbl(b) - nbl(a));
    for (const m of use.slice()) {
      const rest = use.filter((x) => x !== m);
      if (rest.length && nbl(meetAll(rest)) === A.n) use = rest;
    }
    return use;
  }
  // the center: the largest congruence centralized by 1 (BS II 13.1)
  function center(A, cap = 60000) {
    const one = nabla(A);
    let z = delta(A);
    for (const { p } of principals(A)) if (!leqP(p, z) && nbl(commutator(A, p, one, cap)) === A.n) z = joinP(z, p);
    return z;
  }
  const uniformP = (p) => {
    const c = blocks(p).map((b) => b.length);
    return c.every((x) => x === c[0]);
  };
  function regularFail(A, L) {
    for (let i = 0; i < L.length; i++)
      for (let j = i + 1; j < L.length; j++)
        for (let a = 0; a < A.n; a++) {
          let same = true;
          for (let x = 0; x < A.n; x++)
            if ((L[i][x] === L[i][a]) !== (L[j][x] === L[j][a])) {
              same = false;
              break;
            }
          if (same) return [i, j, a];
        }
    return null;
  }
  const fullyInv = (p, En) => En.every((e) => p.every((r, i) => p[e[i]] === p[e[r]]));
  function bases(A) {
    if (A.n > 13) return null;
    const m = new Map(),
      gen = new Uint8Array(1 << A.n);
    for (let X = 0; X < 1 << A.n; X++) {
      const s = range(A.n).filter((i) => (X >> i) & 1);
      if (sg(A, s).length !== A.n) continue;
      gen[X] = 1;
      if (s.every((i) => !gen[X & ~(1 << i)])) {
        if (!m.has(s.length)) m.set(s.length, []);
        m.get(s.length).push(s);
      }
    }
    return m;
  }
  const withConst = (A) => ({
    name: A.name,
    n: A.n,
    labels: A.labels,
    ops: [...A.ops, ...range(A.n).map((i) => ({ name: 'c' + i, ar: 0, t: [i] }))],
  });
  // commutators defined by a condition on the matrices, following Kearnes and Kiss
  function rectComm(A, al, be, kind, cap = 200000) {
    const M = matrices(A, al, be, cap),
      L = cons(A);
    const ok = (d) => {
      const D = M.data;
      for (let i = 0; i < M.size; i++) {
        const o = i * 4,
          a = d[D[o]],
          b = d[D[o + 1]],
          c = d[D[o + 2]],
          e = d[D[o + 3]];
        if (c !== e && (kind === 'weak' ? a === b && b === c : b === c)) return false;
      }
      return true;
    };
    return L.filter(ok).reduce(meetP, nabla(A));
  }

  /* ---------- varieties ---------- */
  const cdv = (A, cap) => memo(A, 'cd' + cap, () => RUN.path(A, { id: 'cd', cap }));
  const majv = (A, cap) => memo(A, 'mj' + cap, () => (A.n === 1 ? true : RUN.term(A, { id: 'majority', k: 0, cap }).v));
  const malv = (A, cap) => memo(A, 'ml' + cap, () => (A.n === 1 ? true : RUN.term(A, { id: 'maltsev', k: 0, cap }).v));
  const siv = (A) => memo(A, 'si', () => siMembers(A)),
    apv = (A) => memo(A, 'vap', () => varietyOf(siv(A), trivOf(A)));
  // M is epic in C with respect to K when no two homomorphisms from C into a member of K agree on M
  const epic = (M, HS) => {
    for (const H of HS) {
      const m = new Set();
      for (const h of H) {
        const k = M.map((x) => h[x]).join();
        if (m.has(k)) return false;
        m.add(k);
      }
    }
    return true;
  };
  const maximal = (Ss, s) => {
    const b = Ss.filter((t) => t.length && t.length < s.length && t.every((x) => s.includes(x)));
    return b.filter((t) => !b.some((u) => u.length > t.length && t.every((x) => u.includes(x))));
  };
  // Surjective epimorphisms for ISP(K), K finite. With a majority term it is enough to look at subalgebras of products of two members (Campercholi).
  function esFail(K, o = {}) {
    const old = deadline;
    deadline = Math.min(old, Date.now() + (o.ms || 20000));
    try {
      return esFail0(K, o);
    } finally {
      deadline = old;
    }
  }
  function esFail0(K, { all = false, cap = 2500, single = false } = {}) {
    const seen = [],
      found = [];
    const look = (P) => {
      const Ss = subs(P, cap).filter((s) => s.length > 1);
      for (const s of Ss) {
        tick(seen.length);
        late();
        const C = s.length === P.n ? P : subAlg(P, s, 'C');
        if (seen.some((X) => iso(X, C))) continue;
        seen.push(C);
        const cs = subs(C, cap),
          HS = K.map((D) => homs(C, D));
        for (const M of all ? cs.filter((t) => t.length && t.length < C.n) : maximal(cs, delta(C)))
          if (epic(M, HS)) {
            if (!all) return { C, M };
            found.push({ C, M });
          }
      }
      return null;
    };
    for (const D of K) {
      const r = look(D);
      if (r) return r;
    }
    if (!single)
      for (let i = 0; i < K.length; i++)
        for (let j = i; j < K.length; j++) {
          if (K[i].n * K[j].n > 200) throw new Cap(200);
          const r = look(product([K[i], K[j]]));
          if (r) return r;
        }
    return all ? found : null;
  }
  // [1,1] = 0 in 𝔄, or null when the computation is too large
  const abelianv = (A) =>
    memo(A, 'abel', () => {
      const c = guard(() => commutator(A, nabla(A), nabla(A), 60000));
      return c && nbl(c) === A.n;
    });
  // V(𝔄) is affine: 𝔄 is abelian and has a Maltsev term. Then every member is polynomially equivalent to a module.
  const affinev = (A, cap) =>
    memo(A, 'affine' + cap, () => {
      if (latRed(A)) return false;
      const a = abelianv(A);
      if (!a) return a;
      return malv(A, cap);
    });
  // For affine V(𝔄). Congruences of a member are those of the module, so everything is read off from Con 𝔄.
  const affineFacts = (A) =>
    memo(A, 'affineFacts', () => {
      const n = A.n,
        L = cons(A).filter((p) => nbl(p) > 1),
        max = L.filter((p) => isSimple(quot(A, p))),
        semisimple = nbl(max.reduce(meetP, nabla(A))) === n;
      const Q = [];
      for (const p of max) {
        const D = quot(A, p);
        if (!Q.some((X) => iso(X, D))) Q.push(D);
      }
      const idem = (D) => subs(D).some((s) => s.length === 1),
        minimal = semisimple && Q.length === 1 && idem(Q[0]);
      // whether every coefficient of every operation is an integer multiple of the identity
      const M = matrices(A, nabla(A), nabla(A)),
        plus = new Array(n * n);
      for (let i = 0; i < M.size; i++) {
        const o = i * 4;
        if (M.data[o] === 0) plus[M.data[o + 1] * n + M.data[o + 2]] = M.data[o + 3];
      }
      const neg = range(n).map((x) => range(n).find((y) => plus[x * n + y] === 0)),
        mult = [Array(n).fill(0)];
      for (;;) {
        const next = mult[mult.length - 1].map((y, x) => plus[y * n + x]);
        if (next.every((y) => y === 0)) break;
        mult.push(next);
      }
      const integral = A.ops.every((o) =>
        range(o.ar).every((j) => {
          const c = neg[o.t[0]],
            f = range(n).map((x) => plus[o.t[x * n ** j] * n + c]);
          return mult.some((m) => m.every((y, x) => y === f[x]));
        }),
      );
      return { semisimple, simple: Q, idem: Q.map(idem), minimal, integral };
    });
  // (C1): α ≤ [β,β] implies [α,β] = α. The commutator is additive, so principal α are enough.
  const c1v = (A) =>
    memo(A, 'c1', () => {
      if (A.n > 16) return null;
      const end = Date.now() + 8000;
      return guard(() => {
        for (const s of subs(A, 300)) {
          if (s.length < 2) continue;
          const B = s.length === A.n ? A : subAlg(A, s),
            P = principals(B).map((x) => x.p);
          for (const b of cons(B, 300)) {
            if (Date.now() > end) return null;
            const bb = commutator(B, b, b, 60000);
            for (const a of P) if (leqP(a, bb) && !leqP(a, commutator(B, a, b, 60000))) return { ok: false, s };
          }
        }
        return { ok: true };
      });
    });
  // Kiss: if V has the CEP and a Maltsev term, then [1,1] of 𝔄 restricts to [1,1] of every subalgebra
  const kissFail = (A) =>
    memo(A, 'kiss', () =>
      guard(() => {
        const c = commutator(A, nabla(A), nabla(A), 60000);
        for (const s of subs(A, 1500)) {
          if (s.length < 2 || s.length === A.n) continue;
          const B = subAlg(A, s),
            d = commutator(B, nabla(B), nabla(B), 60000);
          for (let i = 0; i < s.length; i++)
            for (let j = 0; j < i; j++) if (c[s[i]] === c[s[j]] && d[i] !== d[j]) return { s };
        }
        return null;
      }),
    );
  // 'group' or 'ring' when all operations are those of a group or of an associative ring
  const groupOrRing = (A) =>
    memo(A, 'gor', () => {
      if (A.n < 2 || A.n > 64) return null;
      const n = A.n,
        R = range(n),
        bin = A.ops.filter((o) => o.ar === 2),
        rest = A.ops.filter((o) => o.ar !== 2);
      const grp = bin.filter((o) => /^(abelian )?group$/.test(kindOf(A, o).k));
      for (const g of grp) {
        const m = (x, y) => g.t[x * n + y],
          e = kindOf(A, g).unit,
          own = (o) => (o.ar === 0 ? o.t[0] === e : o.ar === 1 && R.every((x) => m(x, o.t[x]) === e));
        if (bin.length === 1 && rest.every(own)) return 'group';
        if (bin.length !== 2 || !R.every((x) => R.every((y) => m(x, y) === m(y, x)))) continue;
        const t = bin.find((o) => o !== g).t,
          p = (x, y) => t[x * n + y],
          one = R.find((u) => R.every((x) => p(u, x) === x && p(x, u) === x));
        if (
          rest.every((o) => own(o) || (o.ar === 0 && o.t[0] === one)) &&
          R.every((x) =>
            R.every((y) =>
              R.every(
                (z) =>
                  p(p(x, y), z) === p(x, p(y, z)) &&
                  p(x, m(y, z)) === m(p(x, y), p(x, z)) &&
                  p(m(x, y), z) === m(p(x, z), p(y, z)),
              ),
            ),
          )
        )
          return 'ring';
      }
      return null;
    });
  const AFF = 'V(𝔄) is affine: 𝔄 is abelian and has a Maltsev term, so every member is a module up to polynomials.',
    AREF = 'Proof under “How the verdicts are reached”; C. Bergman 7.35';
  const esv = (A, cap) =>
    memo(A, 'es' + cap, () => {
      if (affinev(A, cap)) return { v: true, why: 'V(𝔄) is affine, so it has strong amalgamation.', aff: true };
      const cd = cdv(A, cap);
      if (!cd.v)
        return {
          v: null,
          why:
            cd.v === false
              ? 'V(𝔄) is not congruence distributive, so its subdirectly irreducible members are not known.'
              : 'Congruence distributivity is undecided at this limit.',
        };
      const S = siv(A);
      let r;
      const ar = PIX(A, cap).ok && apv(A).closed;
      try {
        r = esFail(S, { single: ar });
      } catch (e) {
        if (!(e instanceof Cap)) throw e;
        return { v: null, why: 'Undecided: too many subalgebras to check.' };
      }
      if (r)
        return {
          v: false,
          r,
          why: `${an(r.C.n, 1)}-element member of V(𝔄) has the proper subalgebra ${setL(r.C, r.M)}, and no two homomorphisms into V(𝔄) that agree on it differ. So this inclusion is an epimorphism that is not onto.`,
        };
      if (ar)
        return {
          v: true,
          why: 'V(𝔄) is arithmetical and its subdirectly irreducible members are closed under subalgebras, so it is enough that none of them has a proper epic subalgebra (Campercholi 2018).',
        };
      return majv(A, cap)
        ? {
            v: true,
            why: 'No proper epic subalgebra occurs in products of two subdirectly irreducible members, which is enough because V(𝔄) has a majority term (Campercholi 2018).',
          }
        : {
            v: null,
            why: 'No failure among products of two subdirectly irreducible members, but without a majority term that does not settle it.',
          };
    });
  function sub2(si) {
    return si.map((S) => siMembers(S).map((T) => si.findIndex((X) => iso(X, T))));
  }

  const over0 = RUN.overview;
  RUN.overview = (A) => {
    const o = over0(A),
      n = A.n,
      yn = (v) => (v === null || v === undefined ? 'not computed' : v ? 'yes' : 'no'),
      L = guard(() => cons(A, 1500)),
      E = n <= 10 ? guard(() => homs(A, A, { cap: 2e5 })) : null,
      G = [];
    const D = n > 1 ? guard(() => decompose(A)) : null;
    G.push({
      h: 'Structure',
      rows: [
        ['Generated by', o.gens.length ? o.gens.join(', ') : 'the constants'],
        ['Subuniverses', o.subs === null ? 'over 4,000' : N0(o.subs)],
        ['Automorphisms', o.aut === null ? 'not computed' : N0(o.aut)],
        ...(E ? [['Endomorphisms', N0(E.length)]] : []),
        ...(n > 1
          ? [
              ['Simple', yn(o.simple)],
              ['Subdirectly irreducible', yn(o.si)],
              [
                'Directly indecomposable',
                D ? (D.length === 1 ? 'yes' : 'no, a product of ' + D.map((x) => x.n).join(' × ')) : 'not computed',
              ],
            ]
          : []),
      ],
    });
    if (L && n > 1) {
      const u = L.find((p) => !uniformP(p)),
        rg = L.length <= 150 ? regularFail(A, L) : undefined;
      G.push({
        h: 'Congruences',
        rows: [
          ['Number', N0(o.cons)],
          [
            'Lattice',
            o.dist
              ? 'distributive'
              : o.mod
                ? 'modular, not distributive'
                : o.mod === undefined
                  ? 'not computed'
                  : 'not modular',
          ],
          ['Permuting', o.perm ? (o.perm.level <= 2 ? 'yes' : `no, ${o.perm.level}-permutable`) : 'not computed'],
          ['Extension property', yn(o.cep), o.cepWhy],
          ['Uniform', u ? 'no' : 'yes', u ? `The blocks of ${part(A, u)} differ in size.` : ''],
          [
            'Regular',
            rg === undefined ? 'not computed' : rg ? 'no' : 'yes',
            rg ? `${part(A, L[rg[0]])} and ${part(A, L[rg[1]])} have the same block of ${lab(A, rg[2])}.` : '',
          ],
          ...(E ? [['Fully invariant', N0(L.filter((p) => fullyInv(p, E)).length)]] : []),
          ['Types', o.types ? o.types.join(', ') + (o.typesAll ? '' : ', incomplete') : 'not computed'],
        ],
      });
    }
    if (o.com) {
      const z = guard(() => center(A, 30000));
      G.push({
        h: 'Commutator',
        rows: [
          ['Center', z ? part(A, z) : 'not computed'],
          ['[∇, ∇]', o.com],
          ['Abelian', yn(o.abelian)],
          ['Nilpotent', o.nil ? 'yes, class ' + o.nil : 'no'],
          ['Solvable', o.sol ? 'yes, length ' + o.sol : 'no'],
        ],
      });
    }
    G.push({
      h: 'Operations',
      rows: o.ops.map((p) => [`${p.name} (${p.ar})`, p.is.length ? p.is.join(', ') : 'no special laws']),
    });
    o.groups = G;
    return o;
  };
  RUN.decomp = (A) => {
    const title = 'Direct and subdirect decomposition';
    if (A.n === 1) return { v: undefined, title, lines: ['𝔄 has one element.'] };
    const D = decompose(A),
      F = factorPairs(A, cons(A)),
      S = subdirect(A);
    return {
      v: undefined,
      title,
      lines: [
        D.length === 1
          ? '𝔄 is directly indecomposable: its only factor congruences are Δ and ∇ (BS II 7.7).'
          : `𝔄 is a product of ${D.length} directly indecomposable algebras, with ${D.map((x) => x.n).join(' × ')} elements. It has ${plural(F.length, 'pair')} of proper factor congruences.`,
        S.length === 1 && nbl(S[0]) === A.n
          ? '𝔄 is subdirectly irreducible.'
          : `𝔄 is an irredundant subdirect product of ${S.length} subdirectly irreducible quotients, with ${S.map(nbl).join(', ')} elements.`,
      ],
      terms: D.length > 1 ? F.slice(0, 12).map(([a, b]) => `factor congruences ${part(A, a)} and ${part(A, b)}`) : [],
      algs: [
        ...(D.length > 1 ? D.map((x, i) => ({ ...strip(x), name: `${A.name} factor ${i + 1}` })) : []),
        ...(S.length > 1 ? S.map((p, i) => ({ ...strip(quot(A, p)), name: `${A.name} SI quotient ${i + 1}` })) : []),
      ],
    };
  };
  RUN.center = (A, { cap }) => {
    const z = center(A),
      all = nbl(z) === 1,
      m = all && A.n > 1 ? malv(A, cap) : null;
    return {
      v: undefined,
      title: 'Center',
      lines: [
        `Z(𝔄) = ${part(A, z)} (BS II 13.1).`,
        ...(all
          ? [
              m
                ? 'Z(𝔄) = ∇ and V(𝔄) is congruence permutable, so 𝔄 is polynomially equivalent to a module (BS II 13.4).'
                : 'Z(𝔄) = ∇, so 𝔄 is abelian.',
            ]
          : []),
      ],
    };
  };
  RUN.bases = (A) => {
    const m = bases(A);
    if (!m) return { v: undefined, title: 'Irredundant generating sets', lines: ['Available for up to 13 elements.'] };
    const k = [...m.keys()].sort((a, b) => a - b);
    return {
      v: undefined,
      title: 'Irredundant generating sets',
      lines: [`Sizes: ${k.map((x) => `${x} (${m.get(x).length})`).join(', ')}, with the number of sets in brackets.`],
      terms: k.flatMap((x) =>
        m
          .get(x)
          .slice(0, 40)
          .map((s) => setL(A, s)),
      ),
    };
  };
  RUN.finv = (A) => {
    const E = homs(A, A),
      L = cons(A),
      f = L.filter((p) => fullyInv(p, E));
    return {
      v: undefined,
      title: 'Fully invariant congruences',
      lines: [
        `${f.length} of ${plural(L.length, 'congruence')} ${f.length === 1 ? 'is' : 'are'} preserved by all ${plural(E.length, 'endomorphism')} (BS II 14.1).`,
      ],
      terms: f.map((p) => part(A, p)),
    };
  };
  RUN.qcong = (A) => {
    const L = cons(A).filter((p) => nbl(p) > 1),
      q = L.filter((p) => RUN.qcrit(quot(A, p)).v);
    return {
      v: undefined,
      title: 'Quasicritical congruences',
      lines: [
        `${q.length} of the ${L.length} congruences below ∇ have a quasicritical quotient.`,
        ...(q.length
          ? [`The nonzero ones meet in ${part(A, q.filter((p) => nbl(p) < A.n).reduce(meetP, nabla(A)))}.`]
          : []),
      ],
      terms: q.map((p) => part(A, p)),
    };
  };
  RUN.upoly = (A) => {
    const n = A.n,
      title = 'Unary maps that preserve every congruence';
    if (n > 9) return { v: undefined, title, lines: ['Available for up to 9 elements.'] };
    const P = principals(A)
        .map((x) => x.p)
        .filter((p) => nbl(p) > 1),
      f = Array(n),
      out = [];
    if (!P.length) return { v: undefined, title, lines: [`𝔄 is simple, so all ${N0(n ** n)} unary maps qualify.`] };
    let c = 0;
    const go = (i) => {
      if (out.length > 20000) throw new Cap(20000);
      if (i === n) {
        out.push(f.slice());
        return;
      }
      for (let v = 0; v < n; v++) {
        f[i] = v;
        let ok = true;
        for (const p of P) {
          for (let j = 0; j < i; j++)
            if (p[j] === p[i] && p[f[j]] !== p[v]) {
              ok = false;
              break;
            }
          if (!ok) break;
        }
        if ((++c & 4095) === 0) tick(c);
        if (ok) go(i + 1);
      }
    };
    go(0);
    const C = closure(Array(n).fill(A), [range(n), ...range(n).map((i) => Array(n).fill(i))], { cap: 20000 });
    const all = C.size === out.length;
    return {
      v: undefined,
      title,
      lines: [
        `${N0(out.length)} maps preserve all congruences, and ${N0(C.size)} of them are unary polynomials.`,
        all
          ? 'So every such unary map is a polynomial.'
          : 'So some of them are not polynomials, and 𝔄 is not affine complete.',
      ],
      alg:
        out.length <= 60
          ? {
              name: A.name + ' unary polymorphisms',
              n,
              labels: A.labels,
              ops: out.map((t, i) => ({ name: 'f' + i, ar: 1, t })),
            }
          : null,
    };
  };
  RUN.spec = (A, { cap }) => {
    const r = [];
    let more = '';
    for (let k = 1; k <= 5; k++) {
      if (A.n ** k > 3000) {
        more = ' The next one needs too many coordinates.';
        break;
      }
      try {
        r.push([k, free(A, k, cap, Math.max(4e8, cap * 2e4)).C.size]);
      } catch (e) {
        if (!(e instanceof Cap)) throw e;
        more = ` For ${plural(k, 'generator')} it ${e.late ? 'has at least ' + N0(e.cap) + ' elements, and the count did not finish' : 'exceeds ' + N0(e.cap)}.`;
        break;
      }
    }
    return {
      v: undefined,
      title: 'Free spectrum of V(𝔄)',
      lines: [`${r.map(([k, s]) => `|F(${k})| = ${N0(s)}`).join(', ') || 'None computed'}.${more}`],
    };
  };
  RUN.rect = (A, { a, b }) => ({
    c: part(A, commutator(A, a, b, 200000)),
    w: part(A, rectComm(A, a, b, 'weak')),
    s: part(A, rectComm(A, a, b, 'strong')),
  });

  /* ---------- primality ---------- */
  const row = (k, v, why, ref, x = {}) => ({ title: k, v, lines: [why, ref].filter(Boolean), ...x });
  // with a Boolean reduct and c(0) = 0, c(x) = 1 otherwise: t = (x ∧ c(x△y)) ∨ (z ∧ ¬c(x△y))
  function boolDisc(A, cap) {
    if (A.n <= 8 || !boolRed(A)) return null;
    const B = bool(A),
      s = switching(A, cap);
    if (!s.t || s.u !== B.lo || s.f[s.u ? 0 : 1] !== B.hi) return null;
    const L = latRed(A),
      nm = (i) => A.ops[i].name,
      swap = /∧|meet|and/i.test(nm(L[0])),
      j = nm(L[swap ? 1 : 0]),
      m = nm(L[swap ? 0 : 1]),
      c = A.ops.find((o) => o.ar === 1 && o.t.every((y, x) => B.J(x, y) === B.hi && B.M(x, y) === B.lo)).name,
      b = (o, x, y) => (infix(o) ? `(${x} ${o} ${y})` : `${o}(${x},${y})`),
      no = (x) => (infix(c) ? c + x : `${c}(${x})`),
      d = b(j, b(m, 'x', no('y')), b(m, no('x'), 'y')),
      c1 = s.t.replace(/(?<![A-Za-z0-9_])x(?![A-Za-z0-9_₀-₉])/g, d),
      cd = / /.test(s.t) ? `(${c1})` : c1;
    return 't(x,y,z) = ' + b(j, b(m, 'x', cd), b(m, no(cd), 'z'));
  }
  function discTerm(A, cap) {
    const V = valuations(A.n, 3),
      tg = V.map(([x, y, z]) => (x === y ? z : x));
    if (V.length > 1000) return null;
    try {
      const C = closure(
        V.map(() => A),
        [0, 1, 2].map((j) => V.map((v) => v[j])),
        {
          cap,
          pure: true,
          stop: (i, D, k) => {
            for (let c = 0; c < k; c++) if (D[i * k + c] !== tg[c]) return false;
            return true;
          },
        },
      );
      return C.hit >= 0 ? 't(x,y,z) = ' + term(C, A.ops, C.hit, ['x', 'y', 'z']) : null;
    } catch (e) {
      if (e instanceof Cap) return null;
      throw e;
    }
  }
  // Term functions respect every subuniverse of the square, and with a majority term that is also enough (Baker and Pixley).
  function switching(A, cap) {
    const c = [...new Set(A.ops.filter((o) => o.ar === 0).map((o) => o.t[0]))],
      n = A.n,
      tg = [];
    for (const u of c) for (const v of c) if (u !== v) tg.push({ u, f: range(n).map((x) => (x === u ? u : v)) });
    if (!tg.length) return { v: false };
    let live = tg,
      hit = null;
    const stop = (i, D, k) => {
        for (const w of live) {
          let ok = true;
          for (let x = 0; x < k; x++)
            if (D[i * k + x] !== w.f[x]) {
              ok = false;
              break;
            }
          if (ok) {
            hit = w;
            return true;
          }
        }
        return false;
      },
      got = (C, ops) => ({ v: true, u: hit.u, f: hit.f, t: term(C, ops, C.hit, ['x']) });
    // a few operations at a time first: that finds the short terms quickly
    if (n > 4) {
      const S = ordOps(A),
        un = A.ops.filter((o) => o.ar === 1);
      for (const ops of [un, [...un, ...S.slice(0, 1).map((i) => A.ops[i])], A.ops.filter((o, i) => !S.includes(i))])
        if (ops.length) {
          const B = { n, ops };
          try {
            const C = closure(
              range(n).map(() => B),
              [range(n)],
              { cap: 400, work: 2e7, stop },
            );
            if (hit) return got(C, ops);
          } catch (e) {
            if (!(e instanceof Cap)) throw e;
          }
        }
    }
    for (let x = 0; x < n && live.length; x++)
      for (let y = 0; y <= x && live.length; y++) {
        const C = closure([A, A], [[x, y]], { quiet: true });
        live = live.filter(({ f }) => C.find([f[x], f[y]]) >= 0);
      }
    if (!live.length) return { v: false };
    const maj = majv(A, cap) === true;
    try {
      const C = closure(
        range(n).map(() => A),
        [range(n)],
        { cap: 20000, work: 2e8, stop },
      );
      return hit ? got(C, A.ops) : { v: false };
    } catch (e) {
      if (!(e instanceof Cap)) throw e;
      return maj ? { v: true, u: live[0].u, f: live[0].f } : { v: null };
    }
  }
  /* ---------- operations on 0, …, n-1 as people write them ---------- */
  // \begin{cases} 1 & x = 0 \\ 0 & \text{otherwise} \end{cases}, on one line or several, as a list of [value, condition]
  const CASES = /\\begin\s*\{cases\}([\s\S]*?)\\end\s*\{cases\}/g,
    caseRows = (s) =>
      s
        .split(/\\\\/)
        .map((l) => l.replace(/\\(text|textrm|mathrm)\s*\{([^{}]*)\}/g, '$2').trim())
        .filter(Boolean)
        .map((l) => {
          const i = l.indexOf('&');
          const c = (i < 0 ? 'otherwise' : l.slice(i + 1))
            .trim()
            .replace(/^(if|when|for)\b\s*/i, '')
            .replace(/[.,;]$/, '')
            .trim();
          return [(i < 0 ? l : l.slice(0, i)).trim().replace(/[.,;]$/, ''), /^(otherwise|else)$/i.test(c) ? '' : c];
        });
  // arithmetic with comparisons, a ? b : c, min, max, abs, powers and products without a sign; “x + y mod n” is (x + y) mod n
  function formula(src, vars) {
    let i = 0;
    const ws = () => {
        while (/\s/.test(src[i] || '')) i++;
      },
      is = (s) => {
        ws();
        if (src.startsWith(s, i)) {
          i += s.length;
          return true;
        }
        return false;
      },
      word = (w) => {
        ws();
        if (src.startsWith(w, i) && !/[A-Za-z]/.test(src[i + w.length] || '')) {
          i += w.length;
          return true;
        }
        return false;
      },
      need = (s) => {
        if (!is(s)) throw new Error(`Expected “${s}” in the formula “${src.trim()}”.`);
      },
      mod = (a, b) => (e) => {
        const m = b(e);
        return ((a(e) % m) + m) % m;
      };
    const tern = () => {
        const c = or();
        if (is('?')) {
          const a = tern();
          need(':');
          const b = tern();
          return (e) => (c(e) ? a(e) : b(e));
        }
        return c;
      },
      or = () => {
        let a = and();
        while (is('||') || is('∨') || word('or')) {
          const l = a,
            b = and();
          a = (e) => +(!!l(e) || !!b(e));
        }
        return a;
      },
      and = () => {
        let a = cmp();
        while (is('&&') || is('∧') || word('and')) {
          const l = a,
            b = cmp();
          a = (e) => +(!!l(e) && !!b(e));
        }
        return a;
      },
      cmp = () => {
        let a = low();
        for (const [s, f] of [
          ['<=', (x, y) => x <= y],
          ['>=', (x, y) => x >= y],
          ['≤', (x, y) => x <= y],
          ['≥', (x, y) => x >= y],
          ['≠', (x, y) => x !== y],
          ['==', (x, y) => x === y],
          ['=', (x, y) => x === y],
          ['!=', (x, y) => x !== y],
          ['<', (x, y) => x < y],
          ['>', (x, y) => x > y],
        ])
          if (is(s)) {
            const l = a,
              b = low();
            return (e) => +f(l(e), b(e));
          }
        return a;
      },
      low = () => {
        let a = sum();
        while (word('mod')) a = mod(a, un());
        return a;
      },
      sum = () => {
        let a = mul();
        for (;;) {
          const l = a;
          if (is('+')) {
            const b = mul();
            a = (e) => l(e) + b(e);
          } else if (is('-')) {
            const b = mul();
            a = (e) => l(e) - b(e);
          } else return a;
        }
      },
      mul = () => {
        let a = un();
        for (;;) {
          const l = a;
          if (is('*')) {
            const b = un();
            a = (e) => l(e) * b(e);
          } else if (is('%')) a = mod(l, un());
          else {
            ws();
            if (/^[a-z(]/.test(src.slice(i)) && !/^(mod|and|or)(?![a-z])/.test(src.slice(i))) {
              const b = un();
              a = (e) => l(e) * b(e);
            } else return a;
          }
        }
      },
      un = () => {
        if (is('-')) {
          const a = un();
          return (e) => -a(e);
        }
        const a = at();
        if (is('^')) {
          const b = un();
          return (e) => a(e) ** b(e);
        }
        return a;
      },
      at = () => {
        if (is('(')) {
          const a = tern();
          need(')');
          return a;
        }
        if (is('|')) {
          const a = tern();
          need('|');
          return (e) => Math.abs(a(e));
        }
        ws();
        const m = /^(min|max|abs)(?![a-z])/.exec(src.slice(i));
        if (m) {
          i += 3;
          need('(');
          const l = [tern()];
          while (is(',')) l.push(tern());
          need(')');
          const f = Math[m[1]];
          return (e) => f(...l.map((a) => a(e)));
        }
        const d = /^\d+/.exec(src.slice(i));
        if (d) {
          i += d[0].length;
          return () => +d[0];
        }
        const v = /^[a-z]/.exec(src.slice(i));
        if (v && (v[0] === 'n' || vars.includes(v[0]))) {
          i++;
          return (e) => e[v[0]];
        }
        if (v) throw new Error(`“${v[0]}” in the formula “${src.trim()}” is not a variable on the left side.`);
        throw new Error(`Cannot read “${src.slice(i, i + 6) || 'the end'}” in the formula “${src.trim()}”.`);
      };
    const f = tern();
    ws();
    if (i < src.length) throw new Error(`Cannot read “${src.slice(i, i + 6)}” in the formula “${src.trim()}”.`);
    return f;
  }
  function tableOps(n, text) {
    const bad = (m) => {
        throw new Error(m);
      },
      ops = [],
      get = (nm, ar) => {
        let o = ops.find((o) => o.name === nm);
        if (!o) ops.push((o = { name: nm, ar, rules: [], list: null, proj: false }));
        else if (o.ar !== ar) bad(`${nm} is used with ${o.ar} and with ${ar} arguments.`);
        if (n ** ar > 3e5) bad('That table would be too large.');
        return o;
      };
    text = text
      .replace(
        CASES,
        (_, b) =>
          '(' +
          caseRows(b).reduceRight((r, [v, c]) => (c ? `((${c}) ? (${v}) : ${r ?? `(${v})`})` : `(${v})`), null) +
          ')',
      )
      .replace(/\\(max|min)(?![a-z])/g, '$1')
      .replace(/\\b?mod(?![a-z])/g, ' mod ')
      .replace(/\\pmod\s*\{?\s*(\w+)\s*\}?/g, ' mod $1 ')
      .replace(/\\[lr]?vert(?![a-z])/g, '|');
    const tidy = (s) =>
        detex(s)
          .replace(/\\?%(?=\s*\d*[a-z(\d])/g, '%')
          .replace(/−/g, '-'),
      plain = (s) => s.replace(/[·×∙⋅]/g, '*');
    let open = null;
    const row = /^[\d\s,;|]+$/,
      nums = (s) => (s.match(/\d+/g) || []).map(Number);
    const V = /^[a-z]$/,
      arg = (s) =>
        V.test(s) && s !== 'n'
          ? { v: s }
          : /^\d+$/.test(s) && +s < n
            ? { m: +s }
            : bad(`“${s}” is neither a variable nor an element from 0 to ${n - 1}.`);
    const rule = (nm, L, rhs, line) => {
      if (L.some((s) => !s) || !rhs.trim()) bad(`Something is missing in “${line.trim()}”.`);
      const o = get(nm, L.length),
        args = L.map(arg),
        vs = [...new Set(args.filter((a) => a.v).map((a) => a.v))];
      if (o.list) bad(`${nm} already has a whole table.`);
      o.rules.push({ args, vs, f: formula(plain(rhs), vs), fixed: args.length - vs.length });
    };
    for (const raw of text.split('\n')) {
      if (!raw.trim()) {
        continue;
      }
      const line = tidy(raw);
      let q;
      if (open && row.test(line)) {
        open.list.push(...nums(line));
        continue;
      }
      open = null;
      if ((q = /^\s*(\S+?)\s*\/\s*(\d)\s*(?:[:=]\s*(.*))?$/.exec(line))) {
        const had = ops.some((o) => o.name === q[1]);
        if (had) bad(`${q[1]} appears twice.`);
        const o = get(q[1], +q[2]);
        if (q[3] === undefined) {
          o.proj = true;
          continue;
        }
        if (!q[3].trim() || (row.test(q[3]) && nums(q[3]).length > 1)) {
          o.list = nums(q[3]);
          open = o;
          continue;
        }
        const vs = [...'xyzuvw'].slice(0, o.ar);
        if (o.ar > 6) bad('An operation has at most 6 arguments.');
        o.rules.push({ args: vs.map((v) => ({ v })), vs, f: formula(plain(q[3]), vs), fixed: 0 });
        continue;
      }
      if ((q = /^\s*([^\s:=()]+)\s*\(([^()]*)\)\s*=\s*(.*)$/.exec(line))) {
        rule(
          q[1],
          q[2].split(',').map((s) => s.trim()),
          q[3],
          raw,
        );
        continue;
      }
      if ((q = /^\s*([a-z]|\d+)\s*(?:⁻¹|(′|'))\s*=\s*(.*)$/.exec(line))) {
        rule(q[2] ? '′' : 'inv', [q[1]], q[3], raw);
        continue;
      }
      if ((q = /^\s*([a-z]|\d+)\s*([^\sA-Za-z0-9(),=:]+)\s*([a-z]|\d+)\s*=(?!=)\s*(.*)$/.exec(line))) {
        rule(q[2], [q[1], q[3]], q[4], raw);
        continue;
      }
      if ((q = /^\s*([^\sA-Za-z0-9(),=:]+)\s*([a-z]|\d+)\s*=(?!=)\s*(.*)$/.exec(line))) {
        rule(q[1], [q[2]], q[3], raw);
        continue;
      }
      if ((q = /^\s*([^\s(),=:]+)\s*[=:](?!=)\s*(.*)$/.exec(line))) {
        const l = nums(q[2]);
        if (ops.some((o) => o.name === q[1])) bad(`${q[1]} appears twice.`);
        if (!q[2].trim() || (row.test(q[2]) && l.length > 1)) {
          const o = { name: q[1], ar: null, rules: [], list: l, proj: false };
          ops.push(o);
          open = o;
          continue;
        }
        rule(q[1], [], q[2], raw);
        continue;
      }
      bad(`Cannot read “${raw.trim()}”. Write for example x * y = (x + y) mod n, f(0) = 1, or */2.`);
    }
    return ops.map((o) => {
      let ar = o.ar;
      const vals = o.list;
      if (vals) {
        if (ar === null) {
          ar = [0, 1, 2, 3].find((a) => n ** a === vals.length);
          if (ar === undefined || !vals.length)
            bad(
              `${o.name} has ${vals.length} value${vals.length === 1 ? '' : 's'}. With ${n} elements, one argument needs ${n} of them and two need ${n * n}.`,
            );
        } else if (vals.length !== n ** ar) bad(`${o.name} needs ${n ** ar} values, and you gave ${vals.length}.`);
        const w = vals.find((v) => v >= n);
        if (w !== undefined) bad(`${w} in the table of ${o.name} is not an element from 0 to ${n - 1}.`);
        return { name: o.name, ar, t: vals };
      }
      const t = [];
      for (let q = 0; q < n ** ar; q++) {
        const a = [];
        let r = q;
        for (let j = 0; j < ar; j++) {
          a.unshift(r % n);
          r = (r / n) | 0;
        }
        let best = null,
          env = null;
        for (const u of o.rules) {
          if (best && u.fixed < best.fixed) continue;
          const e = { n };
          if (
            u.args.every((g, i) =>
              g.v === undefined ? g.m === a[i] : e[g.v] === undefined ? ((e[g.v] = a[i]), true) : e[g.v] === a[i],
            )
          ) {
            if (best && u.fixed === best.fixed && u.fixed === ar && best.f(env) !== u.f(e))
              bad(`${o.name}(${a.join(', ')}) has two different values.`);
            best = u;
            env = e;
          }
        }
        const v = best ? best.f(env) : o.proj && ar ? a[0] : 0;
        if (!Number.isInteger(v) || v < 0 || v >= n)
          bad(
            `${o.name}${ar ? `(${a.join(', ')})` : ''} comes out as ${Number.isNaN(v) ? 'no number' : v}, which is not an element from 0 to ${n - 1}.`,
          );
        t.push(v);
      }
      return { name: o.name, ar, t };
    });
  }
  /* ---------- algebras from atoms, and set algebras ---------- */
  const DIG = '₀₁₂₃₄₅₆₇₈₉',
    subn = (s) => (/^[cd][0-9]+$/.test(s) ? s.replace(/[0-9]/g, (d) => DIG[d]) : s);
  const MAXAT = 7;
  // operators on atoms, one per line: "c0: ab|cd" classes, "◇: a→bc, b→b" arrows, "d01 = ad" constant, "; : aa=a, ab=bc" products,
  // "f(a) = b" values, "f(x) = ¬x ∨ a" formulas, "f = random monotone". Conditions such as "f(f(x)) = f(x)", "x ≤ y ⇒ f(x) ≤ f(y)" or
  // "f is additive" are taken out by atomPlan; then the values that are left out are searched for
  const caseText = (text) =>
    detex(
      String(text).replace(new RegExp('([^\\n]*?)\\(\\s*([a-z])\\s*\\)\\s*=\\s*' + CASES.source, 'g'), (_, f, x, b) =>
        caseRows(b)
          .map(([v, c]) => {
            if (!c || /\\neq?|≠|!=/.test(c)) return `${f}(${x}) = ${v}`;
            const q = new RegExp('^\\s*' + x + '\\s*=\\s*(.+)$').exec(c);
            if (!q)
              throw new Error(`In the cases for ${f.trim()}, write “${x} = an element” or “otherwise”, not “${c}”.`);
            return `${f}(${q[1]}) = ${v}`;
          })
          .join('\n'),
      ),
    );
  const atomList = (atoms) => {
    const at = [...String(atoms).replace(/[\s,]+/g, '')],
      bad = (m) => {
        throw new Error(m);
      };
    if (!at.length) bad('Give at least one atom.');
    if (new Set(at).size < at.length) bad('Each atom needs its own letter.');
    if (at.length > MAXAT) bad(`At most ${MAXAT} atoms: the algebra has 2 to that power elements.`);
    if (at.some((a) => /[|;:=→>01∨∧¬⇒≤≥≠()]/.test(a))) bad('Use letters for the atoms.');
    return at;
  };
  // open: also return which values are still open (-1), and the equations between single values that they have to satisfy
  function fromAtoms(name, atoms, text, open) {
    text = caseText(text);
    const at = atomList(atoms),
      bad = (m) => {
        throw new Error(m);
      };
    const k = at.length,
      N = 1 << k,
      nm0 = setN(at),
      mask = (s, line) => {
        s = s.replace(/[\s{}∨]+/g, '');
        if (s === '0' || s === '∅') return 0;
        if (s === '1') return N - 1;
        let m = 0;
        for (const c of s) {
          const i = at.indexOf(c);
          if (i < 0) bad(`“${c}” in “${line.trim()}” is not one of the atoms.`);
          m |= 1 << i;
        }
        return m;
      },
      one = (s, line) => {
        const m = mask(s, line);
        if (pc(m) !== 1) bad(`Expected a single atom before the sign in “${line.trim()}”.`);
        return 31 - Math.clz32(m);
      };
    const ops = [],
      given = [],
      seen = new Set(['∨', '∧', '¬', '0', '1']),
      rec = new Map(),
      claim = (nm) => {
        if (seen.has(nm)) bad(`${nm} is already used.`);
        seen.add(nm);
      };
    // f given by rules: each has its arguments (a variable or an element) and its right side
    const get = (nm, ar) => {
      let r = rec.get(nm);
      if (!r) {
        claim(nm);
        rec.set(nm, (r = { nm, ar, rules: [] }));
        const u = r;
        ops.push([nm, ar ?? 1, (...x) => u.t[x.reduce((q, y) => q * N + y, 0)], r]);
      }
      if (ar !== undefined && r.ar !== undefined && r.ar !== ar)
        bad(`${nm} is used with ${r.ar} and with ${ar} arguments.`);
      if (ar !== undefined) {
        r.ar = ar;
        ops.find((o) => o[3] === r)[1] = ar;
        if (N ** ar > 20000) bad(`${nm} would have too many values for this many atoms.`);
      }
      return r;
    };
    // a term over the atoms, the variables vs and the operations that come before
    const value = (src, vs, upto, line) => {
      const B = bao('', at, [
        ...ops.slice(0, upto).map((o) => [o[0], o[1], () => 0]),
        ...at.filter((a) => !ops.slice(0, upto).some((o) => o[0] === a)).map((a) => [a, 0, () => 1 << at.indexOf(a)]),
      ]);
      let p;
      try {
        p = parseTerm(
          B,
          src.replace(/[^\s()¬∨∧→,=0-9₀-₉]+/g, (w) =>
            [...w].length > 1 &&
            !B.ops.some((o) => o.name === w || o.name === subn(w)) &&
            [...w].every((c) => at.includes(c))
              ? [...w].reduce((s, c) => (s ? `(${s} ∨ ${c})` : c), '')
              : w,
          ),
        );
      } catch (x) {
        const w = /^There is no operation (\S+)\.$/.exec(x.message);
        bad(
          w && (rec.has(w[1]) || ops.some((o) => o[0] === w[1]))
            ? `${w[1]} is used in “${line.trim()}” before its own lines. Put the lines for ${w[1]} first.`
            : `${x.message} This is in “${line.trim()}”.`,
        );
      }
      if (p.rest && p.rest.trim()) bad(`Cannot read “${p.rest.trim().slice(0, 12)}” in “${line.trim()}”.`);
      const T = p.t || p;
      const free = (t) => (t.v !== undefined ? [t.v] : t.a.flatMap(free));
      for (const v of free(T))
        if (!vs.includes(v))
          bad(
            `“${v}” in “${line.trim()}” is ${rec.has(v) || ops.some((o) => o[0] === v) ? 'defined only later' : 'neither an atom nor a variable on the left side'}.`,
          );
      return {
        T,
        f: (e) => {
          const go = (t) =>
            t.v !== undefined
              ? e[t.v]
              : t.o.name in own
                ? own[t.o.name]
                : tabs.get(t.o.name)
                  ? tabs.get(t.o.name)[t.a.reduce((s, x) => s * N + go(x), 0)]
                  : ev(B, t.o, t.a.map(go));
          return go(T);
        },
      };
    };
    const own = Object.fromEntries(at.map((a, i) => [a, 1 << i])),
      tabs = new Map();
    const rnd = () => (Math.random() * N) | 0,
      joinBelow = (g) =>
        range(N).map((x) => {
          let v = 0;
          for (let y = x; ; y = (y - 1) & x) {
            v |= g[y];
            if (!y) break;
          }
          return v;
        });
    for (const [n, ar] of open || []) get(n, ar);
    for (let line of text.split('\n')) {
      line = line.replace(/%.*$/, '');
      if (!line.trim()) continue;
      let q;
      if (/^\s*[^\s:=()]+\s*\([^()]*\)\s*=/.test(line)) {
        const parts = [];
        let deep = 0,
          cur = '';
        for (const c of line) {
          if (c === '(') deep++;
          if (c === ')') deep--;
          if ((c === ',' || c === ';') && !deep) {
            parts.push(cur);
            cur = '';
          } else cur += c;
        }
        parts.push(cur);
        for (const e of parts) {
          if (!e.trim()) continue;
          q = /^\s*([^\s:=()]+)\s*\(([^()]*)\)\s*=\s*([^=]+)$/.exec(e);
          if (!q) bad(`Write values as f(a) = b, not “${e.trim()}”.`);
          const L = q[2].split(',').map((s) => s.trim());
          if ([...L, q[3]].some((s) => !s.trim())) bad(`Something is missing in “${e.trim()}”.`);
          const r = get(subn(q[1]), L.length),
            args = L.map((s) => (/^[a-z][₀-₉]*$/.test(s) && !at.includes(s) ? { v: s } : { m: mask(s, e) })),
            same = r.rules.find((x) => x.args.every((a, i) => a.v === undefined && a.m === args[i].m));
          r.rules.push({ args, src: q[3], line: e });
          if (same && args.every((a) => a.v === undefined))
            (r.twice = r.twice || []).push([same, r.rules[r.rules.length - 1]]);
        }
        continue;
      }
      const m = /^\s*([^\s:=]+)\s*([:=])\s*(.*)$/.exec(line);
      if (!m) bad(`Write a name, then “:” or “=”, in “${line.trim()}”.`);
      const nm = subn(m[1] === '<>' ? '◇' : m[1]),
        b = m[3];
      if (m[2] === '=' && /[¬∧()→◇□]/.test(b)) {
        const r = get(nm, 0);
        if (r.rules.length) bad(`${nm} is already used.`);
        r.rules.push({ args: [], src: b, line });
        continue;
      }
      claim(nm);
      if (m[2] === '=') {
        const l = b.trim().split(/[\s,]+/);
        if ((q = /^random(?:\s+(additive|monotone))?$/i.exec(b.trim()))) {
          const w = (q[1] || '').toLowerCase(),
            t =
              w === 'additive'
                ? (() => {
                    const g = at.map(rnd);
                    return range(N).map((x) => g.reduce((s, v, i) => ((x >> i) & 1 ? s | v : s), 0));
                  })()
                : w === 'monotone'
                  ? joinBelow(range(N).map(() => rnd() & rnd() & (Math.random() < 0.5 ? 0 : N - 1)))
                  : range(N).map(rnd);
          ops.push([nm, 1, (x) => t[x]]);
        } else if (b.includes('|')) {
          const w = b.split('|').map((r) =>
            r
              .trim()
              .split(/[\s,]+/)
              .filter(Boolean),
          );
          if (w.length !== N || w.some((r) => r.length !== N))
            bad(`A table with rows needs ${N} rows of ${N} values, separated by |, in “${line.trim().slice(0, 40)}”.`);
          const t = w.map((r) => r.map((x) => mask(x, line)));
          ops.push([nm, 2, (x, y) => t[x][y]]);
        } else if (l.length > 1 && !b.includes('∨')) {
          if (l.length !== N)
            bad(
              `${nm} needs ${N} values, one for each element in the order 0, ${range(Math.min(N - 1, 4))
                .map((i) =>
                  range(k)
                    .filter((j) => ((i + 1) >> j) & 1)
                    .map((j) => at[j])
                    .join(''),
                )
                .join(', ')}, …. You gave ${l.length}.`,
            );
          const t = l.map((x) => mask(x, line));
          ops.push([nm, 1, (x) => t[x]]);
        } else {
          const v = mask(b, line);
          ops.push([nm, 0, () => v]);
        }
      } else if (b.includes('=')) {
        const T = Array.from({ length: k }, () => Array(k).fill(0));
        for (const e of b.split(/[,\s]+/).filter(Boolean)) {
          const q = /^(.)[;·]?(.)=(.*)$/u.exec(e);
          if (!q) bad(`Write products as ab=c, not “${e}”.`);
          T[one(q[1], line)][one(q[2], line)] |= mask(q[3], line);
        }
        ops.push([
          nm,
          2,
          (x, y) => {
            let r = 0;
            for (let i = 0; i < k; i++) if ((x >> i) & 1) for (let j = 0; j < k; j++) if ((y >> j) & 1) r |= T[i][j];
            return r;
          },
        ]);
      } else if (/→|>/.test(b)) {
        const R = Array.from({ length: k }, () => []);
        for (const e of b.split(',')) {
          if (!e.trim()) continue;
          const q = e.split(/→|->|>/);
          if (q.length !== 2) bad(`Write arrows as a→bc, separated by commas, in “${line.trim()}”.`);
          const v = mask(q[1], line);
          R[one(q[0], line)].push(...range(k).filter((j) => (v >> j) & 1));
        }
        ops.push([nm, 1, dia(R)]);
      } else {
        const cl = b.split('|').map((s) => mask(s, line));
        let u = 0;
        for (const c of cl) {
          if (u & c) bad(`The classes in “${line.trim()}” overlap.`);
          u |= c;
        }
        ops.push([
          nm,
          1,
          dia(
            range(k).map((i) => {
              const c = cl.find((c) => (c >> i) & 1) ?? 1 << i;
              return range(k).filter((j) => (c >> j) & 1);
            }),
          ),
        ]);
      }
    }
    // now the tables of the operations given by rules, in the order in which they were written
    const ground = [],
      lazy = new Set(),
      C = (x) => ({ c: x }),
      fill = (t, e) =>
        t.v !== undefined
          ? C(e[t.v])
          : t.o.name in own
            ? C(own[t.o.name])
            : { o: t.o.name, a: t.a.map((x) => fill(x, e)) },
      uses = (t) => (t.v !== undefined ? [] : [t.o.name, ...t.a.flatMap(uses)]);
    ops.forEach((o, ix) => {
      const r = o[3];
      if (!r) {
        tabs.set(
          o[0],
          range(N ** o[1]).map((q) => {
            const x = [];
            for (let j = 0; j < o[1]; j++) {
              x.unshift(q % N);
              q = (q / N) | 0;
            }
            return o[2](...x);
          }),
        );
        return;
      }
      const ar = r.ar ?? 1,
        nx = (x) => nm0[x],
        R = r.rules
          .map((u) => ({ ...u, vs: [...new Set(u.args.filter((a) => a.v !== undefined).map((a) => a.v))] }))
          .map((u) => {
            const w = value(u.src, u.vs, ix, u.line);
            return { ...u, ...w, late: uses(w.T).some((n) => lazy.has(n)), fixed: u.args.length - u.vs.length };
          });
      for (const [x, y] of r.twice || []) {
        const f = (u) => {
          const w = R[r.rules.indexOf(u)];
          return w.late ? u.src.trim() : w.f({});
        };
        if (f(x) !== f(y)) bad(`${r.nm}(${x.args.map((a) => nx(a.m)).join(', ')}) has two different values.`);
      }
      r.t = range(N ** ar).map((q) => {
        const x = [];
        let p = q;
        for (let j = 0; j < ar; j++) {
          x.unshift(p % N);
          p = (p / N) | 0;
        }
        let best = null,
          env = null;
        for (const u of R) {
          if (best && u.fixed <= best.fixed) continue;
          const e = {};
          if (
            u.args.every((a, i) =>
              a.v === undefined ? a.m === x[i] : e[a.v] === undefined ? ((e[a.v] = x[i]), true) : e[a.v] === x[i],
            )
          ) {
            best = u;
            env = e;
          }
        }
        if (best && best.late) {
          ground.push({ op: r.nm, q, l: { o: r.nm, a: x.map(C) }, r: fill(best.T, env), src: best.line.trim() });
          return -1;
        }
        if (!best) return open ? -1 : 0;
        const v = best.f(env);
        if (open)
          given.push({
            op: r.nm,
            q,
            v,
            one: best.vs.length === 0 && ar > 0,
            src: best.vs.length === 0 && ar > 0 ? `${r.nm}(${x.map(nx).join(', ')}) = ${nx(v)}` : best.line.trim(),
          });
        return v;
      });
      tabs.set(r.nm, r.t);
      if (open && r.t.includes(-1)) lazy.add(r.nm);
    });
    if (open)
      return {
        A: bao(
          name,
          at,
          ops.map((o) => [o[0], o[1], o[2]]),
        ),
        ground,
        given,
      };
    return bao(
      name,
      at,
      ops.map((o) => [o[0], o[1], o[2]]),
    );
  }
  // names for laws: what “f is …” stands for. u(t) applies the operation, g(s, t) the one with two arguments
  const LAWN = {
    1: {
      additive: (u) => [`${u('x ∨ y')} = ${u('x')} ∨ ${u('y')}`],
      multiplicative: (u) => [`${u('x ∧ y')} = ${u('x')} ∧ ${u('y')}`],
      monotone: (u) => [`${u('x')} ≤ ${u('x ∨ y')}`],
      antitone: (u) => [`${u('x ∨ y')} ≤ ${u('x')}`],
      normal: (u) => [`${u('0')} = 0`],
      idempotent: (u) => [`${u(u('x'))} = ${u('x')}`],
      involutive: (u) => [`${u(u('x'))} = x`],
      extensive: (u) => [`x ≤ ${u('x')}`],
      injective: (u) => [`${u('x')} = ${u('y')} ⇒ x = y`],
      constant: (u) => [`${u('x')} = ${u('y')}`],
      'self-dual': (u) => [`${u('¬x')} = ¬${u('x')}`],
      'closure operator': (u) => [`x ≤ ${u('x')}`, `${u(u('x'))} = ${u('x')}`, `${u('x')} ≤ ${u('x ∨ y')}`],
      'interior operator': (u) => [`${u('x')} ≤ x`, `${u(u('x'))} = ${u('x')}`, `${u('x')} ≤ ${u('x ∨ y')}`],
      homomorphism: (u) => [`${u('x ∨ y')} = ${u('x')} ∨ ${u('y')}`, `${u('¬x')} = ¬${u('x')}`],
    },
    2: {
      commutative: (g) => [`${g('x', 'y')} = ${g('y', 'x')}`],
      associative: (g) => [`${g(g('x', 'y', 1), 'z')} = ${g('x', g('y', 'z', 1))}`],
      idempotent: (g) => [`${g('x', 'x')} = x`],
      additive: (g) => [
        `${g('x ∨ y', 'z')} = ${g('x', 'z', 1)} ∨ ${g('y', 'z', 1)}`,
        `${g('x', 'y ∨ z')} = ${g('x', 'y', 1)} ∨ ${g('x', 'z', 1)}`,
      ],
      monotone: (g) => [`${g('x', 'z')} ≤ ${g('x ∨ y', 'z')}`, `${g('x', 'y')} ≤ ${g('x', 'y ∨ z')}`],
      normal: (g) => [`${g('0', 'x')} = 0`, `${g('x', '0')} = 0`],
    },
  };
  const LAWALT = {
    'join-preserving': 'additive',
    'meet-preserving': 'multiplicative',
    'order-preserving': 'monotone',
    isotone: 'monotone',
    monotonic: 'monotone',
    'order-reversing': 'antitone',
    antitonic: 'antitone',
    'an involution': 'involutive',
    involution: 'involutive',
    inflationary: 'extensive',
    closure: 'closure operator',
    'a closure': 'closure operator',
    interior: 'interior operator',
    'one-to-one': 'injective',
    '1-1': 'injective',
    endomorphism: 'homomorphism',
    'boolean homomorphism': 'homomorphism',
    'boolean endomorphism': 'homomorphism',
  };
  // splits the text of “From atoms” into values and conditions. Without conditions the algebra is ready: {alg}. Otherwise {vals, open, conds, list}
  function atomPlan(name, atoms, text) {
    const at = atomList(atoms),
      src = caseText(text),
      bad = (m) => {
        throw new Error(m);
      },
      atom = (w) => [...w].every((c) => at.includes(c)),
      isV = (s) => /^[a-z][0-9₀-₉]*$/.test(s) && !at.includes(s),
      isT = (s) => isV(s) && /^[t-z]/.test(s),
      isN = (s) =>
        new RegExp('^(?:[A-Za-zÀ-ɏͰ-Ͽ][A-Za-z0-9_₀-₉]*|[^A-Za-zÀ-ɏͰ-Ͽ0-9\\s]+)$').test(s) &&
        !/[∧∨¬→]/.test(s) &&
        !(/^[a-z]{2,}$/.test(s) && isT(s.slice(-1)));
    const el = (s) => {
        s = s.replace(/[\s{}∨]+/g, '');
        return s === '0' || s === '1' || s === '∅' || (s !== '' && atom(s));
      },
      plain = (s) => s.trim() === '' || el(s) || isV(s.trim()),
      WORD = '[A-Za-zÀ-ɏͰ-Ͽ][A-Za-z0-9_₀-₉]*',
      calls = (s) =>
        [...s.matchAll(new RegExp(`(${WORD})\\s*\\(`, 'g'))].map((m) => [subn(m[1]), m.index + m[0].length]),
      SY = /[◇□]/g;
    const arity = (s, i) => {
      let d = 0,
        n = 1;
      for (; i < s.length; i++) {
        if (s[i] === '(') d++;
        else if (s[i] === ')') {
          if (!d) return n;
          d--;
        } else if (s[i] === ',' && !d) n++;
      }
      return n;
    };
    // pieces of a line “f(a) = b, f(b) = 1”
    const parts = (l) => {
        if (/⇒/.test(l)) return [l];
        const q = splitC(l),
          semi = (x) => {
            const r = splitC(x.replace(/,/g, '\u0001').replace(/;/g, ','));
            return r.length > 1 && r.every((y) => /[=≤≥≠]/.test(y)) ? r.map((y) => y.replace(/\u0001/g, ',')) : [x];
          };
        return q.every((x) => /[=≤≥≠]/.test(x)) ? q.flatMap(semi) : [l];
      },
      conds = [],
      def = new Map(),
      dec = new Map(),
      L = [];
    for (let raw of src.split('\n')) {
      raw = raw.replace(/%.*$/, '').replace(ALL, '').trim();
      if (!raw) continue;
      let q;
      if ((q = /^(\S+)\s+is\s+(.+?)\.?$/i.exec(raw))) {
        L.push({ raw, op: subn(q[1]), laws: q[2] });
        continue;
      }
      if (/^[^\s:=()]+\s*:|^;\s*:/.test(raw)) {
        def.set(subn(raw.split(':')[0].trim()), null);
        L.push({ raw, val: raw });
        continue;
      }
      const line = wordsC(raw).replace(/≈/g, '=');
      if (/^[^\s=()]+\s*=\s*(random|[^=()]*$)/.test(line) && !/[⇒≤≥≠]/.test(line)) {
        const nm = line.split('=')[0].trim();
        if (
          !el(nm) &&
          isN(nm) &&
          !isT(nm) &&
          !(isV(nm) && new RegExp(`(?<![A-Za-z])${nm}(?![A-Za-z0-9₀-₉])`).test(line.slice(line.indexOf('=') + 1)))
        ) {
          def.set(subn(nm === '<>' ? '◇' : nm), null);
          L.push({ raw, val: raw });
          continue;
        }
      }
      for (const p of parts(line)) L.push({ raw: p === line ? raw : p.trim(), p });
    }
    // values: f(a) = b, or f(x) = a formula without f. Everything else is a condition
    const later = [];
    for (const l of L) {
      if (!l.p) continue;
      const p = l.p,
        eq = p.split('=');
      let q;
      if (
        !/[⇒≤≥≠]/.test(p) &&
        eq.length === 2 &&
        eq[1].trim() &&
        (q = /^\s*([^\s:=()¬∧∨→]+)\s*\(([^()]*)\)\s*$/.exec(eq[0])) &&
        isN(q[1]) &&
        !isT(q[1]) &&
        q[2].split(',').every(plain) &&
        new Set(
          q[2]
            .split(',')
            .map((s) => s.trim())
            .filter(isV),
        ).size === q[2].split(',').filter((s) => isV(s.trim())).length
      ) {
        const nm = subn(q[1]);
        if (!calls(eq[1]).some(([w]) => w === nm) && !((SY.lastIndex = 0), /[◇□]/.test(nm) && eq[1].includes(nm))) {
          l.nm = nm;
          l.val = p.trim();
          def.set(nm, q[2].split(',').length);
          continue;
        }
      }
      q = !/[⇒≤≥≠]/.test(p) && eq.length === 2 && /^\s*([^\s:=()]+)\s*$/.exec(eq[0]);
      if (
        q &&
        eq[1].trim() &&
        isN(q[1]) &&
        !el(q[1]) &&
        !isT(q[1]) &&
        !new RegExp(`(?<![A-Za-z])${q[1].replace(/[^A-Za-z0-9₀-₉_]/g, '\\$&')}(?![A-Za-z0-9₀-₉])`).test(eq[1])
      ) {
        l.nm = subn(q[1].trim());
        l.val = p.trim();
        def.set(l.nm, 0);
        continue;
      }
      later.push(l);
    }
    // the operations that only the conditions mention
    const see = (w, n) => {
      if (def.has(w) || ['∨', '∧', '¬'].includes(w)) return;
      if (isV(w) && /[t-z]/.test(w) && n === 1) bad(`There is no operation ${w}. The letters t to z are variables.`);
      if (dec.has(w) && dec.get(w) !== n && n !== undefined && dec.get(w) !== undefined)
        bad(`${w} is used with ${dec.get(w)} and with ${n} arguments.`);
      if (!dec.has(w) || dec.get(w) === undefined) dec.set(w, n);
    };
    const texts = [
      ...later.map((l) => l.p),
      ...L.filter((l) => l.val && l.p).map((l) => l.val.slice(l.val.indexOf('=') + 1)),
    ];
    for (const t of texts) {
      const X = typed(bao('', at.slice(0, 1)), t);
      for (const [w, i] of calls(X)) see(w, arity(X, i));
      for (const [c] of X.matchAll(SY))
        if (!(c === '□' && (def.has('◇') || X.includes('◇') || dec.has('◇'))) && !(c === '◇' && def.has('□')))
          see(c, 1);
      for (const [c] of X.matchAll(/[·∘⊗⊕;*+]/g)) see(c, 2);
      for (const [c] of X.matchAll(/⁻¹|′/g)) see(c, 1);
      // fx for f(x), when f, g or h is not an atom
      for (const [w] of X.matchAll(new RegExp(WORD, 'g')))
        if (/^[fgh]{1,3}[a-z]$/.test(w) && !def.has(w) && !atom(w))
          for (const c of w.slice(0, -1)) if (!at.includes(c)) see(c, 1);
    }
    const nameOf = (w) => {
      let s = w.trim().toLowerCase().replace(/\s+/g, ' '),
        not = false;
      const m = /^not\s+/.exec(s);
      if (m) {
        not = true;
        s = s.slice(m[0].length);
      }
      s = s.replace(/^(an?|the)\s+/, '');
      return [LAWALT[s] || s, not];
    };
    for (const l of L)
      if (l.laws) {
        const W = l.laws
          .split(/\s*,\s*(?:and\s+|but\s+)?|\s+and\s+|\s+but\s+/i)
          .filter(Boolean)
          .map(nameOf);
        for (const [w] of W)
          if (!LAWN[1][w] && !LAWN[2][w])
            bad(
              `“${w}” is not a name this page knows. It knows ${[...new Set([...Object.keys(LAWN[1]), ...Object.keys(LAWN[2])])].join(', ')}. You can also write the condition itself, such as f(f(x)) = f(x).`,
            );
        l.W = W;
        const two = W.some(([w]) => !LAWN[1][w]) ? 2 : 1;
        if (!def.has(l.op) && dec.get(l.op) === undefined) dec.set(l.op, W.some(([w]) => !LAWN[1][w]) ? 2 : undefined);
        l.two = two;
      }
    for (const l of L)
      if (l.laws) {
        let ar = def.get(l.op) ?? dec.get(l.op);
        if (ar === undefined || ar === null) {
          const v = L.find((x) => x.val && !x.p && subn(x.val.split(/[:=]/)[0].trim()) === l.op);
          ar =
            v && /^[^:]*:.*=/.test(v.val)
              ? 2
              : v &&
                  /=/.test(v.val) &&
                  !/random/.test(v.val) &&
                  v.val
                    .split('=')[1]
                    .trim()
                    .split(/[\s,]+/).length === 1
                ? 0
                : 1;
          if (dec.has(l.op)) dec.set(l.op, ar);
        }
        if (!LAWN[ar]) bad(`These names are for operations with one or two arguments, and ${l.op} has ${ar}.`);
        const o = l.op,
          simple = (t) => /^(\S|¬\S|\([^()]*\)|[^\s∧∨]+\([^()]*\))$/.test(t),
          br = (t) => (simple(t) ? t : `(${t})`),
          u = (t) => (/^[⁻′]/.test(o) ? br(t) + o : infix(o) ? o + br(t) : `${o}(${t})`),
          g = (s, t, inner) =>
            infix(o) ? (inner ? `(${br(s)} ${o} ${br(t)})` : `${br(s)} ${o} ${br(t)}`) : `${o}(${s}, ${t})`;
        for (const [w, not] of l.W) {
          const f = LAWN[ar][w];
          if (!f)
            bad(
              `“${w}” is a name for an operation with ${ar === 1 ? 'two arguments' : 'one argument'}, and ${o} has ${ar}.`,
            );
          const c = f(ar === 1 ? u : g);
          conds.push({
            title: `${o} is ${not ? 'not ' : ''}${/operator|homomorphism/.test(w) ? (/^[aeiou]/.test(w) ? 'an ' : 'a ') : ''}${w}`,
            src: c,
            not,
          });
        }
      }
    for (const l of later) {
      const t = l.raw.replace(/\s+/g, ' ').trim();
      conds.push({ title: t, src: [l.p.trim()], not: false });
    }
    if (!conds.length && !dec.size) return { alg: fromAtoms(name, atoms, text) };
    const plan = {
      vals: L.filter((l) => l.val)
        .map((l) => l.val)
        .join('\n'),
      open: [...dec].map(([n, ar]) => [n, ar ?? 1]),
      conds,
    };
    atomRead(name, atoms, plan);
    return { plan };
  }
  // the elements of A as constants, so that a condition can name them
  const withEls = (A) => ({
    ...A,
    ops: [
      ...A.ops,
      ...range(A.n)
        .map((x) => [lab(A, x), x])
        .filter(([l]) => /^[^\s()=,∨∧¬→⇒≤≥≠]+$/.test(l) && !A.ops.some((o) => o.name === l))
        .map(([l, x]) => ({ name: l, ar: 0, t: [x], el: true })),
    ],
  });
  const wordsA = (at, X, s) =>
    s.replace(/[A-Za-zÀ-ɏͰ-Ͽ]+/g, (w) =>
      [...w].length > 1 && !X.ops.some((o) => o.name === w) && [...w].every((c) => at.includes(c))
        ? `(${[...w].reduce((a, c) => (a ? `(${a} ∨ ${c})` : c), '')})`
        : w,
    );
  const opsIn = (e) => {
    const s = new Set(),
      go = (t) => {
        if (t.v === undefined) {
          s.add(t.o.name);
          t.a.forEach(go);
        }
      };
    for (const q of [e, ...e.prem]) {
      go(q.l);
      go(q.r);
    }
    return s;
  };
  function atomRead(name, atoms, plan) {
    const at = atomList(atoms),
      S = fromAtoms(name, atoms, plan.vals, plan.open),
      X = withEls(S.A);
    const C = plan.conds.map((c) => ({
      ...c,
      e: c.src.map((s) => {
        try {
          const e = seq(X, wordsA(at, X, s)),
            w = e.vs.find((v) => !/^[t-z][0-9₀-₉]*$/.test(v));
          if (w)
            throw new Error(`“${w}” is neither an atom nor an operation here. For variables, use the letters t to z.`);
          return e;
        } catch (x) {
          throw new Error(
            / in “/.test(x.message) || x.message.includes(`“${c.title}”`)
              ? x.message
              : `${x.message} This is in “${c.title}”.`,
          );
        }
      }),
    }));
    return { ...S, X, C, at };
  }
  /* fills in the values that a plan leaves open so that all conditions hold; lists one algebra of each isomorphism type */
  const search4 = ({ name = 'From atoms', atoms, plan, stop = 100, ms = 60000 }) => {
    const { A, X, C, at, ground, given } = atomRead(name, atoms, plan),
      n = A.n,
      k = at.length,
      T0 = Date.now(),
      els = n <= 16;
    const O = A.ops.slice(5).filter((o) => o.t.includes(-1)),
      isO = new Set(O.map((o) => o.name)),
      bad = (m) => {
        throw new Error(m);
      };
    const el = X.ops.filter((o) => o.el || o.name === '0' || o.name === '1'),
      con = (x) => {
        const o = el.find((o) => o.t[0] === x);
        return { o: o.name, a: [] };
      },
      own = (t) => (t.c !== undefined ? con(t.c) : { o: t.o, a: t.a.map(own) });
    const tests = C.map((c) => {
      const f = c.e.map((e) => tester(X, e));
      return { c, f, ok: () => (c.not ? f.some((x) => !x()) : f.every((x) => x())) };
    });
    const vals = (e, v) => e.vs.map((x, i) => `${x} = ${lab(A, v[i])}`).join(', ');
    // conditions about finished operations only are checked at once
    for (const { c, f, ok } of tests)
      if (!c.e.some((e) => [...opsIn(e)].some((o) => isO.has(o))) && !ok()) {
        const i = c.not ? -1 : f.findIndex((x) => !x()),
          e = c.e[i],
          v = e && !e.neg ? f[i].at() : null;
        bad(
          c.not || e.neg
            ? `With these values, ${c.not ? `“${c.title}” is false` : `“${c.title}” fails, because both sides are always equal`}.`
            : `With these values, ${c.title.includes(' is ') && c.src.length ? `${c.src[i]} fails` : `“${c.title}” fails`}${v && v.length ? ` for ${vals(e, v)}` : ''}.`,
        );
      }
    const sig = new Map(X.ops.map((o) => [o.name, o.ar])),
      fixT = X.ops.map((o) => [o.name, o.t.slice()]);
    const solve = (use, gr, giv, lim, all) => {
      const fix = new Map(fixT.map(([a, t]) => [a, t.slice()]));
      if (giv) for (const g of given) if (isO.has(g.op) && !giv.includes(g)) fix.get(g.op)[g.q] = -1;
      const ax = [
          ...gr.map((g) => ({ l: own(g.l), r: own(g.r) })),
          ...use.filter((t) => !t.c.not).flatMap((t) => t.c.e.filter((e) => !e.neg).map(axOf)),
        ],
        late = use.filter((t) => t.c.not || t.c.e.some((e) => e.neg));
      return finder.find1({ sig, ax, prem: [], goals: [] }, n, {
        ms: lim,
        fix,
        all: (M) => {
          for (const o of O) o.t.splice(0, o.t.length, ...M.ops.find((p) => p.name === o.name).t);
          return late.every((t) => t.ok()) ? all(M) : Date.now() - T0 > ms;
        },
      });
    };
    const PM = [];
    if (k <= 5) {
      const pg = (p, u) => {
        if (p.length === k) {
          PM.push(range(n).map((x) => p.reduce((m, y, i) => ((x >> i) & 1 ? m | (1 << y) : m), 0)));
          return;
        }
        for (let i = 0; i < k; i++)
          if (!((u >> i) & 1)) {
            p.push(i);
            pg(p, u | (1 << i));
            p.pop();
          }
      };
      pg([], 0);
    } else PM.push(range(n));
    const ext = A.ops.slice(5),
      from = PM.map((m) => {
        const v = [];
        m.forEach((y, x) => (v[y] = x));
        return new Map(
          [...new Set(ext.map((o) => o.ar))].map((a) => [
            a,
            range(n ** a).map((q) => {
              let r = 0,
                w = 1;
              for (let j = 0; j < a; j++) {
                r += v[q % n] * w;
                w *= n;
                q = (q / n) | 0;
              }
              return r;
            }),
          ]),
        );
      }),
      seen = new Set();
    const key = () => {
      let best = null;
      for (let j = 0; j < PM.length; j++) {
        const m = PM[j],
          s = ext
            .map((o) => {
              const f = from[j].get(o.ar);
              let r = '';
              for (let q = 0; q < o.t.length; q++) r += String.fromCharCode(48 + m[o.t[f[q]]]);
              return r;
            })
            .join('|');
        if (best === null || s < best) best = s;
      }
      return best;
    };
    const show1 = (o) =>
      o.ar === 0
        ? `${o.name} = ${lab(A, o.t[0])}`
        : o.ar === 1
          ? `${o.name} = ${o.t
              .slice(0, 64)
              .map((x) => lab(A, x))
              .join(' ')}${n > 64 ? ' …' : ''}`
          : `${o.name} = ${range(Math.min(n, 16))
              .map((x) =>
                o.t
                  .slice(x * n, x * n + Math.min(n, 16))
                  .map((y) => lab(A, y))
                  .join(' '),
              )
              .join(' | ')}${n > 16 ? ' …' : ''}`;
    let ways = 0,
      types = 0,
      last = Date.now(),
      halt = false,
      cut = false,
      out = [];
    const post = (done) => emit({ atoms: true, ways, types, out: out.splice(0), done });
    let r;
    try {
      r = solve(tests, ground, null, ms, () => {
        ways++;
        const q = key();
        if (!seen.has(q)) {
          seen.add(q);
          types++;
          if (types <= stop)
            out.push({
              name,
              n,
              labels: A.labels,
              ops: A.ops.map((o) => ({ name: o.name, ar: o.ar, t: o.t.slice() })),
              desc: O.map(show1).join('   '),
              w: O.reduce((s, o) => s + o.t.reduce((a, x) => a + pc(x), 0), 0),
            });
        }
        const t = Date.now();
        if (t - last > 200) {
          last = t;
          post(false);
        }
        if (t - T0 > ms) halt = true;
        if (types >= stop && t - T0 > 2500) cut = true;
        return halt || cut;
      });
    } catch (x) {
      if (x.message === 'big')
        bad(
          'These conditions need too many cases for this many atoms. Use fewer atoms, or fewer variables in a condition.',
        );
      throw x;
    }
    const full = r.done && !halt && !cut,
      res = {
        atoms: true,
        ways,
        types,
        complete: full,
        iso: k <= 5,
        ops: O.map((o) => o.name),
        order: A.labels.slice(0, 16),
      };
    post(true);
    // nothing fits: which of the values and conditions already exclude each other?
    if (!ways && full) {
      const T1 = Date.now(),
        one = (u, g, v) => {
          let hit = false;
          const q = solve(u, g, v, 1500, () => {
            hit = true;
            return true;
          });
          return hit ? true : q.done ? false : null;
        };
      let u = tests,
        g = ground,
        v = given.filter((x) => isO.has(x.op)),
        okay = true;
      const drop = (l, f) => {
        for (const x of l.slice()) {
          if (Date.now() - T1 > 8000) {
            okay = false;
            return l;
          }
          const m = l.filter((y) => y !== x);
          if (f(m) === false) l = m;
        }
        return l;
      };
      g = drop(g, (m) => one(u, m, v));
      if (v.length > 24) v = one(u, g, []) === false ? [] : v;
      else v = drop(v, (m) => one(u, g, m));
      u = drop(u, (m) => one(m, g, v));
      res.clash = [...new Set([...v, ...g].map((x) => x.src)), ...u.map((t) => t.c.title)];
      res.least = okay;
    }
    return res;
  };
  /* does a condition that is true in 𝔄 stay true in V(𝔄)? Equations do. If-then conditions stay true in SP(𝔄); in V(𝔄) they do when all subdirectly irreducible members satisfy them */
  function carry(A, src) {
    const X = withEls(A),
      at = A.labels ? [...new Set(A.labels.filter((l) => [...l].length === 1 && !/[01]/.test(l)))] : [],
      e = typeof src === 'string' ? seq(X, wordsA(at, X, src)) : src,
      els = X.ops.filter((o) => o.el).map((o) => o.name),
      names = [...opsIn(e)].some((o) => els.includes(o)),
      t = tester(X, e);
    if (!t()) {
      const v = e.neg ? null : t.at();
      return {
        ok: false,
        v: undefined,
        line: `It is false in 𝔄${v && v.length ? `, for example for ${e.vs.map((x, i) => `${x} = ${lab(A, v[i])}`).join(', ')}` : ''}.`,
      };
    }
    if (names) return { ok: true, v: undefined, line: 'It names elements of 𝔄, so it is about 𝔄 alone.' };
    if (e.neg)
      return {
        ok: true,
        v: undefined,
        line: 'It says that an equation fails in 𝔄. Other algebras in V(𝔄), such as the one with a single element, may satisfy the equation.',
      };
    if (!e.prem.length && !e.neq) return { ok: true, v: true, line: 'It is an equation, so it holds in all of V(𝔄).' };
    // as a list of alternatives: with exactly one “=” among them it is a quasi-equation, whatever side the ≠ stands on
    const alt = e.prem.filter((p) => p.neq).length + (e.neq ? 0 : 1);
    if (!alt)
      return {
        ok: true,
        v: false,
        line: 'It is false in the algebra with a single element, so it does not hold in all of V(𝔄).',
      };
    if (alt > 1) {
      let sq = '';
      if (A.n <= 16) {
        const P = product([A, A]),
          f = tester(P, seq(P, typeof src === 'string' ? src : ''));
        if (P.n ** e.vs.length <= 1e6 && !f()) sq = ' It fails in 𝔄 × 𝔄.';
      }
      return {
        ok: true,
        v: sq ? false : undefined,
        line: `It leaves a choice between ${alt} equations, so it is not a quasi-equation. It holds in every subalgebra of 𝔄, but products need not satisfy it.${sq}`,
      };
    }
    let S = null,
      cd = null;
    try {
      cd = latRed(A) ? true : cdv(A, 4000).v;
      S = siv(A);
    } catch (x) {
      if (!(x instanceof Cap)) throw x;
    }
    const what = 'It holds in SP(𝔄), as every quasi-equation that is true in 𝔄.';
    if (!S)
      return {
        ok: true,
        v: null,
        line: `${what} Whether it holds in V(𝔄) is undecided, because 𝔄 has too many subalgebras or congruences.`,
      };
    for (const D of S) {
      const q = seq(D, src),
        f = tester(D, q);
      if (!f()) {
        const v = f.at();
        let own = D.n === A.n;
        try {
          own = own || cons(A, 1500).some((p) => nbl(p) === D.n && iso(quot(A, p), D));
        } catch (x) {
          if (!(x instanceof Cap)) throw x;
        }
        return {
          ok: true,
          v: false,
          line: `${what} It fails in V(𝔄): ${own ? '𝔄 has a quotient' : 'a subalgebra of 𝔄 has a quotient'} with ${plural(D.n, 'element')} where it fails for ${q.vs.map((x, i) => `${x} = ${lab(D, v[i])}`).join(', ')}.`,
          alg: { ...strip(D), name: `${A.name}, quotient` },
        };
      }
    }
    return cd
      ? { ok: true, v: true, line: 'It holds in all of V(𝔄), since it holds in every subdirectly irreducible member.' }
      : { ok: true, v: null, line: `${what} Whether it holds in all of V(𝔄) is not decided here.` };
  }
  RUN.conds = (A, { list, ways, types }) => {
    if (!Array.isArray(list) || list.length > 60) throw new Error('No conditions.');
    const rows = [];
    for (const c of list) {
      const src = (Array.isArray(c.src) ? c.src : []).slice(0, 6).map((s) => String(s).slice(0, 400)),
        title = String(c.title || src.join(', ')).slice(0, 400);
      if (c.not) {
        rows.push({
          title,
          v: undefined,
          lines: ['It says that something fails in 𝔄, so it is about 𝔄 alone.'],
          terms: [],
        });
        continue;
      }
      const r = src.map((s) => carry(A, s)),
        bad = r.find((x) => !x.ok),
        v = bad
          ? undefined
          : r.some((x) => x.v === false)
            ? false
            : r.some((x) => x.v === null)
              ? null
              : r.some((x) => x.v === undefined)
                ? undefined
                : true,
        own = src.length > 1 || title !== src[0];
      rows.push({
        title,
        v,
        lines: [
          ...(own ? [`${src.join('; ')}.`] : []),
          ...new Set(
            (bad
              ? [bad]
              : src.length > 1 && v === true
                ? [
                    r.some((x) => /subdirectly/.test(x.line))
                      ? r.find((x) => /subdirectly/.test(x.line))
                      : { line: src.length > 1 ? 'These are equations, so they hold in all of V(𝔄).' : r[0].line },
                  ]
                : r
            ).map((x) => x.line),
          ),
        ],
        terms: [],
        ...(r.find((x) => x.alg) ? { alg: r.find((x) => x.alg).alg } : {}),
      });
    }
    const w =
      ways > 1
        ? [
            types === 1
              ? `There are ${ways.toLocaleString('en')} ways to fill in the values you left open, and they all give the same algebra up to isomorphism.`
              : `This is one of ${types.toLocaleString('en')} algebras, up to isomorphism, that fit your values and conditions.`,
          ]
        : ways === 1
          ? ['Only one algebra fits your values and conditions.']
          : [];
    return {
      v: undefined,
      title: 'Do the conditions hold in V(𝔄)?',
      lines: [...w, '𝔄 satisfies all of them. Yes means: every algebra in V(𝔄) does too.'],
      rows,
    };
  };
  // the algebra of n-ary relations on {0,…,m-1} generated by the given relations; its atoms are found by splitting blocks until nothing splits
  function setAlg({ n, m, kind, rels, name }) {
    const P = valuations(m, n),
      N = P.length,
      id = new Map(P.map((p, i) => [p.join(), i])),
      bad = (t) => {
        throw new Error(t);
      };
    if (!(m >= 1 && m <= 8) || !(n >= 1 && n <= 3) || N > 512) bad('Choose a base of 1 to 8 elements.');
    if (kind === 'rel' && n !== 2) bad('Relation algebras need dimension 2.');
    let blk = Array(N).fill(0);
    const split = (f) => {
      const key = blk.map((b, i) => b + '|' + (f(i) ? 1 : 0)),
        ix = new Map();
      key.forEach((k) => {
        if (!ix.has(k)) ix.set(k, ix.size);
      });
      const more = ix.size > new Set(blk).size;
      blk = key.map((k) => ix.get(k));
      return more;
    };
    const R = rels
      .split('\n')
      .filter((l) => l.trim())
      .map((l) => {
        const q = /^\s*([^\s:=]+)\s*[:=]\s*(.*)$/.exec(l);
        if (!q) bad(`Write a relation as R: 01 12, not “${l.trim()}”.`);
        const t = /\(/.test(q[2])
          ? [...q[2].matchAll(/\(([^)]*)\)/g)].map((x) =>
              x[1]
                .split(/[\s,]+/)
                .filter(Boolean)
                .map(Number),
            )
          : q[2]
              .replace(/[{}]/g, '')
              .split(/[\s,]+/)
              .filter(Boolean)
              .map((s) => [...s].map(Number));
        if (t.some((v) => v.length !== t[0].length || v.length > n || v.some((x) => !(x >= 0 && x < m))))
          bad(`${q[1]} needs tuples of the same length, at most ${n}, with entries from 0 to ${m - 1}.`);
        const S = new Set(t.map((v) => v.join()));
        return { name: q[1], has: (i) => S.has(P[i].slice(0, t[0]?.length || 0).join()) };
      });
    for (const r of R) split(r.has);
    if (kind !== 'df') for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) split((p) => P[p][i] === P[p][j]);
    const line = (i) => range(N).map((p) => P[p].filter((_, k) => k !== i).join()),
      L = range(n).map(line),
      swap = P.map((p) => (n === 2 ? id.get([p[1], p[0]].join()) : 0));
    const comp = (b, c) => {
      const s = new Set();
      for (let p = 0; p < N; p++)
        if (blk[p] === b)
          for (let y = 0; y < m; y++) if (blk[id.get([P[p][1], y].join())] === c) s.add(id.get([P[p][0], y].join()));
      return s;
    };
    for (let go = true; go;) {
      go = false;
      const B = [...new Set(blk)],
        old = blk.slice(),
        parts = B.map((b) => new Set(range(N).filter((p) => old[p] === b)));
      if (B.length > MAXAT)
        bad(
          `The generated algebra has at least ${B.length} atoms, so 2 to that power elements. The limit is ${MAXAT} atoms.`,
        );
      if (kind === 'rel') {
        const cs = [];
        for (const b of B) for (const c of B) cs.push(comp(b, c));
        for (const s of cs) if (split((p) => s.has(p))) go = true;
        for (const s of parts) if (split((p) => s.has(swap[p]))) go = true;
      } else
        for (const s of parts)
          for (let i = 0; i < n; i++) {
            const ls = new Set([...s].map((p) => L[i][p]));
            if (split((p) => ls.has(L[i][p]))) go = true;
          }
    }
    const k = new Set(blk).size;
    if (k > MAXAT)
      bad(`The generated algebra has ${k} atoms, so 2 to that power elements. The limit is ${MAXAT} atoms.`);
    const re = new Map();
    blk.forEach((b) => {
      if (!re.has(b)) re.set(b, re.size);
    });
    blk = blk.map((b) => re.get(b));
    const at = [...'abcdefgh'].slice(0, k),
      mk1 = (f) => range(N).reduce((s, p) => (f(p) ? s | (1 << blk[p]) : s), 0),
      ops = [];
    if (kind === 'rel') {
      const T = range(k).map((b) => range(k).map((c) => [...comp(b, c)].reduce((s, p) => s | (1 << blk[p]), 0))),
        cv = range(k).map((b) => 1 << blk[swap[blk.indexOf(b)]]),
        bits = (x) => range(k).filter((i) => (x >> i) & 1);
      ops.push(
        [';', 2, (x, y) => bits(x).reduce((s, i) => bits(y).reduce((r, j) => r | T[i][j], s), 0)],
        ['conv', 1, (x) => bits(x).reduce((s, i) => s | cv[i], 0)],
      );
      const d = mk1((p) => P[p][0] === P[p][1]);
      ops.push(['Id', 0, () => d]);
    } else {
      for (let i = 0; i < n; i++) {
        const see = range(k).map(() => new Set()),
          by = new Map();
        for (let p = 0; p < N; p++) {
          const l = L[i][p];
          if (!by.has(l)) by.set(l, new Set());
          by.get(l).add(blk[p]);
        }
        for (let p = 0; p < N; p++) for (const b of by.get(L[i][p])) see[blk[p]].add(b);
        const D = dia(see.map((s) => [...s]));
        ops.push(['c' + DIG[i], 1, D]);
      }
      if (kind !== 'df')
        for (let i = 0; i < n; i++)
          for (let j = i + 1; j < n; j++) {
            const d = mk1((p) => P[p][i] === P[p][j]);
            ops.push(['d' + DIG[i] + DIG[j], 0, () => d]);
          }
    }
    const A = bao(
        name || (kind === 'rel' ? 'Relation' : kind === 'df' ? 'Diagonal-free' : 'Cylindric') + ' set algebra',
        at,
        ops,
      ),
      show = (b) => {
        const t = P.filter((_, p) => blk[p] === b).map((p) => p.join(''));
        return (
          at[b] + ' = {' + (t.length > 12 ? t.slice(0, 12).join(', ') + `, … ${t.length} in all` : t.join(', ')) + '}'
        );
      };
    return { A, atoms: range(k).map(show), rels: R.map((r) => `${r.name} = ${A.labels[mk1(r.has)]}`) };
  }

  /* ---------- cylindric and relation algebra axioms ---------- */
  const digits = (s) => [...s].map((c) => (DIG.includes(c) ? DIG.indexOf(c) : +c));
  function bool(A) {
    if (!boolRed(A)) return null;
    const n = A.n,
      [a, b] = latRed(A);
    let J = A.ops[a].t,
      M = A.ops[b].t;
    if (/∧|meet|and/i.test(A.ops[a].name) || /∨|join|or/i.test(A.ops[b].name)) [J, M] = [M, J];
    let lo = 0,
      hi = 0;
    for (let x = 1; x < n; x++) {
      lo = M[lo * n + x];
      hi = J[hi * n + x];
    }
    const N = A.ops.find((o) => o.ar === 1 && o.t.every((y, x) => J[x * n + y] === hi && M[x * n + y] === lo)).t;
    return {
      n,
      J: (x, y) => J[x * n + y],
      M: (x, y) => M[x * n + y],
      N: (x) => N[x],
      lo,
      hi,
      le: (x, y) => M[x * n + y] === x,
      at: range(n).filter((x) => x !== lo && range(n).every((y) => M[x * n + y] === lo || M[x * n + y] === x)),
    };
  }
  // N. Bezhanishvili's criterion: a finite CA2 is not representable iff some diagonal atom is alone in its cell while a cell in its row or column has two atoms
  function rep2(B, c0, c1, d) {
    const { at, le, M } = B,
      same = (c, x, y) => le(x, c[y]),
      cell = (x) => at.filter((y) => same(c0, x, y) && same(c1, x, y)),
      dg = at.filter((x) => le(x, d));
    for (const e of dg) {
      if (cell(e).length > 1) continue;
      for (const y of at)
        if ((same(c0, e, y) || same(c1, e, y)) && cell(y).length > 1)
          return { ok: false, e, two: cell(y).slice(0, 2), row: same(c0, e, y) ? 'c₀' : 'c₁' };
    }
    // least base for a simple algebra: one part for each diagonal atom
    const parts = dg.map((e) => {
      const own = cell(e).length;
      if (own === 1) return 1;
      let p = own;
      for (const y of at)
        if (same(c0, e, y) || same(c1, e, y)) {
          const k = cell(y).length;
          if (!cell(e).includes(y)) p = Math.max(p, k);
        }
      return p;
    });
    return { ok: true, base: parts.reduce((s, p) => s + p, 0), parts };
  }
  RUN.axioms = (A) => {
    const title = 'Cylindric and relation algebra axioms',
      B = bool(A),
      n = A.n,
      L = (x) => lab(A, x),
      rows = [];
    const cs = new Map(),
      ds = new Map();
    for (const o of A.ops) {
      let m;
      if (o.ar === 1 && (m = /^c([₀-₉0-9])$/.exec(o.name))) cs.set(digits(m[1])[0], o.t);
      if (o.ar === 0 && (m = /^d([₀-₉0-9])([₀-₉0-9])$/.exec(o.name))) {
        const [i, j] = digits(m[1] + m[2]);
        ds.set(i + ',' + j, o.t[0]);
        ds.set(j + ',' + i, o.t[0]);
      }
    }
    const g = (nm) => A.ops.find((o) => o.name === nm),
      comp = [';', '∘', '·'].map(g).find((o) => o && o.ar === 2),
      conv = ['conv', '˘', '⌣'].map(g).find((o) => o && o.ar === 1),
      Id = ['Id', '1′', "1'"].map(g).find((o) => o && o.ar === 0);
    if (!cs.size && !(comp && conv && Id))
      return {
        v: 'na',
        title,
        lines: [
          'This reads the operations by name. It needs c₀, c₁, … and d₀₁, … for a cylindric algebra, or Id, ; and conv for a relation algebra.',
        ],
      };
    if (!B)
      return {
        v: n > 200 ? null : false,
        title,
        lines: [
          n > 200
            ? 'Available for up to 200 elements.'
            : 'There is no Boolean algebra underneath: the operations need ∨, ∧ and ¬ of a Boolean algebra.',
        ],
      };
    const { J, M, N, lo, hi, le } = B;
    let all = true;
    const S = DIG;
    const ax = (t, vars, f, cite) => {
      let bad = null;
      const run = (k, v) => {
        if (bad) return;
        if (k === vars.length) {
          if (!f(...v)) bad = v;
          return;
        }
        for (let x = 0; x < n && !bad; x++) run(k + 1, [...v, x]);
      };
      run(0, []);
      if (bad) all = false;
      rows.push(
        row(
          t,
          !bad,
          bad
            ? bad.length
              ? 'It fails for ' + bad.map((x, i) => vars[i] + ' = ' + L(x)).join(', ') + '.'
              : 'It fails.'
            : 'It holds for all values.',
          cite,
        ),
      );
    };
    if (cs.size) {
      const dim = Math.max(...cs.keys()) + 1;
      for (let i = 0; i < dim; i++) if (!cs.has(i)) return { v: null, title, lines: [`c${S[i]} is missing.`] };
      const I = range(dim),
        df = !ds.size,
        C = (i) => cs.get(i);
      if (!df)
        for (const i of I)
          for (const j of I)
            if (i < j && !ds.has(i + ',' + j)) return { v: null, title, lines: [`d${S[i]}${S[j]} is missing.`] };
      const D = (i, j) => (i === j ? hi : ds.get(i + ',' + j)),
        H = 'Henkin, Monk and Tarski, Definition 1.1.1';
      for (const i of I) {
        const c = C(i),
          k = 'c' + S[i];
        ax(`${k}0 = 0`, [], () => c[lo] === lo, H);
        ax(`x ≤ ${k}x`, ['x'], (x) => le(x, c[x]), H);
        ax(`${k}(x ∧ ${k}y) = ${k}x ∧ ${k}y`, ['x', 'y'], (x, y) => c[M(x, c[y])] === M(c[x], c[y]), H);
      }
      for (const i of I)
        for (const j of I)
          if (i < j) ax(`c${S[i]}c${S[j]}x = c${S[j]}c${S[i]}x`, ['x'], (x) => C(i)[C(j)[x]] === C(j)[C(i)[x]], H);
      if (!df) {
        for (const i of I)
          for (const j of I)
            if (i <= j)
              for (const k of I)
                if (k !== i && k !== j)
                  ax(
                    i === j
                      ? `c${S[k]}d${S[Math.min(i, k)]}${S[Math.max(i, k)]} = 1`
                      : `d${S[i]}${S[j]} = c${S[k]}(d${S[Math.min(i, k)]}${S[Math.max(i, k)]} ∧ d${S[Math.min(k, j)]}${S[Math.max(k, j)]})`,
                    [],
                    () => C(k)[M(D(i, k), D(k, j))] === D(i, j),
                    H,
                  );
        for (const i of I)
          for (const j of I)
            if (i !== j) {
              const q = `d${S[Math.min(i, j)]}${S[Math.max(i, j)]}`;
              ax(
                `c${S[i]}(${q} ∧ x) ∧ c${S[i]}(${q} ∧ ¬x) = 0`,
                ['x'],
                (x) => M(C(i)[M(D(i, j), x)], C(i)[M(D(i, j), N(x))]) === lo,
                H,
              );
            }
      }
      const cls = (df ? 'Df' : 'CA') + S[dim];
      if (all) {
        let v = null,
          w = '',
          r = null;
        if (dim === 1) {
          v = true;
          w = 'Every CA₁ is representable.';
        } else if (df && dim === 2) {
          v = true;
          w = 'Every Df₂ is representable (Henkin).';
        } else if (dim === 2) {
          r = rep2(B, C(0), C(1), D(0, 1));
          v = r.ok;
          w = r.ok
            ? 'No diagonal atom is alone in its cell next to a cell with two atoms, so the algebra is representable.' +
              (isSimple(A)
                ? ` The smallest base has ${r.base} element${r.base === 1 ? '' : 's'}; this number is worked out for this page, not quoted.`
                : '')
            : `The diagonal atom ${L(r.e)} is alone in its cell, so it would stand for a single point. Then ${L(r.two[0])} and ${L(r.two[1])}, which share a cell and lie under ${r.row}${L(r.e)}, could not both be there.`;
        } else w = `Not decided here. For dimension ${dim} there is no finite set of axioms that settles it (Monk).`;
        rows.push(
          row(
            'Representable',
            v,
            w,
            dim === 2 && !df ? 'N. Bezhanishvili, Varieties of two-dimensional cylindric algebras II, Theorem 3.4' : '',
          ),
        );
      }
      return {
        v: all,
        title: `Is it a ${cls}?`,
        lines: [all ? `Yes: 𝔄 satisfies the axioms of ${cls}.` : `No: 𝔄 breaks at least one axiom of ${cls}.`],
        rows,
      };
    }
    const c = comp.t,
      k = conv.t,
      e = Id.t[0],
      T = 'Tarski’s axioms',
      o = comp.name,
      m = (x, y) => c[x * n + y];
    ax(`x ${o} (y ${o} z) = (x ${o} y) ${o} z`, ['x', 'y', 'z'], (x, y, z) => m(x, m(y, z)) === m(m(x, y), z), T);
    ax(
      `(x ∨ y) ${o} z = (x ${o} z) ∨ (y ${o} z)`,
      ['x', 'y', 'z'],
      (x, y, z) => m(J(x, y), z) === J(m(x, z), m(y, z)),
      T,
    );
    ax(`x ${o} Id = x`, ['x'], (x) => m(x, e) === x, T);
    ax('conv conv x = x', ['x'], (x) => k[k[x]] === x, T);
    ax('conv(x ∨ y) = conv x ∨ conv y', ['x', 'y'], (x, y) => k[J(x, y)] === J(k[x], k[y]), T);
    ax(`conv(x ${o} y) = conv y ${o} conv x`, ['x', 'y'], (x, y) => k[m(x, y)] === m(k[y], k[x]), T);
    ax(`conv x ${o} ¬(x ${o} y) ≤ ¬y`, ['x', 'y'], (x, y) => le(m(k[x], N(m(x, y))), N(y)), T);
    if (all) {
      const a = B.at.length,
        red = (X, t) => ({ name: '', n: X.n, ops: t.map(([ar, t], i) => ({ name: 'o' + i, ar, t })) }),
        jo = Array(n * n);
      for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) jo[x * n + y] = J(x, y);
      let mck = false;
      if (a === 4) {
        const K = Object.values(EXL)
            .flat()
            .find((e) => e[0].startsWith('McKenzie'))[3](),
          f = (q) => K.ops.find((o) => o.name === q).t;
        mck = iso(
          red(A, [
            [2, jo],
            [2, c],
            [1, k],
            [0, [e]],
          ]),
          red(K, [
            [2, f('∨')],
            [2, f(';')],
            [1, f('conv')],
            [0, f('Id')],
          ]),
        );
      }
      if (mck)
        rows.push(
          row(
            'Representable',
            false,
            'It is isomorphic to McKenzie’s algebra. There a is a strict order in which any two points have a common lower and a common upper bound, and any two comparable points have a point incomparable to both. For incomparable x and y, take l below and u above both, then z incomparable to l and u. So z is incomparable to x and y as well, but no three points are pairwise incomparable.',
            'McKenzie',
          ),
        );
      else
        rows.push(
          row(
            'Representable',
            a <= 3 ? true : null,
            a <= 3
              ? 'Every relation algebra with at most 3 atoms is representable.'
              : 'Not decided here. No algorithm decides it for all finite relation algebras (Hirsch and Hodkinson).',
            a <= 3 ? 'Andréka and Maddux' : '',
          ),
        );
    }
    return {
      v: all,
      title: 'Is it a relation algebra?',
      lines: [all ? 'Yes: 𝔄 satisfies Tarski’s axioms.' : 'No: 𝔄 breaks at least one of Tarski’s axioms.'],
      rows,
    };
  };

  /* ---------- more constructions ---------- */
  // the subdirect products of A and B, as subuniverses of the product; each says over which quotient it is a fibre product
  RUN.subdir = (A, { B, cap }) => {
    const title = 'Subdirect products of 𝔄 and 𝔅';
    if (!similar(A, B))
      return { v: 'na', title, lines: ['𝔄 and 𝔅 need operations of the same arities, in the same order.'] };
    if (A.n * B.n > 150)
      return { v: undefined, title, lines: ['Available when the product has at most 150 elements.'] };
    const P = product([A, B]),
      a = (x) => (x / B.n) | 0,
      b = (x) => x % B.n;
    let S;
    try {
      S = subs(P, 3000);
    } catch (e) {
      if (!(e instanceof Cap)) throw e;
      return { v: null, title, lines: ['𝔄 × 𝔅 has more than 3,000 subuniverses, too many to go through.'] };
    }
    const L = S.filter((s) => new Set(s.map(a)).size === A.n && new Set(s.map(b)).size === B.n),
      info = L.map((s) => {
        const has = new Set(s),
          by = range(A.n).map((x) => s.filter((p) => a(p) === x).map(b));
        let dif = true;
        for (let x = 0; x < A.n && dif; x++)
          for (let y = 0; y < A.n && dif; y++)
            if (by[x].some((z) => by[y].includes(z)) && by[x].join() !== by[y].join()) dif = false;
        return { s, size: s.length, q: dif ? new Set(by.map((r) => r.join())).size : 0 };
      }).sort((x, y) => x.size - y.size);
    const fib = info.filter((i) => i.q).length,
      types = [];
    if (info.length <= 400)
      for (const i of info) {
        if (types.length >= 12) break;
        const D = subAlg(P, i.s, `${A.name} ×ₛ ${B.name}`);
        if (!types.some((T) => T.D.n === D.n && guard(() => iso(T.D, D), false))) types.push({ D, i });
      }
    return {
      v: undefined,
      title,
      lines: [
        `𝔅 = ${B.name}. There ${info.length === 1 ? 'is 1 subdirect product' : `are ${info.length} subdirect products`} inside 𝔄 × 𝔅, with ${[...new Set(info.map((i) => i.size))].join(', ')} elements.`,
        fib === info.length
          ? 'Every one is a fibre product: 𝔄 and 𝔅 glued along a common quotient.'
          : `${fib} of them ${fib === 1 ? 'is a fibre product' : 'are fibre products'}, that is, 𝔄 and 𝔅 glued along a common quotient. In a congruence permutable variety all would be (Fleischer, BS IV 10.1).`,
        ...(types.length >= 12 ? ['The first 12 isomorphism types can be opened below.'] : []),
      ],
      terms: types.map(
        ({ D, i }) => `${D.n} elements${i.q ? `, over a quotient with ${i.q}` : ', not a fibre product'}`,
      ),
      algs: types.map((t) => t.D),
    };
  };
  // the coproduct or pushout: generated by the images of B and C inside the product over all compatible pairs of maps
  function coproduct(K, B, C, S, q, cap) {
    const cols = new Map();
    let pairs = 0;
    for (let d = 0; d < K.length; d++) {
      const D = K[d],
        hb = homs(B, D),
        hc = homs(C, D);
      for (const u of hb)
        for (const v of hc) {
          if (S && !S.every((y, x) => u[y] === v[q[x]])) continue;
          pairs++;
          const k = d + ':' + u.join() + '|' + v.join();
          if (!cols.has(k)) cols.set(k, { D, u, v });
          if (cols.size > 5000) throw new Cap(5000);
        }
    }
    const c = [...cols.values()];
    if (!c.length) return { n: 1, triv: true, i: Array(B.n).fill(0), j: Array(C.n).fill(0), pairs };
    const X = closure(
      c.map((o) => o.D),
      [...range(B.n).map((x) => c.map((o) => o.u[x])), ...range(C.n).map((y) => c.map((o) => o.v[y]))],
      { cap, work: cap * 4e5 },
    );
    X.algs = c.map((o) => o.D);
    return {
      n: X.size,
      X,
      i: range(B.n).map((x) => X.find(c.map((o) => o.u[x]))),
      j: range(C.n).map((y) => X.find(c.map((o) => o.v[y]))),
      pairs,
    };
  }
  RUN.coprod = (A, { B, C, S, q, cap }) => {
    const am = !!S,
      cd = similar(A, B) && similar(A, C) ? cdv(A, cap) : null;
    const what = am ? 'Pushout' : 'Coproduct';
    if (!cd)
      return {
        v: 'na',
        title: what,
        lines: ['All three algebras must have operations of the same arities, in the same order.'],
      };
    const K = cd.v ? siv(A) : [A],
      where = cd.v ? 'V(𝔄)' : 'ISP(𝔄)',
      title = `${what} in ${where}`,
      who = `𝔅₁ = ${B.name}, 𝔅₂ = ${C.name}` + (am ? `, over ${setL(B, S)}.` : '.');
    for (const [X, xn] of [
      [B, '𝔅₁'],
      [C, '𝔅₂'],
    ]) {
      const s =
        X.n > 1
          ? separate(
              X,
              K.flatMap((D) => homs(X, D)),
            )
          : null;
      if (s)
        return {
          v: 'na',
          title,
          lines: [who, `${xn} is not in ${where}: ${lab(X, s[0])} and ${lab(X, s[1])} cannot be separated.`],
        };
    }
    let r;
    try {
      r = coproduct(K, B, C, S || null, q, Math.min(cap, 5000));
    } catch (e) {
      if (!(e instanceof Cap)) throw e;
      return {
        v: null,
        title,
        lines: [
          who,
          e.late
            ? `It is finite, with at least ${N0(e.cap)} elements. The computation stopped there.`
            : `It is finite, but larger than the limit of ${N0(e.cap)}.`,
        ],
      };
    }
    const inj = (l) => new Set(l).size === l.length,
      ib = inj(r.i),
      ic = inj(r.j),
      base = am ? new Set(S.map((x) => r.i[x])) : null,
      meet = [...new Set(r.i)].filter((x) => r.j.includes(x)),
      lines = [
        who,
        `It has ${plural(r.n, 'element')}.` +
          (cd.v
            ? ''
            : ' V(𝔄) is not known to be congruence distributive, so this is computed in the quasivariety ISP(𝔄).'),
        ib && ic
          ? `𝔅₁ and 𝔅₂ both embed in it.${am ? (meet.length === base.size ? ' Their images meet exactly in the common part, so this is a strong amalgam.' : ` Their images share ${meet.length} elements, more than the common part, so there is no strong amalgam.`) : ''}`
          : `${!ib && !ic ? 'Neither 𝔅₁ nor 𝔅₂ embeds' : ib ? '𝔅₂ does not embed' : '𝔅₁ does not embed'} in it${am ? `, so there is no amalgam in ${where}.` : '.'}`,
      ];
    let alg = null;
    if (r.n <= 200) {
      if (r.triv) alg = { name: what, n: 1, ops: A.ops.map((o) => ({ name: o.name, ar: o.ar, t: [0] })) };
      else {
        const nm = Array(r.n).fill(null);
        r.i.forEach((e, x) => {
          nm[e] = lab(B, x) + '₁';
        });
        r.j.forEach((e, y) => {
          nm[e] = nm[e] ? nm[e].replace(/₁$/, '') : lab(C, y) + '₂';
        });
        let k = 0;
        const used = new Set(nm.filter(Boolean));
        const lb = nm.map((l) => {
          if (l) return l;
          while (used.has('e' + k)) k++;
          return 'e' + k++;
        });
        alg = closureAlg(
          A,
          r.X,
          `${what.toLowerCase()} of ${B.name} and ${C.name}`,
          new Set(lb).size === lb.length ? lb : undefined,
        );
      }
    }
    return {
      v: am ? ib && ic : undefined,
      ...(am ? { two: ['Amalgam', 'Strong'], v2: ib && ic && meet.length === base.size } : {}),
      title,
      lines,
      ...(alg ? { alg } : {}),
      map: { i: r.i, j: r.j },
      size: r.n,
    };
  };

  /* ---------- free algebras with defining relations (UAL 2.5.10) ---------- */
  // letters for k generators that name no operation and no element of 𝔄
  const genNames = (A, k) =>
    [...VN, 't', 's', 'r', 'q', 'p', ...range(k).map((i) => 'x' + lown(i + 1))]
      .filter((v) => !op(A, v) && !(A.labels || []).includes(v))
      .slice(0, k);
  // the relations, one per line or with commas between them: equations between terms in the generators g, where ≤ is read with ∧
  const relations = (A, src, g) =>
    String(src)
      .split('\n')
      .flatMap((l) => {
        if (ALL.test(l)) throw new Error('A relation is about the generators only. Write it without “for all”.');
        return splitC(typed(A, wordsC(l)));
      })
      .map((s) => {
        s = s.replace(/\s+/g, ' ');
        if (!/[=≈≤≥]/.test(s) || /[≠⇒⇔]/.test(s))
          throw new Error(`“${s}” is not a relation. Write an equation, or an inequality with ≤.`);
        const e = seq(A, s),
          v = e.vs.find((x) => !g.includes(x)),
          who = `the generator${g.length === 1 ? '' : 's'} ${g.join(', ')}`;
        if (v !== undefined)
          throw new Error(
            (A.labels || []).includes(v)
              ? `${v} is an element of 𝔄, but not a constant. A relation can use only ${who} and the operations of 𝔄.`
              : `${v} is not a generator. A relation can use only ${who} and the operations of 𝔄.`,
          );
        return { s, l: e.l, r: e.r };
      });
  // The terms in g, for SP(𝔄) and for V(𝔄), where R holds for g. way: 'quotient' or 'si' to fix the method for V(𝔄); the tests compare them.
  function freeRel(A, R, g, cap, way) {
    const k = g.length,
      over = (D, t) => (t.v !== undefined ? t : { o: D.ops[A.ops.indexOf(t.o)], a: t.a.map((x) => over(D, x)) }),
      pairs = (D) => R.map((q) => [over(D, q.l), over(D, q.r)]),
      most = (c) => Math.min(cap, Math.max(1000, Math.floor(3e8 / c)));
    // All values of g in D that satisfy R. This comes before thin(): a valuation that satisfies R can be redundant because of
    // one that does not, and must then be kept. Among those that satisfy R, leaving out redundant ones changes nothing.
    const solve = (D) => {
      const V = [],
        P = pairs(D),
        e = {};
      for (let i = 0; i < D.n ** k; i++) {
        const v = Array(k);
        for (let j = k - 1, x = i; j >= 0; j--) {
          e[g[j]] = v[j] = x % D.n;
          x = (x / D.n) | 0;
        }
        if (P.every(([l, r]) => evalT(D, l, e) === evalT(D, r, e))) V.push(v);
      }
      return V;
    };
    // generated by g in the product with one factor D for each [D, v]; without factors it has one element
    const inside = (L) => {
      if (!L.length) return { n: 1, C: null };
      const C = closure(
        L.map(([D]) => D),
        range(k).map((j) => L.map(([, v]) => v[j])),
        { cap: most(L.length) },
      );
      C.algs = L.map(([D]) => D);
      return { n: C.size, C };
    };
    const all = A.n ** k;
    if (all > 3e5)
      throw new Error(
        `There are ${N0(all)} ways to give the generators values in 𝔄, which is too many. Use fewer generators.`,
      );
    const V = solve(A),
      out = { all, sat: V.length, sp: null, v: null },
      tryIt = (f) => {
        try {
          return f();
        } catch (e) {
          if (!(e instanceof Cap)) throw e;
          return { n: null, cap: e.cap, late: e.late };
        }
      };
    out.sp = tryIt(() => inside(thin(A, k, V).map((v) => [A, v])));
    // relations that always hold in 𝔄 are equations of V(𝔄)
    if (V.length === all && !way) return { ...out, v: out.sp };
    // V(𝔄): the free algebra modulo the congruence that R generates, when its tables have at most two million entries
    const ar = Math.max(1, ...A.ops.map((o) => o.ar)),
      F = way === 'si' ? { n: null } : tryIt(() => free(A, k, Math.min(most(all), Math.floor(2e6 ** (1 / ar) + 1e-9))));
    if (F.C) {
      const T = closureAlg(A, F.C, 'F'),
        e = Object.fromEntries(g.map((x, j) => [x, F.C.find(F.V.map((v) => v[j]))])),
        p = cg(
          T,
          pairs(T).map(([l, r]) => [evalT(T, l, e), evalT(T, r, e)]),
        );
      out.v = { n: nbl(p), C: F.C, p, free: F.C.size, alg: () => quot(T, p) };
      return out;
    }
    out.v = { n: null, free: F };
    if (way === 'quotient') return out;
    // Every algebra in V(𝔄) is a subdirect product of subdirectly irreducible ones. When these are known, they can take the place of 𝔄.
    const cd = cdv(A, cap).v;
    if (!cd) return { ...out, cd };
    const K = siv(A);
    out.v =
      way !== 'si' && K.every((D) => homs(D, A, { inj: true, first: true }).length)
        ? { ...out.sp, same: true }
        : tryIt(() => inside(K.flatMap((D) => thin(D, k, solve(D)).map((v) => [D, v]))));
    out.v.si = K.length;
    return { ...out, cd };
  }
  // two terms that are equal in SP(𝔄) and different in V(𝔄), as positions in the closure for V(𝔄)
  const relClash = (A, r) => {
    const { C, p } = r.v,
      S = r.sp.C,
      img = [],
      seen = new Map();
    for (let e = 0; e < C.size; e++) {
      if (p && p[e] !== e) {
        img.push(img[p[e]]);
        continue;
      }
      let i = 0;
      if (S) {
        const f = C.from[e];
        i = S.find(
          range(S.k).map((c) =>
            f < 0
              ? S.data[(-1 - f) * S.k + c]
              : ev(
                  A,
                  A.ops[f],
                  C.args[e].map((a) => S.data[img[a] * S.k + c]),
                ),
          ),
        );
      }
      if (seen.has(i)) return [seen.get(i), e];
      seen.set(i, e);
      img.push(i);
    }
    return null;
  };
  RUN.freeRel = (A, { k, src, cap }) => {
    const g = genNames(A, k),
      R = relations(A, src, g),
      r = freeRel(A, R, g, cap),
      rel = R.length === 1 ? 'the relation' : 'the relations',
      title = `Free algebra on ${g.join(', ')} ${R.length ? 'with ' + R.map((x) => x.s).join(', ') : 'without relations'}`,
      ways = `assignment${r.all === 1 ? '' : 's'} of elements of 𝔄 to ${g.join(', ')}`,
      lines = [
        !R.length
          ? `Without relations this is the free algebra on ${g.join(', ')}.`
          : r.sat === r.all
            ? `${r.all === 1 ? 'The only' : `All ${N0(r.all)}`} ${ways} satisf${r.all === 1 ? 'ies' : 'y'} ${rel}. So this is the free algebra on ${g.join(', ')}.`
            : `${r.sat ? N0(r.sat) : 'None'} of the ${N0(r.all)} ${ways} satisf${r.sat > 1 ? 'y' : 'ies'} ${rel}.`,
      ],
      same = !R.length
        ? `under every assignment of elements of 𝔄 to ${g.join(', ')}`
        : r.sat === 1
          ? 'under this assignment'
          : 'under each of these assignments';
    // what can be listed and opened
    const shown = (x, name) => {
      if (!x.C)
        return {
          terms: [g[0]],
          alg: { name, n: 1, labels: [g[0]], ops: A.ops.map((o) => ({ name: o.name, ar: o.ar, t: [0] })) },
        };
      const at = range(x.C.size).filter((i) => !x.p || x.p[i] === i),
        terms = at.slice(0, 300).map((i) => term(x.C, A.ops, i, g, 200)),
        small = x.n <= 200 && A.ops.every((o) => x.n ** o.ar <= 3e5);
      return {
        terms,
        more: Math.max(0, x.n - 300),
        alg: small
          ? { ...strip(x.alg ? x.alg() : closureAlg(A, x.C)), name, labels: x.n <= 60 ? terms : undefined }
          : null,
      };
    };
    const size = (x) => `${x.late ? 'at least' : 'more than'} ${N0(x.cap)} elements`,
      nm = `F(${g.join(', ')}) ${A.name} with relations`,
      none = `Without such an assignment all terms count as equal, so for SP(𝔄) the algebra has one element.`,
      one = r.v && r.v.si === 1,
      bySI = `V(𝔄) is congruence distributive. By Jónsson’s Lemma its subdirectly irreducible members are in HS(𝔄), and there ${one ? 'is 1' : `are ${r.v && r.v.si}`} up to isomorphism.`;
    if (r.sp.n === null)
      return {
        v: null,
        title,
        lines: [
          ...lines,
          r.v === r.sp
            ? `SP(𝔄) and V(𝔄) give the same algebra here. It has ${size(r.sp)}; the search stopped there.`
            : `For SP(𝔄) the algebra has ${size(r.sp)}; the search stopped there. For V(𝔄) it has at least as many.`,
        ],
      };
    const has = `the algebra has ${plural(r.sp.n, 'element')}. Two terms are equal in it exactly when they have the same value ${same}.`;
    if (r.v.n === r.sp.n)
      return {
        v: undefined,
        title,
        lines: [
          ...lines,
          r.sat ? 'T' + has.slice(1) : 'So all terms are equal, and the algebra has one element.',
          'SP(𝔄) and V(𝔄) give the same algebra here.',
          ...(r.v.same
            ? [
                `${bySI} ${one ? 'It embeds' : 'They embed'} in 𝔄, so every algebra in V(𝔄) is isomorphic to one in SP(𝔄).`,
              ]
            : []),
        ],
        ...shown(r.sp, nm),
      };
    if (r.v.n === null)
      return {
        v: undefined,
        title,
        lines: [
          ...lines,
          r.sat ? `For SP(𝔄) ${has}` : none,
          r.v.cap
            ? `For V(𝔄) the algebra has ${size(r.v)}; the search stopped there.`
            : `For V(𝔄) the algebra is not known here. It has at least ${plural(r.sp.n, 'element')}. The free algebra of V(𝔄) on ${g.join(', ')} has ${size(r.v.free)}. When it is that large, this page needs V(𝔄) to be congruence distributive, ${r.cd === false ? 'and it is not' : 'and that is undecided at this search limit'}.`,
        ],
        ...shown(r.sp, nm),
      };
    const [a, b] = relClash(A, r).map((i) => term(r.v.C, A.ops, i, g, 200));
    return {
      v: undefined,
      title,
      lines: [
        ...lines,
        `SP(𝔄) and V(𝔄) give different algebras here, with ${N0(r.sp.n)} and ${N0(r.v.n)} elements.`,
        `For V(𝔄), ${a} and ${b} are different elements. For SP(𝔄) they are equal, because ${r.sat ? `they have the same value ${same}` : 'no assignment satisfies ' + rel}.`,
      ],
      open: true,
      rows: [
        {
          title: `For SP(𝔄): ${plural(r.sp.n, 'element')}`,
          lines: [
            r.sat ? `Two terms are equal exactly when they have the same value ${same}.` : 'All terms are equal.',
          ],
          ...shown(r.sp, nm + ', for SP'),
        },
        {
          title: `For V(𝔄): ${plural(r.v.n, 'element')}`,
          lines: [
            r.v.p
              ? `The free algebra of V(𝔄) on ${g.join(', ')} has ${plural(r.v.free, 'element')}. This is its quotient by the smallest congruence that makes ${rel} true.`
              : bySI +
                ` Two terms are equal exactly when they have the same value under every assignment of elements of ${one ? 'this algebra' : 'one of these algebras'} that satisfies ${rel}.`,
          ],
          ...shown(r.v, nm + ', for V'),
        },
      ],
    };
  };
  const congAlg = (A, p) => {
    const P = product([A, A], `congruence of ${A.name}`),
      n = A.n,
      s = [];
    if (range(n).reduce((t, x) => t + p.filter((v) => v === p[x]).length, 0) > 200)
      throw new Error('This congruence has more than 200 pairs.');
    for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) if (p[x] === p[y]) s.push(x * n + y);
    return subAlg(P, s, `congruence of ${A.name}`);
  };
  function complexAlg(A) {
    const n = A.n,
      N = 1 << n;
    if (n > 7) throw new Error('The complex algebra has 2 to the power |𝔄| elements, so 𝔄 can have at most 7.');
    for (const o of A.ops) if (N ** o.ar > 3e6) throw new Error(`The table of ${o.name} would be too large.`);
    const L = range(n).map((x) => lab(A, x)),
      one = L.every((l) => [...l].length === 1 && !'01'.includes(l)),
      at = one ? L : [...'abcdefg'].slice(0, n),
      taken = new Set(['∨', '∧', '¬', '0', '1']);
    const ops = A.ops.map((o) => {
      let nm = o.name;
      while (taken.has(nm)) nm += '⁺';
      taken.add(nm);
      return [
        nm,
        o.ar,
        (...xs) => {
          let r = 0;
          const go = (k, i) => {
            if (k === o.ar) {
              r |= 1 << o.t[i];
              return;
            }
            for (let a = 0; a < n; a++) if ((xs[k] >> a) & 1) go(k + 1, i * n + a);
          };
          go(0, 0);
          return r;
        },
      ];
    });
    return {
      ...bao(`complex algebra of ${A.name}`, at, ops),
      key: one ? null : at.map((a, i) => `${a} = {${L[i]}}`).join(', '),
    };
  }
  // lattice reducts stacked on top of each other; Heyting → and pseudocomplement are recomputed
  const lattOf = (A) => {
    const L = latRed(A);
    if (!L) return null;
    const n = A.n;
    let [j, m] = L;
    if (/∧|meet|and/i.test(A.ops[j].name) || /∨|join|or/i.test(A.ops[m].name)) [j, m] = [m, j];
    const J = A.ops[j].t,
      M = A.ops[m].t,
      le = (x, y) => M[x * n + y] === x;
    let lo = 0,
      hi = 0;
    for (let x = 1; x < n; x++) {
      lo = M[lo * n + x];
      hi = J[hi * n + x];
    }
    return { j, m, J, M, le, lo, hi };
  };
  const rpc = (n, L, x, y) =>
    range(n).find((z) => L.le(L.M[x * n + z], y) && range(n).every((w) => !L.le(L.M[x * n + w], y) || L.le(w, z)));
  function ordinalSum(A, B, glue) {
    const a = lattOf(A),
      b = lattOf(B);
    if (!a || !b) throw new Error('Both algebras need lattice operations.');
    const eB = range(B.n).filter((y) => !glue || y !== b.lo),
      n = A.n + eB.length,
      pos = (y) => (glue && y === b.lo ? a.hi : A.n + eB.indexOf(y)),
      la = range(A.n).map((x) => lab(A, x)),
      used = new Set(la),
      lb = eB.map((y) => {
        let l = lab(B, y);
        while (used.has(l)) l += '′';
        used.add(l);
        return l;
      });
    if (n > 200) throw new Error('The sum has more than 200 elements.');
    const mix = (ta, tb, up) => (x, y) =>
        x < A.n && y < A.n
          ? ta[x * A.n + y]
          : x >= A.n && y >= A.n
            ? pos(tb[eB[x - A.n] * B.n + eB[y - A.n]])
            : up
              ? Math.max(x, y)
              : Math.min(x, y),
      R = mk(`${A.name} ⊕ ${B.name}`, n, [
        [A.ops[a.j].name, 2, mix(a.J, b.J, true)],
        [A.ops[a.m].name, 2, mix(a.M, b.M, false)],
      ]);
    R.labels = [...la, ...lb];
    const L = lattOf(R),
      drop = [];
    const heyt = (D, d, o) =>
        o && o.ar === 2 && range(D.n).every((x) => range(D.n).every((y) => o.t[x * D.n + y] === rpc(D.n, d, x, y))),
      pc0 = (D, d, o) => o && o.ar === 1 && range(D.n).every((x) => o.t[x] === rpc(D.n, d, x, d.lo));
    A.ops.forEach((o, i) => {
      if (i === a.j || i === a.m) return;
      const same = B.ops[i];
      if (o.ar === 2 && heyt(A, a, o) && heyt(B, b, same))
        R.ops.push({ name: o.name, ar: 2, t: range(n * n).map((k) => rpc(n, L, (k / n) | 0, k % n)) });
      else if (o.ar === 1 && pc0(A, a, o) && pc0(B, b, same))
        R.ops.push({ name: o.name, ar: 1, t: range(n).map((x) => rpc(n, L, x, L.lo)) });
      else if (o.ar === 0 && o.t[0] === a.lo && (!same || same.ar !== 0 || same.t[0] === b.lo))
        R.ops.push({ name: o.name, ar: 0, t: [L.lo] });
      else if (o.ar === 0 && o.t[0] === a.hi && same && same.ar === 0 && same.t[0] === b.hi)
        R.ops.push({ name: o.name, ar: 0, t: [L.hi] });
      else drop.push(o.name);
    });
    return { A: R, drop };
  }
  function relativize(A, b) {
    const B = bool(A);
    if (!B) throw new Error('This needs a Boolean algebra with operators.');
    const el = range(A.n).filter((x) => B.le(x, b)),
      ix = new Map(el.map((x, i) => [x, i])),
      m = el.length;
    return {
      name: `Rl of ${A.name} to ${lab(A, b)}`,
      n: m,
      labels: el.map((x) => lab(A, x)),
      ops: A.ops.map((o) => {
        const neg = o.ar === 1 && o.t.every((y, x) => y === B.N(x)),
          N = m ** o.ar,
          t = new Array(N);
        for (let i = 0; i < N; i++) {
          let r = i,
            q = 0,
            p = 1;
          for (let j = 0; j < o.ar; j++) {
            q += el[r % m] * p;
            p *= A.n;
            r = (r / m) | 0;
          }
          t[i] = ix.get(B.M(o.t[q], b));
        }
        return { name: o.name, ar: o.ar, t };
      }),
    };
  }
  function neatReduct(A, m) {
    const cs = new Map();
    for (const o of A.ops) {
      const q = /^c([₀-₉])$/.exec(o.name);
      if (q && o.ar === 1) cs.set(DIG.indexOf(q[1]), o.t);
    }
    const n = cs.size;
    if (!n) throw new Error('This needs cylindrifications c₀, c₁, …');
    if (!(m >= 0 && m < n)) throw new Error(`Set k to a dimension below ${n}.`);
    const keep = A.ops.filter((o) => {
        const q = /^[cd]([₀-₉]+)$/.exec(o.name);
        return !q || [...q[1]].every((c) => DIG.indexOf(c) < m);
      }),
      U = range(A.n).filter((x) => [...cs].every(([i, t]) => i < m || t[x] === x)),
      R = { ...A, ops: keep };
    if (sg(R, U).length !== U.length)
      throw new Error('The fixed elements are not closed under the operations, so 𝔄 is not a cylindric algebra.');
    return subAlg(R, U, `Nr${DIG[m]} of ${A.name}`);
  }
  function addTerm(A, src) {
    src = detex(src);
    const m = /^\s*([^\s(]+)\s*(?:\(([^)]*)\))?\s*=\s*(.+)$/.exec(src);
    if (!m) throw new Error('Write it as name(x,y) = term.');
    const vs = (m[2] || '')
        .split(',')
        .map((s) => s.trim())
        .filter(Boolean),
      nm = m[1];
    if (A.ops.some((o) => o.name === nm)) throw new Error(`${nm} is already an operation.`);
    if (
      new Set(vs).size < vs.length ||
      vs.some((v) => !/^[A-Za-z_][A-Za-z0-9_₀-₉]*$/.test(v) || A.ops.some((o) => o.name === v))
    )
      throw new Error('Use different variable names that are not operations.');
    if (A.n ** vs.length > 3e6) throw new Error('That table would be too large.');
    const p = parseTerm(A, m[3]);
    if (p.rest) throw new Error(`Cannot read “${p.rest.slice(0, 8)}”.`);
    const fv = new Set();
    const go = (t) => (t.v !== undefined ? fv.add(t.v) : t.a.forEach(go));
    go(p.t);
    for (const v of fv) if (!vs.includes(v)) throw new Error(`${v} is not among the arguments.`);
    const V = valuations(A.n, vs.length),
      t = V.map((v) => evalT(A, p.t, Object.fromEntries(vs.map((x, i) => [x, v[i]]))));
    return { name: nm, ar: vs.length, t };
  }
  // the dual side: atoms and accessibility relations, or the poset of join irreducibles
  RUN.dual = (A) => {
    const title = 'Dual structure',
      B = bool(A);
    if (B) {
      const at = B.at,
        k = at.length;
      if (k > 7) return { v: undefined, title, lines: ['Available for up to 7 atoms.'] };
      const L = at.map((x) => lab(A, x)),
        one = L.every((l) => [...l].length === 1 && /[^01|;:=→>]/.test(l)),
        nm = one ? L : [...'abcdefg'].slice(0, k),
        str = (x) => {
          const r = range(k)
            .filter((i) => B.le(at[i], x))
            .map((i) => nm[i])
            .join('');
          return r || '0';
        },
        lines = [],
        text = [],
        skip = [],
        sk = new Set(latRed(A));
      A.ops.forEach((o, i) => {
        if (
          sk.has(i) ||
          (o.ar === 1 && o.t.every((y, x) => y === B.N(x))) ||
          (o.ar === 0 && ((o.t[0] === B.lo && o.name === '0') || (o.t[0] === B.hi && o.name === '1')))
        )
          return;
        const f = o.t,
          n = A.n;
        if (o.ar === 0) {
          text.push(`${o.name} = ${str(f[0])}`);
          return;
        }
        if (o.ar === 1) {
          if (f[B.lo] !== B.lo || !range(n).every((x) => range(n).every((y) => f[B.J(x, y)] === B.J(f[x], f[y])))) {
            skip.push(o.name);
            return;
          }
          const see = range(k).map((i) => range(k).filter((j) => B.le(at[i], f[at[j]]))),
            eq = range(k).every((i) => see[i].includes(i) && see[i].every((j) => see[j].join() === see[i].join()));
          text.push(
            eq
              ? `${o.name}: ${[...new Set(see.map((s) => s.map((j) => nm[j]).join('')))].join('|')}`
              : `${o.name}: ${
                  range(k)
                    .filter((i) => see[i].length)
                    .map((i) => `${nm[i]}→${see[i].map((j) => nm[j]).join('')}`)
                    .join(', ') || nm[0] + '→0'
                }`,
          );
          return;
        }
        if (o.ar === 2) {
          const ok =
            range(n).every((x) => f[x * n + B.lo] === B.lo && f[B.lo * n + x] === B.lo) &&
            range(n).every((x) =>
              range(n).every((y) =>
                range(n).every(
                  (z) =>
                    f[B.J(x, y) * n + z] === B.J(f[x * n + z], f[y * n + z]) &&
                    f[z * n + B.J(x, y)] === B.J(f[z * n + x], f[z * n + y]),
                ),
              ),
            );
          if (!ok) {
            skip.push(o.name);
            return;
          }
          const e = [];
          for (const i of range(k))
            for (const j of range(k)) {
              const v = f[at[i] * n + at[j]];
              if (v !== B.lo) e.push(`${nm[i]}${nm[j]}=${str(v)}`);
            }
          text.push(`${o.name} : ${e.join(', ') || nm[0] + nm[0] + '=0'}`);
          return;
        }
        skip.push(o.name);
      });
      return {
        v: undefined,
        title: 'Atom structure',
        lines: [
          `${plural(k, 'atom')}: ${one ? nm.join(', ') : nm.map((a, i) => `${a} = ${L[i]}`).join(', ')}. 𝔄 is the complex algebra of this structure${skip.length ? `, apart from ${skip.join(', ')}, which ${skip.length === 1 ? 'is' : 'are'} not additive and normal` : ''} (Jónsson and Tarski).`,
        ],
        terms: text,
        ...(skip.length ? {} : { atoms: [nm.join(''), text.join('\n')] }),
      };
    }
    const L = lattOf(A);
    if (!L)
      return { v: 'na', title, lines: ['This needs a Boolean algebra with operators or a distributive lattice.'] };
    const n = A.n,
      R = range(n);
    if (
      !R.every((x) =>
        R.every((y) => R.every((z) => L.M[x * n + L.J[y * n + z]] === L.J[L.M[x * n + y] * n + L.M[x * n + z]])),
      )
    )
      return {
        v: 'na',
        title,
        lines: ['The lattice is not distributive, so it is not determined by its join irreducibles in this way.'],
      };
    const ji = R.filter(
        (x) => x !== L.lo && R.filter((y) => y !== x && L.le(y, x)).reduce((s, y) => L.J[s * n + y], L.lo) !== x,
      ),
      cov = [];
    for (const x of ji)
      for (const y of ji)
        if (x !== y && L.le(x, y) && !ji.some((z) => z !== x && z !== y && L.le(x, z) && L.le(z, y)))
          cov.push(`${lab(A, x)} < ${lab(A, y)}`);
    return {
      v: undefined,
      title: 'Poset of join irreducibles',
      lines: [
        `${plural(ji.length, 'join irreducible element')}: ${ji.map((x) => lab(A, x)).join(', ')}. The lattice is isomorphic to the lattice of down-sets of this poset (Birkhoff).`,
      ],
      terms: cov.length ? cov : ['No two of them are comparable.'],
    };
  };

  /* ---------- from the books: sentences, generation, Leibniz congruences, filters, laws, lattices, Latin squares ---------- */
  // first-order sentences over A; free variables are read as universally quantified
  function sentence(A, src) {
    let s = typed(A, src)
      .replace(/\bforall\b/gi, '∀')
      .replace(/\bexists\b/gi, '∃')
      .replace(/<=>|⇔|\biff\b/gi, ' ⟺ ')
      .replace(/=>|⇒|\bimplies\b/gi, ' ⟹ ')
      .replace(/!=|≠/g, ' ≠ ')
      .replace(/<=|=</g, '≤')
      .replace(/\band\b|&&/gi, ' ⩓ ')
      .replace(/\bor\b|\|\|/gi, ' ⩔ ')
      .replace(/\bnot\b/gi, ' ∼ ')
      .replace(/≈/g, '=');
    const err = (m) => {
      throw new Error(m);
    };
    const ws = () => {
        s = s.replace(/^[\s.:]+/, '');
      },
      eat = (c) => {
        ws();
        if (s.startsWith(c)) {
          s = s.slice(c.length);
          return true;
        }
        return false;
      };
    const free = new Set(),
      bound = [];
    const meet = () => A.ops.find((o) => o.ar === 2 && o.name === '∧') || err('≤ needs an operation called ∧.');
    const vars = (t) => {
      if (t.v !== undefined) {
        if (!bound.includes(t.v)) free.add(t.v);
      } else t.a.forEach(vars);
    };
    // elements can be named by their labels, unless a quantifier uses the same name
    const nms = range(A.n)
        .map((x) => lab(A, x))
        .map((l, x) => [l, x])
        .filter(([l]) => /^[A-Za-z0-9][A-Za-z0-9_₀-₉]*$/.test(l) && !A.ops.some((o) => o.name === l)),
      ext = () => ({
        ...A,
        ops: [...A.ops, ...nms.filter(([l]) => !bound.includes(l)).map(([l, x]) => ({ name: l, ar: 0, t: [x] }))],
      });
    const eqn = () => {
      const X = ext(),
        p = parseTerm(X, s);
      let r = p.rest.trim();
      const m = /^(=|≠|≤)/.exec(r);
      if (!m) return null;
      const q = parseTerm(X, r.slice(1));
      s = q.rest;
      vars(p.t);
      vars(q.t);
      return m[1] === '≤' ? { k: '=', l: { o: meet(), a: [p.t, q.t] }, r: p.t } : { k: m[1], l: p.t, r: q.t };
    };
    const unit = () => {
      ws();
      if (eat('∼')) return { k: 'not', a: unit() };
      if (s[0] === '∀' || s[0] === '∃') {
        const k = s[0];
        s = s.slice(1);
        const vs = [];
        for (;;) {
          ws();
          const m = /^([A-Za-z][A-Za-z0-9_₀-₉]*)\s*,?/.exec(s);
          if (!m || A.ops.some((o) => o.name === m[1])) break;
          const rest = s.slice(m[0].length);
          /* a name directly followed by an operation starts the formula */ if (
            vs.length &&
            !/,$/.test(m[0].trim()) &&
            !/^\s*([.:(∀∃∼]|[A-Za-z])/.test(rest)
          )
            break;
          vs.push(m[1]);
          s = rest;
          if (/^\s*[.:(]/.test(s) && !/,$/.test(m[0].trim())) break;
        }
        if (!vs.length) err('Name a variable after the quantifier.');
        bound.push(...vs);
        const f = iff();
        bound.splice(-vs.length);
        return vs.reduceRight((f, v) => ({ k, v, a: f }), f);
      }
      const keep = s,
        fr = new Set(free);
      let e = null;
      try {
        e = eqn();
      } catch (x) {
        e = null;
        var why = x;
      }
      if (e) return e;
      s = keep;
      free.clear();
      fr.forEach((v) => free.add(v));
      if (eat('¬') || eat('~')) return { k: 'not', a: unit() };
      if (eat('(')) {
        const f = iff();
        if (!eat(')')) err('A closing bracket is missing.');
        return f;
      }
      err((why && why.message) || `Expected an equation at “${s.slice(0, 12)}”.`);
    };
    const chain = (sub, ops, k) => () => {
      let l = sub();
      for (;;) {
        if (ops.some(eat)) l = { k, a: l, b: sub() };
        else return l;
      }
    };
    const conj = chain(unit, ['⩓', ',', '∧', '&'], 'and'),
      disj = chain(conj, ['⩔', '∨'], 'or'),
      imp = () => {
        const l = disj();
        if (eat('⟹') || eat('→')) return { k: 'imp', a: l, b: imp() };
        return l;
      },
      iff = chain(imp, ['⟺', '↔'], 'iff');
    const f = iff();
    ws();
    if (/^[=≠≤]/.test(s)) err('Write “and”, “or” or “implies” between equations, or put each one in brackets.');
    if (s) err(`Cannot read “${s.slice(0, 12)}”.`);
    return { f, free: [...free] };
  }
  const evalF = (A, f, e, lim) => {
    switch (f.k) {
      case '=':
        return evalT(A, f.l, e) === evalT(A, f.r, e);
      case '≠':
        return evalT(A, f.l, e) !== evalT(A, f.r, e);
      case 'not':
        return !evalF(A, f.a, e, lim);
      case 'and':
        return evalF(A, f.a, e, lim) && evalF(A, f.b, e, lim);
      case 'or':
        return evalF(A, f.a, e, lim) || evalF(A, f.b, e, lim);
      case 'imp':
        return !evalF(A, f.a, e, lim) || evalF(A, f.b, e, lim);
      case 'iff':
        return evalF(A, f.a, e, lim) === evalF(A, f.b, e, lim);
      default: {
        const old = e[f.v];
        if (++lim.n > 3e7) throw new Cap(3e7);
        let r = f.k === '∀';
        for (let x = 0; x < A.n; x++) {
          e[f.v] = x;
          if (evalF(A, f.a, e, lim) !== r) {
            r = !r;
            break;
          }
        }
        e[f.v] = old;
        return r;
      }
    }
  };
  RUN.sentence = (A, { src }) => {
    const { f, free } = sentence(A, src);
    let g = free.reduceRight((h, v) => ({ k: '∀', v, a: h }), f);
    const lim = { n: 0 };
    let ok;
    try {
      ok = evalF(A, g, {}, lim);
    } catch (e) {
      if (!(e instanceof Cap)) throw e;
      return { v: null, title: src, lines: ['This has too many variables for this algebra.'] };
    }
    // walk down the leading quantifiers that decide the answer
    const e = {},
      w = [];
    let h = g;
    while (h.k === (ok ? '∃' : '∀')) {
      let hit = -1;
      for (let x = 0; x < A.n && hit < 0; x++) {
        e[h.v] = x;
        if (evalF(A, h.a, e, lim) === ok) hit = x;
      }
      if (hit < 0) break;
      e[h.v] = hit;
      w.push(`${h.v} = ${lab(A, hit)}`);
      h = h.a;
    }
    let up = null;
    if (ok && free.length && !/[∀∃]|\b(?:forall|exists|or|not)\b/i.test(src) && (latRed(A) ? A.n <= 64 : A.n <= 8))
      try {
        up = carry(A, src);
      } catch {}
    return {
      v: ok,
      title: src,
      lines: [
        ...(free.length ? [`Read with ∀${free.join(', ∀')} in front.`] : []),
        w.length
          ? ok
            ? `True, for example with ${w.join(', ')}.`
            : `It fails for ${w.join(', ')}.`
          : ok
            ? 'It is true in 𝔄.'
            : 'It is false in 𝔄.',
        ...(up && up.ok ? [up.line] : []),
      ],
      ...(up && up.ok && up.alg ? { alg: up.alg } : {}),
    };
  };
  // subalgebras and congruences from generators, with the reason
  RUN.gen = (A, { els, pairs, why }) => {
    const L = (x) => lab(A, x);
    if (els) {
      const st = [[...new Set(els)]];
      for (;;) {
        const S = new Set(st[st.length - 1]),
          add = new Set();
        for (const o of A.ops) {
          const l = [...S],
            N = l.length ** o.ar;
          if (N > 4e6) break;
          for (let i = 0; i < N; i++) {
            let r = i,
              q = 0;
            for (let j = 0; j < o.ar; j++) {
              q = q * A.n + l[r % l.length];
              r = (r / l.length) | 0;
            }
            const v = o.t[q];
            if (!S.has(v)) add.add(v);
          }
        }
        if (!add.size) break;
        st.push([...S, ...add]);
      }
      const s = st[st.length - 1].sort((a, b) => a - b);
      return {
        v: undefined,
        title: `Sg(${els.map(L).join(', ')})`,
        lines: [
          `${setL(A, s)}, ${plural(s.length, 'element')}.`,
          ...(st.length > 1
            ? [
                `Reached in ${plural(st.length - 1, 'step')}: ${st
                  .slice(1)
                  .map(
                    (x, i) =>
                      `+ ${x
                        .filter((y) => !st[i].includes(y))
                        .map(L)
                        .join(', ')}`,
                  )
                  .join('; ')} (BS II 3.2).`,
              ]
            : ['It is already closed.']),
        ],
        ...(s.length && s.length < A.n ? { alg: subAlg(A, s, `${A.name} subalgebra`) } : {}),
      };
    }
    const p = cg(A, pairs),
      lines = [`${part(A, p)}, ${plural(nbl(p), 'block')}.`],
      terms = [];
    // Maltsev chains: images of the generating pairs under unary polynomials, then a path
    const seen = new Map(),
      q = [];
    const put = (a, b, t) => {
      const k = a * A.n + b;
      if (a === b || seen.has(k) || seen.has(b * A.n + a)) return;
      seen.set(k, t);
      q.push([a, b, t]);
    };
    pairs.forEach(([a, b]) => put(a, b, (x) => x));
    for (let i = 0; i < q.length && q.length < 4000; i++) {
      const [a, b, t] = q[i];
      for (const o of A.ops) {
        if (o.ar < 1 || o.ar > 3) continue;
        const N = A.n ** (o.ar - 1);
        for (let j = 0; j < o.ar; j++)
          for (let c = 0; c < N; c++) {
            const ps = [];
            let r = c;
            for (let k = 0; k < o.ar - 1; k++) {
              ps.unshift(r % A.n);
              r = (r / A.n) | 0;
            }
            const f = (x) => {
              let z = 0,
                m = 0;
              for (let k = 0; k < o.ar; k++) z = z * A.n + (k === j ? x : ps[m++]);
              return o.t[z];
            };
            const u = f(a),
              v = f(b);
            if (u === v || seen.has(u * A.n + v) || seen.has(v * A.n + u)) continue;
            const nm = (y) => {
              let m = 0;
              const as = range(o.ar).map((k) => (k === j ? t(y) : L(ps[m++])));
              return o.ar === 2 && infix(o.name)
                ? `(${as[0]} ${o.name} ${as[1]})`
                : o.ar === 1 && infix(o.name)
                  ? o.name + as[0]
                  : `${o.name}(${as.join(', ')})`;
            };
            put(u, v, nm);
          }
      }
    }
    if (why) {
      const [c, d] = why;
      if (p[c] !== p[d]) lines.push(`(${L(c)}, ${L(d)}) is not in it.`);
      else if (c !== d) {
        const adj = range(A.n).map(() => []);
        for (const [a, b, t] of q) {
          adj[a].push([b, a, b, t]);
          adj[b].push([a, b, a, t]);
        }
        const from = new Map([[c, null]]),
          Q = [c];
        while (Q.length && !from.has(d)) {
          const x = Q.shift();
          for (const e of adj[x])
            if (!from.has(e[0])) {
              from.set(e[0], [x, e]);
              Q.push(e[0]);
            }
        }
        if (from.has(d)) {
          const path = [];
          for (let x = d; from.get(x); x = from.get(x)[0]) path.unshift([from.get(x)[0], x, from.get(x)[1]]);
          lines.push(
            `(${L(c)}, ${L(d)}) is in it. Each step below replaces one side of a generating pair by the other (Maltsev, BS V 3.1).`,
          );
          const gl = pairs.map(([a, b]) => [a, b]);
          path.forEach(([x, y, e]) => {
            const t = e[3];
            terms.push(`${L(x)} ~ ${L(y)}:  p(z) = ${t('z').replace(/^\((.*)\)$/, '$1')}`);
          });
        }
      }
    }
    return {
      v: why ? p[why[0]] === p[why[1]] : undefined,
      title: `Θ(${pairs.map(([a, b]) => `(${L(a)}, ${L(b)})`).join(', ')})`,
      lines,
      terms,
      ...(nbl(p) > 1 && nbl(p) < A.n ? { alg: quot(A, p) } : {}),
    };
  };
  // the largest congruence that never mixes D with its complement
  const leibniz = (A, D) => {
    let p = range(A.n).map((x) => (D.includes(x) ? 1 : 0));
    for (let k = 0; ;) {
      const key = range(A.n).map((x) => {
          const r = [p[x]];
          for (const o of A.ops) {
            if (!o.ar) continue;
            const N = A.n ** (o.ar - 1);
            for (let j = 0; j < o.ar; j++)
              for (let c = 0; c < N; c++) {
                let q = 0,
                  r0 = c;
                const ps = [];
                for (let i = 0; i < o.ar - 1; i++) {
                  ps.unshift(r0 % A.n);
                  r0 = (r0 / A.n) | 0;
                }
                let m = 0;
                for (let i = 0; i < o.ar; i++) q = q * A.n + (i === j ? x : ps[m++]);
                r.push(p[o.t[q]]);
              }
          }
          return r.join();
        }),
        ix = new Map();
      key.forEach((s) => {
        if (!ix.has(s)) ix.set(s, ix.size);
      });
      p = key.map((s) => ix.get(s));
      if (ix.size === k) break;
      k = ix.size;
    }
    const f = new Map();
    return p.map((b, x) => {
      if (!f.has(b)) f.set(b, x);
      return f.get(b);
    });
  };
  RUN.leib = (A, { D }) => {
    const p = leibniz(A, D),
      k = nbl(p),
      Q = k < A.n ? quot(A, p) : null;
    return {
      v: undefined,
      title: `Leibniz congruence of D = ${setL(A, D)}`,
      lines: [
        `Ω(D) = ${part(A, p)}. It is the largest congruence that has D as a union of blocks; for monoids and automata it is the syntactic congruence (BS III 4.20).`,
        k === A.n
          ? 'It is Δ, so the matrix ⟨𝔄, D⟩ is already reduced: different values can always be told apart by a formula with parameters.'
          : `The reduced matrix has ${plural(k, 'element')}, with ${new Set(D.map((x) => p[x])).size} of them designated. It has the same consequences as ⟨𝔄, D⟩.`,
      ],
      ...(Q ? { alg: Q } : {}),
    };
  };
  RUN.filters = (A) => {
    const L = lattOf(A),
      title = 'Filters and ideals';
    if (!L) return { v: 'na', title, lines: ['This needs lattice operations.'] };
    const n = A.n,
      R = range(n),
      jp = R.filter(
        (p) => p !== L.lo && R.every((x) => R.every((y) => !L.le(p, L.J[x * n + y]) || L.le(p, x) || L.le(p, y))),
      ),
      at = R.filter((a) => a !== L.lo && R.every((x) => !L.le(x, a) || x === a || x === L.lo)),
      nm = (l) => (l.length ? l.map((x) => '↑' + lab(A, x)).join(', ') : 'none'),
      B = bool(A),
      lines = [
        `Since 𝔄 is finite, every filter is ↑x, all elements above some x, and every ideal is ↓x, all elements below some x. So there are ${n} of each.`,
        `Prime filters: ${nm(jp)}.`,
        `Maximal proper filters: ${nm(at)}.`,
      ];
    if (B) {
      const f = cons(A).map((p) => R.filter((x) => p[x] === p[B.hi]).reduce((m, x) => B.M(m, x), B.hi));
      lines.push(
        `In a Boolean algebra the two lists agree: they are the ultrafilters, one for each atom (BS IV 3.12).`,
        `Filters that are the class of 1 of a congruence: ${f.map((x) => '↑' + lab(A, x)).join(', ')}.`,
      );
    }
    return { v: undefined, title, lines };
  };
  RUN.conseq = (A, { D, src, cond }) => {
    const Vs = cond ? allowed(A, 'cond', cond) : null,
      only = cond ? `Atoms take only values with ${typed(A, cond)}. ` : '';
    const m = typed(A, src)
      .replace(/\|=|⇒|=>|⊢|\|-/g, '⊨')
      .split('⊨');
    if (m.length > 2) throw new Error('Use one ⊨ sign.');
    const fs = pieces(m.length === 2 ? m[0] : ''),
      con = m[m.length - 1].trim();
    if (!con) throw new Error('Write a formula after ⊨.');
    const P = (s) => {
        const p = parseTerm(A, s);
        if (p.rest) throw new Error(`Cannot read “${p.rest.slice(0, 10)}”.`);
        return p.t;
      },
      pr = fs.map(P),
      co = P(con),
      vs = [],
      go = (t) => {
        if (t.v !== undefined) {
          if (!vs.includes(t.v)) vs.push(t.v);
        } else t.a.forEach(go);
      };
    [...pr, co].forEach(go);
    if (A.n ** vs.length > 5e6) throw new Error('Too many variables for this algebra.');
    const Ds = range(A.n).map((x) => D.includes(x)),
      V = Vs ? valuations(Vs.length, vs.length).map((v) => v.map((i) => Vs[i])) : valuations(A.n, vs.length);
    let used = 0;
    for (const v of V) {
      const e = Object.fromEntries(vs.map((x, i) => [x, v[i]]));
      if (!pr.every((p) => Ds[evalT(A, p, e)])) continue;
      used++;
      const c = evalT(A, co, e);
      if (!Ds[c])
        return {
          v: false,
          title: `${fs.join(', ')} ⊨ ${con}`,
          lines: [
            `${only}It fails in the model ${vs.map((x) => `${x} = ${lab(A, e[x])}`).join(', ') || 'without variables'}: ${pr.length ? 'the premises are true and ' : ''}${con} has the value ${lab(A, c)}, which is not in D = ${setL(A, D)}.`,
          ],
        };
    }
    return {
      v: true,
      title: `${fs.join(', ')} ⊨ ${con}`,
      lines: [
        only +
          (pr.length
            ? used
              ? `It holds in all ${plural(V.length, 'model')}; the premises are true in ${used} of them.`
              : 'It holds, but only because the premises are never true together.'
            : `The formula is valid: it takes only values in D = ${setL(A, D)}.`),
      ],
    };
  };
  // A rule that preserves validity is a consequence iff 𝔄 ∈ ISP(F(ω)); testing F(|𝔄|) is enough
  RUN.sc = (A, { cap }) => {
    const title = 'Structurally complete',
      n = A.n;
    if (n === 1) return { v: true, title, lines: ['𝔄 is trivial.'] };
    const ref =
      'The criterion is C. Bergman’s; the proof that this many generators are enough is in the notes at the end of the page.';
    const C0 = sg(A, []);
    if (C0.length && !homs(A, subAlg(A, C0), { first: true }).length)
      return {
        v: false,
        title,
        lines: [
          `The constants generate ${setL(A, C0)}, which is the free algebra on no generators. Every free algebra has a homomorphism onto it, but 𝔄 has none. So some set of premises can hold in 𝔄 although no substitution makes all of them valid, and from it a rule with any conclusion preserves validity.`,
          ref,
        ],
      };
    {
      const S = guard(() =>
        subs(A, 500).find((s) => s.length && s.length < n && !homs(A, subAlg(A, s), { first: true }).length),
      );
      if (S)
        return {
          v: false,
          title,
          lines: [
            `Every free algebra on at least ${plural(S.length, 'generator')} has a homomorphism onto the subalgebra ${setL(A, S)}, but 𝔄 has no homomorphism to it, and so none to a free algebra. So some set of premises can hold in 𝔄 although no substitution makes all of them valid, and from it a rule with any conclusion preserves validity.`,
            ref,
          ],
        };
    }
    for (let k = 1; k <= Math.min(n, 4); k++) {
      let F;
      try {
        F = free(A, k, Math.min(cap, 1500));
      } catch (e) {
        if (!(e instanceof Cap)) throw e;
        return { v: null, title, lines: [`Undecided: the free algebra on ${k} generators is too large.`, ref] };
      }
      const G = closureAlg(A, F.C, 'F');
      let s;
      try {
        s = separate(A, homs(A, G));
      } catch (e) {
        if (!(e instanceof Cap)) throw e;
        return { v: null, title, lines: ['Undecided: too many homomorphisms into the free algebra.', ref] };
      }
      if (!s)
        return {
          v: true,
          title,
          lines: [
            `𝔄 embeds in a power of the free algebra on ${plural(k, 'generator')}, so every quasi-identity of the free algebras holds in 𝔄. Every rule that preserves valid formulas is therefore a valid consequence.`,
            ref,
          ],
        };
      if (k === n)
        return {
          v: false,
          title,
          lines: [
            `No homomorphism from 𝔄 to the free algebra on ${n} generators separates ${lab(A, s[0])} from ${lab(A, s[1])}. So some rule preserves valid formulas without being a valid consequence.`,
            ref,
          ],
        };
    }
    return { v: null, title, lines: ['Undecided: more generators would be needed.', ref] };
  };
  // which familiar kinds of structure the operations form, by the laws they satisfy
  const kindOf = (A, o) => {
    const n = A.n,
      t = o.t,
      R = range(n),
      m = (x, y) => t[x * n + y],
      all2 = (f) => R.every((x) => R.every((y) => f(x, y))),
      all3 = (f) => R.every((x) => R.every((y) => R.every((z) => f(x, y, z))));
    const comm = all2((x, y) => m(x, y) === m(y, x)),
      assoc = all3((x, y, z) => m(m(x, y), z) === m(x, m(y, z))),
      idem = R.every((x) => m(x, x) === x),
      unit = R.find((e) => R.every((x) => m(e, x) === x && m(x, e) === x)),
      zero = R.find((e) => n > 1 && R.every((x) => m(e, x) === e && m(x, e) === e)),
      latin = R.every((x) => new Set(R.map((y) => m(x, y))).size === n && new Set(R.map((y) => m(y, x))).size === n),
      has = unit !== undefined;
    let k;
    if (assoc && latin) k = comm ? 'abelian group' : 'group';
    else if (latin)
      k = has
        ? comm
          ? 'commutative loop'
          : 'loop'
        : idem && comm && all2((x, y) => m(x, m(x, y)) === y)
          ? 'Steiner quasigroup'
          : 'quasigroup';
    else if (assoc && idem && comm) k = 'semilattice';
    else if (assoc) k = (idem ? 'band' : 'semigroup') + (has ? ' with identity' : '');
    else k = 'groupoid';
    const x = [];
    if (comm && !/abelian|commut|semilattice|Steiner/.test(k)) x.push('commutative');
    if (idem && !/band|semilattice|Steiner/.test(k)) x.push('idempotent');
    if (!assoc) {
      if (all2((x, y) => m(m(x, x), y) === m(x, m(x, y)) && m(y, m(x, x)) === m(m(y, x), x))) x.push('alternative');
      if (all2((x, y) => m(m(x, y), x) === m(x, m(y, x)))) x.push('flexible');
    }
    if (
      !/group|semilattice/.test(k) &&
      R.every((a) => R.every((b) => R.every((c) => R.every((d) => m(m(a, b), m(c, d)) === m(m(a, c), m(b, d))))))
    )
      x.push('medial');
    if (all3((x, y, z) => m(x, m(y, z)) === m(m(x, y), m(x, z))) && !/semilattice|abelian|group/.test(k))
      x.push('left self-distributive');
    if (has) x.push(`identity ${lab(A, unit)}`);
    if (zero !== undefined) x.push(`zero ${lab(A, zero)}`);
    return { k, x, comm, assoc, latin, unit, zero, idem };
  };
  RUN.laws = (A) => {
    const title = 'What kind of algebra is it?',
      n = A.n,
      R = range(n);
    if (n > 40) return { v: undefined, title, lines: ['Available for up to 40 elements.'] };
    const bin = A.ops.filter((o) => o.ar === 2),
      un = A.ops.filter((o) => o.ar === 1),
      K = new Map(bin.map((o) => [o, kindOf(A, o)])),
      lines = [],
      terms = [];
    const m = (o, x, y) => o.t[x * n + y],
      all3 = (f) => R.every((x) => R.every((y) => R.every((z) => f(x, y, z)))),
      all2 = (f) => R.every((x) => R.every((y) => f(x, y)));
    const L = lattOf(A),
      B = bool(A),
      names = [];
    if (L) {
      const J = A.ops[L.j],
        M = A.ops[L.m];
      const dis = all3((x, y, z) => m(M, x, m(J, y, z)) === m(J, m(M, x, y), m(M, x, z))),
        mod = dis || all3((x, y, z) => m(M, x, m(J, y, m(M, x, z))) === m(J, m(M, x, y), m(M, x, z)));
      names.push(`${J.name}, ${M.name}: ${dis ? 'distributive' : mod ? 'modular' : 'non-modular'} lattice`);
      if (B) names.push('With its complement it is a Boolean algebra.');
      for (const o of un) {
        if (B && o.t.every((y, x) => y === B.N(x))) continue;
        const f = o.t,
          inv = f.every((y, x) => f[y] === x),
          dm = all2((x, y) => f[m(J, x, y)] === m(M, f[x], f[y])),
          comp = f.every((y, x) => m(J, x, y) === L.hi && m(M, x, y) === L.lo),
          pc = f.every((y, x) => y === rpc(n, L, x, L.lo));
        if (inv && dm)
          names.push(
            `${o.name}: ${
              comp
                ? dis
                  ? 'Boolean complement'
                  : (() => {
                      const om = all2((x, y) => m(J, x, m(M, f[x], m(J, x, y))) === m(J, x, y));
                      return om ? 'orthocomplement of an orthomodular lattice' : 'orthocomplement';
                    })()
                : dis
                  ? `De Morgan negation${all2((x, y) => L.le(m(M, x, f[x]), m(J, y, f[y]))) ? ', a Kleene algebra' : ''}`
                  : 'polarity'
            }`,
          );
        else if (pc)
          names.push(
            `${o.name}: pseudocomplement${all2((x) => m(J, f[x], f[f[x]]) === L.hi) ? ', and the Stone identity holds' : ''}`,
          );
        else {
          const add = all2((x, y) => f[m(J, x, y)] === m(J, f[x], f[y])),
            nrm = f[L.lo] === L.lo,
            ext = R.every((x) => L.le(x, f[x])),
            id = R.every((x) => f[f[x]] === f[x]),
            mon = all2((x, y) => !L.le(x, y) || L.le(f[x], f[y]));
          const w = [];
          if (add && nrm) w.push('normal and additive');
          else if (add) w.push('additive');
          else if (mon) w.push('monotone');
          if (ext && id && mon) w.push('a closure operator');
          if (R.every((x) => L.le(f[x], x)) && id && mon) w.push('an interior operator');
          if (B && add && nrm) {
            const s4 = ext && id,
              b = R.every((x) => L.le(x, B.N(f[B.N(f[x])])));
            if (s4) w.push(b ? 'the S5 axioms hold' : 'the S4 axioms hold');
            else if (R.every((x) => L.le(f[f[x]], f[x]))) w.push('the K4 axioms hold');
            if (!s4 && b) w.push('the KB axioms hold');
            if (R.every((x) => f[x] === f[B.M(x, B.N(f[x]))])) w.push('the GL axioms hold');
          }
          if (w.length) names.push(`${o.name}: ${w.join('; ')}`);
        }
      }
      for (const o of bin) {
        if (o === J || o === M) continue;
        if (all2((x, y) => m(o, x, y) === rpc(n, L, x, y)))
          names.push(`${o.name}: relative pseudocomplement, a Heyting implication`);
        else
          for (const p of bin) {
            if (p === o) continue;
            if (all3((x, y, z) => L.le(m(p, x, y), z) === L.le(y, m(o, x, z))))
              names.push(`${o.name} is the residual of ${p.name}`);
          }
      }
    }
    for (const [o, k] of K)
      if ((!L || (o !== A.ops[L.j] && o !== A.ops[L.m])) && (k.k !== 'groupoid' || k.x.length))
        terms.push(`${o.name}: ${k.k}${k.x.length ? '; ' + k.x.join(', ') : ''}`);
    for (const o of bin)
      for (const p of bin)
        if (
          bin.indexOf(o) < bin.indexOf(p) &&
          (!L || o !== A.ops[L.j] || p !== A.ops[L.m]) &&
          K.get(o).k === 'semilattice' &&
          K.get(p).k === 'semilattice' &&
          all2((x, y) => m(o, x, m(p, x, y)) === x && m(p, x, m(o, x, y)) === x)
        )
          names.push(
            `${o.name}, ${p.name}: ${all3((x, y, z) => m(p, x, m(o, y, z)) === m(o, m(p, x, y), m(p, x, z))) ? 'distributive ' : ''}lattice`,
          );
    for (const [o, k] of K) {
      if (
        k.idem &&
        all3((x, y, z) => m(o, m(o, x, y), z) === m(o, m(o, x, z), m(o, y, z))) &&
        R.every((y) => new Set(R.map((x) => m(o, x, y))).size === n) &&
        n > 1
      )
        names.push(`${o.name}: quandle`);
      if (k.comm && k.assoc && k.unit !== undefined)
        for (const c of un) {
          const f = c.t,
            z = k.unit,
            u = f[z];
          if (
            R.every((x) => f[f[x]] === x && m(o, x, u) === u) &&
            all2((x, y) => m(o, f[m(o, f[x], y)], y) === m(o, f[m(o, f[y], x)], x))
          )
            names.push(`${o.name}, ${c.name}: MV-algebra`);
        }
      const e = m(o, 0, 0);
      if (
        n > 1 &&
        R.every((x) => m(o, x, x) === e && m(o, e, x) === x) &&
        all2((x, y) => m(o, x, m(o, y, x)) === e && (m(o, x, y) !== e || m(o, y, x) !== e || x === y)) &&
        all3((x, y, z) => m(o, m(o, x, m(o, y, z)), m(o, m(o, x, y), m(o, x, z))) === e)
      )
        names.push(
          `${o.name}: ${all2((x, y) => m(o, m(o, x, y), x) === x) ? 'implication algebra (classical →)' : 'Hilbert algebra (positive implication)'}`,
        );
    }
    for (const [p, k] of K)
      if (k.k === 'abelian group')
        for (const [o, q] of K)
          if (
            o !== p &&
            all3(
              (x, y, z) =>
                m(o, x, m(p, y, z)) === m(p, m(o, x, y), m(o, x, z)) &&
                m(o, m(p, x, y), z) === m(p, m(o, x, z), m(o, y, z)),
            )
          ) {
            const z = k.unit,
              nz = R.filter((x) => x !== z),
              fld = q.assoc && q.unit !== undefined && n > 1 && nz.every((x) => nz.some((y) => m(o, x, y) === q.unit));
            names.push(
              `${p.name}, ${o.name}: ${!q.assoc ? 'nonassociative ring' : fld ? (q.comm ? 'field' : 'division ring') : `${q.comm ? 'commutative ' : ''}ring${q.unit !== undefined ? ' with identity' : ' without identity'}${q.idem ? ', a Boolean ring' : ''}`}`,
            );
          }
    if (!L)
      for (const o of un)
        if (o.t.every((y, x) => o.t[y] === x) && !o.t.every((y, x) => y === x)) {
          const anti = bin.filter((b) => all2((x, y) => o.t[m(b, x, y)] === m(b, o.t[y], o.t[x])));
          terms.push(
            `${o.name}: an involution${anti.length ? `, reversing ${anti.map((b) => b.name).join(', ')}` : ''}`,
          );
        }
    for (const o of A.ops)
      if (o.ar === 3) {
        const t = (x, y, z) => o.t[(x * n + y) * n + z],
          w = [];
        if (all2((x, y) => t(x, y, y) === x && t(x, x, y) === y))
          w.push(all2((x, y) => t(x, y, x) === x) ? 'a Pixley operation' : 'a Maltsev operation');
        if (all2((x, y) => t(x, x, y) === x && t(x, y, x) === x && t(y, x, x) === x)) w.push('a majority operation');
        if (all3((x, y, z) => t(x, y, z) === (x === y ? z : x))) w.push('the discriminator');
        if (w.length) terms.push(`${o.name}: ${w.join(', ')}`);
      }
    return {
      v: undefined,
      title,
      lines: names.length ? names : terms.length ? [] : ['No familiar laws were recognised.'],
      terms,
    };
  };
  RUN.latt = (A) => {
    const L = lattOf(A),
      title = 'Lattice profile';
    if (!L) return { v: 'na', title, lines: ['This needs two lattice operations.'] };
    const n = A.n,
      R = range(n),
      J = (x, y) => L.J[x * n + y],
      M = (x, y) => L.M[x * n + y],
      le = L.le,
      l = (x) => lab(A, x),
      rows = [],
      O = lattice(R, le),
      cov = (x, y) => O.up[x].includes(y),
      add = (...a) => rows.push(row(...a));
    const find3 = (f) => {
        for (const x of R) for (const y of R) for (const z of R) if (f(x, y, z)) return [x, y, z];
        return null;
      },
      md = find3((x, y, z) => le(x, z) && J(x, M(y, z)) !== M(J(x, y), z)),
      ds = find3((x, y, z) => M(x, J(y, z)) !== J(M(x, y), M(x, z)));
    let m3 = null;
    if (ds && !md) {
      const [x, y, z] = ds,
        lo = J(J(M(x, y), M(y, z)), M(z, x)),
        hi = M(M(J(x, y), J(y, z)), J(z, x)),
        s = (v) => J(M(v, hi), lo);
      m3 = [lo, s(x), s(y), s(z), hi];
    }
    add(
      'Distributive',
      !ds,
      ds
        ? md
          ? `x = ${l(ds[0])}, y = ${l(ds[1])}, z = ${l(ds[2])} break x ∧ (y ∨ z) = (x ∧ y) ∨ (x ∧ z).`
          : `{${m3.map(l).join(', ')}} is a sublattice isomorphic to M₃.`
        : 'It holds for all elements.',
      'BS I 3.6',
    );
    let n5 = '';
    if (md) {
      const [x, y, z] = md;
      n5 = [M(y, z), J(x, M(y, z)), M(J(x, y), z), y, J(x, y)];
    }
    add(
      'Modular',
      !md,
      md ? `{${[...new Set(n5)].map(l).join(', ')}} is a sublattice isomorphic to N₅.` : 'It holds for all elements.',
      'BS I 3.5',
    );
    const sm = R.flatMap((a) => O.up[a].flatMap((b) => O.up[a].filter((c) => c > b).map((c) => [a, b, c]))).find(
      ([a, b, c]) => !cov(b, J(b, c)) || !cov(c, J(b, c)),
    );
    add(
      'Upper semimodular',
      !sm,
      sm
        ? `${l(sm[1])} and ${l(sm[2])} cover ${l(sm[0])}, but their join does not cover both.`
        : 'Whenever x and y cover a common element, x ∨ y covers both.',
    );
    const cs = R.map((x) => R.filter((y) => M(x, y) === L.lo && J(x, y) === L.hi)),
      nc = R.find((x) => !cs[x].length);
    add(
      'Complemented',
      nc === undefined,
      nc === undefined
        ? `Every element has a complement${cs.every((c) => c.length === 1) ? ', and only one' : ''}.`
        : `${l(nc)} has no complement.`,
    );
    const rc = (() => {
      for (const a of R)
        for (const b of R)
          if (le(a, b))
            for (const x of R)
              if (le(a, x) && le(x, b) && !R.some((y) => M(x, y) === a && J(x, y) === b)) return [a, x, b];
      return null;
    })();
    add(
      'Relatively complemented',
      !rc,
      rc
        ? `${l(rc[1])} has no complement in the interval [${l(rc[0])}, ${l(rc[2])}].`
        : 'Every interval is complemented.',
      'BS IV 8.6',
    );
    const at = O.up[L.lo],
      na = R.find((x) => x !== L.lo && at.filter((a) => le(a, x)).reduce((s, a) => J(s, a), L.lo) !== x);
    add(
      'Atomistic',
      na === undefined,
      na === undefined ? 'Every element is a join of atoms.' : `${l(na)} is not a join of atoms.`,
    );
    const dual = {
        name: 'd',
        n,
        ops: [
          { name: 'j', ar: 2, t: L.M },
          { name: 'm', ar: 2, t: L.J },
        ],
      },
      self = guard(() =>
        iso(
          {
            name: 'l',
            n,
            ops: [
              { name: 'j', ar: 2, t: L.J },
              { name: 'm', ar: 2, t: L.M },
            ],
          },
          dual,
        ),
      );
    add(
      'Self-dual',
      self,
      self === null
        ? 'Undecided at this limit.'
        : self
          ? 'It is isomorphic to its dual.'
          : 'It is not isomorphic to its dual.',
    );
    // width by Dilworth: n minus a maximum matching of comparabilities
    const mt = Array(n).fill(-1),
      tryM = (x, s) => {
        for (const y of R)
          if (x !== y && le(x, y) && !s.has(y)) {
            s.add(y);
            if (mt[y] < 0 || tryM(mt[y], s)) {
              mt[y] = x;
              return true;
            }
          }
        return false;
      };
    let w = 0;
    for (const x of R) if (tryM(x, new Set())) w++;
    return {
      v: undefined,
      title,
      lines: [
        `${plural(n, 'element')}, length ${O.height}, width ${n - w}. Bottom ${l(L.lo)}, top ${l(L.hi)}.`,
        `Atoms: ${at.map(l).join(', ') || 'none'}. Join irreducibles: ${O.ji.map(l).join(', ') || 'none'}. Meet irreducibles: ${O.mi.map(l).join(', ') || 'none'}.`,
      ],
      rows,
    };
  };
  // Latin squares: transversals and an orthogonal mate
  RUN.latin = (A) => {
    const title = 'Latin squares',
      n = A.n,
      R = range(n),
      bin = A.ops.filter((o) => o.ar === 2);
    if (!bin.length) return { v: 'na', title, lines: ['This needs a binary operation.'] };
    const o = bin.find((o) => kindOf(A, o).latin);
    if (!o)
      return {
        v: false,
        title,
        lines: [
          `No binary operation of 𝔄 has a Latin square as its table: ${bin
            .map((o) => {
              for (const x of R)
                for (const y of R)
                  for (const z of R)
                    if (y < z && o.t[x * n + y] === o.t[x * n + z])
                      return `${lab(A, x)} appears to repeat in row ${lab(A, x)} of ${o.name}`.replace(
                        /^.* appears to repeat/,
                        `${lab(A, o.t[x * n + y])} repeats`,
                      );
              for (const x of R)
                for (const y of R)
                  for (const z of R)
                    if (y < z && o.t[y * n + x] === o.t[z * n + x])
                      return `${lab(A, o.t[y * n + x])} repeats in column ${lab(A, x)} of ${o.name}`;
              return '';
            })
            .join('; ')}.`,
        ],
      };
    const k = kindOf(A, o),
      lines = [
        `The table of ${o.name} is a Latin square: 𝔄 is ${/^[aeiou]/.test(k.k) ? 'an' : 'a'} ${k.k}${k.x.length ? ' (' + k.x.join(', ') + ')' : ''}.`,
      ];
    if (n > 8)
      return {
        v: true,
        title,
        lines: [...lines, 'Transversals and orthogonal mates are computed for up to 8 elements.'],
      };
    const T = [];
    const go = (r, cols, vals, p) => {
      if (r === n) {
        T.push(p.slice());
        return;
      }
      for (let c = 0; c < n; c++) {
        const v = o.t[r * n + c];
        if ((cols >> c) & 1 || (vals >> v) & 1) continue;
        p.push(c);
        go(r + 1, cols | (1 << c), vals | (1 << v), p);
        p.pop();
      }
    };
    go(0, 0, 0, []);
    lines.push(
      `${plural(T.length, 'transversal')}: choices of one cell in each row and column with all values different.`,
    );
    const by = R.map((c) => T.filter((t) => t[0] === c));
    let mate = null,
      st = 0;
    const cover = (c, used, acc) => {
      if (++st > 4e6) throw new Cap(4e6);
      if (c === n) {
        mate = acc.slice();
        return true;
      }
      for (const t of by[c]) {
        if (t.some((x, r) => (used[r] >> x) & 1)) continue;
        const u = used.map((m, r) => m | (1 << t[r]));
        acc.push(t);
        if (cover(c + 1, u, acc)) return true;
        acc.pop();
      }
      return false;
    };
    let ok;
    try {
      ok = cover(0, Array(n).fill(0), []);
    } catch (e) {
      if (!(e instanceof Cap)) throw e;
      ok = null;
    }
    if (!ok)
      return {
        v: true,
        title,
        lines: [
          ...lines,
          ok === null
            ? 'Whether it has an orthogonal mate is undecided at this limit.'
            : 'It has no orthogonal mate: the square cannot be split into disjoint transversals (BS III §3).',
        ],
      };
    const t = Array(n * n);
    mate.forEach((p, i) => p.forEach((c, r) => (t[r * n + c] = i)));
    return {
      v: true,
      title,
      lines: [
        ...lines,
        'It has an orthogonal mate: overlaying the two squares gives every pair exactly once (BS III 3.1).',
      ],
      alg: {
        name: `orthogonal pair from ${A.name}`,
        n,
        ...(A.labels ? { labels: A.labels } : {}),
        ops: [
          { name: o.name, ar: 2, t: o.t.slice() },
          { name: o.name === '∘' ? '∗' : '∘', ar: 2, t },
        ],
      },
    };
  };
  RUN.tmon = (A, { cap }) => {
    const un = A.ops.filter((o) => o.ar === 1),
      all = !un.length,
      n = A.n,
      title = all ? 'Translation monoid' : 'Transition monoid',
      gens = all
        ? A.ops.flatMap((o) => {
            const r = [],
              N = n ** (o.ar - 1);
            if (o.ar > 0)
              for (let j = 0; j < o.ar; j++)
                for (let c = 0; c < N; c++) {
                  const ps = [];
                  let q = c;
                  for (let i = 0; i < o.ar - 1; i++) {
                    ps.unshift(q % n);
                    q = (q / n) | 0;
                  }
                  r.push(
                    range(n).map((x) => {
                      let z = 0,
                        m = 0;
                      for (let i = 0; i < o.ar; i++) z = z * n + (i === j ? x : ps[m++]);
                      return o.t[z];
                    }),
                  );
                }
            return r;
          })
        : un.map((o) => o.t);
    const el = [range(n)],
      ix = new Map([[el[0].join(), 0]]),
      wd = [''],
      lim = Math.min(cap, 5000);
    for (let i = 0; i < el.length; i++)
      for (let g = 0; g < gens.length; g++) {
        const f = el[i].map((x) => gens[g][x]),
          k = f.join();
        if (!ix.has(k)) {
          if (el.length >= lim) return { v: null, title, lines: [`It has more than ${N0(lim)} elements.`] };
          ix.set(k, el.length);
          el.push(f);
          wd.push(all ? '' : wd[i] + un[g].name);
        }
      }
    const N = el.length,
      lines = [
        all
          ? 'The monoid generated by all maps x ↦ f(c₁, …, x, …, cₘ), where the cᵢ are fixed elements.'
          : `The monoid generated by ${un.map((o) => o.name).join(', ')}, seen as the letters of an automaton with the elements of 𝔄 as states (BS III §4).`,
        `It has ${plural(N, 'element')}, ${el.filter((f) => new Set(f).size === n).length} of them permutations.`,
      ];
    return {
      v: undefined,
      title,
      lines,
      ...(N <= 200
        ? {
            alg: {
              name: `${title.toLowerCase()} of ${A.name}`,
              n: N,
              labels:
                wd.every((w, i) => i === 0 || w) && !all
                  ? wd.map((w) => w || '1')
                  : el.map((f) => '[' + f.map((x) => lab(A, x)).join('') + ']'),
              ops: [
                {
                  name: '·',
                  ar: 2,
                  t: (() => {
                    const t = [];
                    for (const f of el) for (const g of el) t.push(ix.get(f.map((x) => g[x]).join()));
                    return t;
                  })(),
                },
                { name: '1', ar: 0, t: [0] },
              ],
            },
          }
        : {}),
    };
  };

  RUN.primality = (A, { cap }) => {
    const title = 'Primality and its relatives';
    if (A.n < 2) return { v: null, title, lines: ['These notions need at least two elements.'] };
    const S0 = guard(() => subs(A)),
      Ss = (S0 || [range(A.n)]).filter((s) => s.length),
      px = PIX(A, cap),
      S1 = Ss.filter((s) => s.length > 1),
      alg = S1.map((s) => (s.length === A.n ? A : subAlg(A, s))),
      bad = alg.findIndex((S) => !isSimple(S)),
      hs = bad >= 0 ? false : S0 ? true : null,
      and = (...l) => (l.includes(false) ? false : l.includes(null) ? null : true);
    const q = and(px.ok, hs),
      aut = guard(() => homs(A, A, { inj: true })),
      rows = [];
    const pxw = px.ok
      ? 'V(𝔄) has a Pixley term.'
      : px.ok === false
        ? 'V(𝔄) has no Pixley term. ' + (px.why || '')
        : 'Whether V(𝔄) has a Pixley term is undecided at this limit.';
    rows.push(row('Arithmetical variety', px.ok, pxw, 'BS II§12', { terms: px.term ? [px.term] : [] }));
    rows.push(
      row(
        'Hereditarily simple',
        hs,
        hs
          ? 'Every subalgebra with more than one element is simple.'
          : hs === null
            ? '𝔄 is simple, but it has too many subalgebras to check them all.'
            : `The subalgebra ${setL(A, S1[bad])} is not simple.`,
        'BS IV 10.5',
      ),
    );
    const dt = q ? boolDisc(A, cap) || discTerm(A, Math.min(cap, 20000)) : null;
    rows.push(
      row(
        'Quasiprimal: has a discriminator term',
        q,
        q
          ? 'V(𝔄) is arithmetical and 𝔄 is hereditarily simple.' +
              (dt ? '' : ' The term itself was not found within the limit.')
          : 'One of the two conditions above ' + (q === false ? 'fails.' : 'is undecided.'),
        'BS IV 10.6–10.7; UAL 2.7.1',
        { terms: dt ? [dt] : [] },
      ),
    );
    if (new Set(A.ops.filter((o) => o.ar === 0).map((o) => o.t[0])).size > 1) {
      const sw = switching(A, cap);
      rows.push(
        row(
          'Switching term between constants',
          sw.v,
          sw.v
            ? `It fixes ${lab(A, sw.u)} and sends every other element to ${lab(A, sw.f[sw.u ? 0 : 1])}.` +
                (sw.t ? '' : ' It exists by the Baker–Pixley theorem; the term itself was not found within the limit.')
            : sw.v === null
              ? 'Undecided at this limit.'
              : 'No unary term fixes one constant and sends everything else to another.',
          'UAL §2.7',
          { terms: sw.t ? ['c(x) = ' + sw.t] : [] },
        ),
      );
    }
    let demi = S0 && aut ? true : null,
      dw =
        S0 && aut
          ? 'Every isomorphism between nontrivial subalgebras extends to an automorphism.'
          : 'Undecided at this limit.',
      semi = true,
      sws = 'Distinct nontrivial subalgebras are not isomorphic, and none has a proper automorphism.';
    if (q !== false)
      for (let i = 0; i < S1.length; i++)
        for (let j = 0; j < S1.length; j++) {
          if (S1[i].length !== S1[j].length) continue;
          for (const h of homs(alg[i], alg[j], { inj: true })) {
            const m = S1[i].map((x, k) => [x, S1[j][h[k]]]);
            if (m.some(([x, y]) => x !== y) && semi) {
              semi = false;
              sws = `There is the isomorphism ${m.map(([x, y]) => lab(A, x) + ' ↦ ' + lab(A, y)).join(', ')} between subalgebras.`;
            }
            if (demi && aut && !aut.some((a) => m.every(([x, y]) => a[x] === y))) {
              demi = false;
              dw = `The isomorphism ${m.map(([x, y]) => lab(A, x) + ' ↦ ' + lab(A, y)).join(', ')} does not extend to an automorphism.`;
            }
          }
        }
    rows.push(
      row('Demi-semi-primal', and(q, demi), q === false ? '𝔄 is not quasiprimal.' : dw, 'BS IV§10, Exercise 5'),
      row('Semiprimal', and(q, semi), q === false ? '𝔄 is not quasiprimal.' : sws, 'BS IV§10, Exercise 6'),
    );
    const nosub = !!S0 && Ss.every((s) => s.length === A.n),
      rigid = aut ? aut.length === 1 : null,
      P = and(q, nosub, rigid);
    rows.push(
      row(
        'Primal',
        P,
        q === false
          ? '𝔄 is not quasiprimal.'
          : !nosub
            ? S0
              ? `𝔄 has the proper subalgebra ${setL(A, Ss[0])}.`
              : '𝔄 has proper subalgebras.'
            : rigid === false
              ? `𝔄 has ${aut.length} automorphisms.`
              : P
                ? '𝔄 is quasiprimal, has no proper subalgebra and no proper automorphism, so every function on it is a term operation.'
                : 'Undecided at this limit.',
        'BS IV§7 and IV§10',
      ),
    );
    const si = isSimple(A);
    let fc, fw;
    if (!si) {
      fc = false;
      fw = '𝔄 is not simple, and polynomials preserve congruences.';
    } else if (px.ok) {
      fc = true;
      fw = '𝔄 is simple and V(𝔄) is arithmetical.';
    } else {
      const e = PIX(withConst(A), cap);
      fc = e.ok;
      fw = e.ok
        ? '𝔄 is simple, and with every element named as a constant it has a Pixley term.'
        : e.ok === false
          ? 'Even with every element named as a constant there is no Pixley term. ' + (e.why || '')
          : 'Undecided at this limit.';
    }
    rows.push(row('Functionally complete', fc, fw, 'BS IV 11.1; IV§11, Exercise 1'));
    return { v: undefined, title, lines: [], rows };
  };

  /* ---------- the variety, one verdict per property ---------- */
  const distLat = (A, [j, m]) => {
    const R = range(A.n),
      J = (x, y) => A.ops[j].t[x * A.n + y],
      M = (x, y) => A.ops[m].t[x * A.n + y];
    return R.every((x) => R.every((y) => R.every((z) => M(x, J(y, z)) === J(M(x, y), M(x, z)))));
  };
  // whether V(𝔄) has a finite base of equations, as far as known theorems tell
  function finBased(A, cd, aff, c1) {
    if (cd.v)
      return {
        v: true,
        why: 'It is finitely generated, congruence distributive and of finite type.',
        ref: 'BS V 4.18',
      };
    if (A.n === 2)
      return {
        v: true,
        why: 'Every two-element algebra of finite type is finitely based (Lyndon).',
        ref: 'C. Bergman §5.4',
      };
    const g = groupOrRing(A);
    if (g)
      return {
        v: true,
        why:
          g === 'group'
            ? 'Every finite group is finitely based (Oates and Powell).'
            : 'Every finite ring is finitely based (Kruse; L’vov).',
        ref: 'C. Bergman §5.4',
      };
    if (aff) return { v: true, why: 'V(𝔄) is affine, finitely generated and of finite type.', ref: AREF };
    if (c1 && c1.ok)
      return {
        v: true,
        why: 'V(𝔄) is congruence modular, of finite type, and its subdirectly irreducible members have bounded size (McKenzie).',
        ref: 'R. McKenzie, Algebra Universalis 24 (1987)',
      };
    return {
      v: null,
      why: 'None of the known theorems that are tested here applies.',
      ref: 'BS V 4.18; C. Bergman §5.4',
    };
  }

  RUN.vprofile = (A, { cap }) => {
    const title = 'Profile of V(𝔄)',
      rows = [];
    if (A.n === 1) return { v: undefined, title, lines: ['V(𝔄) is trivial.'] };
    const add = (...a) => {
      const r = row(...a);
      rows.push(r);
      emit(r);
      return r.v;
    };
    const cd = cdv(A, cap),
      cm = cd.v ? { v: true, lines: ['It is congruence distributive.'] } : RUN.path(A, { id: 'cm', cap }),
      mal = malv(A, cap),
      pm = mal ? { v: true, lines: ['V(𝔄) has a Maltsev term.'] } : RUN.path(A, { id: 'perm', cap }),
      px = PIX(A, cap),
      maj = majv(A, cap);
    add('Congruence distributive', cd.v, cd.lines[0], 'BS II 12.6', { terms: cd.terms });
    add('Congruence modular', cm.v, cm.lines[0], null, { terms: cm.terms });
    add(
      'Congruence permutable',
      mal,
      mal ? 'V(𝔄) has a Maltsev term.' : mal === false ? 'V(𝔄) has no Maltsev term.' : 'Undecided at this limit.',
      'BS II 12.2',
    );
    add('n-permutable for some n', pm.v, pm.lines[0]);
    add('Arithmetical', px.ok, px.ok ? 'V(𝔄) has a Pixley term.' : px.why || 'Undecided at this limit.', 'BS II 12.5');
    const aff = !cd.v && cm.v && mal ? affinev(A, cap) : false,
      af = aff ? affineFacts(A) : null,
      c1 = !cd.v && cm.v && !aff ? c1v(A) : null;
    const na =
      cd.v === false
        ? 'The method needs congruence distributivity, which fails.'
        : 'The method needs congruence distributivity, which is undecided at this limit.';
    let S = null,
      V = null;
    if (cd.v) {
      S = siv(A);
      V = apv(A);
    } else {
      const hs = siv(A);
      var hsBad = hs.find((D) => !isSimple(D));
    }
    add(
      'Finitely many subdirectly irreducibles',
      S || aff ? true : c1 ? c1.ok : null,
      S
        ? `${S.length} up to isomorphism, with ${S.map((D) => D.n).join(', ')} elements, all in HS(𝔄).`
        : aff
          ? AFF + ' Over a finite ring there are finitely many subdirectly irreducible modules, all finite.'
          : c1
            ? c1.ok
              ? 'V(𝔄) is congruence modular, and in every subalgebra of 𝔄 the commutator satisfies (C1): α ∧ [β,β] ≤ [α,β].'
              : `The commutator condition (C1), α ∧ [β,β] ≤ [α,β], fails in ${c1.s.length === A.n ? '𝔄' : 'the subalgebra ' + setL(A, c1.s)}, so V(𝔄) has arbitrarily large subdirectly irreducible members.`
            : na,
      S ? 'BS IV 6.10' : aff ? AREF : 'Freese and McKenzie, Trans. AMS 264 (1981); C. Bergman 7.53–7.55',
      S ? { algs: S.map((D, i) => ({ ...strip(D), name: `${A.name} SI${lown(i + 1)}` })) } : {},
    );
    const ns = S ? S.find((D) => !isSimple(D)) : hsBad;
    const ss = ns ? false : S ? true : aff ? af.semisimple : null;
    add(
      'Semisimple',
      ss,
      ns
        ? `${an(ns.n, 1)}-element subdirectly irreducible member is not simple.`
        : S
          ? 'Every subdirectly irreducible member is simple.'
          : aff
            ? af.semisimple
              ? 'V(𝔄) is affine and the maximal congruences of 𝔄 meet in 0, so its ring is semisimple.'
              : 'V(𝔄) is affine and the maximal congruences of 𝔄 do not meet in 0, so its ring is not semisimple.'
            : na,
      aff && !ns ? AREF : 'BS IV 12.2',
    );
    const L = cons(A),
      un = L.find((p) => !uniformP(p));
    const mixed = cd.v || !mal ? null : guard(() => siv(A).find((D) => !isSimple(D) && abelianv(D) === false));
    let dr = null,
      dw = na,
      dref = 'BS IV 13.4, 13.7, 13.8';
    if (mal === false) {
      dr = false;
      dw = 'Directly representable varieties are congruence permutable, and V(𝔄) is not.';
    } else if (un) {
      dr = false;
      dw = `Finite members would be congruence uniform, but ${part(A, un)} has blocks of different sizes.`;
    } else if (S && px.ok !== null) {
      dr = !!(ss && px.ok);
      dw = dr ? 'V(𝔄) is semisimple and arithmetical.' : ss ? 'V(𝔄) is not arithmetical.' : 'V(𝔄) is not semisimple.';
    } else if (aff && (af.semisimple || af.integral)) {
      dr = true;
      dw = af.semisimple
        ? 'V(𝔄) is affine and semisimple, so its finite directly indecomposable members are simple, and there are finitely many.'
        : 'V(𝔄) is affine and its ring is ℤₘ for some m, so its finite directly indecomposable members are cyclic modules, and there are finitely many.';
      dref = AREF;
    } else if (aff) {
      dw =
        'V(𝔄) is affine, so this depends on whether its ring has finitely many finite indecomposable modules. That is not tested here.';
      dref = 'C. Bergman 7.58';
    } else if (mixed) {
      dr = false;
      dw = `${an(mixed.n, 1)}-element subdirectly irreducible member is neither simple nor abelian.`;
      dref = 'C. Bergman 7.56 (McKenzie)';
    } else if (c1 && !c1.ok) {
      dr = false;
      dw = 'V(𝔄) has infinitely many subdirectly irreducible members.';
      dref = 'C. Bergman 7.12';
    }
    add('Directly representable', dr, dw, dref);
    let dv = null,
      vw = na;
    if (ss === false || px.ok === false) {
      dv = false;
      vw = ss === false ? 'Discriminator varieties are semisimple.' : 'Discriminator varieties are arithmetical.';
    } else if (S && px.ok) {
      const b = S.find((D) => subs(D).some((s) => s.length > 1 && !isSimple(s.length === D.n ? D : subAlg(D, s))));
      dv = !b;
      vw = b
        ? `${an(b.n, 1)}-element subdirectly irreducible member has a subalgebra that is not simple.`
        : 'V(𝔄) is arithmetical and its subdirectly irreducible members are hereditarily simple. This is the argument of BS IV 10.7 for finitely many algebras.';
    }
    add('Discriminator variety', dv, vw, 'BS IV§9–10; UAL 2.7.2');
    let cep = null,
      cw = na,
      cref = 'BS IV§11, Exercise 8 (Day)';
    if (aff) {
      cep = true;
      cw =
        'V(𝔄) is affine: a congruence of a subalgebra is given by a submodule, which is also a submodule for the larger algebra.';
      cref = AREF;
    } else if (V) {
      cep = V.cep;
      cw = cep
        ? 'Every subdirectly irreducible member has the CEP.'
        : `It fails in the ${V.cepBad.D.n}-element subdirectly irreducible member, on its subalgebra ${setL(V.cepBad.D, V.cepBad.c.s)}.`;
    } else {
      const c = guard(() => cepFail(A));
      if (c) {
        cep = false;
        cw = `𝔄 itself fails it on the subalgebra ${setL(A, c.s)}.`;
      } else {
        const k = mal ? kissFail(A) : null;
        if (k) {
          cep = false;
          cw = `With the CEP, [1,1] in 𝔄 would restrict to [1,1] in every subalgebra. It does not for ${setL(A, k.s)}, so the CEP fails in the square of 𝔄.`;
          cref = 'C. Bergman, Exercise 7.52.7 (Kiss)';
        }
      }
    }
    add('Congruence extension property', cep, cw, cref);
    const skw = cd.v
      ? null
      : guard(() => subs(A, 300), []).find(
          (s) => s.length > 1 && s.length <= 5 && skew(s.length === A.n ? A : subAlg(A, s)),
        );
    add(
      'Fraser–Horn property',
      cd.v ? true : skw ? false : null,
      cd.v
        ? 'Congruence distributivity gives it.'
        : skw
          ? `${skw.length === A.n ? '𝔄' : 'The subalgebra ' + setL(A, skw)} has a square with a congruence that is not a product of congruences.`
          : 'Not decided: no such congruence was found on squares of small subalgebras.',
      'BS IV 11.5 (skew-free products)',
    );
    const lat = latRed(A),
      nodpc = !!lat && A.ops.length === 2 && !distLat(A, lat);
    add(
      'Definable principal congruences',
      cep || dr ? true : nodpc ? false : null,
      cep
        ? 'V(𝔄) is finitely generated and has the CEP.'
        : dr
          ? 'V(𝔄) is directly representable.'
          : nodpc
            ? '𝔄 is a lattice that is not distributive, and no nondistributive variety of lattices has them.'
            : 'Neither sufficient condition holds: the CEP, or direct representability.',
      nodpc && !cep && !dr ? 'McKenzie (1970); C. Bergman §5.5' : 'BS V§3, Exercise 8; V 3.5',
    );
    add(
      'Equationally definable principal congruences',
      cd.v && cep ? true : cd.v === false || cep === false ? false : null,
      cd.v && cep
        ? 'V(𝔄) is finitely generated and has the CEP, so principal congruences are definable. With the Fraser–Horn property they are then equationally definable.'
        : cd.v === false
          ? 'EDPC implies congruence distributivity.'
          : cep === false
            ? 'EDPC implies the CEP.'
            : na,
      'BS V§3, Exercise 8 with arXiv:1506.07501, Proposition 15',
    );
    let ap = null,
      aw = na;
    if (aff) {
      ap = true;
      aw = 'V(𝔄) is affine: with a common element as zero, the pushout of modules is an amalgam, even a strong one.';
    } else if (V) {
      ap = V.ap;
      aw = ap
        ? `Its subdirectly irreducible members are closed under subalgebras, and all ${N0(V.tested)} V-formations pass the one-sided test.`
        : V.cepBad
          ? 'The CEP fails, and here the AP would imply it.'
          : ap === false
            ? `A V-formation from ${V.bad.A.n} elements to ${V.bad.B.n} and ${V.bad.C.n} has no amalgam in V(𝔄).`
            : `No failing V-formation among ${N0(V.tested)}, but the subdirectly irreducible members are not closed under subalgebras.`;
    }
    add('Amalgamation property', ap, aw, aff ? AREF : 'arXiv:2205.05148, Corollary 3.4');
    const es = esv(A, cap);
    add(
      'Surjective epimorphisms',
      es.v,
      es.why,
      es.aff ? AREF : 'arXiv:1607.03139, Corollary 11 and Theorem 14; UAL 4.3.7',
      es.r ? { algs: [{ ...strip(es.r.C), name: 'ES counterexample' }] } : {},
    );
    const sap = ap === false || es.v === false ? false : ap && es.v ? true : null;
    add(
      'Strong amalgamation property',
      sap,
      sap
        ? 'It has the AP and surjective epimorphisms.'
        : ap === false
          ? 'The AP fails.'
          : es.v === false
            ? 'Some epimorphism is not surjective.'
            : 'The AP or surjectivity of epimorphisms is undecided.',
      'Isbell; arXiv:2205.05148, Theorem 4.4',
    );
    add(
      'Transferable injections',
      ap === false || cep === false ? false : ap && cep ? true : null,
      ap && cep
        ? 'It has the AP and the CEP.'
        : ap === false || cep === false
          ? 'It would imply both the AP and the CEP.'
          : 'The AP or the CEP is undecided.',
      'arXiv:2512.00924, Theorem 29',
    );
    let mn = null,
      mw = na,
      mref = 'BS II§14';
    if (aff) {
      const D = af.simple[0];
      mn = af.minimal;
      mw = mn
        ? `V(𝔄) is affine, and 𝔄 is a subdirect power of a simple algebra with ${D.n} elements that has a one-element subalgebra.`
        : !af.semisimple
          ? 'V(𝔄) is affine, and 𝔄 is not a subdirect product of simple algebras, so a simple quotient of 𝔄 generates a smaller variety.'
          : af.simple.length > 1
            ? 'V(𝔄) is affine, and 𝔄 has simple quotients that are not isomorphic, which generate different subvarieties.'
            : 'V(𝔄) is affine, and the simple quotient of 𝔄 has no one-element subalgebra, so there is a smaller nontrivial variety with one.';
      mref = 'C. Bergman 7.67';
    } else if (S) {
      mn = S.length === 1;
      mw = mn
        ? 'Up to isomorphism it has one subdirectly irreducible member.'
        : `Its ${S.length} subdirectly irreducible members generate more than one nontrivial subvariety.`;
    } else {
      const D = siv(A).find((D) => D.n < A.n);
      if (D && RUN.inV(D, { B: { ...strip(A), name: '𝔄' }, cap: Math.min(cap, 5000) }).v === false) {
        mn = false;
        mw = `${an(D.n, 1)}-element member of HS(𝔄) generates a smaller nontrivial variety.`;
      } else if (cd.v === false && mal && abelianv(A) === false) {
        mn = false;
        mw = 'A minimal, locally finite variety with a Maltsev term is arithmetical or abelian, and V(𝔄) is neither.';
        mref = 'C. Bergman 7.68';
      }
    }
    add('Minimal (equationally complete)', mn, mw, mref);
    const fb = finBased(A, cd, aff, c1);
    add('Finitely based', fb.v, fb.why, fb.ref);
    return { v: undefined, title, lines: [], rows };
  };
  function skew(A) {
    const P = product([A, A]),
      n = A.n;
    for (const p of guard(() => cons(P, 600), [])) {
      /* a product congruence is recovered from its two projections */ const a = cg(
          A,
          pairsOf(p).map(([x, y]) => [(x / n) | 0, (y / n) | 0]),
        ),
        b = cg(
          A,
          pairsOf(p).map(([x, y]) => [x % n, y % n]),
        );
      const q = norm2(range(P.n).map((x) => a[(x / n) | 0] * n + b[x % n]));
      if (!eqP(p, q)) return true;
    }
    return false;
  }
  const norm2 = (k) => {
    const m = new Map();
    return k.map((v, i) => {
      if (!m.has(v)) m.set(v, i);
      return m.get(v);
    });
  };

  /* ---------- lattice of subvarieties ---------- */
  RUN.subvar = (A, { cap }) => {
    const title = 'Subvarieties of V(𝔄)';
    const cd = cdv(A, cap);
    if (!cd.v)
      return {
        v: null,
        title,
        lines: [
          cd.v === false
            ? 'V(𝔄) is not congruence distributive, so its subvarieties are not determined by HS(𝔄).'
            : 'Congruence distributivity is undecided at this limit.',
        ],
      };
    const S = siv(A),
      N = S.length,
      B = sub2(S);
    if (N > 24)
      return { v: null, title, lines: [`${N} subdirectly irreducible members, too many to list the subvarieties.`] };
    const mask = B.map((l) => l.reduce((m, i) => m | (1 << i), 0));
    let sets = new Set([0]);
    for (let i = 0; i < N; i++)
      for (const s of [...sets]) {
        sets.add(s | mask[i]);
        if (sets.size > 260)
          return {
            v: null,
            title,
            lines: [`More than 260 subvarieties, from ${N} subdirectly irreducible members.`],
            algs: S.map((D, i) => ({ ...strip(D), name: `SI${lown(i + 1)}` })),
          };
      }
    // close under union until stable
    for (let g = true; g;) {
      g = false;
      for (const a of [...sets])
        for (const m of mask)
          if (!sets.has(a | m)) {
            sets.add(a | m);
            g = true;
          }
      if (sets.size > 260) return { v: null, title, lines: ['More than 260 subvarieties.'] };
    }
    const l = [...sets].sort((a, b) => popc(a) - popc(b) || a - b),
      la = lattice(l, (a, b) => (a & b) === a),
      maj = majv(A, cap),
      arith = PIX(A, cap).ok,
      end = Date.now() + 45000,
      tr = trivOf(A);
    const info = l.map((m, ix) => {
      const I = range(N).filter((i) => (m >> i) & 1),
        K = I.map((i) => S[i]),
        top = I.filter((i) => !I.some((j) => j !== i && (mask[j] >> i) & 1));
      tick(ix);
      if (!K.length) return { gen: 'trivial', cep: true, ap: true, es: true, sap: true, ss: true };
      const o = {
        gen: top.map((i) => 'SI' + lown(i + 1)).join(', '),
        ss: K.every(isSimple),
        cep: null,
        ap: null,
        es: null,
      };
      if (Date.now() > end) return { ...o, sap: null };
      const V = varietyOf(K, tr);
      o.cep = V.cep;
      o.ap = V.ap;
      const e = guard(() => ({ r: esFail(K, { ms: 8000, single: arith && V.closed }) }));
      o.es = !e ? null : e.r ? false : maj ? true : null;
      o.sap = o.ap === false || o.es === false ? false : o.ap && o.es ? true : null;
      return o;
    });
    return {
      v: undefined,
      title,
      lines: [
        `${N0(l.length)} subvarieties, one for each set of subdirectly irreducible members closed under HS (from BS IV 6.10). The lattice is distributive.`,
      ],
      lat: { N: la.N, up: la.up, rank: la.rank, names: info.map((o, i) => String(i + 1)) },
      vars: info,
      algs: S.map((D, i) => ({ ...strip(D), name: `SI${lown(i + 1)}` })),
    };
  };
  const popc = (x) => {
    let c = 0;
    while (x) {
      c += x & 1;
      x >>>= 1;
    }
    return c;
  };

  /* ---------- superamalgamation of one V-formation, for the order given by a meet operation ---------- */
  const ordOps = (A) =>
    A.ops
      .map((o, i) => i)
      .filter((i) => {
        const o = A.ops[i],
          n = A.n;
        if (o.ar !== 2) return false;
        for (let x = 0; x < n; x++) {
          if (o.t[x * n + x] !== x) return false;
          for (let y = 0; y < n; y++) {
            if (o.t[x * n + y] !== o.t[y * n + x]) return false;
            for (let z = 0; z < n; z++) if (o.t[o.t[x * n + y] * n + z] !== o.t[x * n + o.t[y * n + z]]) return false;
          }
        }
        return true;
      });
  function superFail(K, oi, B, C, p, q) {
    const le = (D, a, b) => D.ops[oi].t[a * D.n + b] === a,
      all = [];
    for (const D of K) {
      const hb = homs(B, D),
        hc = homs(C, D);
      for (const u of hb) for (const v of hc) if (p.every((y, x) => u[y] === v[q[x]])) all.push([D, u, v]);
    }
    for (let x = 0; x < B.n; x++)
      for (let y = 0; y < C.n; y++) {
        if (all.every(([D, u, v]) => le(D, u[x], v[y])) && !p.some((b, z) => le(B, x, b) && le(C, q[z], y)))
          return [x, y, 0];
        if (all.every(([D, u, v]) => le(D, v[y], u[x])) && !p.some((b, z) => le(C, y, q[z]) && le(B, b, x)))
          return [x, y, 1];
      }
    return null;
  }
  RUN.supap = (A, { cap }) => {
    const title = 'Superamalgamation in V(𝔄)',
      O = ordOps(A);
    if (!O.length) return { v: 'na', title, lines: ['This needs a semilattice operation, to define the order.'] };
    const cd = cdv(A, cap);
    if (!cd.v) return { v: null, title, lines: ['The method needs V(𝔄) to be congruence distributive.'] };
    const oi = O.find((i) => /∧|meet|and/i.test(A.ops[i].name)) ?? O[0],
      on = A.ops[oi].name,
      V = apv(A),
      e = esv(A, cap),
      lead = `The order is x ≤ y when x ${on} y = x.`;
    if (V.ap === false) return { v: false, title, lines: [lead, 'The AP already fails.'] };
    if (e.v === false)
      return {
        v: false,
        title,
        lines: [
          lead,
          'It implies strong amalgamation, and that fails because some epimorphism is not surjective.',
          e.why,
        ],
      };
    const S = siv(A),
      base = [];
    for (const D of S)
      for (const s of subs(D))
        if (s.length) {
          const R = subAlg(D, s);
          if (!base.some((X) => iso(X, R))) base.push(R);
        }
    let c = 0;
    for (const R of base)
      for (const B of S)
        for (const C of S) {
          if (B.n < R.n || C.n < R.n) continue;
          for (const p of homs(R, B, { inj: true }))
            for (const q of homs(R, C, { inj: true })) {
              tick(++c);
              const f = superFail(S, oi, B, C, p, q);
              if (f)
                return {
                  v: false,
                  title,
                  lines: [
                    lead,
                    `In every amalgam of the V-formation below, ${f[2] ? `${lab(C, f[1])} of 𝔅₂ lies below ${lab(B, f[0])} of 𝔅₁` : `${lab(B, f[0])} of 𝔅₁ lies below ${lab(C, f[1])} of 𝔅₂`}, but no element of 𝔅₀ lies between them (UAL 4.4.23).`,
                  ],
                  terms: ['𝔅₀ → 𝔅₁: ' + map(R, B, p), '𝔅₀ → 𝔅₂: ' + map(R, C, q)],
                  algs: [
                    { ...strip(R), name: '𝔅₀' },
                    { ...strip(B), name: '𝔅₁' },
                    { ...strip(C), name: '𝔅₂' },
                  ],
                };
            }
        }
    return {
      v: null,
      title,
      lines: [
        lead,
        `No failure among ${plural(c, 'V-formation')} of subdirectly irreducible members. No theorem used here extends that to the whole variety, so it stays undecided.`,
      ],
    };
  };

  /* ---------- 𝔄 as the semantics of a logic: models are all valuations into 𝔄, D is the set of designated elements ---------- */
  function binaryTerm(A, want, cap) {
    const V = valuations(A.n, 2);
    try {
      const C = closure(
        V.map(() => A),
        [0, 1].map((j) => V.map((v) => v[j])),
        {
          cap,
          pure: true,
          stop: (i, D, k) => {
            for (let c = 0; c < k; c++) if (!want(D[i * k + c], c)) return false;
            return true;
          },
        },
      );
      return C.hit >= 0 ? { ok: true, t: term(C, A.ops, C.hit, ['x', 'y']), vec: C.at(C.hit) } : { ok: false };
    } catch (e) {
      if (!(e instanceof Cap)) throw e;
      return { ok: null, cap: e.cap };
    }
  }
  // a finite set of binary terms that are designated on all of E and, together, only on E
  function binarySet(A, D, E, cap) {
    const V = valuations(A.n, 2),
      n = A.n,
      left = new Set();
    for (let i = 0; i < n * n; i++) if (!E[i]) left.add(i);
    const use = [];
    const res = () => ({ ok: left.size === 0, use, left: [...left] });
    if (!left.size && E.every(Boolean) && false) return res();
    const see = (i, d, k) => {
      for (let c = 0; c < k; c++) if (E[c] && !D[d[i * k + c]]) return false;
      let hit = false;
      for (const c of [...left])
        if (!D[d[i * k + c]]) {
          left.delete(c);
          hit = true;
        }
      if (hit) use.push(i);
      return left.size === 0 && use.length > 0;
    };
    try {
      const C = closure(
        V.map(() => A),
        [0, 1].map((j) => V.map((v) => v[j])),
        { cap, stop: see },
      );
      if (!use.length && !left.size)
        for (let i = 0; i < C.size && !use.length; i++) {
          let ok = true;
          for (let c = 0; c < C.k; c++) if (E[c] && !D[C.data[i * C.k + c]]) ok = false;
          if (ok) use.push(i);
        }
      return { ...res(), ok: left.size === 0 && use.length > 0, terms: use.map((i) => term(C, A.ops, i, ['x', 'y'])) };
    } catch (e) {
      if (!(e instanceof Cap)) throw e;
      return {
        ok: left.size === 0 && use.length > 0 ? true : null,
        terms: use.map((i) => term(e.C, A.ops, i, ['x', 'y'])),
        left: [...left],
      };
    }
  }
  // pairs of unary terms (ε, δ) with D = {a : ε(a) = δ(a) for every pair}
  function unaryPairs(A, D, cap) {
    // a few terms are usually enough; what is found among them stays correct when the rest is cut off
    let r = null;
    for (const c of [Math.min(400, cap), cap]) {
      r = unaryPairs1(A, D, c);
      if (r.ok !== null) return r;
    }
    return r;
  }
  function unaryPairs1(A, D, cap) {
    const n = A.n;
    let C,
      cut = false;
    try {
      C = closure(Array(n).fill(A), [range(n)], { cap });
    } catch (e) {
      if (!(e instanceof Cap)) throw e;
      C = e.C;
      cut = true;
    }
    const g = new Map();
    for (let i = 0; i < C.size; i++) {
      const v = C.at(i),
        k = v.filter((_, a) => D[a]).join();
      if (!g.has(k)) g.set(k, []);
      g.get(k).push([i, v]);
    }
    const out = [];
    for (let a = 0; a < n; a++) {
      if (D[a] || out.some(([p, q]) => p[1][a] !== q[1][a])) continue;
      let f = null;
      for (const l of g.values()) {
        const p = l[0],
          q = l.find((x) => x[1][a] !== p[1][a]);
        if (q) {
          f = [p, q];
          break;
        }
      }
      if (!f) return { ok: cut ? null : false, a };
      out.push(f);
    }
    return { ok: true, terms: out.map(([p, q]) => [term(C, A.ops, p[0], ['x']), term(C, A.ops, q[0], ['x'])]) };
  }
  // Interpolation inside the free algebra: k1 private variables on the left, s shared, k2 private on the right.
  function interp(A, { k1, s, k2, cap, mode, R, D }) {
    const n = A.n,
      nz = n ** s;
    const side = (k) => {
      const V = valuations(n, k + s),
        C = closure(
          V.map(() => A),
          range(k + s).map((j) => V.map((v) => v[j])),
          { cap },
        );
      return {
        V,
        C,
        k,
        at: (i, f) => {
          const m = Array(nz).fill(0);
          for (let c = 0; c < V.length; c++) m[c % nz] |= 1 << C.data[i * C.k + c];
          return m;
        },
      };
    };
    const L = side(k1),
      Q = k2 === k1 ? L : side(k2),
      Z = side(0),
      full = (1 << n) - 1,
      dm = D.reduce((m, d, i) => (d ? m | (1 << i) : m), 0);
    const pv = (k) => range(k).map((i) => (k === 1 ? 'p' : 'p' + (i + 1))),
      qv = (k) => range(k).map((i) => (k === 1 ? 'q' : 'q' + (i + 1))),
      sv = range(s).map((i) => (s === 1 ? 'r' : 'r' + (i + 1)));
    const uniq = (S, f) => {
      const m = new Map();
      for (let i = 0; i < S.C.size; i++) {
        const v = f(S.at(i)),
          k = v.join();
        if (!m.has(k)) m.set(k, { i, v });
      }
      return [...m.values()];
    };
    const text = (f, g, h) => [
      `φ = ${term(L.C, A.ops, f, [...pv(k1), ...sv], 600)}`,
      `ψ = ${term(Q.C, A.ops, g, [...qv(k2), ...sv], 600)}`,
    ];
    if (mode === 'cons') {
      const F = uniq(L, (m) => m.map((x) => +((x & dm) !== 0))),
        G = uniq(Q, (m) => m.map((x) => +((x & ~dm) === 0))),
        X = uniq(Z, (m) => m.map((x) => +((x & dm) !== 0)));
      let c = 0;
      for (const f of F)
        for (const g of G) {
          if (!f.v.every((x, z) => !x || g.v[z])) continue;
          c++;
          if (!X.some((h) => h.v.every((x, z) => (!f.v[z] || x) && (!x || g.v[z])))) return { fail: text(f.i, g.i), c };
        }
      return { c };
    }
    const Rl = range(n).map((c) => range(n).reduce((m, a) => (R[a * n + c] ? m | (1 << a) : m), 0)),
      Rr = range(n).map((a) => range(n).reduce((m, b) => (R[a * n + b] ? m | (1 << b) : m), 0));
    const F = uniq(L, (m) => m),
      G = uniq(Q, (m) => m),
      X = range(Z.C.size).map((i) => Z.C.at(i));
    if (F.length * G.length > 6e7) throw new Cap(F.length);
    const after = (S) => {
      let m = full;
      for (let a = 0; a < n; a++) if ((S >> a) & 1) m &= Rr[a];
      return m;
    };
    const Zs = mode === 'weak' ? valuations(n, s).map((z) => sg(A, z)) : null;
    let c = 0,
      w = 0;
    for (const f of F) {
      const N = f.v.map(after),
        ok = X.filter((x) => x.every((u, z) => (f.v[z] & ~Rl[u]) === 0));
      for (const g of G) {
        if ((++w & 0xfffff) === 0) tick(w);
        let v = true;
        for (let z = 0; z < nz; z++)
          if (g.v[z] & ~N[z]) {
            v = false;
            break;
          }
        if (!v) continue;
        c++;
        if (mode === 'weak') {
          for (let z = 0; z < nz; z++)
            for (let a = 0; a < n; a++)
              if ((f.v[z] >> a) & 1)
                for (let b = 0; b < n; b++)
                  if ((g.v[z] >> b) & 1 && !Zs[z].some((u) => R[a * n + u] && R[u * n + b]))
                    return { fail: text(f.i, g.i), c };
        } else if (!ok.some((x) => x.every((u, z) => (g.v[z] & ~Rr[u]) === 0))) return { fail: text(f.i, g.i), c };
      }
    }
    return { c };
  }

  // The local deduction theorem, for an algebraizable logic. Γ, φ and ψ give a set S of pairs (value of φ, value of ψ), one for each model
  // of Γ, and a set of terms works for them when it is designated on S and rules out every pair with a in D and b outside D.
  // All that matters about S is whether 𝔄 to the power S has a homomorphism to 𝔄 that designates φ but not ψ (then φ does not
  // entail ψ), and whether the terms designated on S rule out all bad pairs. The proof is on the page under “How the verdicts are reached”.
  function localDed(A, D, cap, single) {
    const n = A.n,
      n2 = n * n,
      V = valuations(n, 2);
    let C,
      cut = false;
    try {
      C = closure(
        V.map(() => A),
        [0, 1].map((j) => V.map((v) => v[j])),
        { cap: Math.min(cap, 5000), work: 3e8 },
      );
    } catch (e) {
      if (!(e instanceof Cap)) throw e;
      C = e.C;
      cut = true;
    }
    const M = new Map();
    for (let i = 0; i < C.size; i++) {
      const m = C.at(i).map((v) => (D[v] ? 1 : 0)),
        k = m.join('');
      if (!M.has(k)) M.set(k, { i, m });
    }
    const T = [...M.values()],
      bad = range(n2).filter((c) => D[(c / n) | 0] && !D[c % n]),
      H = homs(A, A),
      img = (h, c) => h[(c / n) | 0] * n + h[c % n],
      isBad = new Set(bad),
      N0 = range(n2).filter((c) => !H.some((h) => isBad.has(img(h, c)))),
      N = N0.filter((c) => !N0.some((d) => d < c && H.some((h) => img(h, d) === c) && H.some((h) => img(h, c) === d))),
      under = new Map(N.map((c) => [c, new Set(H.map((h) => img(h, c)))]));
    // the terms for S, or a bad pair that none of them rules out
    const termsFor = (S) => {
      const U = T.filter((t) => S.every((c) => t.m[c])),
        use = [];
      for (const b of bad) {
        if (use.some((t) => !t.m[b])) continue;
        const t = U.find((t) => !t.m[b]);
        if (!t) return { left: b };
        use.push(t);
      }
      return { use };
    };
    const all = termsFor(N0);
    if (all.use) return { ok: true, one: true };
    if (single) return { ok: cut ? null : false };
    const fam = [];
    let steps = 0,
      open = false;
    // 𝔄 to the power S: does some homomorphism designate the first element but not the second?
    const refuted = (S) => {
      if (n ** S.length > 1200 || ++steps > 400) return null;
      const P = S.length === 1 ? A : product(S.map(() => A)),
        p = S.reduce((x, c) => x * n + ((c / n) | 0), 0),
        q = S.reduce((x, c) => x * n + (c % n), 0);
      return guard(() => homs(P, A, { first: true, accept: (h) => D[h[p]] && !D[h[q]], cap: 3e5 }).length > 0);
    };
    const go = (S, from) => {
      let grew = false;
      if (S.length) {
        const r = refuted(S);
        if (r === null) {
          open = true;
          return true;
        }
        if (r) return false;
        const t = termsFor(S);
        if (!t.use) {
          if (cut) open = true;
          else return { S, left: t.left };
        }
      }
      for (let i = from; i < N.length; i++) {
        if (S.some((c) => under.get(c).has(N[i]) || under.get(N[i]).has(c))) continue;
        const r = go([...S, N[i]], i + 1);
        if (r && r.S) return r;
        if (r) grew = true;
      }
      if (!grew && S.length) fam.push(S);
      return true;
    };
    const r = go([], 0);
    if (r.S) return { ok: false, S: r.S, left: r.left };
    if (open) return { ok: null };
    const sets = [],
      top = fam.filter((S) => !fam.some((X) => X !== S && X.length > S.length && S.every((c) => X.includes(c))));
    for (const S of top) {
      const t = termsFor(S).use.map((x) => term(C, A.ops, x.i, ['x', 'y'], 400));
      if (!sets.some((x) => x.join('|') === t.join('|'))) sets.push(t);
    }
    return { ok: true, sets };
  }
  // How many variables are enough: each valuation can be replaced by one that generates its subalgebra with as few elements as possible.
  function mostGenerators(A, Ss) {
    let k = 1;
    for (const s of Ss) {
      let r = 1;
      const pick = (g, i) => {
        if (g.length === r) return sg(A, g).length === s.length;
        for (let j = i; j < s.length; j++) if (pick([...g, s[j]], j + 1)) return true;
        return false;
      };
      while (r < s.length && !pick([], 0)) r++;
      k = Math.max(k, r);
    }
    return k;
  }
  // Post and Halldén completeness are read off from all formulas in that many variables.
  function postHallden(A, D, Ss, alg, cap) {
    const n = A.n,
      k = mostGenerators(A, Ss),
      use = n ** k <= 4096 ? k : 1,
      join = A.ops.find((o) => o.ar === 2 && o.name === '∨'),
      out = [...D.keys()].filter((x) => !D[x]),
      subsOut = Ss.filter((s) => s.length < n && s.some((x) => !D[x])),
      prime = join && out.every((a) => out.every((b) => !D[join.t[a * n + b]]));
    const V = valuations(n, use);
    let C = null,
      whole = use === k;
    const formulas = () => {
      if (C) return C;
      try {
        C = closure(
          V.map(() => A),
          range(use).map((j) => V.map((v) => v[j])),
          { cap: Math.min(cap, 3000), work: 3e8 },
        );
      } catch (e) {
        if (!(e instanceof Cap)) throw e;
        C = e.C;
        whole = false;
      }
      return C;
    };
    const names = (l) => (use === 1 ? [l] : range(use).map((i) => l + sub(i + 1)));
    let post = { v: true, none: !subsOut.length },
      hall = join ? { v: true, prime } : { v: 'na' };
    if (subsOut.length) {
      const F = formulas(),
        within = subsOut.map((s) => range(V.length).filter((c) => V[c].every((x) => s.includes(x))));
      post.v = whole ? true : null;
      search: for (let i = 0; i < F.size; i++) {
        const v = F.at(i);
        if (v.every((x) => D[x])) continue;
        for (let j = 0; j < within.length; j++)
          if (within[j].every((c) => D[v[c]])) {
            post = { v: false, s: subsOut[j], t: term(F, A.ops, i, names('p'), 600) };
            break search;
          }
      }
      if (post.v === null && alg) {
        const r = subsOut.map((s) => guard(() => RUN.inV(subAlg(A, s), { B: A, cap: Math.min(cap, 2000) }).v));
        const i = r.indexOf(false);
        if (i >= 0) post = { v: false, s: subsOut[i] };
        else if (r.every((x) => x === true)) post = { v: true };
      }
    }
    if (join && !prime) {
      const F = formulas(),
        S = new Map();
      for (let i = 0; i < F.size; i++) {
        const v = F.at(i);
        if (v.every((x) => D[x])) continue;
        const r = [...new Set(v)].sort((a, b) => a - b),
          key = r.join();
        if (!S.has(key)) S.set(key, { i, r });
      }
      hall.v = whole ? true : null;
      const l = [...S.values()];
      search: for (const a of l)
        for (const b of l)
          if (a.r.every((x) => b.r.every((y) => D[join.t[x * n + y]]))) {
            hall = {
              v: false,
              t: [`φ = ${term(F, A.ops, a.i, names('p'), 600)}`, `ψ = ${term(F, A.ops, b.i, names('q'), 600)}`],
            };
            break search;
          }
    }
    return { post, hall, k };
  }

  RUN.logic = (A, { D: des, conn, own, cap, k = 1, s = 1 }) => {
    const n = A.n,
      D = range(n).map((i) => des.includes(i)),
      rows = [],
      K = [A],
      title = 'The logic of 𝔄',
      Dn = setL(A, des);
    const add = (...a) => {
      const r = row(...a);
      rows.push(r);
      emit(r);
      return r.v;
    };
    if (!des.length || des.length === n)
      return { v: null, title, lines: ['Choose at least one designated element, and not all of them.'] };
    if (n > 16) return { v: undefined, title, lines: ['Available for up to 16 elements.'] };
    const lead = [
      `Formulas are the terms of 𝔄, models are all valuations into 𝔄, and a formula is true in a model when its value lies in D = ${Dn}. So Algₘ is the class of subalgebras of 𝔄, and Alg⊨ = SP(𝔄) (UAL 3.3.36).`,
    ];
    const diag = range(n * n).map((i) => i % n === ((i / n) | 0)),
      dl = binarySet(A, D, diag, cap),
      un = unaryPairs(A, D, cap);
    const alg = dl.ok === false || un.ok === false ? false : dl.ok === null || un.ok === null ? null : true;
    add(
      'Filter property (algebraizable)',
      alg,
      alg
        ? 'Meanings can be compared by formulas, and truth can be expressed by equations.'
        : un.ok === false
          ? `No set of unary equations separates D from ${lab(A, un.a)}.`
          : alg === false
            ? `No binary term, designated on the diagonal, is undesignated at (${lab(A, (dl.left[0] / n) | 0)}, ${lab(A, dl.left[0] % n)}).`
            : 'Undecided at this limit.',
      'UAL 3.3.18',
      {
        terms: alg
          ? [
              ...dl.terms.map((t, i) => `x Δ${dl.terms.length > 1 ? sub(i) : ''} y = ${t}`),
              ...un.terms.map(
                ([e, d], i) =>
                  `${un.terms.length > 1 ? `ε${sub(i)}` : 'ε'}(x) = ${e},  ${un.terms.length > 1 ? `δ${sub(i)}` : 'δ'}(x) = ${d}`,
              ),
            ]
          : [],
      },
    );
    const na =
      alg === false
        ? 'The theorem needs an algebraizable logic.'
        : 'The theorem needs the filter property, which is undecided at this limit.';
    const T = (k, v, w, ref, x) => (alg ? add(k, v, w, ref, x) : add(k, alg === false ? 'na' : null, na, ref));
    add(
      'Compact',
      true,
      'This holds for every finite 𝔄. The valuations form a compact space, a product of finite ones, and the truth of a formula depends on finitely many variables only. So if every finite part of Γ has a model in which φ is not true, then so has Γ.',
      'UAL 4.1.1',
    );
    add(
      'Decidable',
      true,
      'This holds for every finite 𝔄. A formula is valid when it takes only designated values, and there are finitely many valuations of its variables.',
      'UAL 4.5.2',
    );
    const cd = cdv(A, cap),
      S = cd.v ? siv(A) : null,
      QV = S ? S.every((B) => B.n <= n && homs(B, A, { inj: true, first: true }).length > 0) : null;
    T(
      'Weakly complete, strongly sound Hilbert system',
      cd.v ? true : null,
      cd.v ? 'V(𝔄) is finitely based by Baker’s theorem.' : 'Baker’s theorem does not apply, so this is not decided.',
      'UAL 4.2.13; BS V 4.18',
    );
    T(
      'Strongly complete, strongly sound Hilbert system',
      cd.v && QV ? true : null,
      cd.v && QV
        ? 'Every subdirectly irreducible member of V(𝔄) embeds in 𝔄, so SP(𝔄) = V(𝔄), and that is finitely based.'
        : 'It holds exactly when SP(𝔄) is a finitely axiomatizable quasivariety. That is not settled here.',
      'UAL 4.2.20',
    );
    // deduction theorem
    const Ss = subs(A).filter((x) => x.length);
    let E = null,
      clash = null;
    if (alg) {
      E = Array(n * n).fill(null);
      for (const s of Ss) {
        const B = subAlg(A, s),
          H = homs(B, A);
        for (let i = 0; i < s.length; i++)
          for (let j = 0; j < s.length; j++) {
            const e = H.every((h) => !D[h[i]] || D[h[j]]),
              c = s[i] * n + s[j];
            if (E[c] === null) E[c] = e;
            else if (E[c] !== e && !clash) clash = [s[i], s[j]];
          }
      }
    }
    let ded = null,
      dt = null;
    if (alg) {
      if (clash)
        ded = T(
          'Deduction theorem',
          false,
          `Whether ${lab(A, clash[0])} entails ${lab(A, clash[1])} depends on the subalgebra they are taken in, so no term can express it.`,
          'UAL 4.2.16',
        );
      else {
        dt = binaryTerm(A, (v, c) => D[v] === E[c], cap);
        const set = dt.ok ? null : binarySet(A, D, E, cap);
        ded = T(
          'Deduction theorem',
          dt.ok,
          dt.ok
            ? 'Σ ∪ {φ} ⊨ ψ if and only if Σ ⊨ φ ∇ ψ.'
            : dt.ok === false
              ? set && set.ok
                ? 'No single term works, but a finite set of terms does.'
                : 'No term, and no finite set of terms, expresses it.'
              : 'Undecided at this limit.',
          'UAL 4.2.16',
          { terms: dt.ok ? ['x ∇ y = ' + dt.t] : set && set.ok ? set.terms : [] },
        );
      }
    } else T('Deduction theorem', null, '', 'UAL 4.2.16');
    // the term typed in by the reader
    let mine = null;
    if (own) {
      const p = parseTerm(A, own);
      if (p.rest) throw new Error(`Cannot read “${p.rest.slice(0, 8)}”.`);
      mine = range(n * n).map((c) => evalT(A, p.t, { x: (c / n) | 0, y: c % n }));
      lead.push(`Your own connective is defined by x ⇝ y = ${own.trim()}.`);
      const c = clash ? -1 : alg ? mine.findIndex((v, i) => E[i] !== null && D[v] !== E[i]) : -1,
        a = lab(A, (c / n) | 0),
        b = lab(A, c % n);
      T(
        'Your own connective ⇝ is a deduction term',
        !clash && c < 0,
        clash
          ? 'No term is one, because the logic has no deduction theorem.'
          : c < 0
            ? 'Σ ∪ {φ} ⊨ ψ if and only if Σ ⊨ φ ⇝ ψ.'
            : D[mine[c]]
              ? `${a} ⇝ ${b} is designated. But if φ has the value ${a} and ψ the value ${b} in some model, then φ does not entail ψ, given the formulas that are true in that model.`
              : `${a} ⇝ ${b} is not designated. But if φ has the value ${a} and ψ the value ${b} in some model, then φ entails ψ, given the formulas that are true in that model.`,
        'UAL 4.2.16',
      );
    }
    // local deduction theorem
    const REF = 'Blok and Pigozzi, 1991; proof of the test under “How the verdicts are reached”';
    if (!alg) T('Local deduction theorem', null, '', REF);
    else if (dt && dt.ok)
      T('Local deduction theorem', true, 'It follows from the deduction theorem, with one set of one term.', REF);
    else {
      const r = guard(() => localDed(A, D, cap, !!(cd.v && QV))) || { ok: null },
        tuple = (S, f) => {
          const l = S.map((c) => lab(A, f(c)));
          return l.length === 1 ? l[0] : `(${l.join(', ')})`;
        };
      T(
        'Local deduction theorem',
        r.ok,
        r.ok
          ? r.one
            ? 'One finite set of terms works for all Γ, φ and ψ.'
            : `For all Γ, φ and ψ, one of the ${plural(r.sets.length, 'set')} below works.`
          : r.ok === false
            ? r.S
              ? `${r.S.length === 1 ? 'In 𝔄' : `In the power of 𝔄 with ${r.S.length} factors`} take φ = ${tuple(r.S, (c) => (c / n) | 0)} and ψ = ${tuple(r.S, (c) => c % n)}. Every homomorphism to 𝔄 that sends φ to a designated element sends ψ to a designated element as well. But the terms t(x, y) that are designated ${r.S.length === 1 ? 'at this pair' : 'at all the pairs of coordinates'} are also designated at (${lab(A, (r.left / n) | 0)}, ${lab(A, r.left % n)}), where the first element is designated and the second is not. So no set of these terms expresses that φ entails ψ.`
              : 'Every subdirectly irreducible member of V(𝔄) embeds in 𝔄 and V(𝔄) is congruence distributive. Then one set of terms would work for all Γ, φ and ψ, and there is none.'
            : 'Undecided at this limit.',
        REF,
        { terms: r.sets ? r.sets.map((t, i) => `${r.sets.length > 1 ? `Set ${i + 1}: ` : ''}{${t.join(', ')}}`) : [] },
      );
    }
    // definability
    if (alg) {
      let r = null,
        w,
        x = {};
      try {
        const f = esFail(K);
        if (f) {
          r = false;
          w = `SP(𝔄) contains ${an(f.C.n)}-element algebra with the proper epic subalgebra ${setL(f.C, f.M)}: its elements determine the rest, but no terms express how.`;
          x = { algs: [{ ...strip(f.C), name: 'Beth counterexample' }] };
        } else if (majv(A, cap)) {
          r = true;
          w =
            'Epimorphisms in SP(𝔄) are onto: no proper epic subalgebra occurs in subalgebras of 𝔄², which is enough because 𝔄 has a majority term.';
        } else w = 'No failure in subalgebras of 𝔄², but without a majority term that does not settle it.';
      } catch (e) {
        if (!(e instanceof Cap)) throw e;
        w = 'Undecided: too many subalgebras to check.';
      }
      const beth = T('Beth definability property', r, w, 'UAL 4.3.7, 4.3.19; arXiv:1607.03139, Corollary 11', x);
      if (beth) T('Weak Beth property', true, 'It follows from the Beth property.', 'UAL 4.3.28–4.3.30');
      else {
        let wk = null,
          ww = 'No failure found among subalgebras of 𝔄². That does not settle it.';
        try {
          const l = esFail(K, { all: true });
          for (const { C, M } of l) {
            const R = subAlg(C, M),
              hc = homs(C, A);
            if (homs(R, A).every((f) => hc.some((h) => f.every((y, i) => h[M[i]] === y)))) {
              wk = false;
              ww = `The ${C.n}-element algebra above has an epic subalgebra ${setL(C, M)} from which every homomorphism to 𝔄 extends.`;
              break;
            }
          }
        } catch (e) {
          if (!(e instanceof Cap)) throw e;
          ww = 'Undecided: too many subalgebras to check.';
        }
        T('Weak Beth property', wk, ww, 'UAL 4.3.34');
      }
      let lb = true,
        lw = 'In every subalgebra of 𝔄, no proper subalgebra is epic with respect to the subalgebras of 𝔄.';
      for (const s of Ss) {
        const C = s.length === n ? A : subAlg(A, s),
          m = maximal(subs(C), delta(C)).find((M) => epic(M, [homs(C, A)]));
        if (m) {
          lb = false;
          lw = `In the subalgebra ${setL(A, s)}, the proper subalgebra ${setL(C, m)} is epic with respect to the subalgebras of 𝔄.`;
          break;
        }
      }
      T('Local Beth property', lb, lw, 'UAL 4.3.27');
    } else
      for (const [a, b] of [
        ['Beth definability property', 'UAL 4.3.7, 4.3.19'],
        ['Weak Beth property', 'UAL 4.3.34'],
        ['Local Beth property', 'UAL 4.3.27'],
      ])
        T(a, null, '', b);
    // how much can be added to the logic, and what its valid formulas and rules look like
    {
      const r = guard(() => postHallden(A, D, Ss, alg, cap)) || { post: { v: null }, hall: { v: null }, k: 0 },
        { post, hall } = r;
      add(
        'Post complete',
        post.v,
        post.v === false
          ? post.t
            ? `φ below is not valid. It is valid in the subalgebra ${setL(A, post.s)}, which has an element that is not designated. So φ can be added without making every formula derivable.`
            : `The subalgebra ${setL(A, post.s)} has an element that is not designated, and more formulas are valid in it than in 𝔄. They can be added without making every formula derivable.`
          : post.v
            ? post.none
              ? 'Every proper subalgebra of 𝔄 has only designated elements. So a formula that is not valid can hold, under all substitutions, only in models that make every formula true.'
              : 'Every subalgebra of 𝔄 with an element that is not designated has the same valid formulas as 𝔄. So a formula that is not valid can hold, under all substitutions, only in models that make every formula true.'
            : 'Undecided at this limit.',
        'Proof under “How the verdicts are reached”',
        { terms: post.t ? ['φ = ' + post.t] : [] },
      );
      add(
        'Halldén complete',
        hall.v,
        hall.v === 'na'
          ? 'The property is about a disjunction, and 𝔄 has no binary operation ∨.'
          : hall.v === false
            ? 'φ ∨ ψ is valid for the formulas below. They have no variable in common, and neither of them is valid.'
            : hall.v
              ? hall.prime
                ? 'When two values are not designated, their join ∨ is not designated either. So if φ and ψ both fail for some values of their variables, then φ ∨ ψ fails as well.'
                : `All formulas in up to ${plural(r.k, 'variable')} were compared, and no more variables are needed.`
              : 'Undecided at this limit.',
        'Proof under “How the verdicts are reached”',
        { terms: hall.t || [] },
      );
    }
    if (alg) {
      const r = guard(() => RUN.sc(A, { cap })) || { v: null, lines: ['Undecided at this limit.'] };
      T('Structurally complete', r.v, r.lines[0], 'C. Bergman, 1991; proof under “How the verdicts are reached”');
    } else T('Structurally complete', null, '', 'C. Bergman, 1991');
    // interpolation
    const consts = sg(A, []).length > 0,
      vtext = `with up to ${k} private variable${k > 1 ? 's' : ''} on each side and ${s} shared`;
    let ip = null,
      iw,
      ix = {};
    const run = (o) => {
      try {
        return interp(A, { k1: k, s, k2: k, cap, D, ...o });
      } catch (e) {
        if (!(e instanceof Cap)) throw e;
        return { cap: e.cap };
      }
    };
    const say = (r) =>
      r.cap ? 'Undecided at this limit.' : `No failure among ${N0(r.c)} entailments ${vtext}. That does not settle it.`;
    const c1 = run({ mode: 'cons' });
    if (c1.fail) {
      ip = false;
      iw = `φ ⊨ ψ holds below, but no formula in the shared variable${s > 1 ? 's' : ''} lies between them.`;
      ix = { terms: c1.fail };
    } else if (alg) {
      const and = binaryTerm(A, (v, c) => D[v] === (D[(c / n) | 0] && D[c % n]), cap);
      if (ded && and.ok && consts) {
        let ap = null;
        const bad = spanFail(A, Ss);
        if (bad) ap = false;
        else if (QV && cd.v) ap = apv(A).ap;
        if (ap !== null) {
          ip = ap;
          iw = ap
            ? 'SP(𝔄) has the amalgamation property, and the logic has a conjunction, a constant and a deduction theorem.'
            : 'SP(𝔄) fails the amalgamation property. A pair of formulas showing this needs more variables than were tried.';
        } else iw = say(c1);
      } else iw = say(c1);
    } else iw = say(c1);
    add('Interpolation for ⊨', ip, iw, 'UAL 4.4.15, 4.4.18', ix);
    let R = null,
      cn = null;
    if (mine) {
      R = mine.map((v) => D[v]);
      cn = '⇝';
    } else if (conn) {
      if (conn === '∇') {
        if (dt && dt.ok) {
          R = dt.vec.map((v) => D[v]);
          cn = '∇';
        }
      } else {
        const o = op(A, conn);
        if (o && o.ar === 2) {
          R = o.t.map((v) => D[v]);
          cn = conn;
        }
      }
    }
    if (R) {
      const g = run({ mode: 'global', R });
      const isD = E && !clash && R.every((x, i) => x === E[i]);
      let v = null,
        w = g.fail
          ? `φ ${cn} ψ is valid below, but there is no interpolant in the shared variable${s > 1 ? 's' : ''}.`
          : say(g);
      if (g.fail) v = false;
      else if (isD && ip !== null) {
        v = ip;
        w = `${cn} is a deduction term here, so this is equivalent to interpolation for ⊨.`;
      }
      add(`Interpolation for ${cn}`, v, w, 'UAL 4.4.1; Exercise 4.4.16', g.fail ? { terms: g.fail } : {});
      const wk = v ? { c: 0, yes: 1 } : run({ mode: 'weak', R });
      add(
        `Weak (modelwise) interpolation for ${cn}`,
        wk.yes ? true : wk.fail ? false : null,
        wk.yes
          ? 'It follows from interpolation.'
          : wk.fail
            ? `φ ${cn} ψ is valid below, but some model has no interpolant for it.`
            : say(wk),
        'UAL 4.4.9–4.4.10',
        wk.fail ? { terms: wk.fail } : {},
      );
      if (consts) {
        const c0 = sg(A, []);
        let bad = null;
        for (let a = 0; a < n && !bad; a++)
          for (let b = 0; b < n; b++)
            if (R[a * n + b] && !c0.some((u) => R[a * n + u] && R[u * n + b])) {
              bad = [a, b];
              break;
            }
        add(
          `Local interpolation for ${cn}`,
          !bad,
          bad
            ? `For p with value ${lab(A, bad[0])} and q with value ${lab(A, bad[1])}, p ${cn} q is true, and no constant lies between them.`
            : 'Between any two related values there is the value of a constant term, which is the hardest case.',
          'UAL 4.4.7',
        );
      } else
        add(`Local interpolation for ${cn}`, null, 'The book assumes constants here, and 𝔄 has none.', 'UAL 4.4.7');
    }
    return { v: undefined, title, lines: lead, rows };
  };
  // a V-formation of subalgebras of 𝔄 with no amalgam in SP(𝔄)
  function spanFail(A, Ss) {
    const L = [];
    for (const s of Ss) {
      const B = subAlg(A, s);
      if (!L.some((X) => iso(X, B))) L.push(B);
    }
    let c = 0;
    for (const R of L)
      for (const B of L)
        for (const C of L) {
          if (B.n <= R.n || C.n <= R.n) continue;
          for (const p of homs(R, B, { inj: true }))
            for (const q of homs(R, C, { inj: true })) {
              if ((++c & 31) === 0) tick(c);
              if (!amalgam([A], B, C, p, q).ok) return { R, B, C, p, q };
            }
        }
    return null;
  }

  /* ---------- search over all algebras of a small signature ---------- */
  const allBin = (A, f) => A.ops.filter((o) => o.ar === 2).every((o) => f(o.t, A.n));
  const SCOND = {
    simple: (A) => isSimple(A),
    si: (A) => isSI(A),
    indec: (A) => decompose(A).length === 1,
    rigid: (A) => homs(A, A, { inj: true }).length === 1,
    abelian: (A) => nbl(commutator(A, nabla(A), nabla(A), 30000)) === A.n,
    uniform: (A) => cons(A).every(uniformP),
    cep: (A) => !cepFail(A),
    maj: (A, c) => majv(A, c),
    mal: (A, c) => malv(A, c),
    cd: (A, c) => cdv(A, c).v,
    cm: (A, c) => RUN.path(A, { id: 'cm', cap: c }).v,
    taylor: (A, c) => RUN.term(A, { id: 'taylor', k: 0, cap: c }).v,
    arith: (A, c) => PIX(A, c).ok,
    quasi: (A, c) => {
      const p = PIX(A, c).ok;
      return p ? subs(A).every((s) => s.length < 2 || isSimple(s.length === A.n ? A : subAlg(A, s))) : p;
    },
    primal: (A, c) => RUN.primal(A, { cap: c }).v,
    ss: (A, c) => {
      const b = siv(A).some((D) => !isSimple(D));
      return b ? false : cdv(A, c).v ? true : affinev(A, c) ? affineFacts(A).semisimple : null;
    },
    vcep: (A, c) =>
      affinev(A, c) ? true : cdv(A, c).v ? apv(A).cep : cepFail(A) || (malv(A, c) && kissFail(A)) ? false : null,
    ap: (A, c) => (affinev(A, c) ? true : cdv(A, c).v ? apv(A).ap : null),
    es: (A, c) => esv(A, c).v,
    sap: (A, c) => {
      const a = SCOND.ap(A, c),
        e = SCOND.es(A, c);
      return a === false || e === false ? false : a && e ? true : null;
    },
    disc: (A, c) => {
      const p = PIX(A, c).ok,
        s = SCOND.ss(A, c);
      if (p === false || s === false) return false;
      return p && s
        ? !siv(A).some((D) => subs(D).some((t) => t.length > 1 && !isSimple(t.length === D.n ? D : subAlg(D, t))))
        : null;
    },
  };
  const SORDER = [
    'simple',
    'si',
    'indec',
    'rigid',
    'abelian',
    'uniform',
    'cep',
    ...Object.keys(SCOND).filter((k) => !['simple', 'si', 'indec', 'rigid', 'abelian', 'uniform', 'cep'].includes(k)),
  ];
  /* ---------- models, meaning algebras, theories and Lindenbaum algebras ---------- */
  // A model gives each atom a value in 𝔄. Its meaning function is the homomorphism that this extends to, and its meaning algebra the range of that.
  const ATOM0 = ['p', 'q', 'r', 's', 't', 'u', 'v', 'w'],
    atomsOf = (A) => {
      const l = ATOM0.filter((a) => !op(A, a));
      return [...l, ...range(8).map((i) => 'p' + lown(i + 1))];
    },
    leaves = (t, s = []) => {
      if (t.v !== undefined) {
        if (!s.includes(t.v)) s.push(t.v);
      } else t.a.forEach((x) => leaves(x, s));
      return s;
    };
  const show = (t) => {
    const go = (t) => {
      if (t.v !== undefined) return t.v;
      const { o, a } = t;
      if (!a.length) return o.name;
      if (o.ar === 2 && infix(o.name)) return `(${go(a[0])} ${o.name} ${go(a[1])})`;
      if (o.ar === 1 && infix(o.name)) {
        const x = go(a[0]);
        return o.name === '′' ? (a[0].o && a[0].o.ar === 1 && a[0].o.name !== '′' ? `(${x})′` : x + '′') : o.name + x;
      }
      return `${o.name}(${a.map(go).join(', ')})`;
    };
    const s = go(t);
    return t.o && t.o.ar === 2 && infix(t.o.name) ? s.slice(1, -1) : s;
  };
  const put = (t, e) => (t.v !== undefined ? e[t.v] || t : { o: t.o, a: t.a.map((x) => put(x, e)) });
  const pieces = (s) => {
    const r = [];
    let d = 0,
      c = '';
    for (const x of s) {
      if (/[({[]/.test(x)) d++;
      if (/[)}\]]/.test(x)) d--;
      if (/[,;\n]/.test(x) && d <= 0) {
        r.push(c);
        c = '';
        d = 0;
      } else c += x;
    }
    r.push(c);
    return r.map((x) => x.trim().replace(/\s+/g, ' ')).filter(Boolean);
  };
  const formula1 = (A, s) => {
    const p = parseTerm(A, s);
    if (/^[=≈]/.test(p.rest))
      throw new Error(`“${s}” is an equation. A theory consists of formulas; write φ ↔ ψ if 𝔄 has such a connective.`);
    if (p.rest) throw new Error(`Cannot read “${p.rest.slice(0, 10)}”.`);
    return { s, t: p.t };
  };
  const theory = (A, src) => pieces(typed(A, src || '').replace(/^\s*Γ\s*=/, '')).map((s) => formula1(A, s));
  // the values an atom may take: all, or those that satisfy a condition in one variable
  const allowed = (A, mode, cond) => {
    const all = range(A.n);
    if (mode !== 'cond') return all;
    const s = typed(A, cond || '').trim();
    if (!s) throw new Error('Write a condition on the atoms, such as ¬¬x = x.');
    const m = /^[a-z]\s*(?:∈|in\b)\s*(.*)$/.exec(s);
    let r;
    if (m)
      r = [
        ...new Set(
          pieces(m[1]).map((e) => {
            const i = A.labels ? A.labels.indexOf(e) : -1;
            if (i >= 0) return i;
            if (/^\d+$/.test(e) && +e < A.n) return +e;
            throw new Error(`${e} is not an element of 𝔄.`);
          }),
        ),
      ].sort((a, b) => a - b);
    else {
      const E = pieces(s).map((e) => parseEq(A, e));
      if (new Set(E.flatMap((e) => e.vs)).size > 1)
        throw new Error('The condition may use only one variable, which stands for any atom.');
      r = all.filter((x) =>
        E.every((e) => {
          const v = { [e.vs[0]]: x };
          return evalT(A, e.l, v) === evalT(A, e.r, v);
        }),
      );
    }
    if (!r.length) throw new Error('No element of 𝔄 satisfies this condition, so there would be no models.');
    return r;
  };
  const autD = (A, D, Vs) => {
    const d = new Set(D),
      w = new Set(Vs);
    return guard(() => homs(A, A, { inj: true, cap: 3e5 }), [range(A.n)]).filter((h) =>
      range(A.n).every((x) => d.has(x) === d.has(h[x]) && w.has(x) === w.has(h[x])),
    );
  };
  // all models in k atoms, or an error when there are too many
  const modelsOf = (A, k, mode, Vs) => {
    if (Vs.length ** k > (mode === 'gen' ? 3e4 : 2e5)) throw new Error('Too many valuations. Use fewer atoms.');
    const L = valuations(Vs.length, k).map((v) => v.map((i) => Vs[i]));
    if (mode !== 'gen') return L;
    const m = new Map();
    return L.filter((v) => {
      const q = [...new Set(v)].sort((a, b) => a - b).join();
      if (!m.has(q)) m.set(q, sg(A, v).length === A.n);
      return m.get(q);
    });
  };
  // one model from each class under the automorphisms of ⟨𝔄, D⟩, which change no truth and no kernel
  const orbits = (A, L, G) => {
    const n = A.n,
      code = (v) => v.reduce((s, x) => s * n + x, 0),
      seen = new Set(),
      r = [];
    for (const v of L) {
      if (seen.has(code(v))) continue;
      const o = new Set(G.map((h) => code(v.map((x) => h[x]))));
      o.forEach((c) => seen.add(c));
      r.push({ v, c: o.size });
    }
    return r;
  };
  const truth = (A, D, cap) => {
    const n = A.n,
      d = range(n).map((i) => D.includes(i)),
      dl = binarySet(
        A,
        d,
        range(n * n).map((i) => i % n === ((i / n) | 0)),
        cap,
      ),
      un = unaryPairs(A, d, cap);
    return { dl, un, v: dl.ok === false || un.ok === false ? false : dl.ok === null || un.ok === null ? null : true };
  };
  const quotL = (A, p, T) => {
    const Q = quot(A, p);
    Q.labels = range(A.n)
      .filter((i) => p[i] === i)
      .map((i) => T[i]);
    return Q;
  };
  const sizes = (C) => {
    const l = new Float64Array(C.size);
    for (let i = 0; i < C.size; i++) l[i] = 1 + (C.args[i] || []).reduce((s, a) => s + l[a], 0);
    return l;
  };

  /* the subalgebra C of 𝔄 is in Alg⊨ iff some separating set H of maps C → 𝔄 sends a generating set of C into the allowed values */
  const inAlg = (A, C, Vs) => {
    const ok = new Set(Vs),
      H = homs(C, A, { cap: 2e5 }),
      G0 = range(C.n);
    let n = 0;
    const gen = (G) => sg(C, G).length === C.n;
    const go = (cls, G) => {
      if (++n > 4000) throw new Cap(0);
      let a = -1,
        b = -1;
      for (let i = 0; i < C.n && a < 0; i++)
        if (cls[i] !== i) {
          a = cls[i];
          b = i;
        }
      if (a < 0) return true;
      for (const h of H) {
        if (h[a] === h[b]) continue;
        const g = G.filter((x) => ok.has(h[x]));
        if (
          gen(g) &&
          go(
            meetP(
              cls,
              h.map((y, i) => h.indexOf(y)),
            ),
            g,
          )
        )
          return true;
      }
      return false;
    };
    return (
      gen(G0) &&
      go(
        range(C.n).map(() => 0),
        G0,
      )
    );
  };
  // substitution properties and what they say about the class Alg⊨, for models that are not all valuations
  const substRows = (A, D, mode, Vs, k, cap) => {
    const ATOM = atomsOf(A),
      n = A.n,
      R = [],
      ds = new Set(D),
      L = (x) => lab(A, x);
    if (mode === 'all') {
      R.push(
        row(
          'Substitution properties',
          true,
          'Every valuation is a model, so replacing atoms by formulas always leads from a model to a model. Hence Alg⊨ = SP(𝔄).',
          'UAL 3.3.10–3.3.12, 3.3.36',
        ),
      );
      return { R, sem: true, con: true, syn: true };
    }
    let sem = null,
      con = null,
      syn = null,
      top;
    if (mode === 'cond') {
      top = sg(A, Vs);
      const sub = subAlg(A, top),
        ok = new Set(Vs),
        out = top.filter((x) => !ok.has(x));
      sem = !out.length;
      if (sem) {
        con = syn = true;
        R.push(
          row(
            'Semantical substitution property',
            true,
            'The values allowed for atoms form a subalgebra, so formulas take allowed values too.',
            'UAL 3.3.10–3.3.11',
          ),
        );
      } else {
        const g = closure(
            [A],
            Vs.map((x) => [x]),
            { cap: n + 1 },
          ),
          x = out[0],
          used = [];
        const go = (i) => {
          if (g.from[i] < 0) {
            if (!used.includes(i)) used.push(i);
          } else g.args[i].forEach(go);
        };
        go(g.find([x]));
        const nm = range(Vs.length).map(() => '');
        used.forEach((u, i) => (nm[-1 - g.from[u]] = ATOM[i] || 'p' + lown(i + 1)));
        const f = term(g, A.ops, g.find([x]), nm);
        R.push(
          row(
            'Semantical substitution property',
            false,
            `${f} takes the value ${L(x)}${used.length ? ` when ${used.map((u, i) => `${ATOM[i] || 'p' + lown(i + 1)} = ${L(g.at(u)[0])}`).join(', ')}` : ''}, and no atom may have that value. So there is no model for replacing an atom by this formula.`,
            'UAL 3.3.10–3.3.11',
          ),
        );
        guard(() => {
          const m = new Map(),
            ix = top.map((_, i) => i).filter((i) => ok.has(top[i])),
            bad = new Map(),
            left = new Set(out.map((y) => top.indexOf(y)));
          const C = closure(
            top.map(() => A),
            [top],
            {
              cap,
              stop: (i, d, K) => {
                const key = ix.map((c) => d[i * K + c]).join(),
                  j = m.get(key);
                if (j === undefined) {
                  m.set(key, i);
                  return false;
                }
                for (const c of [...left])
                  if (d[i * K + c] !== d[j * K + c]) {
                    left.delete(c);
                    bad.set(c, [j, i]);
                  }
                return !left.size;
              },
            },
          );
          con = !left.size;
          const tm = (i) => term(C, A.ops, i, [ATOM[0]]);
          R.push(
            row(
              'Conditional semantical substitution property',
              con,
              con
                ? `The allowed values are exactly those elements of the meaning algebras that satisfy every equation in one atom that all models satisfy, such as ${bad.values().next().value.map(tm).join(' = ')}.`
                : `${L(top[[...left][0]])} satisfies every equation in one atom that all models satisfy, but it is not an allowed value.`,
              'UAL 3.3.14–3.3.16',
            ),
          );
        }, 0);
        if (con === null)
          R.push(row('Conditional semantical substitution property', null, 'Undecided at this limit.', 'UAL 3.3.14'));
        // syntactical: a formula valid in all models stays valid when its atoms take any value of a formula
        for (let j = 1; j <= 3 && syn === null; j++) {
          if (top.length ** j > 800) break;
          const W = valuations(top.length, j).map((v) => v.map((i) => top[i])),
            inn = W.map((v) => v.every((x) => ok.has(x))),
            K = W.length,
            o = range(K).sort((a, b) => inn[b] - inn[a]),
            W2 = o.map((i) => W[i]),
            m = inn.filter(Boolean).length;
          let hit = -1;
          const r = guard(() =>
            closure(
              W2.map(() => A),
              range(j).map((c) => W2.map((v) => v[c])),
              {
                cap,
                quiet: true,
                stop: (i, d, K) => {
                  for (let c = 0; c < m; c++) if (!ds.has(d[i * K + c])) return false;
                  for (let c = m; c < K; c++)
                    if (!ds.has(d[i * K + c])) {
                      hit = c;
                      return true;
                    }
                  return false;
                },
              },
            ),
          );
          if (!r) break;
          if (r.hit >= 0) {
            syn = false;
            const at = ATOM.slice(0, j),
              f = term(r, A.ops, r.hit, at);
            R.push(
              row(
                'Syntactical substitution property',
                false,
                `${f} is valid, but it has the value ${L(r.at(r.hit)[hit])} when ${at.map((p, c) => `${p} is replaced by a formula with the value ${L(W2[hit][c])}`).join(' and ')}.`,
                'UAL 3.3.9',
              ),
            );
          } else if (j >= top.length) syn = true;
        }
        if (syn !== false)
          R.push(
            row(
              'Syntactical substitution property',
              syn,
              syn
                ? 'Every valid formula stays valid when its atoms are replaced by formulas.'
                : 'No failure was found among formulas with few atoms. That does not settle it.',
              'UAL 3.3.9',
            ),
          );
      }
      if (sem)
        R.push(
          row(
            'Alg⊨ is closed under subalgebras',
            true,
            'Alg⊨ = SP Algₘ, because the logic is substitutional.',
            'UAL 3.3.36',
          ),
        );
      else {
        let bad = null;
        const r = guard(() => {
          for (const s of subs(sub, 500)) {
            if (!s.length) continue;
            const C = subAlg(
              A,
              s.map((i) => top[i]),
            );
            if (!inAlg(A, C, Vs)) {
              bad = s.map((i) => top[i]);
              break;
            }
          }
          return true;
        });
        R.push(
          bad
            ? row(
                'Alg⊨ is closed under subalgebras',
                false,
                `The subalgebra ${setL(A, bad)} of a meaning algebra is not in Alg⊨: it is not generated by elements that can be the values of atoms.`,
                'UAL 3.3.44, where unary first-order logic has the same defect',
                { algs: [{ ...strip(subAlg(A, bad)), name: 'Subalgebra outside Alg⊨' }] },
              )
            : row(
                'Alg⊨ is closed under subalgebras',
                null,
                r
                  ? 'Every subalgebra of a meaning algebra is in Alg⊨. Subalgebras of products were not checked.'
                  : 'Undecided at this limit.',
                'UAL 3.3.44–3.3.45',
              ),
        );
      }
    } else {
      const Ss = guard(() => subs(A, 2000));
      const pr = Ss && Ss.find((s) => s.length && s.length < n); // the models are the k-tuples that generate 𝔄
      const L0 = modelsOf(A, k, 'all', Vs),
        good = new Set(modelsOf(A, k, 'gen', Vs).map((v) => v.join())),
        bad = L0.find((v) => !good.has(v.join()));
      sem = !bad;
      const at = ATOM.slice(0, k);
      if (sem) {
        con = syn = true;
        R.push(
          row(
            'Semantical substitution property',
            true,
            `Every choice of ${k === 1 ? 'a value' : 'values'} generates 𝔄, so all valuations are models.`,
            'UAL 3.3.10–3.3.11',
          ),
        );
      } else {
        R.push(
          row(
            'Semantical substitution property',
            false,
            `The values ${at.map((p, i) => `${p} = ${L(bad[i])}`).join(', ')} are values of formulas in some model, but they generate only ${setL(A, sg(A, bad))}. No model gives them to the atoms.`,
            'UAL 3.3.10–3.3.11',
          ),
        );
        guard(() => {
          const G = autD(A, D, Vs),
            O = orbits(A, L0, G),
            o = [...O.filter((x) => good.has(x.v.join())), ...O.filter((x) => !good.has(x.v.join()))],
            m = O.filter((x) => good.has(x.v.join())).length;
          if (o.length > 900) throw new Cap(0);
          const C = closure(
              o.map(() => A),
              range(k).map((j) => o.map((x) => x.v[j])),
              { cap },
            ),
            f = new Map(),
            l1 = new Set(range(o.length).slice(m)),
            l2 = new Set(l1);
          let e1 = null,
            e2 = null;
          for (let i = 0; i < C.size; i++) {
            const q = i * C.k,
              key = String.fromCharCode(...C.data.subarray(q, q + m)),
              j = f.get(key);
            if (j === undefined) f.set(key, i);
            else
              for (const c of [...l1])
                if (C.data[q + c] !== C.data[j * C.k + c]) {
                  l1.delete(c);
                  e1 = e1 || [j, i];
                }
            let val = true;
            for (let c = 0; c < m && val; c++) val = ds.has(C.data[q + c]);
            if (val) for (const c of l2) if (!ds.has(C.data[q + c]) && !e2) e2 = [i, c];
          }
          const tm = (i) => term(C, A.ops, i, at);
          con = !l1.size;
          syn = !e2;
          R.push(
            row(
              'Conditional semantical substitution property',
              con,
              con
                ? `Each valuation that is not a model breaks an equation that all models satisfy, such as ${e1.map(tm).join(' = ')}.`
                : `${at.map((p, i) => `${p} = ${L(o[[...l1][0]].v[i])}`).join(', ')} satisfies every equation that all models satisfy, but it is not a model.`,
              'UAL 3.3.14–3.3.15',
            ),
          );
          R.push(
            row(
              'Syntactical substitution property',
              syn,
              syn
                ? `Every valid formula in ${at.join(', ')} stays valid when its atoms are replaced by such formulas.`
                : `${tm(e2[0])} is valid, but it is not true when ${at.map((p, i) => `${p} is replaced by a formula with the value ${L(o[e2[1]].v[i])}`).join(' and ')}.`,
              'UAL 3.3.9',
            ),
          );
        }, 0);
        if (con === null)
          R.push(
            row(
              'Conditional semantical and syntactical substitution',
              null,
              'Undecided at this limit.',
              'UAL 3.3.9, 3.3.14',
            ),
          );
      }
      const small = Ss && Ss.find((s) => s.length > 1 && s.length < n);
      R.push(
        row(
          'Alg⊨ is closed under subalgebras',
          small ? false : Ss ? true : null,
          small
            ? `Every algebra in Alg⊨ with more than one element maps onto 𝔄, so the subalgebra ${setL(A, small)} is not in it.`
            : Ss
              ? '𝔄 has no proper subalgebra with more than one element.'
              : 'Undecided: too many subalgebras.',
          'UAL 3.3.3, 3.3.36',
        ),
      );
    }
    return { R, sem, con, syn };
  };

  // finitely many simple algebras in an arithmetical variety: a subdirect product is the direct product of those with different kernels
  const powN = (b, k) => (b ** k < 1e6 ? N0(b ** k) : b + [...String(k)].map((d) => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]).join(''));
  const directSize = (A, reps, kinds, cap) => {
    if (
      reps.length > 400 ||
      !kinds.every((x) => x.B.n === 1 || isSimple(x.B)) ||
      !(boolRed(A) || guard(() => PIX(A, cap).ok))
    )
      return null;
    const keep = [];
    const same = (v, w) => {
      const f = new Map(),
        g = new Map(),
        C = closure(
          [A, A],
          v.map((x, i) => [x, w[i]]),
          {
            cap: 1e5,
            quiet: true,
            stop: (i, d) => {
              const a = d[2 * i],
                b = d[2 * i + 1];
              if ((f.has(a) && f.get(a) !== b) || (g.has(b) && g.get(b) !== a)) return true;
              f.set(a, b);
              g.set(b, a);
              return false;
            },
          },
        );
      return C.hit < 0;
    };
    for (const r of reps)
      if (r.S.length > 1 && !keep.some((s) => s.S.length === r.S.length && same(s.v, r.v))) keep.push(r);
    const p = keep.reduce((s, r) => s * BigInt(r.S.length), 1n);
    let e2 = 0,
      x = p;
    while (x > 1n && x % 2n === 0n) {
      x /= 2n;
      e2++;
    }
    return { k: keep.length, size: x === 1n && e2 >= 20 ? powN(2, e2) : p.toLocaleString('en') };
  };

  RUN.mean = (A, { D, k = 2, src = '', mode = 'all', cond = '', cap = 20000 }) => {
    const ATOM = atomsOf(A),
      G = theory(A, src),
      Vs = allowed(A, mode, cond),
      n = A.n,
      ds = new Set(D),
      at = [];
    G.forEach((g) => leaves(g.t, at));
    for (const p of ATOM) if (at.length < k && !at.includes(p)) at.push(p);
    at.sort((a, b) => ATOM.indexOf(a) - ATOM.indexOf(b) || (a < b ? -1 : 1));
    k = at.length;
    const L = (x) => lab(A, x),
      title = G.length ? `Lindenbaum algebra of {${G.map((g) => g.s).join(', ')}}` : 'Lindenbaum algebra of the logic',
      env = (v) => Object.fromEntries(at.map((p, i) => [p, v[i]]));
    const all = modelsOf(A, k, mode, Vs),
      ms = all.filter((v) => {
        const e = env(v);
        return G.every((g) => ds.has(evalT(A, g.t, e)));
      }),
      Au = autD(A, D, Vs),
      reps = orbits(A, ms, Au),
      m = reps.length,
      lines = [],
      who = mode === 'all' ? plural(all.length, 'valuation') : plural(all.length, 'allowed valuation');
    if (!all.length)
      return {
        v: null,
        title,
        lines: [
          `There are no models in ${at.join(', ')}. ${mode === 'gen' ? `𝔄 is not generated by ${plural(k, 'element')}, so use more atoms.` : ''}`.trim(),
        ],
      };
    lines.push(
      G.length
        ? `${ms.length === all.length ? 'All' : N0(ms.length)} of the ${who} of ${at.join(', ')} ${ms.length === 1 ? 'is a model' : 'are models'} of Γ.`
        : `The models are the ${who} of ${at.join(', ')}.`,
    );
    if (!m)
      return {
        v: undefined,
        title,
        lines: [
          ...lines,
          'So Γ is inconsistent. Every formula follows from it, all formulas are identified, and the Lindenbaum algebra has one element.',
        ],
      };
    const Ss = new Map();
    for (const r of reps) {
      r.S = sg(A, r.v);
      const q = r.S.join();
      if (!Ss.has(q)) Ss.set(q, { S: r.S, c: 0 });
      Ss.get(q).c += r.c;
    }
    const kinds = [];
    for (const x of Ss.values()) {
      const B = subAlg(A, x.S),
        f = kinds.find((y) => iso(y.B, B));
      if (f) f.c += x.c;
      else kinds.push({ B, S: x.S, c: x.c });
    }
    kinds.sort((a, b) => b.B.n - a.B.n);
    const ml = `Meaning algebras, up to isomorphism: ${kinds
      .slice(0, 6)
      .map((x) => `${setL(A, x.S)} (${plural(x.c, 'model')})`)
      .join(', ')}${kinds.length > 6 ? `, and ${kinds.length - 6} more` : ''}.`;
    const malg = kinds
      .slice(0, 8)
      .map((x, i) => ({ ...strip(x.B), name: kinds.length === 1 ? 'Meaning algebra' : `Meaning algebra ${i + 1}` }));
    if (m > 3000)
      return {
        v: null,
        title,
        lines: [...lines, ml, 'There are too many models to build the Lindenbaum algebra from them. Use fewer atoms.'],
        algs: malg,
      };
    let C;
    try {
      C = closure(
        reps.map(() => A),
        range(k).map((j) => reps.map((r) => r.v[j])),
        { cap },
      );
    } catch (e) {
      if (!(e instanceof Cap)) throw e;
      const big = directSize(A, reps, kinds, cap),
        fp = big ? truthOn(A, D, mode, Vs, cap) : null;
      return {
        v: big ? undefined : null,
        title,
        lines: [
          ...lines,
          ml,
          ...(big
            ? [
                `The Lindenbaum algebra has ${big.size} elements, too many to list. These meaning algebras are simple and V(𝔄) is arithmetical, so it is the direct product of the ${big.k} that belong to models with different kernels.`,
                ...(fp.v
                  ? [
                      `Its congruences match the theories, so there are ${powN(2, big.k)} theories in these atoms${G.length ? ' that contain Γ' : ''}. Adding formulas to Γ makes the algebra smaller.`,
                    ]
                  : ['Adding formulas to Γ makes the algebra smaller.']),
              ]
            : [
                `The Lindenbaum algebra has ${e.late ? 'at least' : 'more than'} ${N0(e.cap)} elements. The search stopped there. Adding formulas to Γ makes it smaller.`,
              ]),
        ],
        algs: malg,
      };
    }
    const N = C.size,
      X = C.data,
      ext = [],
      len = sizes(C),
      lim = N * m <= 3e6;
    let nt = 0;
    for (let i = 0; i < N; i++) {
      let ok = true;
      if (lim) {
        let b = 0n;
        for (let c = 0; c < m; c++)
          if (ds.has(X[i * m + c])) b |= 1n << BigInt(c);
          else ok = false;
        ext.push(b);
      } else for (let c = 0; c < m && ok; c++) ok = ds.has(X[i * m + c]);
      if (ok) nt++;
    }
    const T = range(Math.min(N, 300)).map((i) => term(C, A.ops, i, at, 160)),
      small = N <= 200 && A.ops.every((o) => N ** o.ar <= 3e5),
      alg = small
        ? {
            ...strip(
              closureAlg(
                A,
                C,
                G.length
                  ? `Lindenbaum algebra of ${G.map((g) => g.s).join(', ')}`
                  : `Lindenbaum algebra, ${plural(k, 'atom')}`,
              ),
            ),
            labels: N <= 80 ? T : undefined,
          }
        : null;
    if (alg && alg.name.length > 60) alg.name = 'Lindenbaum algebra of Γ';
    lines.push(
      `The Lindenbaum algebra F/∼ has ${plural(N, 'element')}. Two formulas are identified when they have the same value in every model${G.length ? ' of Γ' : ''}. ${nt === 0 ? 'No formula is ' + (G.length ? 'a consequence of Γ' : 'valid') + '.' : nt === 1 ? `The ${G.length ? 'consequences of Γ' : 'valid formulas'} form one of the elements.` : `${N0(nt)} of the elements consist of ${G.length ? 'consequences of Γ' : 'valid formulas'}.`}`,
      ml,
    );
    lines.push(
      m === 1
        ? 'All models agree up to an automorphism, so F/∼ is isomorphic to their meaning algebra.'
        : `F/∼ is a subdirect product of these meaning algebras: the projection that belongs to a model takes the class of a formula to its value there (UAL 3.3.5).`,
    );
    // which formulas each model makes true, and which it identifies
    const rows = [];
    const fp = truthOn(A, D, mode, Vs, cap);
    rows.push(
      row(
        'Filter property',
        fp.v,
        fp.v
          ? 'Equality of meanings can be expressed by formulas, and truth by equations. So theories and the matching congruences of F/∼ determine each other.'
          : fp.v === false
            ? 'Formulas cannot express equality of meanings together with equations expressing truth, so theories and congruences of F/∼ need not match.'
            : 'Undecided at this limit.',
        'UAL 3.3.18, 3.3.20',
        {
          terms: fp.v
            ? [
                ...fp.dl.terms.map((t, i) => `x Δ${fp.dl.terms.length > 1 ? sub(i) : ''} y = ${t}`),
                ...fp.un.terms.map(
                  ([e, d], i) =>
                    `${fp.un.terms.length > 1 ? `ε${sub(i)}` : 'ε'}(x) = ${e},  ${fp.un.terms.length > 1 ? `δ${sub(i)}` : 'δ'}(x) = ${d}`,
                ),
              ]
            : [],
        },
      ),
    );
    const sr = substRows(A, D, mode, Vs, k, cap);
    rows.push(...sr.R);
    if (mode === 'cond')
      lines.push(`The answers on substitution below are for any number of atoms, not only for ${at.join(', ')}.`);
    else if (mode === 'gen')
      lines.push(`The answers on substitution below are only for the ${k === 1 ? 'atom' : 'atoms'} ${at.join(', ')}.`);
    const kind = fp.v && sr.sem ? 'algebraizable' : fp.v && sr.con ? 'conditionally algebraizable' : null;
    if (kind || (fp.v && sr.syn)) {
      const w = [kind, fp.v && sr.syn ? 'nice' : null].filter(Boolean),
        all3 = [
          ['algebraizable', 'it has the filter property and the semantical substitution property'],
          ['conditionally algebraizable', 'it has the filter property and the conditional substitution property'],
          ['nice', 'it has the filter property and the syntactical substitution property'],
        ];
      rows.push(
        row(
          `In the terms of the book: ${w.join(' and ')}`,
          undefined,
          w
            .map(
              (x) => `${x === 'nice' ? 'Nice' : x[0].toUpperCase() + x.slice(1)}: ${all3.find((y) => y[0] === x)[1]}.`,
            )
            .join(' '),
          'UAL 3.4.1',
        ),
      );
    }
    let th = null;
    if (lim) {
      const best = new Map();
      for (let i = 0; i < N; i++) {
        const b = best.get(ext[i]);
        if (b === undefined || len[i] < len[b]) best.set(ext[i], i);
      }
      const gens = [...best.keys()],
        full = (1n << BigInt(m)) - 1n,
        cl = new Set([full]),
        q = [full];
      let over = false;
      for (let i = 0; i < q.length && !over; i++)
        for (const g of gens) {
          const x = q[i] & g;
          if (!cl.has(x)) {
            if (cl.size >= 3000) {
              over = true;
              break;
            }
            cl.add(x);
            q.push(x);
          }
        }
      const pc = (b) => {
          let c = 0;
          while (b) {
            b &= b - 1n;
            c++;
          }
          return c;
        },
        one = new Set(range(m).map((c) => gens.filter((g) => (g >> BigInt(c)) & 1n).reduce((x, g) => x & g, full)));
      th = { n: q.length, over };
      lines.push(
        `${over ? 'There are more than 3,000 theories' : q.length === 1 ? 'There is one theory' : `There are ${N0(q.length)} theories`} in these atoms${G.length ? ' that contain Γ' : ''}${q.includes(0n) && q.length > 1 ? ', the inconsistent one included' : ''}. ${one.size === 1 ? 'One of them is' : `${one.size} of them are`} the set of all formulas true in ${one.size === 1 ? 'a' : 'some'} single model.`,
      );
      if (!over && q.length <= 90 && N * q.length * m <= 3e7) {
        const key = (i, cs) => {
            let s = '';
            for (const c of cs) s += String.fromCharCode(X[i * m + c] + 33);
            return s;
          },
          items = q.map((e) => {
            const cs = range(m).filter((c) => (e >> BigInt(c)) & 1n),
              f = new Map(),
              p = [];
            let t = 0;
            for (let i = 0; i < N; i++) {
              const s = key(i, cs);
              if (!f.has(s)) f.set(s, i);
              p.push(f.get(s));
              if ((ext[i] & e) === e) t++;
            }
            let ax = [];
            if (e !== full) {
              const b = best.get(e);
              if (b !== undefined) ax = [b];
              else {
                let cur = full;
                while (cur !== e) {
                  let bg = null,
                    bk = null;
                  for (const g of gens)
                    if ((g & e) === e) {
                      const x = cur & g;
                      if (x === cur) continue;
                      const s = [pc(x), len[best.get(g)]];
                      if (!bk || s[0] < bk[0] || (s[0] === bk[0] && s[1] < bk[1])) {
                        bk = s;
                        bg = g;
                      }
                    }
                  ax.push(best.get(bg));
                  cur &= bg;
                }
              }
            }
            return {
              e,
              ax: ax.map((i) => term(C, A.ops, i, at, 160)),
              mods: cs.reduce((s, c) => s + reps[c].c, 0),
              t,
              size: f.size,
              one: one.has(e),
              p,
            };
          });
        items.sort((a, b) => a.t - b.t || b.mods - a.mods);
        const lat = lattice(items, (a, b) => (a.e & b.e) === b.e),
          same = new Map();
        let twin = null;
        items.forEach((x, i) => {
          const s = x.p.join();
          if (same.has(s)) twin = twin || [same.get(s), i];
          else same.set(s, i);
        });
        if (twin && fp.v !== true)
          rows.push(
            row(
              'Different theories can identify the same formulas',
              undefined,
              `Adding ${items[twin[1]].ax.join(', ')} ${items[twin[0]].ax.length ? `and adding ${items[twin[0]].ax.join(', ')} give` : 'gives a new theory but'} the same quotient of F/∼.`,
              'UAL 3.3.20',
            ),
          );
        const cg = alg && N <= 64 ? guard(() => cons(alg, 3000).length) : null;
        if (cg !== null) {
          const ker = new Map(
              range(m).map((c) => {
                const f = new Map(),
                  p = range(N).map((i) => {
                    const v = X[i * m + c];
                    if (!f.has(v)) f.set(v, i);
                    return f.get(v);
                  });
                return [p.join(), p];
              }),
            ),
            R = new Map([[Array(N).fill(0).join(), Array(N).fill(0)]]),
            qq = [...R.values()];
          for (let i = 0; i < qq.length && R.size <= 3000; i++)
            for (const p of ker.values()) {
              const x = meetP(qq[i], p),
                s = x.join();
              if (!R.has(s)) {
                R.set(s, x);
                qq.push(x);
              }
            }
          const rel = R.size,
            all1 = cg === 1;
          if (rel <= 3000)
            rows.push(
              row(
                'Every congruence of F/∼ comes from a theory',
                cg === same.size,
                `F/∼ has ${plural(cg, 'congruence')}. ${rel === cg ? (all1 ? 'It is' : 'Each is') : `${rel} of them ${rel === 1 ? 'is' : 'are'}`} ∼ for some set of models${same.size === rel ? (twin ? ', and each comes from a theory, but not always from only one' : `, and ${all1 || rel === 1 ? 'it belongs' : 'each of these belongs'} to exactly one theory`) : `, but only ${same.size} for the set of all models of a theory`}.${rel < cg && sr.con ? ' The quotients by the rest are not in Alg⊨.' : ''}`,
                'UAL 3.3.3, 3.3.20',
              ),
            );
        }
        th = {
          n: q.length,
          names: items.map((x) => (x.ax.length ? x.ax.join(', ') : G.length ? 'Γ' : 'no axioms')),
          up: lat.up,
          rank: lat.rank,
          ji: [],
          mi: [],
          N: items.length,
          items: items.map((x) => ({
            ax: x.ax,
            mods: x.mods,
            t: x.t,
            size: x.size,
            one: x.one,
            ...(alg && N <= 64 ? { p: x.p } : {}),
          })),
        };
      }
    }
    const mt = {
        atoms: at,
        all: m,
        rows: reps.slice(0, 40).map((r) => ({ v: r.v.map(L), S: setL(A, r.S), c: r.c })),
        t: lim ? reps.slice(0, 40).map((_, c) => ext.reduce((s, b) => s + Number((b >> BigInt(c)) & 1n), 0)) : null,
      },
      wide = m <= 8;
    const el = {
      rows: range(Math.min(N, 64)).map((i) => ({
        f: T[i],
        ...(wide ? { v: range(m).map((c) => L(X[i * m + c])) } : {}),
        t: lim ? ext[i] === (1n << BigInt(m)) - 1n : undefined,
      })),
      all: N,
    };
    return {
      v: undefined,
      title,
      lines,
      rows,
      mean: { mt, el, th, gamma: G.length > 0, k, src: G.map((g) => g.s).join(', ') },
      ...(alg ? { alg } : {}),
      algs: malg,
    };
  };
  // the filter property only matters for values that formulas can take
  const truthOn = (A, D, mode, Vs, cap) => {
    const S = mode === 'cond' ? sg(A, Vs) : null;
    if (!S || S.length === A.n) return truth(A, D, cap);
    const B = subAlg(A, S);
    return truth(
      B,
      range(S.length).filter((i) => D.includes(S[i])),
      cap,
    );
  };

  // the way back: a theory whose Lindenbaum algebra is 𝔅, with one atom for each element of a generating set
  RUN.theoryOf = (A, { D, B, cap = 20000 }) => {
    const title = `A theory for ${B.name}`,
      no = (l) => ({ v: null, title, lines: l });
    if (!similar(A, B)) return no(['𝔄 and 𝔅 must have operations of the same arities, in the same order.']);
    const H = homs(B, A),
      s = separate(B, H),
      ds = new Set(D);
    if (s) {
      const p = range(B.n).map((x) => range(B.n).find((y) => H.every((h) => h[x] === h[y]))),
        Q = quot(B, p),
        t = nbl(p);
      return {
        v: false,
        title,
        lines: [
          `Let 𝔅 be ${B.name}. It is not a Lindenbaum algebra of this logic. ${H.length ? `${plural(H.length, 'homomorphism')} to 𝔄 ${H.length === 1 ? 'exists, and it does' : 'exist, and none of them'} ${H.length === 1 ? 'not separate' : 'separates'} ${lab(B, s[0])} from ${lab(B, s[1])}` : 'It has no homomorphism to 𝔄'}, so it is not in SP(𝔄) = Alg⊨.`,
          t > 1
            ? `Its largest quotient in Alg⊨ has ${plural(t, 'element')}.`
            : 'Its only quotient in Alg⊨ is the trivial one.',
        ],
        ...(t > 1 ? { alg: { ...strip(Q), name: B.name + ', largest quotient in Alg⊨' } } : {}),
      };
    }
    if (B.n === 1) return { v: true, title, lines: ['It has one element, so it belongs to the inconsistent theory.'] };
    const g = genset(B),
      k = g.length,
      at = atomsOf(A).slice(0, k),
      n = A.n,
      K = new Set(H.map((h) => g.map((x) => h[x]).join())),
      dB = range(B.n).filter((b) => H.every((h) => ds.has(h[b]))),
      head = `Let 𝔅 be ${B.name}. ${!k ? 'It is generated by constants, so no atoms are needed' : at.every((p, i) => p === lab(B, g[i])) ? `Its generators ${at.join(', ')} are taken as the atoms` : `Take an atom for each generator: ${at.map((p, i) => `${p} for ${lab(B, g[i])}`).join(', ')}`}. Among all valuations, ${H.length === 1 ? 'the only model is then the homomorphism from 𝔅 to 𝔄' : `the models are then the ${N0(H.length)} homomorphisms from 𝔅 to 𝔄`}.`,
      cons1 = `The consequences of Γ are the formulas whose value in 𝔅 lies in ${setL(B, dB)}.`;
    if (n ** k > 2e5) return no([head, 'There are too many valuations to look for axioms.']);
    const V = valuations(n, k),
      Au = autD(A, D, range(n)),
      O = orbits(A, V, Au),
      yes = O.map((o) => K.has(o.v.join())),
      bad = range(O.length).filter((i) => !yes[i]);
    if (!bad.length)
      return {
        v: true,
        title,
        lines: [
          head,
          'Every valuation is such a model, so Γ is empty: 𝔅 is the Lindenbaum algebra of the logic itself.',
          cons1,
        ],
        back: { k, src: '' },
      };
    const fin = (ax, extra = [], how = '') => ({
      v: true,
      title,
      lines: [
        head,
        `Γ consists of ${ax.length === 1 ? 'this formula' : `these ${ax.length} formulas`}.${how} 𝔅 is its Lindenbaum algebra.`,
        cons1,
        ...extra,
      ],
      terms: ax,
      back: { k, src: ax.join(', ') },
    });
    let C = null;
    if (O.length <= 3000)
      C = guard(() =>
        closure(
          O.map(() => A),
          range(k).map((j) => O.map((o) => o.v[j])),
          { cap },
        ),
      );
    if (C) {
      const m = O.length,
        len = sizes(C),
        good = [];
      for (let i = 0; i < C.size; i++) {
        let ok = true;
        for (let c = 0; c < m && ok; c++) if (yes[c] && !ds.has(C.data[i * m + c])) ok = false;
        if (!ok) continue;
        const out = [];
        for (const c of bad) if (!ds.has(C.data[i * m + c])) out.push(c);
        if (out.length) good.push([i, out]);
      }
      good.sort((a, b) => b[1].length - a[1].length || len[a[0]] - len[b[0]]);
      let left = new Set(bad);
      const ax = [];
      while (left.size) {
        let bg = null,
          bn = 0;
        for (const x of good) {
          if (x[1].length < bn) break;
          let c = 0;
          for (const y of x[1]) if (left.has(y)) c++;
          if (c > bn || (c === bn && c && len[x[0]] < len[bg[0]])) {
            bn = c;
            bg = x;
          }
        }
        if (!bg) break;
        ax.push(bg);
        bg[1].forEach((y) => left.delete(y));
      }
      // drop axioms that the others make superfluous
      for (let i = ax.length - 1; i >= 0; i--) {
        const u = new Set(ax.filter((_, j) => j !== i).flatMap((x) => x[1]));
        if (ax[i][1].every((y) => u.has(y) || left.has(y))) ax.splice(i, 1);
      }
      const T = ax.map((x) => term(C, A.ops, x[0], at));
      if (!left.size) return fin(T);
      const M = O.filter((o, i) => yes[i] || left.has(i)),
        E = closure(
          M.map(() => A),
          range(k).map((j) => M.map((o) => o.v[j])),
          { cap },
        );
      return {
        v: E.size === B.n ? true : false,
        title,
        lines: [
          head,
          `No set of formulas has exactly these models, because the logic cannot express equality of meanings. The strongest theory true in all of them also has other models, ${E.size === B.n ? `but its Lindenbaum algebra is still 𝔅` : `and its Lindenbaum algebra has ${plural(E.size, 'element')} instead of ${B.n}`}.`,
          cons1,
        ],
        terms: T,
        ...(E.size === B.n ? { back: { k, src: T.join(', ') } } : {}),
      };
    }
    // too many formulas to list: say with Δ that the operations of 𝔅 have the values they have
    const f = truth(A, D, cap);
    if (!f.dl.ok)
      return no([
        head,
        'The formulas in these atoms are too many to list, and equality of meanings could not be expressed by formulas at this limit.',
      ]);
    const R = closure(
        [B],
        g.map((x) => [x]),
        { cap: B.n + 1 },
      ),
      tm = (x) => term(R, B.ops, R.find([x]), at),
      dt = f.dl.terms.map((t) => parseTerm(A, t).t),
      left = new Set(bad),
      ax = [];
    for (let i = 0; i < B.ops.length && left.size; i++) {
      const o = B.ops[i];
      for (const a of valuations(B.n, o.ar)) {
        if (!left.size) break;
        const l = { o: A.ops[i], a: a.map((x) => parseTerm(A, tm(x)).t) },
          r = parseTerm(A, tm(ev(B, o, a))).t;
        if (show(l) === show(r)) continue;
        for (const d of dt) {
          const q = put(d, { x: l, y: r }),
            out = [...left].filter((c) => !ds.has(evalT(A, q, Object.fromEntries(at.map((p, j) => [p, O[c].v[j]])))));
          if (out.length) {
            ax.push(show(q));
            out.forEach((c) => left.delete(c));
          }
        }
      }
    }
    if (left.size) return no([head, 'No axioms were found at this limit.']);
    return fin(ax, [], ' They say which values the operations have, and shorter axioms may exist.');
  };

  // Theorem 3.3.23: a consequence as quasi-equations in 𝔄, and a quasi-equation as consequences
  RUN.transl = (A, { D, src, cap = 20000 }) => {
    const s = typed(A, src)
        .replace(/\|=|⊢|\|-/g, '⊨')
        .replace(/=>|⟹/g, '⇒')
        .trim(),
      f = truth(A, D, cap),
      ds = new Set(D),
      bin = f.dl.ok ? f.dl.terms.map((t) => parseTerm(A, t).t) : null,
      un = f.un.ok ? f.un.terms.map((p) => p.map((t) => parseTerm(A, t).t)) : null;
    const test = (vs, pre, con) => {
        if (A.n ** vs.length > 2e6) throw new Error('Too many variables for this algebra.');
        for (const v of valuations(A.n, vs.length)) {
          const e = Object.fromEntries(vs.map((x, i) => [x, v[i]]));
          if (pre.every((p) => p(e)) && !con.every((p) => p(e)))
            return vs.map((x) => `${x} = ${lab(A, e[x])}`).join(', ') || 'the only model';
        }
        return null;
      },
      E =
        ([l, r]) =>
        (e) =>
          evalT(A, l, e) === evalT(A, r, e),
      F = (t) => (e) => ds.has(evalT(A, t, e)),
      eqs = ([l, r]) => `${show(l)} = ${show(r)}`;
    const verdict = (a, b) =>
      a === null && b === null
        ? 'Both hold.'
        : a !== null && b !== null
          ? `Both fail, for example at ${a}.`
          : 'The two sides disagree. Please report this.';
    if (s.includes('⊨')) {
      const m = s.split('⊨');
      if (m.length > 2) throw new Error('Use one ⊨ sign.');
      if (!m[1].trim()) throw new Error('Write a formula after ⊨.');
      const P = pieces(m[0]).map((x) => formula1(A, x)),
        c = formula1(A, m[1].trim()),
        title = `${P.map((p) => p.s).join(', ')} ⊨ ${c.s}`.trim();
      if (f.un.ok === null)
        return {
          v: null,
          title: 'Translation of ' + title,
          lines: ['Whether equations can express truth here is undecided at this limit.'],
        };
      if (!un)
        return {
          v: null,
          title: 'Translation of ' + title,
          lines: [
            `Truth cannot be expressed by equations here: no equations in one variable separate D from ${lab(A, f.un.a)}.`,
          ],
        };
      const vs = [];
      [...P, c].forEach((p) => leaves(p.t, vs));
      const at = (t) => un.map((p) => p.map((u) => put(u, { x: t }))),
        pre = P.flatMap((p) => at(p.t)),
        con = at(c.t),
        x = test(
          vs,
          P.map((p) => F(p.t)),
          [F(c.t)],
        ),
        y = test(vs, pre.map(E), con.map(E));
      return {
        v: x === null,
        title: 'Translation of ' + title,
        lines: [
          `A formula φ is true exactly when ${un.map(([e, d]) => `${show(put(e, { x: { v: 'φ' } }))} = ${show(put(d, { x: { v: 'φ' } }))}`).join(' and ')}. So the consequence says that 𝔄 satisfies ${pre.length ? (con.length === 1 ? 'this quasi-equation' : 'these quasi-equations') : con.length === 1 ? 'this equation' : 'these equations'} (UAL 3.3.23).`,
          verdict(x, y),
        ],
        terms: con.map((q) => (pre.length ? pre.map(eqs).join(' and ') + ' ⇒ ' : '') + eqs(q)),
      };
    }
    const m = s.split('⇒');
    if (m.length > 2) throw new Error('Use one ⇒ sign.');
    const P = m.length === 2 ? pieces(m[0].replace(/\band\b|&&/g, ',')).map((x) => parseEq(A, x)) : [],
      c = parseEq(A, m[m.length - 1]),
      title = `${P.map((p) => eqs([p.l, p.r])).join(', ')}${P.length ? ' ⇒ ' : ''}${eqs([c.l, c.r])}`;
    if (!bin)
      return {
        v: null,
        title: 'Translation of ' + title,
        lines: ['Equality of meanings cannot be expressed by formulas here, or not at this limit.'],
      };
    const vs = [];
    [...P, c].forEach((p) => {
      leaves(p.l, vs);
      leaves(p.r, vs);
    });
    const d = (p) => bin.map((t) => put(t, { x: p.l, y: p.r })),
      pre = P.flatMap(d),
      con = d(c),
      x = test(
        vs,
        P.map((p) => E([p.l, p.r])),
        [E([c.l, c.r])],
      ),
      y = test(vs, pre.map(F), con.map(F));
    return {
      v: x === null,
      title: 'Translation of ' + title,
      lines: [
        `Two formulas φ and ψ have the same meaning exactly when ${bin.map((t) => show(put(t, { x: { v: 'φ' }, y: { v: 'ψ' } }))).join(' and ')} ${bin.length === 1 ? 'is' : 'are'} true. So the ${P.length ? 'quasi-equation' : 'equation'} holds in 𝔄 exactly when ${con.length === 1 ? 'this consequence holds' : 'these consequences hold'} in the logic (UAL 3.3.23).`,
        verdict(x, y),
      ],
      terms: con.map((q) => `${pre.map(show).join(', ')} ⊨ ${show(q)}`.trim()),
    };
  };
  // the elements that satisfy equations in one variable
  const solutions = (A, src) => {
    const E = pieces(typed(A, src)).map((e) => parseEq(A, e));
    if (!E.length) throw new Error('Write an equation in one variable, such as x = 1.');
    if (new Set(E.flatMap((e) => e.vs)).size > 1) throw new Error('Use only one variable.');
    return range(A.n).filter((x) =>
      E.every((e) => {
        const v = { [e.vs[0]]: x };
        return evalT(A, e.l, v) === evalT(A, e.r, v);
      }),
    );
  };
  // known logics: [name, example, designated elements, note, {cond, conn}]
  const LOGICS = [
    [
      'Classical',
      [
        [
          'Classical propositional logic',
          'Boolean algebra, 2 elements',
          ['1'],
          'A model gives every atom a truth value. The only meaning algebra is 𝔄 itself, and Alg⊨ is the class of all Boolean algebras (UAL 5.1.2). In formulas you can write p → q and p ↔ q.',
        ],
        [
          'Classical logic over two worlds',
          'Boolean algebra, 4 elements',
          ['1'],
          'A model gives every atom a set of worlds, and a formula is true when it holds at both worlds. Now 𝔄 and {0, 1} are the meaning algebras, but Alg⊨ is again the class of all Boolean algebras (UAL 5.1.3).',
        ],
      ],
    ],
    [
      'Modal',
      [
        [
          'S5 over two worlds',
          'S5, cluster of 2',
          ['1'],
          'A formula is true in a model when it holds at every world, so ⊨ is the global consequence relation. For one atom, two worlds are enough to get the Lindenbaum algebra of S5 itself, which has 16 elements.',
        ],
        [
          'S4 over a chain of three worlds',
          'S4, chain of 3',
          ['1'],
          'A formula is true in a model when it holds at every world, so ⊨ is the global consequence relation. In formulas you can write □ for ¬◇¬.',
        ],
        [
          'Provability logic GL over a chain of three worlds',
          'GL, chain of 3',
          ['1'],
          'A formula is true in a model when it holds at every world, so ⊨ is the global consequence relation. In formulas you can write □ for ¬◇¬.',
        ],
      ],
    ],
    [
      'Intuitionistic',
      [
        [
          'Gödel logic G₃',
          'Heyting chain of 3',
          ['2'],
          'The truth values are 0, 1 and 2, and only 2 counts as true. In formulas you can write ¬p for p → 0.',
          { conn: '→' },
        ],
        [
          'Intuitionistic logic over the fork',
          'Heyting algebra 2² ⊕ 1',
          ['1'],
          'The values are the upward closed sets of a frame with one root and two leaves. In formulas you can write ¬p for p → 0.',
          { conn: '→' },
        ],
        [
          'Inquisitive logic over two worlds',
          'Heyting algebra 2² ⊕ 1',
          ['1'],
          'Atoms take only values with ¬¬x = x, and other formulas need not. So ¬¬p → p is valid for atoms only, and valid formulas are not closed under substitution.',
          { cond: '¬¬x = x', conn: '→' },
        ],
      ],
    ],
    [
      'Many-valued',
      [
        [
          'Łukasiewicz logic Ł₃',
          'Łukasiewicz logic Ł₃',
          ['1'],
          'Three truth values, with p → q equal to 1 when p ≤ q. The formula (p ∧ ¬p) → (q ∨ ¬q) is valid and has no interpolant (UAL 4.4.13).',
          { conn: '→' },
        ],
        [
          'Strong Kleene logic K₃',
          'Kleene algebra K₃',
          ['1'],
          'The third value ½ means “undefined”, and only 1 counts as true.',
        ],
        [
          'Logic of paradox LP',
          'Kleene algebra K₃',
          ['½', '1'],
          'The same tables as K₃, but ½ means “both true and false” and counts as true.',
        ],
        [
          'Belnap–Dunn logic',
          'De Morgan algebra, 4 elements',
          ['b', '1'],
          'The values are false, neither, both and true. Both and true are designated.',
        ],
        [
          'Relevant logic RM₃',
          'Sugihara chain S₃',
          ['0', '1'],
          'The three-element Sugihara matrix, with 0 and 1 designated.',
          { conn: '→' },
        ],
        [
          'Nelson’s logic N₃',
          'Nelson algebra N₃',
          ['1'],
          'Constructive logic with strong negation, on three values.',
          { conn: '→' },
        ],
        ['Weak Kleene logic', 'Weak Kleene WK₃', ['1'], 'The third value u is contagious, and only 1 counts as true.'],
        ['Paraconsistent weak Kleene logic', 'Weak Kleene WK₃', ['u', '1'], 'The same tables, but u counts as true.'],
      ],
    ],
    [
      'First-order and relational',
      [
        [
          'Two-variable logic, base of 2',
          'Cylindric set algebra, n = 2',
          ['1'],
          'L₂ with atoms R(v₀, v₁), restricted to models with two elements. A formula is true when every evaluation of the variables satisfies it (UAL 5.4).',
        ],
        [
          'Two-variable logic with unary relations, base of 2',
          'Cylindric set algebra, n = 2',
          ['1'],
          'The same with atoms R(v₀), so ∃v₁ does not change them: c₁(p) = p. Atoms can no longer be replaced by arbitrary formulas, as in ordinary first-order logic (UAL 3.3.14–3.3.17). Start with one atom.',
          { cond: 'c₁(x) = x' },
        ],
        [
          'Arrow logic on two points',
          'All relations on 2 points',
          ['1'],
          'Atoms are binary relations on a base of two points, and a formula is true when it holds of all pairs (UAL 5.2).',
        ],
      ],
    ],
  ];
  RUN.search = (_, p) => {
    fast = true;
    try {
      return search0(p);
    } finally {
      fast = false;
    }
  };
  // with equations and many possible tables, models are built cell by cell instead of trying every table
  // a finer isomorphism invariant: colours of elements, refined through the binary and unary tables
  const inv2 = (A) => {
    const n = A.n,
      R = range(n);
    let c = R.map(() => '');
    for (let r = 0; r < 3; r++) {
      const d = R.map(() => []);
      A.ops.forEach((o, k) => {
        if (o.ar === 0) d[o.t[0]].push('c' + k);
        else if (o.ar === 1) {
          for (const x of R) {
            d[x].push(k + '>' + c[o.t[x]]);
            d[o.t[x]].push(k + '<' + c[x]);
          }
        } else if (o.ar === 2)
          for (const x of R) {
            const l = [];
            for (const y of R) {
              const a = o.t[x * n + y],
                b = o.t[y * n + x];
              l.push(
                c[y] + '.' + c[a] + '.' + c[b] + (a === x ? 'l' : '') + (a === y ? 'r' : '') + (a === b ? 'c' : ''),
              );
              d[a].push('v' + k);
            }
            d[x].push(k + l.sort().join());
          }
      });
      const s = R.map((x) => c[x] + '|' + d[x].sort().join(';')),
        u = [...new Set(s)].sort(),
        h = new Map(u.map((v, i) => [v, i]));
      if (r === 2) {
        const hz = (v) => {
          let z = 0;
          for (let i = 0; i < v.length; i++) z = (Math.imul(z, 31) + v.charCodeAt(i)) | 0;
          return z;
        };
        const col = s.map(hz);
        return {
          key: col
            .slice()
            .sort((a, b) => a - b)
            .join(),
          col,
        };
      }
      c = s.map((v) => String(h.get(v)));
    }
  };
  const iso2 = (A, ca, B, cb) => {
    const n = A.n,
      h = Array(n).fill(-1),
      used = Array(n).fill(false),
      ord = range(n).sort((x, y) => ca.filter((c) => c === ca[x]).length - ca.filter((c) => c === ca[y]).length);
    const fine = (k) => {
      const D = ord.slice(0, k + 1),
        x = ord[k];
      for (let i = 0; i < A.ops.length; i++) {
        const o = A.ops[i],
          p = B.ops[i];
        const t = (a, b) => {
          const v = o.t[b === undefined ? a : a * n + b],
            w = p.t[b === undefined ? h[a] : h[a] * n + h[b]];
          return h[v] >= 0 ? h[v] === w : !used[w] && ca[v] === cb[w];
        };
        if (o.ar === 0) {
          if (h[o.t[0]] >= 0 ? h[o.t[0]] !== p.t[0] : used[p.t[0]]) return false;
        } else if (o.ar === 1) {
          if (!t(x)) return false;
        } else if (o.ar === 2) {
          for (const y of D) if (!t(x, y) || !t(y, x)) return false;
        }
      }
      return true;
    };
    const go = (k) => {
      if (k === n)
        return A.ops.every(
          (o, i) =>
            o.ar < 3 ||
            range(n ** o.ar).every((j) => {
              let q = 0,
                r = j,
                w = 1;
              for (let z = 0; z < o.ar; z++) {
                q += h[r % n] * w;
                w *= n;
                r = (r / n) | 0;
              }
              return h[o.t[j]] === B.ops[i].t[q];
            }),
        );
      const x = ord[k];
      for (let y = 0; y < n; y++) {
        if (used[y] || ca[x] !== cb[y]) continue;
        h[x] = y;
        used[y] = true;
        if (fine(k) && go(k + 1)) return true;
        h[x] = -1;
        used[y] = false;
      }
      return false;
    };
    return go(0);
  };
  let finder = null;
  const search1 = ({ n, ops, idem: id, comm, eqs, cond: cn, stop, cap, ms = 600000 }) => {
    const A = { name: 'found', n, ops: ops.map((o) => ({ name: o.name, ar: o.ar, t: Array(n ** o.ar).fill(0) })) },
      Es = eqs.map((s) => seq(A, s)),
      neg = Es.filter((e) => e.neg).map((e) => tester(A, e)),
      ax = Es.filter((e) => !e.neg).map(axOf);
    for (const o of ops) {
      if (id && o.ar) ax.push({ l: { o: o.name, a: Array(o.ar).fill({ v: 'x' }) }, r: { v: 'x' } });
      if (comm && o.ar === 2)
        ax.push({ l: { o: o.name, a: [{ v: 'x' }, { v: 'y' }] }, r: { o: o.name, a: [{ v: 'y' }, { v: 'x' }] } });
    }
    const want = SORDER.filter((k) => cn[k]).map((k) => [k, cn[k] === 'y']),
      by = new Map(),
      out = [];
    let found = 0,
      und = 0,
      classes = 0,
      raw = 0,
      last = Date.now();
    const post = (done, complete) =>
      emit({ finder: true, raw, complete: !!complete, found, und, classes, out: out.splice(0), done });
    const r = finder.find1({ sig: new Map(ops.map((o) => [o.name, o.ar])), ax, prem: [], goals: [] }, n, {
      ms,
      all: (M) => {
        raw++;
        if (Date.now() - last > 150) {
          post(false);
          last = Date.now();
        }
        if (neg.length) {
          A.ops.forEach((o) => {
            o.t = M.ops.find((p) => p.name === o.name).t;
          });
          if (!neg.every((f) => f())) return false;
        }
        const B = { name: 'found', n, ops: M.ops.map((o) => ({ name: o.name, ar: o.ar, t: o.t })) },
          iv = inv2(B),
          l = by.get(iv.key) || [];
        if (l.some(([D, c]) => iso2(D, c, B, iv.col))) return false;
        l.push([B, iv.col]);
        by.set(iv.key, l);
        classes++;
        let ok = true,
          un = false;
        for (const [c, y] of want) {
          let v;
          try {
            v = SCOND[c](B, cap);
          } catch (e) {
            if (!(e instanceof Cap)) throw e;
            v = null;
          }
          if (v === null || v === undefined) {
            un = true;
            continue;
          }
          if (v !== y) {
            ok = false;
            break;
          }
        }
        if (!ok) return false;
        if (un) {
          und++;
          return false;
        }
        found++;
        if (found <= 200) out.push(B);
        return !!stop && found >= stop;
      },
    });
    post(true, r.done && !(stop && found >= stop));
    return { v: undefined, title: 'Search', lines: [], found, und, classes, raw, complete: r.done };
  };
  // words for the signs of a condition: “if … then …”, “implies”, “and”
  const ALL = /^\s*(?:(?:for all|∀)\s*[t-z][0-9₀-₉]*(?:\s*,\s*[t-z][0-9₀-₉]*)*\s*[:.,]?\s*)+/i,
    wordsC = (s) =>
      s
        .replace(/<=>|⟺|⇔|\biff\b/gi, '⇔')
        .replace(ALL, '')
        .replace(/^\s*if\s+/i, '')
        .replace(/=>|⟹|\b(?:implies|then)\b/gi, '⇒')
        .replace(/!=/g, '≠')
        .replace(/<=|=<|\bleq\b/g, '≤')
        .replace(/>=|\bgeq\b/g, '≥')
        .replace(/&&|⩓|\band\b/gi, ',')
        .replace(/,\s*⇒/g, ' ⇒');
  // conditions of a search. An equation has to hold for all values, ≤ is read with ∧, and l ≠ r alone has to fail for some values.
  // After “… ⇒” the premises are in prem, and there ≠ means different for these values. The result: {l,r,neq,prem,vs,neg}
  const seq = (A, src) => {
    const s = typed(A, wordsC(String(src)));
    if (s.includes('⇔')) throw new Error('Write the two directions as two conditions, each with ⇒.');
    const part = s.split('⇒');
    if (part.length > 2) throw new Error(`Use one ⇒ in “${String(src).trim()}”.`);
    const vs = [];
    const lit = (t) => {
      const m = /[≠≤≥]/.exec(t);
      if (!m && !/[=≈]/.test(t))
        throw new Error(
          t.trim()
            ? `“${t.trim()}” is not an equation. Write =, ≤ or ≠ in it.`
            : `Something is missing in “${String(src).trim()}”.`,
        );
      const e = parseEq(A, m ? t.slice(0, m.index) + ' = ' + t.slice(m.index + 1) : t);
      for (const v of e.vs) if (!vs.includes(v)) vs.push(v);
      if (!m) return { l: e.l, r: e.r, neq: false };
      if (m[0] === '≠') return { l: e.l, r: e.r, neq: true };
      const M = A.ops.find((o) => o.name === '∧' && o.ar === 2);
      if (!M) throw new Error(`${m[0]} needs an operation called ∧.`);
      const [a, b] = m[0] === '≤' ? [e.l, e.r] : [e.r, e.l];
      return { l: { o: M, a: [a, b] }, r: a, neq: false };
    };
    if (part.length === 1) {
      const c = lit(s);
      return { l: c.l, r: c.r, neq: false, prem: [], vs, neg: c.neq };
    }
    const P = splitC(part[0]);
    if (!P.length) throw new Error(`Write a premise before ⇒ in “${String(src).trim()}”.`);
    const prem = P.map(lit),
      c = lit(part[1]);
    return { ...c, prem, vs, neg: false };
  };
  // at commas outside brackets
  const splitC = (t) => {
    const r = [];
    let d = 0,
      c = '';
    for (const x of t) {
      if (x === '(') d++;
      if (x === ')') d--;
      if (x === ',' && d <= 0) {
        r.push(c);
        c = '';
      } else c += x;
    }
    r.push(c);
    return r.map((x) => x.trim()).filter(Boolean);
  };
  // for the finder: an equation, or premises that fail or a conclusion that holds
  const plainT = (t) => (t.v !== undefined ? { v: t.v } : { o: t.o.name, a: t.a.map(plainT) }),
    axOf = (e) => {
      const c = { l: plainT(e.l), r: plainT(e.r) };
      return e.prem.length || e.neq
        ? { lits: [...e.prem.map((p) => ({ l: plainT(p.l), r: plainT(p.r), neq: !p.neq })), { ...c, neq: e.neq }] }
        : c;
    };
  // the test as a function that reads the tables of A as they are at the moment
  const tester = (A, e) => {
    const n = A.n,
      comp = (t) => {
        if (t.v !== undefined) {
          const i = e.vs.indexOf(t.v);
          return (v) => v[i];
        }
        const o = A.ops.find((p) => p.name === t.o.name),
          f = t.a.map(comp);
        if (f.length === 0) return () => o.t[0];
        if (f.length === 1) {
          const [g] = f;
          return (v) => o.t[g(v)];
        }
        if (f.length === 2) {
          const [g, h] = f;
          return (v) => o.t[g(v) * n + h(v)];
        }
        return (v) => {
          let q = 0;
          for (const g of f) q = q * n + g(v);
          return o.t[q];
        };
      },
      a = comp(e.l),
      b = comp(e.r),
      q = !!e.neq,
      P = (e.prem || []).map((p) => [comp(p.l), comp(p.r), !!p.neq]),
      V = valuations(n, e.vs.length);
    // the values at which it fails, or null if it holds for all of them
    const at = () => {
        for (const v of V) if ((a(v) === b(v)) === q && P.every(([x, y, d]) => (x(v) !== y(v)) === d)) return v;
        return null;
      },
      f = () => (at() !== null) === e.neg;
    f.at = at;
    return f;
  };
  /* Boolean algebras with extra operations. The Boolean part is fixed, so only the extra tables are tried, and the only
     symmetries left are the permutations of the atoms. kind: 'normal' (additive in each place, 0 if a place is 0), 'additive', 'monotone', 'any'. */
  const search3 = ({ n, ops, eqs, cond: cn, stop, cap, kind, ms = 600000 }) => {
    const k = Math.log2(n),
      at = 'abcd'.slice(0, k).split('');
    if (![1, 2, 3, 4].includes(k)) throw new Error('Choose 2, 4, 8 or 16 elements.');
    const A = bao(
        'found',
        at,
        ops.map((o) => [o.name, o.ar, () => 0]),
      ),
      X = A.ops.slice(5);
    A.ops.forEach((o) => {
      o.t = Array.from(o.t);
    });
    const used = (e) => {
      const s = new Set(),
        go = (t) => {
          if (t.v === undefined) {
            const i = X.findIndex((o) => o.name === t.o.name);
            if (i >= 0) s.add(i);
            t.a.forEach(go);
          }
        };
      for (const q of [e, ...e.prem]) {
        go(q.l);
        go(q.r);
      }
      return [...s];
    };
    const Es = eqs
      .map((s) => seq(A, s))
      .map((e) => {
        const u = used(e);
        return { e, u, last: Math.max(-1, ...u), ok: tester(A, e) };
      });
    const base = [0, ...range(k).map((i) => 1 << i)],
      start = (ar) =>
        kind === 'any' || kind === 'monotone' || !ar
          ? range(n ** ar)
          : valuations(kind === 'normal' ? k : k + 1, ar).map((v) =>
              v.reduce((q, i) => q * n + (kind === 'normal' ? 1 << i : base[i]), 0),
            );
    // monotone tables: one up-set of argument tuples for each atom of the value; a table position is itself the set of atoms in its arguments
    const UP = {};
    if (kind === 'monotone')
      for (const ar of new Set(X.map((o) => o.ar)))
        if (ar && k * ar <= 4) {
          let l = [0, 1];
          for (let b = 0; b < k * ar; b++) {
            const w = 1 << b,
              g = [];
            for (const lo of l) for (const hi of l) if ((lo & ~hi) === 0) g.push(hi * 2 ** w + lo);
            l = g;
          }
          UP[ar] = l;
        }
    const cells = X.map((o) => start(o.ar)),
      size = X.map((o, i) => (UP[o.ar] ? UP[o.ar].length ** k : n ** cells[i].length));
    // fill the rest of a table from its cells: by additivity, one place after another; false if the cells are not monotone
    const inBase = (x) => (x & (x - 1)) === 0;
    const fill = X.map((o) => {
      if (kind === 'any' || kind === 'monotone' || !o.ar) return () => true;
      const w = range(o.ar).map((p) => n ** (o.ar - 1 - p)),
        N = n ** o.ar,
        steps = [],
        chk = [];
      for (let p = 0; p < o.ar; p++)
        for (let q = 0; q < N; q++) {
          const x = ((q / w[p]) | 0) % n;
          const free = range(o.ar).every((r) => r <= p || inBase(((q / w[r]) | 0) % n));
          if (x && !inBase(x) && free && range(p).every(() => true))
            steps.push([q, q - (x - (x & -x)) * w[p], q - (x & -x) * w[p]]);
        }
      if (kind === 'additive')
        for (let q = 0; q < N; q++)
          if (range(o.ar).every((r) => inBase(((q / w[r]) | 0) % n)))
            for (let p = 0; p < o.ar; p++) {
              const x = ((q / w[p]) | 0) % n;
              if (x) chk.push([q, q - x * w[p]]);
            }
      return () => {
        const t = o.t;
        for (const [q, z] of chk) if (t[z] & ~t[q]) return false;
        for (const [q, a, b] of steps) t[q] = t[a] | t[b];
        return true;
      };
    });
    const put = (i, c) => {
      const t = X[i].t,
        L = cells[i],
        U = UP[X[i].ar];
      if (U) {
        t.fill(0);
        for (let j = 0; j < k; j++) {
          const u = U[c % U.length];
          c = (c / U.length) | 0;
          for (let q = 0; q < t.length; q++) if ((u / 2 ** q) & 1) t[q] |= 1 << j;
        }
        return true;
      }
      for (let j = 0; j < L.length; j++) {
        const v = c % n;
        c = (c - v) / n;
        t[L[j]] = v;
      }
      return fill[i]();
    };
    // permutations of the atoms, as maps of elements and of table positions
    const PM = [];
    const pg = (p, u) => {
      if (p.length === k) {
        PM.push(range(n).map((x) => p.reduce((m, y, i) => ((x >> i) & 1 ? m | (1 << y) : m), 0)));
        return;
      }
      for (let i = 0; i < k; i++)
        if (!((u >> i) & 1)) {
          p.push(i);
          pg(p, u | (1 << i));
          p.pop();
        }
    };
    pg([], 0);
    const ars = [...new Set(X.map((o) => o.ar))],
      from = PM.map((m) => {
        const v = [];
        m.forEach((y, x) => (v[y] = x));
        return Object.fromEntries(
          ars.map((a) => [
            a,
            range(n ** a).map((q) => {
              let r = 0,
                w = 1;
              for (let j = 0; j < a; j++) {
                r += v[q % n] * w;
                w *= n;
                q = (q / n) | 0;
              }
              return r;
            }),
          ]),
        );
      });
    // compares the i-th table with its image under the j-th permutation: negative if the image is smaller
    const cmp = (i, j) => {
      const t = X[i].t,
        m = PM[j],
        f = from[j][X[i].ar];
      for (let q = 0; q < t.length; q++) {
        const g = m[t[f[q]]];
        if (g !== t[q]) return g - t[q];
      }
      return 0;
    };
    const names = (x) => lab(A, x), // written as in the form “From atoms”: a→bc says that a sees b and c, that is, a ≤ ◇b and a ≤ ◇c
      show1 = (o, t) =>
        o.ar === 0
          ? `${o.name} = ${names(t[0])}`
          : kind !== 'normal'
            ? `${o.name} = ${
                o.ar === 1
                  ? t.map(names).join(' ')
                  : range(n)
                      .map((x) =>
                        t
                          .slice(x * n, x * n + n)
                          .map(names)
                          .join(' '),
                      )
                      .join(' | ')
              }`
            : o.ar === 1
              ? `${o.name}: ${range(k)
                  .map(
                    (i) => `${at[i]}→${names(range(k).reduce((m, j) => ((t[1 << j] >> i) & 1 ? m | (1 << j) : m), 0))}`,
                  )
                  .join(', ')}`
              : `${o.name}: ${range(k * k)
                  .map((q) => {
                    const i = (q / k) | 0,
                      j = q % k;
                    return `${at[i]}${at[j]}=${names(t[(1 << i) * n + (1 << j)])}`;
                  })
                  .join(', ')}`;
    const want = SORDER.filter((c) => cn[c]).map((c) => [c, cn[c] === 'y']);
    let found = 0,
      und = 0,
      classes = 0,
      raw = 0,
      part = 0,
      last = Date.now();
    const t0 = last,
      out = [];
    const post = (done, complete, rnd) =>
      emit({
        finder: !rnd,
        i: raw,
        total: 0,
        raw,
        part,
        complete: !!complete,
        found,
        und,
        classes,
        out: out.splice(0),
        done,
      });
    const beat = () => {
      if (Date.now() - last > 150) {
        post(false, false, sample);
        last = Date.now();
        if (last - t0 > ms) return true;
      }
      return false;
    };
    let sample = false;
    // with one unary operation the Boolean core decides these conditions, much faster than the general code
    const CORE = { simple: 0, si: 0, cep: 0, ap: 1, es: 1, sap: 1, ss: 1, disc: 1, vcep: 2 },
      ONE = core && X.length === 1 && X[0].ar === 1,
      TRUE = ['mal', 'maj', 'arith', 'cd', 'cm', 'taylor'];
    const verdicts = () => {
      let V = null;
      const a = ONE ? { n: k, f: X[0].t } : null;
      return (c, B) =>
        TRUE.includes(c)
          ? true
          : ONE && c in CORE
            ? CORE[c] === 0
              ? core.props[c](a)
              : CORE[c] === 2
                ? core.props.cep(a)
                : (V = V || core.variety(a))[c]
            : SCOND[c](B, cap);
    };
    // a new isomorphism type; true when the search can stop
    const take = () => {
      classes++;
      const judge = verdicts();
      const B = {
        name: 'found',
        n,
        labels: A.labels,
        ops: A.ops.map((o) => ({ name: o.name, ar: o.ar, t: o.t.slice() })),
      };
      let un = false;
      for (const [c, y] of want) {
        let v;
        try {
          v = judge(c, B);
        } catch (e) {
          if (!(e instanceof Cap)) throw e;
          v = null;
        }
        if (v === null || v === undefined) {
          un = true;
          continue;
        }
        if (v !== y) return false;
      }
      if (un) {
        und++;
        return false;
      }
      found++;
      if (found <= 200) out.push({ ...B, desc: X.map((o) => show1(o, o.t)).join('   ') });
      return !!stop && found >= stop;
    };
    const end = (complete, rnd) => {
      post(true, complete, rnd);
      return { v: undefined, title: 'Search', lines: [], found, und, classes, raw, complete };
    };
    if (Es.some((x) => x.last < 0 && !x.ok())) return ((part = 1), end(true));
    const at0 = (i) => Es.filter((x) => x.last === i),
      own = (i) => Es.filter((x) => x.u.length === 1 && x.last === i),
      joint = (i) => Es.filter((x) => x.u.length > 1 && x.last === i);
    const LIM = 2 ** 24;
    if (!X.length) {
      take();
      part = 1;
      return end(true);
    }
    if (size.every((s) => s <= LIM)) {
      // each operation is first tried alone against the equations about it, then the survivors are combined
      let lists = [null],
        ok = true;
      for (let i = 1; i < X.length && ok; i++) {
        const l = [],
          E = own(i);
        for (let c = 0; c < size[i]; c++) {
          if ((c & 4095) === 0 && beat()) return end(false);
          if (put(i, c) && E.every((x) => x.ok())) {
            l.push(c);
            if (l.length > 1e6) {
              ok = false;
              break;
            }
          }
        }
        lists.push(l);
      }
      if (ok) {
        const S = size[0],
          E0 = own(0),
          J = X.map((_, i) => joint(i));
        let step = Math.max(1, Math.floor(S * 0.6180339887)),
          cur = 0;
        const gcd = (a, b) => (b ? gcd(b, a % b) : a);
        while (gcd(step, S) !== 1) step++;
        const all = range(PM.length).slice(1);
        const sym = (i, P) => {
          const r = [];
          for (const j of P) {
            const d = cmp(i, j);
            if (d < 0) return null;
            if (d === 0) r.push(j);
          }
          return r;
        };
        let halt = false;
        const down = (i, P) => {
          if (i === X.length) return take();
          for (const c of lists[i]) {
            raw++;
            if ((raw & 255) === 0 && beat()) {
              halt = true;
              return true;
            }
            put(i, c);
            if (!J[i].every((x) => x.ok())) continue;
            const Q = sym(i, P);
            if (Q && down(i + 1, Q)) return true;
          }
          return false;
        };
        let i = 0;
        for (; i < S; i++) {
          if ((i & 1023) === 0 || want.length) {
            part = i / S;
            if (beat()) {
              halt = true;
              break;
            }
          }
          raw++;
          const c = cur;
          cur = (cur + step) % S;
          if (!put(0, c)) continue;
          const P = sym(0, all);
          if (!P || !E0.every((x) => x.ok())) continue;
          if (down(1, P)) break;
        }
        const whole = i >= S && !halt;
        part = whole ? 1 : i / S;
        return end(whole);
      }
    }
    const seen = new Set(),
      fresh = () => {
        let best = null;
        for (let j = 0; j < PM.length; j++) {
          const s = X.map((o) => {
            const f = from[j][o.ar],
              m = PM[j];
            let r = '';
            for (let q = 0; q < o.t.length; q++) r += m[o.t[f[q]]].toString(16);
            return r;
          }).join('|');
          if (best === null || s < best) best = s;
        }
        if (seen.has(best)) return false;
        if (seen.size < 2e6) seen.add(best);
        return true;
      };
    // too many tables: build them cell by cell from the equations, or draw them at random when there are none to help
    if (finder && (kind !== 'any' || Es.some((x) => !x.e.neg && x.u.length))) {
      const v = (s) => ({ v: s }),
        ax = Es.filter((x) => !x.e.neg && x.u.length).map((x) => axOf(x.e));
      if (kind !== 'any')
        for (const o of X)
          for (let p = 0; p < o.ar; p++) {
            const a = (z) => ({ o: o.name, a: range(o.ar).map((q) => (q === p ? z : v('y' + q))) }),
              J = (x, y) => ({ o: '∨', a: [x, y] });
            ax.push(
              kind === 'monotone'
                ? { l: J(a(v('x')), a(J(v('x'), v('z')))), r: a(J(v('x'), v('z'))) }
                : { l: a(J(v('x'), v('z'))), r: J(a(v('x')), a(v('z'))) },
            );
            if (kind === 'normal') ax.push({ l: a({ o: '0', a: [] }), r: { o: '0', a: [] } });
          }
      const N = Es.filter((x) => x.e.neg),
        r = finder.find1({ sig: new Map(A.ops.map((o) => [o.name, o.ar])), ax, prem: [], goals: [] }, n, {
          ms,
          fix: new Map(A.ops.slice(0, 5).map((o) => [o.name, o.t])),
          all: (M) => {
            raw++;
            if (beat()) return true;
            for (const o of X) o.t = M.ops.find((p) => p.name === o.name).t;
            return N.every((x) => x.ok()) && Es.every((x) => x.ok()) && fresh() ? take() : false;
          },
        });
      part = r.done && !(stop && found >= stop) ? 1 : 0;
      return end(part === 1);
    }
    sample = true;
    for (;;) {
      if ((raw & 63) === 0 || want.length) if (beat()) break;
      raw++;
      X.forEach((o, i) => {
        for (const q of cells[i]) o.t[q] = (Math.random() * n) | 0;
      });
      if (!fill.every((f) => f()) || !Es.every((x) => x.ok()) || !fresh()) continue;
      if (take()) break;
    }
    return end(false, true);
  };
  let core = null;
  const search0 = (p) =>
    p.base === 'atoms'
      ? search4(p)
      : p.base === 'bool'
        ? search3(p)
        : finder &&
            p.eqs.some((s) => !/≠|!=|\\neq?\b/.test(s) || /⇒|=>|⟹|\bthen\b|\bimplies\b/.test(s)) &&
            p.n ** p.ops.reduce((s, o) => s + p.n ** o.ar, 0) > 2e4
          ? search1(p)
          : search2(p);
  const search2 = ({ n, ops, idem: id, comm, eqs, cond: cn, stop, cap, ms = 600000 }) => {
    const A = { name: 'found', n, ops: ops.map((o) => ({ name: o.name, ar: o.ar, t: Array(n ** o.ar).fill(0) })) };
    const cells = [],
      fixed = [];
    A.ops.forEach((o, oi) => {
      const seen = new Map();
      o.t.forEach((_, i) => {
        const ix = [];
        let r = i;
        for (let j = 0; j < o.ar; j++) {
          ix.unshift(r % n);
          r = (r / n) | 0;
        }
        if (id && o.ar && ix.every((x) => x === ix[0])) {
          fixed.push([oi, i, ix[0]]);
          return;
        }
        const k =
          comm && o.ar === 2
            ? ix
                .slice()
                .sort((a, b) => a - b)
                .join()
            : String(i);
        if (seen.has(k)) cells[seen.get(k)].push([oi, i]);
        else {
          seen.set(k, cells.length);
          cells.push([[oi, i]]);
        }
      });
    });
    for (const [o, i, v] of fixed) A.ops[o].t[i] = v;
    const m = cells.length,
      total = n ** m,
      complete = total <= 4e7,
      P = [];
    const pg = (p, u) => {
      if (p.length === n) {
        P.push(p.slice());
        return;
      }
      for (let i = 0; i < n; i++)
        if (!((u >> i) & 1)) {
          p.push(i);
          pg(p, u | (1 << i));
          p.pop();
        }
    };
    pg([], 0);
    const inv = P.map((p) => {
      const r = [];
      p.forEach((y, x) => (r[y] = x));
      return r;
    });
    // is this table the least among its images under renaming the elements?
    const idx = P.map((p, k) =>
      A.ops.map((o) =>
        o.t.map((_, i) => {
          let q = 0,
            r = i,
            w = 1;
          for (let j = 0; j < o.ar; j++) {
            q += inv[k][r % n] * w;
            w *= n;
            r = (r / n) | 0;
          }
          return q;
        }),
      ),
    );
    const least = () => {
      for (let k = 1; k < P.length; k++) {
        const p = P[k];
        let d = 0;
        for (let o = 0; o < A.ops.length && !d; o++) {
          const t = A.ops[o].t,
            x = idx[k][o];
          for (let i = 0; i < t.length; i++) {
            const g = p[t[x[i]]];
            if (g !== t[i]) {
              d = g < t[i] ? -1 : 1;
              break;
            }
          }
        }
        if (d < 0) return false;
      }
      return true;
    };
    const canonKey = () => {
      let best = null;
      for (let k = 0; k < P.length; k++) {
        const s = A.ops.map((o, oi) => o.t.map((_, i) => P[k][o.t[idx[k][oi][i]]]).join('')).join('|');
        if (best === null || s < best) best = s;
      }
      return best;
    };
    const E = eqs.map((s) => tester(A, seq(A, s)));
    const want = SORDER.filter((k) => cn[k]).map((k) => [k, cn[k] === 'y']),
      seen = new Set();
    let step = Math.floor(total * 0.6180339887);
    const gcd = (a, b) => (b ? gcd(b, a % b) : a);
    if (complete) {
      step = Math.max(1, step);
      while (gcd(step, total) !== 1) step++;
    }
    let found = 0,
      und = 0,
      cur = 0,
      i = 0,
      last = Date.now(),
      classes = 0,
      busy = false;
    const end = last + ms,
      out = [];
    const post = (done) => {
      emit({ i, total, complete, found, und, classes, out: out.splice(0), done });
    };
    const max = complete ? total : Infinity;
    for (; i < max; i++) {
      if ((busy || (i & 1023) === 0) && Date.now() - last > 150) {
        busy = false;
        post(false);
        last = Date.now();
        if (last > end) break;
      }
      if (complete) {
        let c = cur;
        for (let j = 0; j < m; j++) {
          const v = c % n;
          c = (c - v) / n;
          for (const [o, q] of cells[j]) A.ops[o].t[q] = v;
        }
        cur = (cur + step) % total;
      } else
        for (let j = 0; j < m; j++) {
          const v = (Math.random() * n) | 0;
          for (const [o, q] of cells[j]) A.ops[o].t[q] = v;
        }
      let ok = true;
      for (const e of E)
        if (!e()) {
          ok = false;
          break;
        }
      if (!ok) continue;
      if (complete) {
        if (!least()) continue;
      } else {
        const k = canonKey();
        if (seen.has(k)) continue;
        if (seen.size < 2e6) seen.add(k);
      }
      classes++;
      const B = { name: 'found', n, ops: A.ops.map((o) => ({ name: o.name, ar: o.ar, t: o.t.slice() })) };
      let un = false;
      busy = want.length > 0;
      for (const [k, y] of want) {
        let v;
        try {
          v = SCOND[k](B, cap);
        } catch (e) {
          if (!(e instanceof Cap)) throw e;
          v = null;
        }
        if (v === null || v === undefined) {
          un = true;
          continue;
        }
        if (v !== y) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
      if (un) {
        und++;
        continue;
      }
      found++;
      if (found <= 200) out.push(B);
      if (stop && found >= stop) {
        i++;
        break;
      }
    }
    post(true);
    return { v: undefined, title: 'Search', lines: [], i, total, complete, found, und, classes };
  };

  return {
    run,
    RUN,
    LOGICS,
    hints,
    atomsOf,
    show,
    solutions,
    allowed,
    theory,
    macros,
    detex,
    typed,
    searchEq: seq,
    setFinder: (f) => {
      finder = f;
    },
    setCore: (c) => {
      core = c;
    },
    sentence,
    evalF,
    leibniz,
    kindOf,
    evalT,
    cg,
    quot,
    free,
    separate,
    coproduct,
    genNames,
    relations,
    freeRel,
    congAlg,
    complexAlg,
    ordinalSum,
    relativize,
    neatReduct,
    addTerm,
    lattOf,
    iso,
    subs,
    cons,
    subAlg,
    boolDisc,
    fromAtoms,
    atomPlan,
    words: (t) => t.split('\n').map(wordsC).join('\n'),
    carry,
    withEls,
    seq,
    tester,
    tableOps,
    setAlg,
    rep2,
    bool,
    EXL,
    orders,
    lattice,
    known,
    latRed,
    boolRed,
    assocClosure,
    matrices,
    rectComm,
    setEmit: (f) => {
      emit = f;
    },
    factorPairs,
    decompose,
    subdirect,
    center,
    regularFail,
    fullyInv,
    bases,
    uniformP,
    esFail,
    epic,
    varietyOf,
    trivOf,
    interp,
    ordOps,
    superFail,
    SCOND,
    spanFail,
    withConst,
    valuations,
    part,
    setL,
    typesNear,
    idemTypes,
    setTick: (f) => {
      tick = f;
    },
    Cap,
    range,
    op,
    ev,
    mk,
    sig,
    similar,
    check,
    closure,
    term,
    infix,
    sg,
    subs,
    genset,
    subAlg,
    lab,
    cg,
    joinP,
    meetP,
    leqP,
    eqP,
    blocks,
    nbl,
    principals,
    cons,
    quot,
    isSimple,
    isSI,
    lattice,
    permLevel,
    atomType,
    conTypes,
    commutator,
    matrices,
    homs,
    iso,
    thin,
    vars,
    free,
    closureAlg,
    COND,
    cond,
    PATH,
    paths,
    idem,
    idemCM,
    idemSD,
    idemPerm,
    idemCyclic,
    cepFail,
    separate,
    siMembers,
    variety,
    amalgam,
    parseTerm,
    parseEq,
    evalT,
    holds,
    readFile,
    toUA,
    product,
    matrixPower,
    EX,
    random,
    pairsOf,
  };
}
if (typeof module !== 'undefined') module.exports = engine;
