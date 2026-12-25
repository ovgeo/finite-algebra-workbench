/* Links. The part after # may hold only letters, digits and hyphens. An example with a standard question gets a readable name;
   anything else is written as JSON, compressed, and spelled in base 36 after "w-". */
function linker(E, questions, theories) {
  const slug = (s) =>
    String(s)
      .replace(/[’']/g, '')
      .replace(/[Łł]/g, 'l')
      .replace(/×/g, 'x')
      .replace(/[+⊕]/g, ' plus ')
      .replace(/−/g, ' minus ')
      .normalize('NFKD')
      .replace(/[\u0300-\u036f]/g, '')
      .toLowerCase()
      .replace(/[^a-z0-9]+/g, '-')
      .replace(/^-|-$/g, '');
  const pure = (A) => ({
    name: A.name,
    n: A.n,
    ...(A.labels ? { labels: A.labels } : {}),
    ops: A.ops.map((o) => ({ name: o.name, ar: o.ar, t: Array.from(o.t) })),
  });
  const body = (A) => JSON.stringify([A.n, A.labels || null, A.ops.map((o) => [o.name, o.ar, Array.from(o.t).join()])]);
  let X = null;
  const examples = () => {
    if (!X) {
      X = { by: new Map(), of: new Map() };
      for (const l of Object.values(E.EXL))
        for (const [k, , , f] of l) {
          const A = pure({ ...f(), name: k }),
            s = slug(k);
          X.by.set(s, A);
          const b = body(A);
          if (!X.of.has(b)) X.of.set(b, s);
        }
    }
    return X;
  };
  const qs = new Map(questions.map(([id, label]) => [slug(label), id])),
    qn = new Map(questions.map(([id, label]) => [id, slug(label)])),
    th = new Map(Object.keys(theories).map((k) => [slug(k), k]));
  const isA = (v) => v && typeof v === 'object' && Array.isArray(v.ops) && Number.isInteger(v.n);
  const enc = (A) => {
    const s = examples().of.get(body(A));
    if (s) return { e: s };
    return {
      m: A.name,
      n: A.n,
      ...(A.labels ? { l: A.labels } : {}),
      o: A.ops.map((o) => [
        o.name,
        o.ar,
        A.n <= 36
          ? Array.from(o.t)
              .map((v) => v.toString(36))
              .join('')
          : Array.from(o.t),
      ]),
    };
  };
  const dec = (d) => {
    if (!d || typeof d !== 'object') throw new Error('No algebra.');
    if (typeof d.e === 'string') {
      const A = examples().by.get(d.e);
      if (!A) throw new Error('Unknown example.');
      return A;
    }
    const A = {
      name: String(d.m || 'untitled').slice(0, 80),
      n: d.n,
      ...(Array.isArray(d.l) && d.l.length === d.n && d.l.every((x) => typeof x === 'string')
        ? { labels: d.l.map((x) => x.slice(0, 40)) }
        : {}),
      ops: (Array.isArray(d.o) ? d.o : []).map(([name, ar, t]) => ({
        name: String(name).slice(0, 20),
        ar,
        t: typeof t === 'string' ? [...t].map((c) => parseInt(c, 36)) : Array.isArray(t) ? t : [],
      })),
    };
    if (
      !(Number.isInteger(A.n) && A.n >= 1 && A.n <= 400) ||
      A.ops.some((o) => !Number.isInteger(o.ar) || o.ar < 0 || o.ar > 6)
    )
      throw new Error('Not an algebra.');
    const e = E.check(A);
    if (e) throw new Error(e);
    return A;
  };
  const walk = (v, f) =>
    v && typeof v === 'object'
      ? (f(v) ??
        (Array.isArray(v)
          ? v.map((x) => walk(x, f))
          : Object.fromEntries(Object.entries(v).map(([k, x]) => [k, walk(x, f)]))))
      : v;
  const squeeze = async (bytes, S) =>
    new Uint8Array(await new Response(new Blob([bytes]).stream().pipeThrough(new S('deflate-raw'))).arrayBuffer());
  const spell = (b) => {
    let h = '1';
    for (const x of b) h += x.toString(16).padStart(2, '0');
    return BigInt('0x' + h).toString(36);
  };
  const read = (s) => {
    let n = 0n;
    for (let i = 0; i < s.length; i += 9) {
      const c = s.slice(i, i + 9);
      n = n * 36n ** BigInt(c.length) + BigInt(parseInt(c, 36));
    }
    const h = n.toString(16).slice(1),
      b = new Uint8Array(h.length >> 1);
    for (let i = 0; i < b.length; i++) b[i] = parseInt(h.substr(2 * i, 2), 16);
    return b;
  };
  // three check bytes, so that a link with a wrong or missing character is refused and never read as another algebra
  const sum = (b) => {
    let h = 2166136261;
    for (const x of b) h = Math.imul(h ^ x, 16777619);
    h ^= h >>> 13;
    h = Math.imul(h, 1540483477);
    h ^= h >>> 15;
    return [h & 255, (h >>> 8) & 255, (h >>> 16) & 255];
  };
  // q: {A?, t, T, p, i?} for a question to 𝔄, {ax, goal | rel, ms, th} for one about axioms
  async function pack(q) {
    if (q.ax !== undefined) {
      const T = theories[q.th];
      if (T && q.goal !== undefined && T[0] === q.ax && T[1] === q.goal) return 'theory-' + slug(q.th);
    } else {
      const e = enc(q.A).e;
      if (e) {
        if (!q.t) return e;
        if (q.i && qn.has(q.i) && q.std) return e + '-' + qn.get(q.i);
      }
    }
    const { std, ...r } = q,
      raw = new TextEncoder().encode(JSON.stringify(walk(r, (v) => (isA(v) ? { $: enc(v) } : undefined))));
    let z = null;
    if (typeof CompressionStream !== 'undefined')
      try {
        z = await squeeze(raw, CompressionStream);
      } catch {}
    const sq = z && z.length < raw.length;
    return 'w-' + (sq ? 'z' : 'r') + spell([...sum(raw), ...(sq ? z : raw)]);
  }
  async function unpack(h) {
    h = h.trim().toLowerCase();
    if (!/^[a-z0-9-]{1,60000}$/.test(h)) return null;
    if (h.startsWith('theory-') && th.has(h.slice(7))) {
      const k = th.get(h.slice(7));
      return { ax: theories[k][0], goal: theories[k][1], th: k };
    }
    if (/^w-[zr][a-z0-9]+$/.test(h)) {
      const w = read(h.slice(3));
      let b = w.slice(3);
      if (h[2] === 'z') {
        if (typeof DecompressionStream === 'undefined') throw new Error('This browser is too old to read this link.');
        b = await squeeze(b, DecompressionStream);
      }
      if (sum(b).some((x, i) => x !== w[i])) return null;
      const q = walk(JSON.parse(new TextDecoder().decode(b)), (v) => (v.$ ? dec(v.$) : undefined));
      if (!q || typeof q !== 'object') return null;
      if (typeof q.ax === 'string')
        return {
          ax: q.ax,
          ...(typeof q.goal === 'string' ? { goal: q.goal } : { rel: String(q.rel ?? '') }),
          ms: +q.ms || 30000,
          th: typeof q.th === 'string' && theories[q.th] ? q.th : '',
        };
      if (!isA(q.A)) return null;
      return q;
    }
    for (const [s, A] of examples().by) {
      if (h === s) return { A };
      if (h.startsWith(s + '-') && qs.has(h.slice(s.length + 1))) return { A, i: qs.get(h.slice(s.length + 1)) };
    }
    return null;
  }
  return { pack, unpack, slug, body, examples };
}
if (typeof module !== 'undefined') module.exports = linker;
