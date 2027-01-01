// The page itself in a real browser: every button and form is used once and the answer it shows is compared with a known one.
// It needs Playwright and Chrome, so it is not part of run-all.js. The README says how to run it.
const fs = require('fs'),
  http = require('http'),
  path = require('path');
const root = path.join(__dirname, '..');
let chromium;
try {
  ({ chromium } = require('playwright-core'));
} catch {
  try {
    ({ chromium } = require('playwright'));
  } catch {
    console.log('Playwright is missing. Install it with: npm install --no-save playwright-core');
    process.exit(1);
  }
}

/* ---------- tools ---------- */
const until = async (get, good, what) => {
  const end = Date.now() + 30000;
  let v;
  for (;;) {
    v = await get();
    if (typeof good === 'function' ? good(v) : good.test(v)) return v;
    if (Date.now() > end) throw new Error(`${what}: expected ${good}, found ${JSON.stringify(v).slice(0, 400)}`);
    await new Promise((r) => setTimeout(r, 50));
  }
};
const text = (p, s) =>
  p
    .locator(s)
    .first()
    .innerText()
    .then((t) => t.replace(/\s+/g, ' ').trim());
const shows = (p, s, good) => until(() => text(p, s), good, s);
const value = (p, s, good) => until(() => p.inputValue(s), good, s);
// the newest result, once it is finished
const result = (p, good) =>
  until(
    () =>
      p.evaluate(() => {
        const a = document.querySelector('#g-res article');
        return !a || a.querySelector('[data-x=stop]') ? '' : a.innerText.replace(/\s+/g, ' ').trim();
      }),
    good,
    'newest result',
  );
const unfold = (p, id) => p.evaluate((i) => (document.getElementById(i).open = true), id);
const pick = (p, label) =>
  p.evaluate((l) => {
    const s = document.getElementById('g-lib'),
      o = [...s.options].find((x) => x.text.startsWith(l));
    if (!o) throw new Error('not in the list: ' + l);
    s.value = o.value;
    s.dispatchEvent(new Event('change'));
  }, label);
const current = (p, good) =>
  until(() => p.evaluate(() => document.querySelector('#g-lib').selectedOptions[0].text), good, 'open algebra');
const count = (p, s, n) =>
  until(
    () => p.locator(s).count(),
    (x) => x === n,
    `number of ${s} should be ${n}`,
  );
const make = async (p, name, n, ops) => {
  await p.click('#g-new');
  await p.click('#n-mode [data-m=n]');
  await p.fill('#n-name', name);
  await p.fill('#n-n', String(n));
  await p.fill('#n-ops', ops);
  await p.click('#n-form .go');
};
const Z = (n) => `x * y = (x + y) mod ${n}`;

/* ---------- tests ---------- */
const tests = {
  async 'start, examples and removing an algebra'(p) {
    await current(p, /^S4, fork \(8\)$/);
    await result(p, /^Subvarieties of V\(𝔄\).* 4 subvarieties/);
    await p.click('#g-ex');
    await p.click('#x-g [data-g=Lattices]');
    await p.locator('#x-l button', { hasText: /^M3/ }).first().click();
    await current(p, /^M₃ \(5\)$/);
    await shows(p, '#g-info', /5 elements.*Simple yes/);
    await count(p, '#g-lib option', 5);
    await p.click('#g-del');
    await count(p, '#g-lib option', 4);
  },
  async 'a new algebra from a formula, its tables and lattices'(p) {
    await make(p, 'Z4', 4, Z(4));
    await current(p, /^Z4 \(4\)$/);
    // the cyclic group of order 4: a chain of 3 subgroups, and a chain of 3 congruences; the empty set is a subuniverse too
    await shows(p, '#g-info', /4 elements; operations \* \(2\).*Automorphisms 2 .*Simple no/);
    await p.click('#g-tabs [data-p=con]');
    await shows(p, '#g-panel', /3 congruences/);
    await p.locator('#g-panel g[data-i]').nth(1).click();
    await p.locator('#g-panel [data-a=quot]').click();
    await current(p, /^Z4 quotient \(2\)$/);
    await pick(p, 'Z4 (4)');
    await p.click('#g-tabs [data-p=sub]');
    await shows(p, '#g-panel', /4 subuniverses/);
    await p.click('#g-tabs [data-p=table]');
    const cell = () => text(p, '#g-panel [data-c="5"]');
    await until(cell, /^2$/, '1 * 1');
    await p.click('#g-panel [data-c="5"]');
    await p.click('#g-vals [data-y="0"]');
    await until(cell, /^0$/, '1 * 1 after the change');
    await p.click('#g-undo');
    await until(cell, /^2$/, '1 * 1 after Undo');
    await p.click('#g-tabs [data-p=dia]');
    await until(
      () => p.locator('#g-panel svg').count(),
      (n) => n > 0,
      'diagram',
    );
  },
  async 'a wrong formula is refused'(p) {
    await make(p, 'bad', 3, 'x * y = (x +');
    await shows(p, '#n-msg', /./);
    await count(p, '#g-lib option', 4);
  },
  async 'from atoms: every way to fill in the rest'(p) {
    await p.click('#g-new');
    await p.click('#n-mode [data-m=a]');
    await p.selectOption('#a-pre', 'Closure operator');
    // 9 of the 61 closure operators on 3 points send a to ab
    await p.click('#a-form .go');
    await shows(p, '#a-stat', /^9 ways to fill in the rest/);
    await count(p, '#a-hits button', 9);
    await p.locator('#a-hits button').first().click();
    await current(p, /^From atoms \(8\)$/);
    await result(p, /^Do the conditions hold/);
    await p.click('#g-new');
    await p.fill('#a-at', 'ab');
    await p.fill('#a-ops', 'f(a) = b\nf(a) = a');
    await p.click('#a-form .go');
    await shows(p, '#a-msg', /two different values/);
    // far too many functions to list, so that there is something to stop
    await p.fill('#a-at', 'abcde');
    await p.fill('#a-ops', 'f(f(x)) = x');
    await p.click('#a-form .go');
    await p.click('#a-stop');
    await shows(p, '#a-stat', /^Stopped/);
  },
  async 'from relations'(p) {
    await p.click('#g-new');
    await p.click('#n-mode [data-m=r]');
    await p.click('#r-form .go');
    // a 3-cycle on 3 points: the relation, its converse and the diagonal partition the 9 pairs
    await current(p, /\(8\)$/);
    await result(p, /representable by construction.*\{00, 11, 22\}.*\{01, 12, 20\}.*\{02, 10, 21\}/);
  },
  async 'from axioms: the two groups of order 4'(p) {
    await p.click('#g-new');
    await p.click('#n-mode [data-m=y]');
    await p.selectOption('#y-pre', 'Groups');
    await p.selectOption('#y-n', '4');
    await p.click('#y-form .go');
    await shows(p, '#s-stat', /^Complete: 2 isomorphism types/);
    await p.locator('#s-hits button').first().click();
    await current(p, /^Search result.* \(4\)$/);
    await p.click('#g-new');
    await p.click('#y-gen');
    await value(p, '#h-ax', /x/);
  },
  async 'save, copy, open and links'(p) {
    await p.click('#g-save');
    const ua = await value(p, '#s-text', /<algName>S4, fork</),
      url = await value(p, '#k-url', /#/);
    await p.click('#k-copy');
    await shows(p, '#k-copy', /^Copied/);
    await p.click('#s-copy');
    await shows(p, '#s-msg', /^Copied/);
    const [d] = await Promise.all([p.waitForEvent('download'), p.click('#s-dl')]);
    if (fs.readFileSync(await d.path(), 'utf8') !== ua) throw new Error('the saved file differs from the text shown');
    await p.click('#g-open');
    await p.fill('#o-text', ua.replace('S4, fork', 'reopened'));
    await p.click('#o-paste');
    await current(p, /^reopened \(8\)$/);
    await p.click('#g-open');
    await p.setInputFiles('#o-file', {
      name: 'x.ua',
      mimeType: 'text/xml',
      buffer: Buffer.from(ua.replace('S4, fork', 'from file')),
    });
    await current(p, /^from file \(8\)$/);
    await p.click('#g-open');
    await p.fill('#o-text', 'nothing useful');
    await p.click('#o-paste');
    await shows(p, '#o-msg', /./);
    // a link to an answer, opened in a page with nothing saved
    await make(p, 'linked', 3, Z(3));
    await p.fill('#ask-q', 'x*y = y*x');
    await p.press('#ask-q', 'Enter');
    await result(p, /^x ?\* ?y = y ?\* ?x yes/);
    await p.locator('#g-res [data-x=link]').first().click();
    const link = await p.locator('#g-res .lk input').first().inputValue(),
      q = await p.browser.newContext().then((c) => c.newPage());
    for (const [u, name, r] of [
      [link, /^linked \(3\)$/, /^x ?\* ?y = y ?\* ?x yes/],
      [url, /^S4, fork \(8\)$/, null],
    ]) {
      await q.goto('about:blank');
      await q.goto(u);
      await current(q, name);
      if (r) await result(q, r);
    }
    await q.context().close();
  },
  async 'what was entered is still there after a reload'(p) {
    await make(p, 'kept', 3, Z(3));
    await p.fill('#ask-q', 'x*x = x');
    await p.press('#ask-q', 'Enter');
    await result(p, /^x ?\* ?x = x no/);
    await p.reload();
    await current(p, /^kept \(3\)$/);
    await result(p, /^x ?\* ?x = x no/);
  },
  async 'LaTeX export'(p) {
    await result(p, /subvarieties/);
    await p.click('#g-tex');
    for (const [k, r] of [
      ['tables', /\\begin\{array\}/],
      ['dia', /\\begin\{tikzpicture\}/],
      ['con', /\\begin\{tikzpicture\}/],
      ['sub', /\\begin\{tikzpicture\}/],
      ['facts', /\\begin\{tabular\}/],
      ['results', /\\paragraph\{Subvarieties/],
    ]) {
      await p.selectOption('#t-what', k);
      await value(p, '#t-text', r);
    }
    await p.click('#t-copy');
    await shows(p, '#t-msg', /^Copied/);
    const [d] = await Promise.all([p.waitForEvent('download'), p.click('#t-dl')]);
    if (d.suggestedFilename() !== 'workbench.tex') throw new Error('file name ' + d.suggestedFilename());
  },
  async 'questions about N₅'(p) {
    await pick(p, 'N₅');
    for (const [q, r] of [
      ['x \\wedge y = y \\wedge x', /^x ∧ y = y ∧ x yes/],
      ['x∧(y∨z) = (x∧y)∨(x∧z)', / no .*At x = /],
      ['amalgamation', /^CEP and AP of V\(𝔄\)/],
    ]) {
      await p.fill('#ask-q', q);
      await p.press('#ask-q', 'Enter');
      await result(p, r);
    }
    // the suggestions come back when the box is empty
    await p.fill('#ask-q', '');
    await p.locator('#g-sug button').first().click();
    await result(p, /^(?!CEP and AP)./);
    await p.click('#g-all');
    // every lattice is congruence distributive, and N₅ is subdirectly irreducible but not simple
    await result(p, /^Full profile.*Congruence distributive yes/);
    await p.locator('#g-res [data-x=del]').first().click();
    await p.click('#g-clear');
    await count(p, '#g-res article', 0);
  },
  async 'definitions open and close'(p) {
    await p.locator('#g-info button.df').first().click();
    await shows(p, '#df', /generat/i);
    await p.keyboard.press('Escape');
    await until(
      () => p.locator('#df').isVisible(),
      (v) => !v,
      'definition closed',
    );
  },
  async 'classical logic'(p) {
    await unfold(p, 'f-logic');
    await p.selectOption('#l-known', { label: 'Classical propositional logic' });
    await p.click('#l-run');
    await result(p, /^The logic of 𝔄.*Deduction theorem yes.*Post complete yes.*Structurally complete yes/);
    for (const [q, r] of [
      ['p, p→q ⊨ q', /⊨ q yes/],
      ['q, p→q ⊨ p', /⊨ p no/],
    ]) {
      await p.fill('#l-q', q);
      await p.click('#l-form .go');
      await result(p, r);
    }
    await p.click('#l-leib');
    await result(p, /^Leibniz congruence/);
    await p.click('#l-sc');
    await result(p, /^Structurally complete yes/);
    await p.fill('#l-eq', 'x = 0');
    await p.click('#l-eqf button');
    await p.click('#l-leib');
    await result(p, /^Leibniz congruence of D = \{0\}/);
    await p.evaluate(() => (document.getElementById('l-ip').open = true));
    await p.fill('#l-own', 'x ∧ z');
    await p.click('#l-run');
    await shows(p, '#l-om', /only the variables x and y/);
  },
  async 'theories and Lindenbaum algebras'(p) {
    await unfold(p, 'f-logic');
    await p.selectOption('#l-known', { label: 'Classical propositional logic' });
    await unfold(p, 'f-mean');
    await p.fill('#me-src', 'p → q');
    await p.click('#me-form .go');
    // 3 of the 4 valuations make p → q true, so there are 2³ classes of formulas
    await result(p, /^Lindenbaum algebra.*3 of the 4 valuations.*has 8 elements/);
    await p.click('#me-back .go');
    await result(p, /^A theory for/);
    await p.fill('#me-t', 'p, p → q ⊨ q');
    await p.click('#me-tr .go');
    await result(p, /^Translation of.*Both hold/);
  },
  async 'proofs, counterexamples, generators and relations'(p) {
    await unfold(p, 'f-theory');
    await p.selectOption('#h-pre', 'Groups');
    await p.fill('#h-goal', '(x·y)^-1 = y^-1·x^-1');
    await p.click('#h-form .go');
    await result(p, / yes .*separate checker/);
    await p.fill('#h-goal', 'x·y = y·x');
    await p.click('#h-form .go');
    // either S₃ or a finished rewriting system refutes it, whichever comes first
    await result(p, /^x·y = y·x no .*It does not follow/);
    await p.fill('#h-rel', 'a·a = e\nb·(b·b) = e\n(a·b)·(a·b) = e');
    await p.click('#p-form .go');
    await result(p, /^Generators and relations.*has 6 elements/);
  },
  async 'search: the semigroups with 3 elements'(p) {
    await unfold(p, 'f-search');
    await p.selectOption('#s-pre', 'Semigroups');
    await p.selectOption('#s-n', '3');
    await p.evaluate(() =>
      document.querySelectorAll('#s-conds select').forEach((s) => {
        s.value = '';
        s.dispatchEvent(new Event('change', { bubbles: true }));
      }),
    );
    await p.click('#s-run');
    await shows(p, '#s-stat', /^Complete: 24 isomorphism types/); // OEIS A027851
    await count(p, '#s-hits button', 24);
    await p.selectOption('#s-pre', '');
    await p.selectOption('#s-n', '6');
    await p.fill('#s-ops', '*/2');
    await p.fill('#s-eq', 'x*x = x');
    await p.click('#s-run');
    await p.click('#s-halt');
    await until(
      () => p.locator('#s-run').isEnabled(),
      (v) => v,
      'search stopped',
    );
  },
  async 'amalgams, pushouts and coproducts'(p) {
    await unfold(p, 'f-amalg');
    await p.click('#v-run');
    await result(p, /^Amalgam in V\(𝔄\) Amalgam yes/);
    await p.click('#v-push');
    await result(p, /^Pushout in V\(𝔄\)/);
    await p.click('#v-cop');
    await result(p, /^Coproduct in V\(𝔄\)/);
  },
  async 'building algebras'(p) {
    await unfold(p, 'f-build');
    for (const [b, r] of [
      ['b-prod', /\(25\)$/],
      ['b-pow', /\(25\)$/],
      ['b-mat', /\(25\)$/],
      ['b-sum', /\(10\)$/],
      ['b-cm', /\(32\)$/],
      ['b-rand', /^random 4.* \(4\)$/],
    ]) {
      await pick(p, 'N₅ (5)');
      await p.click('#' + b);
      await current(p, r);
    }
    await pick(p, 'N₅ (5)');
    await p.fill('#tm', 'd(x,y) = x∧(x∨y)');
    await p.click('#b-term');
    await shows(p, '#g-info', /d \(2\)/);
    await p.fill('#red', 'd');
    await p.click('#b-red');
    await shows(p, '#g-info', /5 elements; operations d \(2\)/);
    await pick(p, 'S4, fork');
    await p.selectOption('#b-el', { index: 1 });
    await p.click('#b-rl');
    await current(p, /^(?!S4, fork \(8\)$)/);
    await p.click('#g-new');
    await p.click('#n-mode [data-m=a]');
    await p.selectOption('#a-pre', 'Cylindric, n = 3 (equality patterns)');
    await p.click('#a-form .go');
    await current(p, /\(32\)$/);
    await p.click('#b-nr');
    await shows(p, '#g-info', /operations (?!.*c2)/);
  },
  async 'generated subalgebras and homomorphisms'(p) {
    await make(p, 'Z6', 6, Z(6));
    await unfold(p, 'f-elem');
    await p.fill('#ge', '2');
    await p.click('#ge-form .go');
    await result(p, /^Sg\(2\).*\{0, 2, 4\}/);
    await p.fill('#ge', '(0, 3)');
    await p.click('#ge-form .go');
    await result(p, /^Θ\(\(0, 3\)\).*\{0, 3\} \{1, 4\} \{2, 5\}/);
    // x ↦ 5x is the only map with 1 ↦ 5
    await p.fill('#m-v', 'h(1) = 5');
    await p.click('#m-form .go');
    await result(p, /^Homomorphism.* yes .*2 ↦ 4/);
    await p.fill('#sp', '1 2');
    await p.click('#sp-form .go');
    // (1, 2) has order 6 in the square
    await result(p, /^Subalgebra of 𝔄.*6 elements/);
  },
  async 'free algebras with defining relations'(p) {
    await p.click('#g-ex');
    await p.click('#x-g [data-g="Groups, rings"]');
    await p.locator('#x-l button', { hasText: /^D4/ }).first().click();
    await current(p, /^D₄ \(8\)$/);
    await p.fill('#ask-q', 'defining relations');
    await p.press('#ask-q', 'Enter');
    await until(
      () => p.evaluate(() => document.activeElement.id),
      (v) => v === 'fr-s',
      'the form is open',
    );
    await p.fill('#fr-s', 'x = r');
    await p.click('#fr-form .go');
    await shows(p, '#fr-msg', /only the generators x, y/);
    await p.fill('#fr-s', 'x \\cdot x = y \\cdot y\nx·y·x = y');
    await p.click('#fr-form .go');
    // the quaternion group is in V(D₄) and not in SP(D₄)
    await result(p, /28 of the 64 .*with 4 and 8 elements.*For SP\(𝔄\): 4 elements.*For V\(𝔄\): 8 elements/);
    await p.locator('#g-res [data-x=link]').first().click();
    const link = await p.locator('#g-res .lk input').first().inputValue(),
      q = await p.browser.newContext().then((c) => c.newPage());
    await q.goto(link);
    await result(q, /28 of the 64 .*with 4 and 8 elements/);
    await q.context().close();
    await p.reload();
    await result(p, /with 4 and 8 elements/);
    await p.locator('#g-res [data-row="1"] summary').click();
    await p.locator('#g-res [data-row="1"] [data-x=open]').click();
    await current(p, /^F\(x, y\) D₄ with relations, for V \(8\)$/);
    await p.fill('#ask-q', 'Free algebra on k generators');
    await p.press('#ask-q', 'Enter');
    await result(p, /^Free algebra on 2 generators in V\(𝔄\) .*32 elements/);
    await pick(p, 'N₅');
    await p.locator('#g-res [data-x=rel]').first().click();
    await current(p, /^F\(x, y\) D₄ with relations, for V \(8\)$/);
    await value(p, '#fr-k', /^2$/);
    await pick(p, 'N₅');
    await p.selectOption('#fr-k', { label: 'x, y, z' });
    await p.fill('#fr-s', 'x ≤ y');
    await p.click('#fr-form .go');
    await result(p, /65 of the 125 .*The algebra has 9 elements.*the same algebra/);
  },
  async 'every published result, checked on the page'(p) {
    await unfold(p, 'f-known');
    await p.click('#kn-all');
    await until(
      () => p.locator('#kn-all').isEnabled(),
      (v) => v,
      'all checked',
    );
    const n = Object.values(require('../known.js')(require('../engine.js')())).reduce((s, [, l]) => s + l.length, 0),
      t = await text(p, '#kn-l'),
      ok = (t.match(/agrees/g) || []).length;
    if (ok !== n) throw new Error(`${ok} of ${n} agree`);
  },
  async 'the links to the sections'(p) {
    for (const b of await p.locator('#jump button').all()) {
      await b.click();
      const id = await b.getAttribute('data-j');
      await until(
        () =>
          p.evaluate((i) => {
            const y = document.getElementById(i).getBoundingClientRect();
            return y.top < innerHeight && y.bottom > 0;
          }, id),
        (v) => v,
        'visible: ' + id,
      );
    }
  },
};

/* ---------- running them ---------- */
const TYPE = { '.html': 'text/html', '.js': 'text/javascript', '.woff2': 'font/woff2' };
const server = http.createServer((q, r) => {
  const f = path.join(root, decodeURIComponent(q.url.split('?')[0]).replace(/\/$/, '/index.html'));
  if (!f.startsWith(root + path.sep) || !fs.existsSync(f)) return r.writeHead(404).end();
  r.writeHead(200, { 'content-type': TYPE[path.extname(f)] || 'text/plain' });
  r.end(fs.readFileSync(f));
});
(async () => {
  let bad = 0,
    n = 0;
  // a button or form that no test uses is reported, so that new ones get a test
  const html = fs.readFileSync(path.join(root, 'index.html'), 'utf8'),
    me = fs.readFileSync(__filename, 'utf8');
  for (const [, id] of html.matchAll(/<(?:button|form)\b[^>]*? id="([^"]+)"/g))
    if (id !== 'qb' && !new RegExp(`['#]${id}\\b(?!-)`).test(me)) {
      bad++;
      console.log('***', `no test uses #${id}`);
    }
  await new Promise((r) => server.listen(0, '127.0.0.1', r));
  const home = `http://127.0.0.1:${server.address().port}/`;
  // Chrome if it is installed, otherwise the browser that comes with Playwright
  const browser = await chromium.launch({ channel: 'chrome' }).catch(() => chromium.launch());
  const only = process.argv[2],
    left = Object.entries(tests).filter(([k]) => !only || k.includes(only));
  const work = async () => {
    for (let t; (t = left.shift());) {
      const [name, f] = t,
        start = Date.now(),
        context = await browser.newContext({ permissions: ['clipboard-read', 'clipboard-write'] }),
        p = await context.newPage(),
        wrong = [];
      n++;
      p.browser = browser;
      p.setDefaultTimeout(20000);
      p.on('pageerror', (e) => wrong.push('error on the page: ' + e.message));
      p.on('console', (m) => m.type() === 'error' && wrong.push('in the console: ' + m.text()));
      p.on(
        'request',
        (r) =>
          /^(blob|data|about):/.test(r.url()) ||
          r.url().startsWith(home) ||
          wrong.push('request to another site: ' + r.url()),
      );
      try {
        await p.goto(home);
        await f(p);
      } catch (e) {
        wrong.push(e.message);
      }
      await context.close();
      if (wrong.length) bad++;
      console.log(
        wrong.length ? '***' : 'ok ',
        name,
        `${((Date.now() - start) / 1000).toFixed(1)} s`,
        ...wrong.map((w) => '\n    ' + w),
      );
    }
  };
  await Promise.all([work(), work(), work()]);
  await browser.close();
  server.close();
  console.log('page: tests', n, 'bad', bad);
  process.exitCode = bad || !n ? 1 : 0;
})();
