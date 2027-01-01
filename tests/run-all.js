// Runs every test: node tests/run-all.js
const { spawnSync } = require('child_process');
const path = require('path');
const tests = [
  'known-counts.js',
  'prover.js',
  'constructions.js',
  'relations.js',
  'book-results.js',
  'examples.js',
  'notation.js',
  'boolean-search.js',
  'functions.js',
  'conditions.js',
  'tables.js',
  'monotone.js',
  'typesetting.js',
  'theories.js',
  'suggestions.js',
  'affine.js',
  'glossary.js',
  'local-deduction.js',
  'known-results.js',
  'links.js',
];
let failed = 0;
for (const t of tests) {
  const start = Date.now();
  const r = spawnSync(process.execPath, [path.join(__dirname, t)], { encoding: 'utf8', maxBuffer: 1e8 });
  const ok =
    r.status === 0 && /(problems|bad) 0\b|\b0 problems/.test(r.stdout) && !/(problems|bad) [1-9]/.test(r.stdout);
  if (!ok) failed++;
  console.log(`${ok ? 'ok    ' : 'FAILED'}  ${t}  ${((Date.now() - start) / 1000).toFixed(1)} s`);
  if (!ok) console.log(r.stdout + r.stderr);
}
process.exit(failed ? 1 : 0);
