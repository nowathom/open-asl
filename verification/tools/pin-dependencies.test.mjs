import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';

const lakefile = readFileSync(new URL('../lakefile.toml', import.meta.url), 'utf8');
const manifest = readFileSync(new URL('../lake-manifest.json', import.meta.url), 'utf8');

function check(t, change, config = lakefile) {
  const dir = mkdtempSync(join(tmpdir(), 'openasl-pins-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  mkdirSync(join(dir, 'tools'));
  const cli = join(dir, 'tools', 'pin-dependencies.mjs');
  copyFileSync(new URL('pin-dependencies.mjs', import.meta.url), cli);
  const lock = JSON.parse(manifest);
  change(lock.packages);
  writeFileSync(join(dir, 'lake-manifest.json'), JSON.stringify(lock));
  writeFileSync(join(dir, 'lakefile.toml'), config);
  return spawnSync(process.execPath, [cli, '--check'], { encoding: 'utf8' });
}

test('published pins also work with Windows line endings', t => {
  const result = check(t, () => {}, lakefile.replace(/\r?\n/g, '\r\n'));
  assert.equal(result.status, 0, result.stderr);
});

test('a later path cannot override a checked Git revision', t => {
  const result = check(t, packages => {
    packages.push({ ...packages[0], type: 'path', dir: '../local' });
  });
  assert.equal(result.status, 1);
  assert.match(result.stderr, /inconsistent Git pin/);
});

test('the language package must resolve to the TypeScript subdirectory', t => {
  const result = check(t, packages => {
    packages.find(entry => entry.name === 'typescriptLean').subDir = 'java-lean';
  });
  assert.equal(result.status, 1);
  assert.match(result.stderr, /inconsistent Git pin for typescriptLean/);
});

test('a moving branch in the configuration disagrees with a pinned manifest', t => {
  const result = check(t, () => {}, lakefile.replace(/rev = "[0-9a-f]{40}"/, 'rev = "main"'));
  assert.equal(result.status, 1);
  assert.match(result.stderr, /inconsistent Git pin/);
});
