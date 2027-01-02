import { execFileSync } from 'node:child_process';
import { readFileSync, writeFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';

const root = new URL('../', import.meta.url);
const lakefile = new URL('lakefile.toml', root);
const manifest = new URL('lake-manifest.json', root);
const original = readFileSync(lakefile, 'utf8');
const previous = readFileSync(manifest, 'utf8');
const dependencies = [
  { name: 'typescriptLean', url: 'https://github.com/BioDisCo/language-semantics.git', subDir: 'typescript-lean' },
  { name: 'squadLeaderReferee', url: 'https://github.com/nowathom/squad-leader-referee.git' },
];

function requirement(config, name) {
  const marker = `[[require]]\nname = "${name}"\n`;
  const matches = config.split(/\n(?=\[\[)/).filter(block => block.startsWith(marker));
  if (matches.length !== 1) throw new Error(`Expected one ${name} declaration`);
  return matches[0].trimEnd();
}

function check(config, lock) {
  const { packages } = JSON.parse(lock);
  for (const { name, url, subDir } of dependencies) {
    // Lake inserts packages by name, so a later duplicate would override an earlier pin.
    const matches = packages.filter(p => p.name === name);
    const [entry] = matches;
    if (matches.length !== 1 || entry.type !== 'git' || entry.url !== url ||
        (entry.subDir ?? undefined) !== subDir || entry.configFile !== 'lakefile.toml' ||
        !/^[0-9a-f]{40}$/.test(entry.rev) || entry.rev !== entry.inputRev ||
        requirement(config, name) !== declaration(name, url, subDir, entry.rev)) {
      throw new Error(`Missing or inconsistent Git pin for ${name}. See verification/README.md.`);
    }
  }
}

function declaration(name, url, subDir, rev) {
  const lines = ['[[require]]', `name = "${name}"`, `git = "${url}"`, `rev = "${rev}"`];
  if (subDir) lines.push(`subDir = "${subDir}"`);
  return lines.join('\n');
}

function pin(revisions) {
  if (revisions.length !== 2 || !revisions.every(rev => /^[0-9a-f]{40}$/.test(rev))) {
    throw new Error('Expected two full published commit IDs in order, language-semantics then squad-leader-referee');
  }
  let config = original.replaceAll('\r\n', '\n');
  for (const [i, { name, url, subDir }] of dependencies.entries()) {
    config = config.replace(requirement(config, name), declaration(name, url, subDir, revisions[i]));
  }
  try {
    writeFileSync(lakefile, config);
    execFileSync('lake', ['--keep-toolchain', 'update'], { cwd: fileURLToPath(root), stdio: 'inherit' });
    check(config, readFileSync(manifest, 'utf8'));
  } catch (error) {
    writeFileSync(lakefile, original);
    writeFileSync(manifest, previous);
    throw error;
  }
}

const args = process.argv.slice(2);
try {
  if (args.length === 1 && args[0] === '--check') check(original.replaceAll('\r\n', '\n'), previous);
  else pin(args);
} catch (error) {
  console.error(error.message);
  process.exitCode = 1;
}
