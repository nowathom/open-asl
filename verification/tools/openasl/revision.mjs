import { createHash } from 'node:crypto';
import { readFileSync, readdirSync } from 'node:fs';
import { resolve } from 'node:path';

// Identify the three local packages even for a git archive without .git.
// Checkout line endings do not affect the source identity.
export function packageDigest(root) {
  const hash = createHash('sha256');
  for (const pkg of ['engine', 'rules', 'content']) {
    const base = `packages/${pkg}/`;
    const files = readdirSync(resolve(root, base, 'src'), {recursive:true,withFileTypes:true});
    const names = files.filter(e => e.isFile()).map(e => {
      const file = resolve(e.parentPath, e.name);
      return file.slice(resolve(root).length + 1).replaceAll('\\', '/');
    });
    for (const path of [base + 'package.json', ...names.sort()]) {
      const body = readFileSync(resolve(root, path),'utf8').replaceAll('\r\n','\n');
      hash.update(JSON.stringify([path,body]) + '\n');
    }
  }
  return hash.digest('hex');
}
