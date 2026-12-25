#!/usr/bin/env node
// Guards the promise the README makes: one page, no libraries, no build step.
// Fails when index.html points at a local file that is not in the repository,
// or when a JavaScript file no longer parses.
import { readFileSync, existsSync, readdirSync, statSync } from 'node:fs';
import { join } from 'node:path';
import { execFileSync } from 'node:child_process';

const root = process.cwd();
const problems = [];

const html = readFileSync(join(root, 'index.html'), 'utf8');
const references = [...html.matchAll(/(?:src|href)\s*=\s*"([^"]+)"/g)].map((match) => match[1]);
const local = references.filter(
  (ref) => !/^(https?:)?\/\//.test(ref) && !ref.startsWith('#') && !ref.startsWith('data:') && !ref.startsWith('mailto:'),
);

for (const ref of local) {
  const file = ref.split('?')[0].split('#')[0];
  if (!existsSync(join(root, file))) {
    problems.push(`index.html references a file that is not in the repository: ${file}`);
  }
}

function check(dir) {
  for (const name of readdirSync(dir)) {
    if (name === 'node_modules' || name.startsWith('.')) continue;
    const full = join(dir, name);
    if (statSync(full).isDirectory()) {
      check(full);
      continue;
    }
    if (!name.endsWith('.js') && !name.endsWith('.mjs')) continue;
    try {
      execFileSync(process.execPath, ['--check', full], { stdio: 'pipe' });
    } catch (error) {
      const first = String(error.stderr ?? error.message).trim().split('\n')[0];
      problems.push(`${full.slice(root.length + 1)} does not parse: ${first}`);
    }
  }
}

check(root);

if (problems.length > 0) {
  console.error(problems.join('\n'));
  process.exit(1);
}

console.log(`OK: ${local.length} local assets present, every JavaScript file parses.`);
