import { readFileSync } from 'node:fs';
import { dirname, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const project = resolve(dirname(fileURLToPath(import.meta.url)), '../../..');
// An undeclared relative import would let Lake reuse stale proof objects.
// The configuration uses one needs list and a literal table per input.
const lake = readFileSync(resolve(project, 'lakefile.toml'), 'utf8');
const lib = lake.split('[[lean_lib]]').find(block => /^name = "Refinement"$/m.test(block));
if (!lib) throw new Error('Missing Refinement library in lakefile.toml');
const needs = new Set(JSON.parse(lib.match(/^needs = (\[[^\]]*\])/m)[1]));
const inputs = new Set();
for (const block of lake.split('[[input_file]]').slice(1)) {
  const name = block.match(/^name = "([^"]+)"$/m)?.[1];
  const path = block.match(/^path = "\.\.\/(packages\/[^"]+\.ts)"$/m)?.[1];
  if (path && needs.has(name)) inputs.add(path);
}

function check(file) {
  if (!inputs.has(file)) throw new Error('Declare the Refinement input in lakefile.toml: ' + file);
}

export default function selectors({ ts, key, reject, tree, term, literal }) {
  // A pair of leader callbacks is registered by a literal for-of loop.
  // Only substitute the loop variable in the ID and the query name.
  function loopQuery(call, items, id) {
    const statement = call.parent;
    const loop = statement.parent;
    if (!ts.isExpressionStatement(statement) || !ts.isForOfStatement(loop) ||
        loop.statement !== statement || !ts.isVariableDeclarationList(loop.initializer) ||
        loop.initializer.declarations.length !== 1 || !(loop.initializer.flags & ts.NodeFlags.Const)) return;
    const variable = loop.initializer.declarations[0].name;
    if (!ts.isIdentifier(variable) || variable.text !== 'query') return;
    const values = ts.isAsExpression(loop.expression) ? loop.expression.expression : loop.expression;
    if (!ts.isArrayLiteralExpression(values) || !values.elements.every(ts.isStringLiteral)) return;
    const template = items.find(p => ts.isPropertyAssignment(p) && key(p.name) === 'id')?.initializer;
    if (!template || !ts.isTemplateExpression(template) || template.templateSpans.length !== 1) return;
    const span = template.templateSpans[0];
    if (!ts.isIdentifier(span.expression) || span.expression.text !== variable.text) return;
    const choices = values.elements.filter(s => template.head.text + s.text + span.literal.text === id);
    if (!choices.length) return;
    if (choices.length !== 1) reject(call, 'ambiguous repeated hook');
    return choices[0];
  }

  function select(source, selector) {
    const found = [];
    let repeatedQuery;
    if (selector.startsWith('procedure:')) {
      const name = selector.slice('procedure:'.length);
      function procedure(n) {
        if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) &&
            n.expression.name.text === 'procedure' && n.arguments.length === 2 &&
            n.arguments[0].getText() === name) found.push(n.arguments[1]);
        ts.forEachChild(n, procedure);
      }
      procedure(source);
    } else if (selector.startsWith('contribution:') || selector.startsWith('action:') || selector.startsWith('hook:')) {
      const action = selector.startsWith('action:');
      const [, id, member] = selector.split(':');
      function visit(n) {
        if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) &&
            n.expression.name.text === (action ? 'action' : 'contribute') && n.arguments.length === 1 && ts.isObjectLiteralExpression(n.arguments[0])) {
          const items = n.arguments[0].properties;
          const repeated = selector.startsWith('hook:') && loopQuery(n, items, id);
          if (repeated) {
            repeatedQuery = repeated;
            found.push(n.arguments[0]);
          } else if (items.some(p => ts.isPropertyAssignment(p) && key(p.name) === (action ? 'type' : 'id') && ts.isStringLiteral(p.initializer) && p.initializer.text === id)) {
            if (selector.startsWith('hook:') || member === 'contract') found.push(n.arguments[0]);
            else for (const p of items) if (p.name && key(p.name) === member) found.push(p.initializer ?? p);
          }
        }
        ts.forEachChild(n, visit);
      }
      visit(source);
    } else return undefined;
    if (found.length !== 1) throw new Error(`Expected one ${selector} in ${source.fileName}, got ${found.length}`);
    if (selector.startsWith('hook:') || selector.endsWith(':contract')) {
      const fields = new Map();
      for (const p of found[0].properties) {
        if (repeatedQuery && ts.isShorthandPropertyAssignment(p) && key(p.name) === 'query' && !p.objectAssignmentInitializer) {
          if (fields.has('query')) reject(p, 'duplicate query');
          fields.set('query', repeatedQuery);
          continue;
        }
        if (!ts.isPropertyAssignment(p) && !ts.isMethodDeclaration(p)) reject(p, 'nonliteral contribution');
        const name = key(p.name);
        if (fields.has(name)) reject(p, 'duplicate contribution member');
        fields.set(name, p.initializer ?? p);
      }
      if (selector.endsWith(':contract')) {
        return term('object', '', ...['type','decisionKinds','validate'].map(name => {
          if (!fields.has(name)) reject(found[0], 'action missing ' + name);
          return term('field', name, tree(fields.get(name)));
        }));
      }
      if (!fields.has('apply') || !fields.has('query')) reject(found[0], 'incomplete contribution');
      return term('array', '', literal(selector.slice(5)), ...['query', 'layer', 'priority', 'when', 'apply'].map(name =>
        fields.has(name) ? tree(fields.get(name)) : term('absent')));
    }
    return tree(found[0]);
  }

  return { root: resolve(project, '..'), check, select };
}
