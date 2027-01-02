# Notes for coding agents

This is a fork of [Open-ASL/open-asl](https://github.com/Open-ASL/open-asl). The branch `squad-leader` adds the classic
Squad Leader (1977) ruleset; `main` stays an exact copy of upstream. Read [CONTRIBUTING.md](CONTRIBUTING.md) first: its
rules hold here too.

## Ground rules

- Commit or push only when asked. Conventional commits, one logical change each.
- No copyrighted material: no scans, chart images or copied rule text. Values only, with the rule number cited.
- Never invent a rule or a rule number. Look it up; if it cannot be found, say so.
- Starter Kit and full ASL behaviour must not change. What Squad Leader needs from `packages/rules/src/sk1` is a query
  whose default is the existing behaviour. `packages/content/test/rulesets.test.ts` pins the SK version hashes.

## Where Squad Leader lives

| What | Where |
| --- | --- |
| What is in, and what is not | `packages/rules/docs/squad-leader.md` (keep it current) |
| Rules | `packages/rules/src/sl/`, registered in `index.ts` |
| Lean proofs and runtime comparisons | [verification](verification/README.md), [results](verification/OPENASL-REFINEMENT.md) |
| Fire and Close Combat tables | `packages/content/src/slTables.ts` |
| Counter values | `slCounters` in `packages/content/src/counters.ts` |
| Scenario 1 (`sl-1`) | `packages/content/src/scenarios/squadLeader.ts` |
| Look and wording switch | `apps/web/src/game/edition.ts` |
| Counter faces | `apps/web/src/game/slCounterArt.ts` |
| Messages worded for this game | `apps/web/src/i18n/en/sl.ts` |

The ruleset is open on the local emulators only.

For classic rule changes, run `lake build --wfail` and `lake test` from `verification/`.
Keep the source-specific proofs in `verification/lean/Refinement/TypeScript/`.
The independent rules and reusable TypeScript semantics are separate [Lake dependencies](verification/lakefile.toml).
Check soundness first. A proof of a counterexample is a recorded failure of the implementation.

## Sources

- Rules text: <https://rulespal.com/squad-leader/rulebook>
- Charts and counter values: [VSQL module for VASSAL](https://vassalengine.org/library/projects/Squad_Leader)
- Scenario cards: [VSQL scenario archive](https://obj.vassalengine.org/images/0/06/VSQL-SSF-Master-Listing.zip)

## The archived runtime

Hotseat and online games run on the build named by `currentId` in `runtime-archive/manifest.json`, not on the edited
source. After any change to rules or content:

1. `node scripts/runtime/archive.mjs runtime-archive` writes the new build and prints its id.
2. In the manifest, add the id to `runtimeIds`, set `currentId` to it, and add an `identity` migration to it from every
   earlier id. Use `identity` only if saved games from those builds still load unchanged.
3. `node scripts/runtime/check.mjs` must pass.

Never change or remove a build that has been pushed: saved games may depend on it.

## Checks

```
pnpm typecheck
npx vitest run squadLeader slTables          # Squad Leader only, about a minute
pnpm test                                    # the fast tier: all but the slow files
ASL_TEST_WORKERS=14 pnpm test:full           # everything: about 40 minutes on 16 cores
npx firebase emulators:exec -P demo-asl-web --only firestore "npx vitest run apps/web/test/firestoreRules.test.ts"
```

Before a commit that touches rules, scenarios or a merge, run everything. The full run skips the Firestore rules tests, which need the emulator. `pnpm lint` does not work: the repository has no
ESLint config.

Try interface changes in the running app as well: `pnpm dev`, then `pnpm seed alice@example.com` in a second terminal,
and sign in at <http://localhost:5173> with the password `password`.

## Merging upstream

Remotes: `upstream` is Open-ASL/open-asl, `origin` is the fork. Merge, do not rebase.

1. `git fetch upstream`, `git switch squad-leader`, `git merge upstream/main`.
2. If `runtime-archive/manifest.json` conflicts, start from upstream's version; do not merge it by hand. Put this
   branch's pushed builds back into `runtimeIds`, with their migrations.
3. If `README.md` conflicts, keep this branch's version: it links to upstream's README instead of repeating it.
4. Build a new runtime as above whenever the merge touched rules or content, even without conflicts.
5. Run all the checks.

## Contributing back

Upstream wants an issue first for a feature this large, small single-topic pull requests, and `git commit -s`. The
sign-off is the author's to give, so never add it for them. It accepts only scenarios released for free distribution,
which has not been established for the Squad Leader scenarios.
