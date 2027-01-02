# OpenASL verification

This Lake project checks the classic Squad Leader implementation against an independent Lean referee. See the [verification report](OPENASL-REFINEMENT.md) for the [soundness failures](OPENASL-REFINEMENT.md#soundness), [missing choices](OPENASL-REFINEMENT.md#completeness), positive results and assumptions. A successful build checks the proofs, including proofs of discrepancies.

| Component | Owner |
| --- | --- |
| Rules, scenarios, boards and [agreement predicates](https://github.com/nowathom/squad-leader-referee/blob/main/lean/Agreement.lean) | [squad-leader-referee](https://github.com/nowathom/squad-leader-referee/blob/main/README.md) |
| Generic TypeScript extraction and interpretation | [language-semantics/typescript-lean](https://github.com/BioDisCo/language-semantics/blob/main/typescript-lean/README.md) |
| Action and query [selectors](lean/Refinement/TypeScript/extract.mjs), [implementation proofs](lean/Refinement/TypeScript/Proofs.lean) and [offline comparisons](tools/openasl/observe.mjs) | This directory |

## Build

Install the fork’s workspace dependencies with `pnpm install --frozen-lockfile` from the repository root. Use Node.js 22 or later and the Lean version in [lean-toolchain](lean-toolchain). Run the following in `verification/`.

```sh
lake build --wfail
lake test
```

Lake fetches the two revisions in the [manifest](lake-manifest.json) automatically. Only the OpenASL checkout is needed. The proofs use the TypeScript compiler installed by pnpm in this checkout. Playing the game requires no Lean installation.

The [proof check](lean/Refinement/TypeScript/Proofs.lean) imports the application theorems and checks their axioms. The [syntax adapter](lean/Refinement/TypeScript/Source.lean) selects functions and callbacks from the current checkout. Every source file that the selector reads must be a Lake input in the `Refinement` library’s `needs` list. Include files reached through relative imports. The selector refuses undeclared files.

## Inspect a counterexample

For J2→G6, [the proof](lean/Refinement/TypeScript/LineDecision.lean) checks that the shot can be declared and that no public roll can produce an unblocked first attack. The referee uses [the two printed marks and an obstruction in H5](lean/Refinement/TypeScript/SightLine.lean). The extracted TypeScript calls use the [clear LOS answer observed in OpenASL](OPENASL-REFINEMENT.md#map-comparisons) as input.

Run this after building to see the propositions, the scope of the comparison and the proof’s axioms.

```sh
lake env lean --stdin <<'EOF'
import Refinement.TypeScript.Proofs
#check OpenASL.SightLine.standard_discrepancy
#print OpenASL.SightLine.ObservedClear
#print OpenASL.SightLine.Clear
#print axioms OpenASL.SightLine.standard_unsound
#check OpenASL.Road.standard_discrepancy
#check OpenASL.Deployment.standard_missing
#check OpenASL.Links.standard_missing
EOF
```

The last three statements cover the two road exits from B5, the Rally order to destroy a weapon and the G3–E4 fire group connected by a leader in F3.

## Work with local dependencies

To test unpublished changes, keep the `open-asl/`, `language-semantics/` and `squad-leader-referee/` checkouts under one parent. From `verification/`, override the two packages for each command without changing the committed pins.

```sh
lake --packages=local-packages.json build --wfail
lake --packages=local-packages.json test
```

The [overrides](local-packages.json) apply only to these commands. Run the normal build and tests again to verify the published versions.

## Update the pins

Use the full commit IDs of two published revisions. Run the following in `verification/`.

```sh
node tools/pin-dependencies.mjs "$LANGUAGE_SEMANTICS_COMMIT" "$REFEREE_COMMIT"
node tools/pin-dependencies.mjs --check
lake build --wfail
lake test
```

The [pinning command](tools/pin-dependencies.mjs) updates [lakefile.toml](lakefile.toml) and runs `lake update`. It restores both files if resolution fails. Review and commit the configuration and manifest together. The [verification workflow](../.github/workflows/verification.yml) checks the pins before building the proofs.

## Compare the runtime

From `verification/`, run the [offline checker](lean/OpenASLCheck.lean) against both the checked-out game source and the selected runtime archive.

```sh
lake exe openASLCheck --witnesses --board
```

[Board 1](https://github.com/nowathom/squad-leader-referee/blob/8145f89c16d89debd0198d859728954dd507eeea/lean/Boards/Board01/Standard.lean) comes with the pinned referee. No local map files or image tools are needed. A successful witness run reproduces the [documented discrepancies](OPENASL-REFINEMENT.md#map-comparisons). See [Reproduce](OPENASL-REFINEMENT.md#reproduce) for the separate soundness and completeness checks.

To check a local VSQL export as well, supply its four TSV files in `BOARD01` and the matching `bd01.gif` and `bd01.map` in `INPUTS`. This optional [source comparison](https://github.com/nowathom/squad-leader-referee/blob/8145f89c16d89debd0198d859728954dd507eeea/README.md#compare-with-vsql) uses `gzip` and ImageMagick’s `magick`. It rejects a mismatch before running the game. Keep original files outside the repository.

```sh
lake exe openASLCheck "$BOARD01" --inputs "$INPUTS" --witnesses --board
```

## Changing a rule

1. Preserve a minimal failing command or history in the fork’s tests. Check all public command paths that encode it.
2. Fix the rule, retaining the behavior of the other rulesets. Follow the [archive instructions](../AGENTS.md#the-archived-runtime) when changing game code.
3. Prove the general property against the changed source. Retain the old witness as evidence for the recorded revision. Check the corrected history in the actual runtime.
4. Update the [report](OPENASL-REFINEMENT.md) with the revision, assumptions and checks. The [rule audit](https://github.com/nowathom/squad-leader-referee/blob/main/RULES-AUDIT.md) tracks the independent specification.
