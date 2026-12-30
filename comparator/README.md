# comparator/: checking the Lean statements

This directory packages the main theorems for [leanprover/comparator](https://github.com/leanprover/comparator). The check answers two questions: what exactly is claimed, and is it proved?

There is one group, [`Headline/`](Headline/):

| File | Content |
|---|---|
| `Challenge.lean` | Imports **mathlib only**. All definitions and the statements, with `sorry` as proofs. |
| `Solution.lean` | Imports the project. The same definitions and statements, proved from the project theorems. |
| `config.json` | The comparator configuration. |
| `axiom-audit.lean` | One `#print axioms` line for each theorem. |
| `formalization.yaml` | Metadata about the formalization. |

Both modules use the namespace `Headline`, because the comparator looks up each theorem under the same name in both.

| Name | Project theorem | External hypothesis |
|---|---|---|
| `Headline.erdos_112` | `Erdos112.erdos_112` | `GeometricLemma` |
| `Headline.theorem_1` | `Erdos112.theorem_1` | `GeometricLemma` |
| `Headline.arrows_k` | `Erdos112.arrows_k` | none |

`GeometricLemma` is Lemma 3.1 of [arXiv:2410.17197v2](https://arxiv.org/abs/2410.17197v2). It is a hypothesis of the theorems and not an axiom, so neither the axiom audit nor the comparator reports it. A reader should compare its statement in `Challenge.lean` with the paper.

`arrows_k` is included because `k n m` is defined as the infimum of a set of natural numbers, and Lean sets the infimum of the empty set to 0. The theorem shows that the set is not empty.

## Quick check

```bash
lake exe cache get
comparator/check-conformance.sh
```

This builds both modules and checks the axioms. It does not check that the two files state the same thing.

## Full check

comparator has no tag for Lean v4.37.0. We use commit `865edc14486c3388e9225daa971da8e157488c3e` with its toolchain set to v4.37.0, and one patch to its dependency lean4export. In `Export/Parse.lean`, `Json.Parser.anyCore.run line` is replaced by `Json.parse line`. The patch changes only how a line of the export file is parsed as JSON.

```bash
CMP="$HOME/comparator-v4.37"
git clone https://github.com/leanprover/comparator "$CMP"
( cd "$CMP"
  git checkout 865edc14486c3388e9225daa971da8e157488c3e
  echo 'leanprover/lean4:v4.37.0' > lean-toolchain
  lake build    # fetches lean4export; may fail in Export/Parse.lean before the patch
  perl -pi -e 's/Json\.Parser\.anyCore\.run line/Json.parse line/' \
    .lake/packages/lean4export/Export/Parse.lean
  lake build comparator lean4export )

# From the root of this repository:
lake build Erdos112 Headline
COMPARATOR_LANDRUN="$CMP/scripts/fake-landrun.sh" \
COMPARATOR_LEAN4EXPORT="$CMP/.lake/packages/lean4export/.lake/build/bin/lean4export" \
  lake env "$CMP/.lake/build/bin/comparator" comparator/Headline/config.json
```

A successful run ends with `Your solution is okay!`. The second kernel, `nanoda_bin`, comes with the Lean v4.37.0 toolchain, and `lake env` puts it on the `PATH`.

`fake-landrun.sh` is a stand-in from the comparator repository that provides **no sandbox**. It is meant for systems without [landrun](https://github.com/Zouuup/landrun), such as macOS. On Linux, build landrun and point `COMPARATOR_LANDRUN` at it. The workflow [`comparator.yml`](../.github/workflows/comparator.yml) does this. It pins landrun to commit `5ed4a3db3a4ad930d577215c6b9abaa19df7f99f`, because later versions consume the `--` separator that comparator passes to lean4export.

A local run on 2026-12-26 was on macOS with `fake-landrun.sh`, with `lean4export` at commit `5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe` plus the patch. Both kernels accepted the solution. The workflow runs the same check on Linux with landrun; its result is shown in the Actions tab of the repository.
