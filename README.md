# A linking form obstruction to double slice genus two

This repository contains the submitted paper, its finite arithmetic verifier, and a Lean 4 companion for the algebraic obstruction layer.

## Reproduction

The finite verifier uses Python 3.9 or later.

```text
python anc/verify.py
```

The Lean source uses `leanprover/lean4:v4.37.1` and the locked Mathlib revision in `lean/lake-manifest.json`.

```text
cd lean
lake build
```

The Lean companion kernel-checks the explicit `9_48` matrix certificate, the mod-three nonresidue, the stored arithmetic witnesses, and the conditional theorem `Linking.Test.obstruction`.

The registered project target is broader. It concerns a locally flat embedding of a rational homology 3-sphere in a closed topological 4-manifold. The current Lean source formalizes the algebraic obstruction under explicit `Filling`, `Cut`, and boundary-pairing compatibility inputs. The construction of those inputs from the local-flat embedding is a separate formalization task.

## Files

- `paper/final.pdf` is the rebuilt paper.
- `paper/main.tex` is the manuscript source.
- `anc/data.json` and `anc/verify.py` reproduce the finite table checks.
- `lean/` contains the fixed-toolchain Lean source and algebraic modules.
- `arxiv-source.tar.gz` is the allowlisted arXiv source package.

The package has no explicit open-source license. Please contact the authors before reusing the manuscript or code.
