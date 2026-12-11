# Extremal Uniform $(\ell_1, \ell_2)$-Intersecting Families Have $\ell_1 = \ell_2$ Unless $n = 5$

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Source Problem:** [arXiv:2210.11858](https://arxiv.org/abs/2210.11858)  
**Read:** [Research Note](NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

In *Tight lower bound for pattern avoidance and symmetric functions* (*Israel J.\ Math.* 270, 2025, 337–356; arXiv:2210.11858v2, Section 5.1), Marmor proved that every $k$-uniform $(\ell_1, \ell_2)$-intersecting family of $m$ distinct subsets of $[n]$ satisfies $m \le n$ (Theorem 1.7) and asked in Question 5.1 whether an extremal ($m = n$) uniform $(\ell_1, \ell_2)$-intersecting family with $\ell_1 \ne \ell_2$ exists for $n \ne 5$. We answer Question 5.1 in the negative by proving that for every integer $n \ge 3$ with $n \ne 5$, every extremal $k$-uniform $(\ell_1, \ell_2)$-intersecting family of $n$ distinct subsets of $[n]$ satisfies $\ell_1 = \ell_2$.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module.
- **Versions.** Lean `v4.33.1` (`leanprover/lean4:v4.33.1`) and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- **Size.** 2 Lean modules (1,498 lines total).

## What is proved

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel build | PASS — verified with `lake build` (`0` `sorry` in proof modules; axioms: `propext`, `Classical.choice`, `Quot.sound`). |
| Static anti-cheating scan | PASS (`files=2 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; Python 3 standard library only). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.33.1` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Python 3.10+:** Standard library only (no third-party packages required).

```bash
git clone https://github.com/linh-math-proofs/marmor-path-intersecting-families
cd marmor-path-intersecting-families
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`NOTE.pdf`](NOTE.pdf) / [`NOTE.tex`](NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`MarmorPathFamilies/Proof.lean`](MarmorPathFamilies/Proof.lean), [`MarmorPathFamilies/Statement.lean`](MarmorPathFamilies/Statement.lean) | Supporting Lean 4 proof modules |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.33.1` kernel;
- Mathlib (`0df444a360ea`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_marmor_path_intersecting_families,
  author       = {Linh V. H. Le},
  title        = {Extremal Uniform (ℓ_1, ℓ_2)-Intersecting Families Have ℓ_1 = ℓ_2 Unless n = 5},
  year         = {2026},
  url          = {https://github.com/linh-math-proofs/marmor-path-intersecting-families}
}
```
