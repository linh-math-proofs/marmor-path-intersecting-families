# Review guide: Extremal Uniform $(\ell_1, \ell_2)$-Intersecting Families Have $\ell_1 = \ell_2$ Unless $n = 5$

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`NOTE.pdf`](NOTE.pdf).

- **Source problem:** [arXiv:2210.11858](https://arxiv.org/abs/2210.11858)
- **Pinned toolchain:** `leanprover/lean4:v4.33.1`, Mathlib `0df444a360ea`

## 1. The trusted specification

This repository uses a single-project Lean 4 layout without a separate `Challenge.lean` split. Audit the top-level theorem statements in the module map below against the paper.

## 2. Dictionary to the paper and mechanization boundary

- **Statement divergences from source paper:** None; formalizes the exact statement from the source paper.

## 3. Proof architecture and module map

Total Lean source: **2 modules** (**1,498 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`MarmorPathFamilies/Proof.lean`](MarmorPathFamilies/Proof.lean) | 1447 | `PathIntersecting` (L5), `IsExtremalFamily` (L9), `ExceptionalFamilyExists` (L12), `pathIntersecting_iff` (L16), `three_sets_key` (L39), `no_exceptional_three` (L44), +22 more |
| [`MarmorPathFamilies/Statement.lean`](MarmorPathFamilies/Statement.lean) | 51 | Extremal `(ℓ₁, ℓ₂)`-intersecting families: is the 5-point family the only exception? — `PathIntersecting` (L30), `IsExtremalFamily` (L37), `ExceptionalFamilyExists` (L42), `marmor_question_5_1_no` (L48) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=2 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel check:** Verified with `lake build` on the pinned toolchain and Mathlib revision.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`0df444a360`), `plausible` (`b7eb3304ae`), `LeanSearchClient` (`5f4d51b81c`), `importGraph` (`16f02aa764`), `proofwidgets` (`4be2e3d508`), `aesop` (`3448c0bcc5`), `Qq` (`92c15be17b`), `batteries` (`4488d40d07`), `Cli` (`6130a47896`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.33.1` kernel.
- Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies pinned in `lake-manifest.json`.
- The top-level theorem statements and the Mathlib definitions they reference.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module.
