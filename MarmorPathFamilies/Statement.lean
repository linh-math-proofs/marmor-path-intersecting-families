import Mathlib

/-!
# Extremal `(ℓ₁, ℓ₂)`-intersecting families: is the 5-point family the only exception?
(`arXiv:2210.11858v2`, Section 5.1 "Intersecting families", Question 5.1, PDF page 11 of 13)

Source: Avichai Marmor, "Tight lower bound for pattern avoidance and symmetric functions",
*Israel Journal of Mathematics* 270 (2025), 337–356 (`doi:10.1007/s11856-025-2783-5`).

Definition 1.5 (PDF p. 3): a family `F = {A_1, …, A_m}` is `k`-uniform if `|A_i| = k` for all `i`,
and `(ℓ₁, ℓ₂)`-intersecting if `|A_i ∩ A_j| = ℓ₁` when `|i - j| = 1` and `|A_i ∩ A_j| = ℓ₂` when
`|i - j| ≥ 2`. Theorem 1.7 (PDF p. 3): a `k`-uniform `(ℓ₁, ℓ₂)`-intersecting family of `m` distinct
subsets of `[n]` has `m ≤ n` (for `ℓ₁ = ℓ₂` this is Bose's theorem, with equality exactly for
symmetric block designs). Section 5.1 (PDF p. 10–11) asks for the *extremal* families (`m = n`)
with `ℓ₁ ≠ ℓ₂`; the only one found is `{1,2}, {3,4}, {1,5}, {2,3}, {1,4}` (`n = 5`), up to
permuting points and complementing sets:

> **Question 5.1.** Is there a uniform `(ℓ₁, ℓ₂)`-intersecting family with `ℓ₁ ≠ ℓ₂` and `n ≠ 5`?
> A computer test for all `n ≤ 16` did not find any such family.

"Such family" is an extremal family: `n` distinct sets on `n` points (without `m = n` the question
is trivially "yes"). `3 ≤ n` makes both `ℓ₁` and `ℓ₂` actual intersection sizes of the family.
-/

namespace Marmor221011858Q51

/-- Definition 1.5(3): the ordered family `A_0, …, A_{m-1}` of subsets of `[n]` is
`(ℓ₁, ℓ₂)`-intersecting: two different sets with consecutive indices meet in exactly `ℓ₁` points
and two sets whose indices differ by at least `2` meet in exactly `ℓ₂` points. -/
def PathIntersecting {n m : ℕ} (A : Fin m → Finset (Fin n)) (l₁ l₂ : ℕ) : Prop :=
  ∀ i j : Fin m, i ≠ j →
    (A i ∩ A j).card = if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then l₁ else l₂

/-- An extremal family for Theorem 1.7 with parameters `(n, k, ℓ₁, ℓ₂)`: `n` pairwise distinct
subsets `A_0, …, A_{n-1}` of an `n`-point set, each of size `k`, forming an
`(ℓ₁, ℓ₂)`-intersecting family. -/
def IsExtremalFamily (n k l₁ l₂ : ℕ) (A : Fin n → Finset (Fin n)) : Prop :=
  Function.Injective A ∧ (∀ i, (A i).card = k) ∧ PathIntersecting A l₁ l₂

/-- Question 5.1 as a proposition: there is an extremal uniform `(ℓ₁, ℓ₂)`-intersecting family
with `ℓ₁ ≠ ℓ₂` on `n ≠ 5` points (`n ≥ 3`). -/
def ExceptionalFamilyExists : Prop :=
  ∃ (n k l₁ l₂ : ℕ) (A : Fin n → Finset (Fin n)),
    3 ≤ n ∧ n ≠ 5 ∧ l₁ ≠ l₂ ∧ IsExtremalFamily n k l₁ l₂ A

/-! Frozen target: the answer to Question 5.1 is "no" — the `n = 5` family is the only extremal
family with `ℓ₁ ≠ ℓ₂`. (A disproof is a proof of `ExceptionalFamilyExists`.) -/
theorem marmor_question_5_1_no : ¬ ExceptionalFamilyExists := by
  sorry

end Marmor221011858Q51
