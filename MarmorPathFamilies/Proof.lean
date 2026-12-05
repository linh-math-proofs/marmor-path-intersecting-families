import Mathlib

namespace Marmor221011858Q51

def PathIntersecting {n m : ℕ} (A : Fin m → Finset (Fin n)) (l₁ l₂ : ℕ) : Prop :=
  ∀ i j : Fin m, i ≠ j →
    (A i ∩ A j).card = if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then l₁ else l₂

def IsExtremalFamily (n k l₁ l₂ : ℕ) (A : Fin n → Finset (Fin n)) : Prop :=
  Function.Injective A ∧ (∀ i, (A i).card = k) ∧ PathIntersecting A l₁ l₂

def ExceptionalFamilyExists : Prop :=
  ∃ (n k l₁ l₂ : ℕ) (A : Fin n → Finset (Fin n)),
    3 ≤ n ∧ n ≠ 5 ∧ l₁ ≠ l₂ ∧ IsExtremalFamily n k l₁ l₂ A

theorem pathIntersecting_iff {n m : ℕ} (A : Fin m → Finset (Fin n)) (l₁ l₂ : ℕ) :
    PathIntersecting A l₁ l₂ ↔
      (∀ i j : Fin m, (i : ℕ) + 1 = j → (A i ∩ A j).card = l₁) ∧
      (∀ i j : Fin m, (i : ℕ) + 2 ≤ j → (A i ∩ A j).card = l₂) := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · have hne : i ≠ j := by intro e; rw [e] at hij; omega
      rw [h i j hne, if_pos (Or.inl hij)]
    · have hne : i ≠ j := by intro e; rw [e] at hij; omega
      rw [h i j hne, if_neg (by omega)]
  · rintro ⟨h1, h2⟩ i j hij
    have hne : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
    by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
    · rw [if_pos hadj]
      rcases hadj with h | h
      · exact h1 i j h
      · rw [Finset.inter_comm]; exact h1 j i h
    · rw [if_neg hadj]
      rcases Nat.lt_or_ge (i : ℕ) j with h | h
      · exact h2 i j (by omega)
      · rw [Finset.inter_comm]; exact h2 j i (by omega)

theorem three_sets_key : ∀ X Y Z : Finset (Fin 3), X ≠ Y → Y ≠ Z → X ≠ Z →
    X.card = Y.card → Y.card = Z.card → (X ∩ Y).card = (Y ∩ Z).card →
    (X ∩ Y).card = (X ∩ Z).card := by
  decide

theorem no_exceptional_three (k l₁ l₂ : ℕ) (A : Fin 3 → Finset (Fin 3))
    (h : IsExtremalFamily 3 k l₁ l₂ A) : l₁ = l₂ := by
  obtain ⟨hinj, hk, hP⟩ := h
  have h01 := hP 0 1 (by decide)
  have h12 := hP 1 2 (by decide)
  have h02 := hP 0 2 (by decide)
  rw [if_pos (by decide)] at h01
  rw [if_pos (by decide)] at h12
  rw [if_neg (by decide)] at h02
  have key := three_sets_key (A 0) (A 1) (A 2) (hinj.ne (by decide)) (hinj.ne (by decide))
    (hinj.ne (by decide)) ((hk 0).trans (hk 1).symm) ((hk 1).trans (hk 2).symm)
    (h01.trans h12.symm)
  rw [← h01, ← h02]
  exact key

theorem two_l₂_le {n m k l₁ l₂ : ℕ} (hm : 4 ≤ m) (A : Fin m → Finset (Fin n))
    (hk : ∀ i, (A i).card = k) (hP : PathIntersecting A l₁ l₂) : 2 * l₂ ≤ l₁ + k := by
  obtain ⟨h1, h2⟩ := (pathIntersecting_iff A l₁ l₂).mp hP
  obtain ⟨a, b, c, hab, hac, hbc⟩ : ∃ a b c : Fin m, (A a ∩ A b).card = l₁ ∧
      (A a ∩ A c).card = l₂ ∧ (A b ∩ A c).card = l₂ :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, h1 _ _ rfl,
      h2 _ _ (show (0 : ℕ) + 2 ≤ 3 by omega), h2 _ _ (show (1 : ℕ) + 2 ≤ 3 by omega)⟩
  have hunion : ((A a ∩ A c) ∪ (A b ∩ A c)).card ≤ k := by
    rw [← hk c]
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_inter.mp hx).2
    · exact (Finset.mem_inter.mp hx).2
  have hinter : ((A a ∩ A c) ∩ (A b ∩ A c)).card ≤ l₁ := by
    rw [← hab]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1).1, (Finset.mem_inter.mp hx2).1⟩
  have hie := Finset.card_union_add_card_inter (A a ∩ A c) (A b ∩ A c)
  omega

theorem card_inter_lt_of_ne {α : Type*} [DecidableEq α] {X Y : Finset α} {k : ℕ}
    (hne : X ≠ Y) (hX : X.card = k) (hY : Y.card = k) : (X ∩ Y).card < k := by
  by_contra hge
  have h1 : X ∩ Y = X := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have h2 : X ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hne (h1.symm.trans h2)

theorem two_k_le_n_add_inter {n k : ℕ} (X Y : Finset (Fin n))
    (hX : X.card = k) (hY : Y.card = k) : 2 * k ≤ n + (X ∩ Y).card := by
  have hu : (X ∪ Y).card ≤ n := (Finset.card_le_univ (X ∪ Y)).trans (by simp)
  have hie := Finset.card_union_add_card_inter X Y
  omega

theorem two_l₁_le {n m k l₁ l₂ : ℕ} (hm : 3 ≤ m) (A : Fin m → Finset (Fin n))
    (hk : ∀ i, (A i).card = k) (hP : PathIntersecting A l₁ l₂) : 2 * l₁ ≤ l₂ + k := by
  obtain ⟨h1, h2⟩ := (pathIntersecting_iff A l₁ l₂).mp hP
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  have h01 : (A i0 ∩ A i1).card = l₁ := h1 i0 i1 rfl
  have h21 : (A i2 ∩ A i1).card = l₁ := by
    rw [Finset.inter_comm]
    exact h1 i1 i2 rfl
  have h02 : (A i0 ∩ A i2).card = l₂ := h2 i0 i2 (show 0 + 2 ≤ 2 by omega)
  have hunion : ((A i0 ∩ A i1) ∪ (A i2 ∩ A i1)).card ≤ k := by
    rw [← hk i1]
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_inter.mp hx).2
    · exact (Finset.mem_inter.mp hx).2
  have hinter : ((A i0 ∩ A i1) ∩ (A i2 ∩ A i1)).card ≤ l₂ := by
    rw [← h02]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1).1, (Finset.mem_inter.mp hx2).1⟩
  have hie := Finset.card_union_add_card_inter (A i0 ∩ A i1) (A i2 ∩ A i1)
  omega

theorem extremal_param_bounds {n k l₁ l₂ : ℕ} {A : Fin n → Finset (Fin n)}
    (hn : 4 ≤ n) (hl : l₁ ≠ l₂) (h : IsExtremalFamily n k l₁ l₂ A) :
    let a : ℤ := (k : ℤ) - (l₂ : ℤ)
    let d : ℤ := (l₁ : ℤ) - (l₂ : ℤ)
    1 ≤ a ∧ 2 * a ≤ (n : ℤ) ∧ d ≠ 0 ∧ -a ≤ d ∧ 2 * d ≤ a ∧ 2 * (a - d) ≤ (n : ℤ) := by
  obtain ⟨hinj, hk, hP⟩ := h
  obtain ⟨h1, h2⟩ := (pathIntersecting_iff A l₁ l₂).mp hP
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : (A i0 ∩ A i1).card = l₁ := h1 i0 i1 rfl
  have h02 : (A i0 ∩ A i2).card = l₂ := h2 i0 i2 (by show 0 + 2 ≤ 2; omega)
  have hl2_lt : l₂ < k := by
    rw [← h02]
    exact card_inter_lt_of_ne
      (hinj.ne (fun e => absurd (congrArg Fin.val e) (by dsimp [i0, i2]; omega)))
      (hk i0) (hk i2)
  have hu01 : 2 * k ≤ n + l₁ := by rw [← h01]; exact two_k_le_n_add_inter (A i0) (A i1) (hk i0) (hk i1)
  have hu02 : 2 * k ≤ n + l₂ := by rw [← h02]; exact two_k_le_n_add_inter (A i0) (A i2) (hk i0) (hk i2)
  have hobs : 2 * l₂ ≤ l₁ + k := two_l₂_le hn A hk hP
  have hobs1 : 2 * l₁ ≤ l₂ + k := two_l₁_le (by omega) A hk hP
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem no_exceptional_four_201 (A : Fin 4 → Finset (Fin 4)) :
    ¬ IsExtremalFamily 4 2 0 1 A := by
  rintro ⟨_, hk, hP⟩
  obtain ⟨h1, h2⟩ := (pathIntersecting_iff A 0 1).mp hP
  have h01 : (A 0 ∩ A 1).card = 0 := h1 0 1 rfl
  have h12 : (A 1 ∩ A 2).card = 0 := h1 1 2 rfl
  have h02 : (A 0 ∩ A 2).card = 1 := h2 0 2 (by decide)
  have hu02 := Finset.card_union_add_card_inter (A 0) (A 2)
  rw [hk 0, hk 2, h02] at hu02
  have hinter : ((A 0 ∪ A 2) ∩ A 1).card ≤ (A 0 ∩ A 1).card + (A 2 ∩ A 1).card := by
    rw [Finset.union_inter_distrib_right]
    exact Finset.card_union_le (A 0 ∩ A 1) (A 2 ∩ A 1)
  rw [Finset.inter_comm (A 2) (A 1), h01, h12] at hinter
  have hu_all : ((A 0 ∪ A 2) ∪ A 1).card ≤ 4 :=
    (Finset.card_le_univ ((A 0 ∪ A 2) ∪ A 1)).trans (by simp)
  have hie := Finset.card_union_add_card_inter (A 0 ∪ A 2) (A 1)
  rw [hk 1] at hie
  omega

private theorem range_adj_sum (n : ℕ) (hn : 1 ≤ n) (d : ℤ) (v : ℕ → ℤ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i + 1 = j then d * (v i * v j) else 0) =
      d * ∑ i ∈ Finset.range (n - 1), v i * v (i + 1) := by
  have hn_eq : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn_eq, Finset.sum_range_succ]
  have hlast : (∑ j ∈ Finset.range ((n - 1) + 1),
      if (n - 1) + 1 = j then d * (v (n - 1) * v j) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [if_neg (by omega)]
  rw [hlast, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hmem : i + 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  rw [← hn_eq, Finset.sum_ite_eq (Finset.range n) (i + 1) (fun j => d * (v i * v j)), if_pos hmem]

theorem gram_quad_nonneg {n k l₁ l₂ : ℕ} {A : Fin n → Finset (Fin n)}
    (hn : 3 ≤ n) (h : IsExtremalFamily n k l₁ l₂ A)
    (v : ℕ → ℤ) (hv : ∑ i ∈ Finset.range n, v i = 0) :
    0 ≤ ((k : ℤ) - (l₂ : ℤ)) * (∑ i ∈ Finset.range n, (v i) ^ 2) +
        2 * ((l₁ : ℤ) - (l₂ : ℤ)) * (∑ i ∈ Finset.range (n - 1), v i * v (i + 1)) := by
  obtain ⟨_, hk, hP⟩ := h
  let a : ℤ := (k : ℤ) - (l₂ : ℤ)
  let d : ℤ := (l₁ : ℤ) - (l₂ : ℤ)
  let c : Fin n → ℤ := fun x => ∑ i : Fin n, if x ∈ A i then v (i : ℕ) else 0
  have hnonneg : 0 ≤ ∑ x : Fin n, (c x) ^ 2 :=
    Finset.sum_nonneg (fun x _ => sq_nonneg (c x))
  have hsq_expand : (∑ x : Fin n, (c x) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, ((A i ∩ A j).card : ℤ) * (v (i : ℕ) * v (j : ℕ)) := by
    have step1 : ∀ x : Fin n, (c x) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, if x ∈ A i ∩ A j then v (i : ℕ) * v (j : ℕ) else 0 := by
      intro x
      dsimp only [c]
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hi : x ∈ A i <;> by_cases hj : x ∈ A j <;> simp [hi, hj]
    simp_rw [step1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hfilter : (∑ x : Fin n, if x ∈ A i ∩ A j then v (i : ℕ) * v (j : ℕ) else 0) =
        ∑ x ∈ A i ∩ A j, v (i : ℕ) * v (j : ℕ) := by
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp
    rw [hfilter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ i j : Fin n, ((A i ∩ A j).card : ℤ) =
      (l₂ : ℤ) + (if i = j then a else 0) +
      (if (i : ℕ) + 1 = (j : ℕ) then d else 0) +
      (if (j : ℕ) + 1 = (i : ℕ) then d else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [Finset.inter_self, hk i, if_pos rfl, if_neg (by omega)]
      dsimp only [a]
      ring
    · rw [hP i j hij, if_neg hij]
      by_cases h12 : (i : ℕ) + 1 = (j : ℕ)
      · rw [if_pos (Or.inl h12), if_pos h12, if_neg (by omega)]
        dsimp only [d]; ring
      · by_cases h21 : (j : ℕ) + 1 = (i : ℕ)
        · rw [if_pos (Or.inr h21), if_neg h12, if_pos h21]
          dsimp only [d]; ring
        · rw [if_neg (by tauto), if_neg h12, if_neg h21]
          ring
  simp_rw [hcard] at hsq_expand
  have hv_fin : (∑ i : Fin n, v (i : ℕ)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range]
    exact hv
  have p_const : (∑ i : Fin n, ∑ j : Fin n, (l₂ : ℤ) * (v (i : ℕ) * v (j : ℕ))) = 0 := by
    have inner : ∀ i : Fin n,
        (∑ j : Fin n, (l₂ : ℤ) * (v (i : ℕ) * v (j : ℕ))) =
        ((l₂ : ℤ) * v (i : ℕ)) * (∑ j : Fin n, v (j : ℕ)) := by
      intro i
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [inner, hv_fin, mul_zero, Finset.sum_const_zero]
  have p_diag : (∑ i : Fin n, ∑ j : Fin n, (if i = j then a else 0) * (v (i : ℕ) * v (j : ℕ))) =
      a * ∑ i ∈ Finset.range n, (v i) ^ 2 := by
    have : (∑ i : Fin n, ∑ j : Fin n, (if i = j then a else 0) * (v (i : ℕ) * v (j : ℕ))) =
        a * ∑ i : Fin n, (v (i : ℕ)) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have inner : (∑ j : Fin n, (if i = j then a else 0) * (v (i : ℕ) * v (j : ℕ))) =
          a * (v (i : ℕ)) ^ 2 := by
        have hrew : ∀ j : Fin n, (if i = j then a else 0) * (v (i : ℕ) * v (j : ℕ)) =
            if i = j then a * (v (i : ℕ) * v (j : ℕ)) else 0 := by
          intro j; by_cases h : i = j <;> simp [h]
        simp_rw [hrew]
        rw [Finset.sum_ite_eq Finset.univ i (fun j => a * (v (i : ℕ) * v (j : ℕ))),
          if_pos (Finset.mem_univ i)]
        ring
      exact inner
    rw [this, Fin.sum_univ_eq_sum_range (fun i => (v i) ^ 2) n]
  have p_adj1 : (∑ i : Fin n, ∑ j : Fin n,
      (if (i : ℕ) + 1 = (j : ℕ) then d else 0) * (v (i : ℕ) * v (j : ℕ))) =
      d * ∑ i ∈ Finset.range (n - 1), v i * v (i + 1) := by
    have hrew : ∀ i j : Fin n,
        (if (i : ℕ) + 1 = (j : ℕ) then d else 0) * (v (i : ℕ) * v (j : ℕ)) =
        if (i : ℕ) + 1 = (j : ℕ) then d * (v (i : ℕ) * v (j : ℕ)) else 0 := by
      intro i j; by_cases h : (i : ℕ) + 1 = (j : ℕ) <;> simp [h]
    simp_rw [hrew]
    let g : ℕ → ℕ → ℤ := fun i j => if i + 1 = j then d * (v i * v j) else 0
    change (∑ i : Fin n, ∑ j : Fin n, g (i : ℕ) (j : ℕ)) = _
    have hfg : ∀ i : Fin n, (∑ j : Fin n, g (i : ℕ) (j : ℕ)) = ∑ j ∈ Finset.range n, g (i : ℕ) j :=
      fun i => Fin.sum_univ_eq_sum_range (g (i : ℕ)) n
    simp_rw [hfg]
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, g i j) n]
    exact range_adj_sum n (by omega) d v
  have p_adj2 : (∑ i : Fin n, ∑ j : Fin n,
      (if (j : ℕ) + 1 = (i : ℕ) then d else 0) * (v (i : ℕ) * v (j : ℕ))) =
      d * ∑ i ∈ Finset.range (n - 1), v i * v (i + 1) := by
    rw [Finset.sum_comm]
    have hmul : ∀ j i : Fin n,
        (if (j : ℕ) + 1 = (i : ℕ) then d else 0) * (v (i : ℕ) * v (j : ℕ)) =
        (if (j : ℕ) + 1 = (i : ℕ) then d else 0) * (v (j : ℕ) * v (i : ℕ)) := by
      intro j i; ring
    simp_rw [hmul]
    exact p_adj1
  have hsplit : (∑ i : Fin n, ∑ j : Fin n,
      ((l₂ : ℤ) + (if i = j then a else 0) +
        (if (i : ℕ) + 1 = (j : ℕ) then d else 0) +
        (if (j : ℕ) + 1 = (i : ℕ) then d else 0)) * (v (i : ℕ) * v (j : ℕ))) =
      (∑ i : Fin n, ∑ j : Fin n, (l₂ : ℤ) * (v (i : ℕ) * v (j : ℕ))) +
      (∑ i : Fin n, ∑ j : Fin n, (if i = j then a else 0) * (v (i : ℕ) * v (j : ℕ))) +
      (∑ i : Fin n, ∑ j : Fin n, (if (i : ℕ) + 1 = (j : ℕ) then d else 0) * (v (i : ℕ) * v (j : ℕ))) +
      (∑ i : Fin n, ∑ j : Fin n, (if (j : ℕ) + 1 = (i : ℕ) then d else 0) * (v (i : ℕ) * v (j : ℕ))) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit, p_const, p_diag, p_adj1, p_adj2] at hsq_expand
  dsimp only [a, d] at hsq_expand
  linarith

def v_cubic (n : ℕ) (t : ℕ) : ℤ :=
  ((t : ℤ) + 1) * ((n : ℤ) - (t : ℤ)) * ((n : ℤ) - 1 - 2 * (t : ℤ))

private theorem sum_v_cubic_aux (n N : ℕ) :
    2 * (∑ t ∈ Finset.range N, v_cubic n t) =
      (N : ℤ) * ((n : ℤ) - (N : ℤ)) * ((N : ℤ) + 1) * ((n : ℤ) - (N : ℤ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    dsimp only [v_cubic]
    push_cast
    ring

theorem sum_v_cubic_zero (n : ℕ) : ∑ t ∈ Finset.range n, v_cubic n t = 0 := by
  have h : 2 * (∑ t ∈ Finset.range n, v_cubic n t) = 0 := by
    rw [sum_v_cubic_aux]
    ring
  omega

private theorem sum_sq_v_cubic_aux (n N : ℕ) :
    210 * (∑ t ∈ Finset.range N, (v_cubic n t) ^ 2) =
      (N : ℤ) * ((N : ℤ) + 1) *
        (120 * (N : ℤ) ^ 5 - 420 * (N : ℤ) ^ 4 * (n : ℤ) - 120 * (N : ℤ) ^ 4 +
         546 * (N : ℤ) ^ 3 * (n : ℤ) ^ 2 + 252 * (N : ℤ) ^ 3 * (n : ℤ) - 174 * (N : ℤ) ^ 3 -
         315 * (N : ℤ) ^ 2 * (n : ℤ) ^ 3 - 126 * (N : ℤ) ^ 2 * (n : ℤ) ^ 2 +
         483 * (N : ℤ) ^ 2 * (n : ℤ) + 174 * (N : ℤ) ^ 2 +
         70 * (N : ℤ) * (n : ℤ) ^ 4 - 35 * (N : ℤ) * (n : ℤ) ^ 3 -
         434 * (N : ℤ) * (n : ℤ) ^ 2 - 273 * (N : ℤ) * (n : ℤ) + 36 * (N : ℤ) +
         35 * (n : ℤ) ^ 4 + 140 * (n : ℤ) ^ 3 + 119 * (n : ℤ) ^ 2 - 42 * (n : ℤ) - 36) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    dsimp only [v_cubic]
    push_cast
    ring

private theorem sum_adj_v_cubic_aux (n N : ℕ) :
    210 * (2 * ∑ t ∈ Finset.range N, v_cubic n t * v_cubic n (t + 1)) =
      2 * (N : ℤ) * ((N : ℤ) + 1) * ((N : ℤ) + 2) *
        (120 * (N : ℤ) ^ 4 - 420 * (N : ℤ) ^ 3 * (n : ℤ) + 60 * (N : ℤ) ^ 3 +
         546 * (N : ℤ) ^ 2 * (n : ℤ) ^ 2 - 168 * (N : ℤ) ^ 2 * (n : ℤ) - 210 * (N : ℤ) ^ 2 -
         315 * (N : ℤ) * (n : ℤ) ^ 3 + 147 * (N : ℤ) * (n : ℤ) ^ 2 +
         399 * (N : ℤ) * (n : ℤ) - 15 * (N : ℤ) +
         70 * (n : ℤ) ^ 4 - 35 * (n : ℤ) ^ 3 - 203 * (n : ℤ) ^ 2 - 21 * (n : ℤ) + 45) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, mul_add, ih]
    dsimp only [v_cubic]
    push_cast
    ring

private theorem q_neg_arith {m a b : ℤ} (hm : 6 ≤ m) (ha : 1 ≤ a)
    (h2b : a + 1 ≤ 2 * b) (hmn : 2 * (a + b) ≤ m) :
    a * (m ^ 2 + 2 * m + 6) - b * (2 * m ^ 2 + 4 * m - 30) < 0 := by
  have h3a : 3 * a + 1 ≤ m := by omega
  have hcm : 0 ≤ 2 * (m - 6) ^ 2 + 28 * (m - 6) + 66 := by
    have h1 : 0 ≤ (m - 6) ^ 2 := sq_nonneg (m - 6)
    linarith
  have hmul : 0 ≤ (2 * b - a - 1) * (2 * (m - 6) ^ 2 + 28 * (m - 6) + 66) :=
    mul_nonneg (by omega) hcm
  by_cases hm6 : m = 6
  · have ha1 : a = 1 := by omega
    subst hm6; subst ha1
    linarith
  · have hm7 : 7 ≤ m := by omega
    have hsq7 : 0 ≤ (m - 7) ^ 2 := sq_nonneg (m - 7)
    have hid : 2 * (a * (m ^ 2 + 2 * m + 6) - b * (2 * m ^ 2 + 4 * m - 30)) =
        -(2 * b - a - 1) * (2 * (m - 6) ^ 2 + 28 * (m - 6) + 66) -
        14 * (m - 1 - 3 * a) - 2 * (m - 7) ^ 2 - 18 * (m - 7) - 12 := by ring
    linarith

theorem cubic_quad_neg {n : ℕ} {a b : ℤ} (hn : 6 ≤ n) (ha : 1 ≤ a)
    (h2b : a + 1 ≤ 2 * b) (hmn : 2 * (a + b) ≤ (n : ℤ)) :
    a * (∑ t ∈ Finset.range n, (v_cubic n t) ^ 2) +
      2 * (-b) * (∑ t ∈ Finset.range (n - 1), v_cubic n t * v_cubic n (t + 1)) < 0 := by
  let m : ℤ := (n : ℤ)
  have hm : 6 ≤ m := by dsimp only [m]; omega
  have hs0 : 210 * (∑ t ∈ Finset.range n, (v_cubic n t) ^ 2) =
      m * (m - 1) * (m + 1) * (m + 2) * (m + 3) * (m ^ 2 + 2 * m + 6) := by
    rw [sum_sq_v_cubic_aux]
    dsimp only [m]
    ring
  have hs1 : 210 * (2 * ∑ t ∈ Finset.range (n - 1), v_cubic n t * v_cubic n (t + 1)) =
      m * (m - 1) * (m + 1) * (m + 2) * (m + 3) * (2 * m ^ 2 + 4 * m - 30) := by
    rw [sum_adj_v_cubic_aux]
    have hcast : ((n - 1 : ℕ) : ℤ) = m - 1 := by dsimp only [m]; omega
    rw [hcast]
    ring
  have hcomb : 210 * (a * (∑ t ∈ Finset.range n, (v_cubic n t) ^ 2) +
        2 * (-b) * (∑ t ∈ Finset.range (n - 1), v_cubic n t * v_cubic n (t + 1))) =
      (m * (m - 1) * (m + 1) * (m + 2) * (m + 3)) *
        (a * (m ^ 2 + 2 * m + 6) - b * (2 * m ^ 2 + 4 * m - 30)) := by
    calc 210 * (a * (∑ t ∈ Finset.range n, (v_cubic n t) ^ 2) +
          2 * (-b) * (∑ t ∈ Finset.range (n - 1), v_cubic n t * v_cubic n (t + 1)))
        = a * (210 * ∑ t ∈ Finset.range n, (v_cubic n t) ^ 2) -
          b * (210 * (2 * ∑ t ∈ Finset.range (n - 1), v_cubic n t * v_cubic n (t + 1))) := by ring
      _ = (m * (m - 1) * (m + 1) * (m + 2) * (m + 3)) *
          (a * (m ^ 2 + 2 * m + 6) - b * (2 * m ^ 2 + 4 * m - 30)) := by
          rw [hs0, hs1]; ring
  have hP : 0 < m * (m - 1) * (m + 1) * (m + 2) * (m + 3) := by
    apply mul_pos
    · apply mul_pos
      · apply mul_pos
        · apply mul_pos <;> omega
        · omega
      · omega
    · omega
  have hQ : a * (m ^ 2 + 2 * m + 6) - b * (2 * m ^ 2 + 4 * m - 30) < 0 :=
    q_neg_arith hm ha h2b hmn
  have hprod : (m * (m - 1) * (m + 1) * (m + 2) * (m + 3)) *
      (a * (m ^ 2 + 2 * m + 6) - b * (2 * m ^ 2 + 4 * m - 30)) < 0 :=
    mul_neg_of_pos_of_neg hP hQ
  linarith

def adjSum {n : ℕ} (z : Fin n → ℚ) (i : Fin n) : ℚ :=
  ∑ j : Fin n, if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then z j else 0

def T_op {n : ℕ} (a d : ℚ) (z : Fin n → ℚ) (i : Fin n) : ℚ :=
  a * z i + d * adjSum z i

def T_lin (n : ℕ) (a d : ℚ) : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun := T_op a d
  map_add' u v := by
    ext i
    dsimp only [T_op, adjSum, Pi.add_apply]
    have hsum : (∑ j : Fin n,
        if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then u j + v j else 0) =
        (∑ j : Fin n, if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then u j else 0) +
        (∑ j : Fin n, if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then v j else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) <;> simp [h]
    rw [hsum]
    ring
  map_smul' r u := by
    ext i
    dsimp only [T_op, adjSum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum : (∑ j : Fin n,
        if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then r * u j else 0) =
        r * (∑ j : Fin n, if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then u j else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) <;> simp [h]
    rw [hsum]
    ring

private theorem range_adj_sum_rat (n : ℕ) (hn : 1 ≤ n) (d : ℚ) (v : ℕ → ℚ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i + 1 = j then d * (v i * v j) else 0) =
      d * ∑ i ∈ Finset.range (n - 1), v i * v (i + 1) := by
  have hn_eq : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn_eq, Finset.sum_range_succ]
  have hlast : (∑ j ∈ Finset.range ((n - 1) + 1),
      if (n - 1) + 1 = j then d * (v (n - 1) * v j) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [if_neg (by omega)]
  rw [hlast, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hmem : i + 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  rw [← hn_eq, Finset.sum_ite_eq (Finset.range n) (i + 1) (fun j => d * (v i * v j)), if_pos hmem]

private theorem sos_tridiag_aux (N : ℕ) (f : ℕ → ℚ) (s : ℚ) (hs : s ^ 2 = 1) :
    (∑ t ∈ Finset.range N, (f t + s * f (t + 1)) ^ 2) + (f 0) ^ 2 + (f N) ^ 2 =
      2 * (∑ t ∈ Finset.range (N + 1), (f t) ^ 2) +
      2 * s * (∑ t ∈ Finset.range N, f t * f (t + 1)) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ (fun t => (f t + s * f (t + 1)) ^ 2) N,
      Finset.sum_range_succ (fun t => (f t) ^ 2) (N + 1),
      Finset.sum_range_succ (fun t => f t * f (t + 1)) N]
    have hexp : (f N + s * f (N + 1)) ^ 2 =
        (f N) ^ 2 + 2 * s * (f N * f (N + 1)) + s ^ 2 * (f (N + 1)) ^ 2 := by ring
    rw [hexp, hs]
    linarith

private theorem zero_of_step_zero (N : ℕ) (f : ℕ → ℚ) (s : ℚ) (hs : s ≠ 0)
    (hf0 : f 0 = 0) (hstep : ∀ t ∈ Finset.range N, f t + s * f (t + 1) = 0) :
    ∀ t ≤ N, f t = 0 := by
  intro t
  induction t with
  | zero => intro _; exact hf0
  | succ t ih =>
    intro ht
    have hprev : f t = 0 := ih (by omega)
    have hst : f t + s * f (t + 1) = 0 := hstep t (Finset.mem_range.mpr (by omega))
    rw [hprev, zero_add, mul_eq_zero] at hst
    exact hst.resolve_left hs

private theorem T_op_quad_eq_range {n : ℕ} (hn : 1 ≤ n) (a d : ℚ) (z : Fin n → ℚ) :
    let zr : ℕ → ℚ := fun t => if h : t < n then z ⟨t, h⟩ else 0
    (∑ i : Fin n, z i * T_op a d z i) =
      a * (∑ t ∈ Finset.range n, (zr t) ^ 2) +
      2 * d * (∑ t ∈ Finset.range (n - 1), zr t * zr (t + 1)) := by
  intro zr
  have hzr : ∀ i : Fin n, zr (i : ℕ) = z i := fun i => dif_pos i.isLt
  have hterm : ∀ i : Fin n, z i * T_op a d z i =
      a * (zr (i : ℕ)) ^ 2 +
      (∑ j : Fin n, if (i : ℕ) + 1 = (j : ℕ) then d * (zr (i : ℕ) * zr (j : ℕ)) else 0) +
      (∑ j : Fin n, if (j : ℕ) + 1 = (i : ℕ) then d * (zr (i : ℕ) * zr (j : ℕ)) else 0) := by
    intro i
    dsimp only [T_op, adjSum]
    rw [mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    have hdiag : z i * a * z i = a * (zr (i : ℕ)) ^ 2 := by rw [hzr]; ring
    have hadj : (∑ j : Fin n, z i * (d * if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then z j else 0)) =
        ∑ j : Fin n, ((if (i : ℕ) + 1 = (j : ℕ) then d * (zr (i : ℕ) * zr (j : ℕ)) else 0) +
          (if (j : ℕ) + 1 = (i : ℕ) then d * (zr (i : ℕ) * zr (j : ℕ)) else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hzr i, hzr j]
      by_cases h12 : (i : ℕ) + 1 = (j : ℕ)
      · rw [if_pos (Or.inl h12), if_pos h12, if_neg (by omega)]; ring
      · by_cases h21 : (j : ℕ) + 1 = (i : ℕ)
        · rw [if_pos (Or.inr h21), if_neg h12, if_pos h21]; ring
        · rw [if_neg (by tauto), if_neg h12, if_neg h21]; ring
    rw [hadj, Finset.sum_add_distrib]
    linarith
  simp_rw [hterm, Finset.sum_add_distrib]
  have p0 : (∑ i : Fin n, a * (zr (i : ℕ)) ^ 2) = a * ∑ t ∈ Finset.range n, (zr t) ^ 2 := by
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun t => (zr t) ^ 2) n]
  let g : ℕ → ℕ → ℚ := fun i j => if i + 1 = j then d * (zr i * zr j) else 0
  have p1 : (∑ i : Fin n, ∑ j : Fin n,
      if (i : ℕ) + 1 = (j : ℕ) then d * (zr (i : ℕ) * zr (j : ℕ)) else 0) =
      d * ∑ t ∈ Finset.range (n - 1), zr t * zr (t + 1) := by
    change (∑ i : Fin n, ∑ j : Fin n, g (i : ℕ) (j : ℕ)) = _
    have hfg : ∀ i : Fin n, (∑ j : Fin n, g (i : ℕ) (j : ℕ)) = ∑ j ∈ Finset.range n, g (i : ℕ) j :=
      fun i => Fin.sum_univ_eq_sum_range (g (i : ℕ)) n
    simp_rw [hfg]
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, g i j) n]
    exact range_adj_sum_rat n hn d zr
  have p2 : (∑ i : Fin n, ∑ j : Fin n,
      if (j : ℕ) + 1 = (i : ℕ) then d * (zr (i : ℕ) * zr (j : ℕ)) else 0) =
      d * ∑ t ∈ Finset.range (n - 1), zr t * zr (t + 1) := by
    rw [Finset.sum_comm]
    have hmul : ∀ j i : Fin n,
        (if (j : ℕ) + 1 = (i : ℕ) then d * (zr (i : ℕ) * zr (j : ℕ)) else 0) =
        (if (j : ℕ) + 1 = (i : ℕ) then d * (zr (j : ℕ) * zr (i : ℕ)) else 0) := by
      intro j i
      by_cases h : (j : ℕ) + 1 = (i : ℕ) <;> simp [h, mul_comm]
    simp_rw [hmul]
    exact p1
  rw [p0, p1, p2]
  ring

theorem T_op_pos_def {n : ℕ} (hn : 1 ≤ n) {a d : ℚ} (hd : d ≠ 0) (hsmall : 2 * |d| ≤ a)
    {z : Fin n → ℚ} (hz : z ≠ 0) :
    0 < ∑ i : Fin n, z i * T_op a d z i := by
  let zr : ℕ → ℚ := fun t => if h : t < n then z ⟨t, h⟩ else 0
  have hquad : (∑ i : Fin n, z i * T_op a d z i) =
      a * (∑ t ∈ Finset.range n, (zr t) ^ 2) +
      2 * d * (∑ t ∈ Finset.range (n - 1), zr t * zr (t + 1)) :=
    T_op_quad_eq_range hn a d z
  let s : ℚ := if 0 < d then 1 else -1
  have hs2 : s ^ 2 = 1 := by
    dsimp only [s]; split_ifs <;> norm_num
  have hs_ne : s ≠ 0 := by
    dsimp only [s]; split_ifs <;> norm_num
  have hds : |d| * s = d := by
    dsimp only [s]
    split_ifs with hpos
    · rw [abs_of_pos hpos, mul_one]
    · have hneg : d < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd
      rw [abs_of_neg hneg]
      ring
  let N : ℕ := n - 1
  have hN : N + 1 = n := by omega
  have hsos := sos_tridiag_aux N zr s hs2
  rw [hN] at hsos
  let ad : ℚ := |d|
  have hident : (∑ i : Fin n, z i * T_op a d z i) =
      (a - 2 * ad) * (∑ t ∈ Finset.range n, (zr t) ^ 2) +
      ad * ((∑ t ∈ Finset.range N, (zr t + s * zr (t + 1)) ^ 2) + (zr 0) ^ 2 + (zr N) ^ 2) := by
    rw [hquad]
    have hd_ad : d = ad * s := hds.symm
    calc a * (∑ t ∈ Finset.range n, (zr t) ^ 2) +
          2 * d * (∑ t ∈ Finset.range N, zr t * zr (t + 1))
        = (a - 2 * ad) * (∑ t ∈ Finset.range n, (zr t) ^ 2) +
          ad * (2 * (∑ t ∈ Finset.range n, (zr t) ^ 2) +
            2 * s * (∑ t ∈ Finset.range N, zr t * zr (t + 1))) := by
          rw [hd_ad]; ring
      _ = (a - 2 * ad) * (∑ t ∈ Finset.range n, (zr t) ^ 2) +
          ad * ((∑ t ∈ Finset.range N, (zr t + s * zr (t + 1)) ^ 2) + (zr 0) ^ 2 + (zr N) ^ 2) := by
          rw [← hsos]
  have hd_pos : 0 < |d| := abs_pos.mpr hd
  have h1_nonneg : 0 ≤ (a - 2 * |d|) * (∑ t ∈ Finset.range n, (zr t) ^ 2) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg (fun t _ => sq_nonneg (zr t)))
  have hsum_sq_nonneg : 0 ≤ ∑ t ∈ Finset.range N, (zr t + s * zr (t + 1)) ^ 2 :=
    Finset.sum_nonneg (fun t _ => sq_nonneg _)
  have h0_sq : 0 ≤ (zr 0) ^ 2 := sq_nonneg _
  have hN_sq : 0 ≤ (zr N) ^ 2 := sq_nonneg _
  by_contra hnotpos
  have hle : ∑ i : Fin n, z i * T_op a d z i ≤ 0 := not_lt.mp hnotpos
  rw [hident] at hle
  have hinner_nonpos : (∑ t ∈ Finset.range N, (zr t + s * zr (t + 1)) ^ 2) +
      (zr 0) ^ 2 + (zr N) ^ 2 ≤ 0 := by
    by_contra hgt
    have hpos2 : 0 < |d| * ((∑ t ∈ Finset.range N, (zr t + s * zr (t + 1)) ^ 2) +
        (zr 0) ^ 2 + (zr N) ^ 2) := mul_pos hd_pos (not_le.mp hgt)
    linarith
  have hzr0_sq : (zr 0) ^ 2 = 0 := by linarith
  have hzr0 : zr 0 = 0 := sq_eq_zero_iff.mp hzr0_sq
  have hsum_zero : ∑ t ∈ Finset.range N, (zr t + s * zr (t + 1)) ^ 2 = 0 := by linarith
  have hstep_sq : ∀ t ∈ Finset.range N, (zr t + s * zr (t + 1)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg _)).mp hsum_zero
  have hstep : ∀ t ∈ Finset.range N, zr t + s * zr (t + 1) = 0 :=
    fun t ht => sq_eq_zero_iff.mp (hstep_sq t ht)
  have hall := zero_of_step_zero N zr s hs_ne hzr0 hstep
  apply hz
  ext i
  have hi : (i : ℕ) ≤ N := by omega
  have hzi : zr (i : ℕ) = 0 := hall (i : ℕ) hi
  dsimp only [zr] at hzi
  rwa [dif_pos i.isLt] at hzi

theorem T_lin_injective {n : ℕ} (hn : 1 ≤ n) {a d : ℚ} (hd : d ≠ 0) (hsmall : 2 * |d| ≤ a) :
    Function.Injective (T_lin n a d) := by
  intro u v huv
  by_contra hne
  have hz : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hpos := T_op_pos_def hn hd hsmall hz
  have hzero : T_op a d (u - v) = 0 := by
    change T_lin n a d (u - v) = 0
    rw [map_sub, huv, sub_self]
  rw [hzero] at hpos
  simp at hpos

private theorem T_op_symm {n : ℕ} (a d : ℚ) (u v : Fin n → ℚ) :
    (∑ i : Fin n, u i * T_op a d v i) = ∑ i : Fin n, T_op a d u i * v i := by
  dsimp only [T_op, adjSum]
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; ring
  · have lhs_eq : (∑ i : Fin n, u i * (d * ∑ j : Fin n,
        if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then v j else 0)) =
        ∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then d * u i * v j else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
      · rw [if_pos h, if_pos h]; ring
      · rw [if_neg h, if_neg h]; ring
    have rhs_eq : (∑ j : Fin n, (d * ∑ i : Fin n,
        if (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) then u i else 0) * v j) =
        ∑ j : Fin n, ∑ i : Fin n,
          if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then d * u i * v j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
      · rw [if_pos (Or.symm h), if_pos h]
      · have h' : ¬ ((j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ)) := fun e => h (Or.symm e)
        rw [if_neg h', if_neg h]; ring
    rw [lhs_eq, rhs_eq, Finset.sum_comm]

theorem adjSum_zero {n : ℕ} (hn : 3 ≤ n) (z : Fin n → ℚ) :
    adjSum z ⟨0, by omega⟩ = z ⟨1, by omega⟩ := by
  dsimp only [adjSum]
  have hrew : ∀ j : Fin n,
      (if (0 : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = 0 then z j else 0) =
      if j = ⟨1, by omega⟩ then z j else 0 := by
    intro j
    by_cases hj : j = ⟨1, by omega⟩
    · subst hj; simp
    · have hval : (j : ℕ) ≠ 1 := fun e => hj (Fin.ext e)
      rw [if_neg (by omega), if_neg hj]
  simp_rw [hrew]
  rw [Finset.sum_ite_eq' Finset.univ ⟨1, by omega⟩ z, if_pos (Finset.mem_univ _)]

theorem adjSum_last {n : ℕ} (hn : 3 ≤ n) (z : Fin n → ℚ) :
    adjSum z ⟨n - 1, by omega⟩ = z ⟨n - 2, by omega⟩ := by
  dsimp only [adjSum]
  have hrew : ∀ j : Fin n,
      (if (n - 1 : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = n - 1 then z j else 0) =
      if j = ⟨n - 2, by omega⟩ then z j else 0 := by
    intro j
    by_cases hj : j = ⟨n - 2, by omega⟩
    · subst hj; rw [if_pos (Or.inr (by dsimp; omega)), if_pos rfl]
    · have hval : (j : ℕ) ≠ n - 2 := fun e => hj (Fin.ext e)
      have hjlt : (j : ℕ) < n := j.isLt
      rw [if_neg (by omega), if_neg hj]
  simp_rw [hrew]
  rw [Finset.sum_ite_eq' Finset.univ ⟨n - 2, by omega⟩ z, if_pos (Finset.mem_univ _)]

theorem adjSum_interior {n : ℕ} (z : Fin n → ℚ) (i : Fin n)
    (h0 : 0 < (i : ℕ)) (hn1 : (i : ℕ) + 1 < n) :
    adjSum z i = z ⟨(i : ℕ) - 1, by omega⟩ + z ⟨(i : ℕ) + 1, by omega⟩ := by
  dsimp only [adjSum]
  let im : Fin n := ⟨(i : ℕ) - 1, by omega⟩
  let ip : Fin n := ⟨(i : ℕ) + 1, by omega⟩
  have hrew : ∀ j : Fin n,
      (if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then z j else 0) =
      (if j = im then z j else 0) + (if j = ip then z j else 0) := by
    intro j
    by_cases hm : j = im
    · subst hm
      have hp : im ≠ ip := fun e => absurd (congrArg Fin.val e) (by dsimp [im, ip]; omega)
      rw [if_pos (Or.inr (by dsimp [im]; omega)), if_pos rfl, if_neg hp, add_zero]
    · by_cases hp : j = ip
      · subst hp
        rw [if_pos (Or.inl (by dsimp [ip])), if_neg hm, if_pos rfl, zero_add]
      · have hvm : (j : ℕ) ≠ (i : ℕ) - 1 := fun e => hm (Fin.ext e)
        have hvp : (j : ℕ) ≠ (i : ℕ) + 1 := fun e => hp (Fin.ext e)
        rw [if_neg (by omega), if_neg hm, if_neg hp, add_zero]
  simp_rw [hrew, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ im z, Finset.sum_ite_eq' Finset.univ ip z,
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]

private theorem T_op_ones {n : ℕ} (hn : 3 ≤ n) (a d : ℚ) (i : Fin n) :
    T_op a d (fun _ => 1) i =
      (a + 2 * d) - (if i = ⟨0, by omega⟩ then d else 0) -
        (if i = ⟨n - 1, by omega⟩ then d else 0) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let in1 : Fin n := ⟨n - 1, by omega⟩
  have h0n : i0 ≠ in1 := fun e => absurd (congrArg Fin.val e) (by dsimp [i0, in1]; omega)
  by_cases hi0 : i = i0
  · subst hi0
    dsimp only [T_op, i0]
    rw [adjSum_zero hn, if_pos rfl, if_neg h0n]
    ring
  · by_cases hin1 : i = in1
    · subst hin1
      dsimp only [T_op, in1]
      rw [adjSum_last hn, if_neg h0n.symm, if_pos rfl]
      ring
    · have hv0 : (i : ℕ) ≠ 0 := fun e => hi0 (Fin.ext e)
      have hvn1 : (i : ℕ) ≠ n - 1 := fun e => hin1 (Fin.ext e)
      have hilt : (i : ℕ) < n := i.isLt
      dsimp only [T_op]
      rw [adjSum_interior (fun _ => 1) i (by omega) (by omega), if_neg hi0, if_neg hin1]
      ring

private def revEquiv {n : ℕ} (_hn : 1 ≤ n) : Fin n ≃ Fin n where
  toFun i := ⟨n - 1 - (i : ℕ), by omega⟩
  invFun i := ⟨n - 1 - (i : ℕ), by omega⟩
  left_inv i := Fin.ext (by dsimp; have := i.isLt; omega)
  right_inv i := Fin.ext (by dsimp; have := i.isLt; omega)

private theorem T_op_comp_rev {n : ℕ} (hn : 1 ≤ n) (a d : ℚ) (z : Fin n → ℚ) :
    T_op a d (z ∘ revEquiv hn) = (T_op a d z) ∘ revEquiv hn := by
  ext i
  dsimp only [Function.comp_apply, T_op, adjSum]
  congr 2
  rw [← Equiv.sum_comp (revEquiv hn)
    (fun k => if ((revEquiv hn i : Fin n) : ℕ) + 1 = (k : ℕ) ∨
      (k : ℕ) + 1 = ((revEquiv hn i : Fin n) : ℕ) then z k else 0)]
  apply Finset.sum_congr rfl
  intro j _
  have hi : (i : ℕ) < n := i.isLt
  have hj : (j : ℕ) < n := j.isLt
  have heq : (((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) ↔
      (((revEquiv hn i : Fin n) : ℕ) + 1 = ((revEquiv hn j : Fin n) : ℕ) ∨
        ((revEquiv hn j : Fin n) : ℕ) + 1 = ((revEquiv hn i : Fin n) : ℕ))) := by
    dsimp [revEquiv]
    omega
  by_cases h : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
  · rw [if_pos h, if_pos (heq.mp h)]
  · rw [if_neg h, if_neg (fun e => h (heq.mpr e))]

private def M_op {n : ℕ} (A : Fin n → Finset (Fin n)) (z : Fin n → ℚ) (i : Fin n) : ℚ :=
  ∑ x ∈ A i, z x

private def MT_op {n : ℕ} (A : Fin n → Finset (Fin n)) (c : Fin n → ℚ) (x : Fin n) : ℚ :=
  ∑ i : Fin n, if x ∈ A i then c i else 0

private def MT_lin {n : ℕ} (A : Fin n → Finset (Fin n)) : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun := MT_op A
  map_add' u v := by
    ext x; dsimp only [MT_op, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; by_cases h : x ∈ A i <;> simp [h]
  map_smul' r u := by
    ext x; dsimp only [MT_op, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; by_cases h : x ∈ A i <;> simp [h]

private theorem M_MT_adjoint {n : ℕ} (A : Fin n → Finset (Fin n)) (c z : Fin n → ℚ) :
    (∑ i : Fin n, c i * M_op A z i) = ∑ x : Fin n, MT_op A c x * z x := by
  dsimp only [M_op, MT_op]
  have lhs_eq : ∀ i : Fin n, c i * (∑ x ∈ A i, z x) =
      ∑ x : Fin n, if x ∈ A i then c i * z x else 0 := by
    intro i
    rw [Finset.mul_sum]
    have hflt : (∑ x : Fin n, if x ∈ A i then c i * z x else 0) =
        ∑ x ∈ Finset.univ.filter (fun x => x ∈ A i), c i * z x :=
      (Finset.sum_filter _ _).symm
    rw [hflt]
    congr 1; ext x; simp
  simp_rw [lhs_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x ∈ A i <;> simp [h]

private theorem M_op_MT_op {n k l₁ l₂ : ℕ} {A : Fin n → Finset (Fin n)}
    (hk : ∀ i, (A i).card = k) (hP : PathIntersecting A l₁ l₂) (c : Fin n → ℚ) (i : Fin n) :
    M_op A (MT_op A c) i =
      T_op ((k : ℚ) - (l₂ : ℚ)) ((l₁ : ℚ) - (l₂ : ℚ)) c i + (l₂ : ℚ) * (∑ j : Fin n, c j) := by
  let aq : ℚ := (k : ℚ) - (l₂ : ℚ)
  let dq : ℚ := (l₁ : ℚ) - (l₂ : ℚ)
  dsimp only [M_op, MT_op]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin n, (∑ x ∈ A i, if x ∈ A j then c j else 0) =
      ((A i ∩ A j).card : ℚ) * c j := by
    intro j
    rw [← Finset.sum_filter]
    have hfeq : (A i).filter (fun x => x ∈ A j) = A i ∩ A j := by ext x; simp
    rw [hfeq, Finset.sum_const, nsmul_eq_mul]
  simp_rw [hinner]
  have hcard : ∀ j : Fin n, ((A i ∩ A j).card : ℚ) * c j =
      (l₂ : ℚ) * c j + (if i = j then aq * c j else 0) +
      (if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then dq * c j else 0) := by
    intro j
    by_cases hij : i = j
    · subst hij
      rw [Finset.inter_self, hk i, if_pos rfl, if_neg (by omega)]
      dsimp only [aq]; ring
    · rw [hP i j hij, if_neg hij]
      by_cases hadj : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
      · rw [if_pos hadj, if_pos hadj]
        dsimp only [dq]; ring
      · rw [if_neg hadj, if_neg hadj]
        ring
  simp_rw [hcard, Finset.sum_add_distrib]
  have p1 : (∑ j : Fin n, (l₂ : ℚ) * c j) = (l₂ : ℚ) * ∑ j : Fin n, c j :=
    (Finset.mul_sum _ _ _).symm
  have p2 : (∑ j : Fin n, if i = j then aq * c j else 0) = aq * c i := by
    rw [Finset.sum_ite_eq Finset.univ i (fun j => aq * c j), if_pos (Finset.mem_univ _)]
  have p3 : (∑ j : Fin n,
      if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then dq * c j else 0) =
      dq * adjSum c i := by
    dsimp only [adjSum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) <;> simp [h]
  rw [p1, p2, p3]
  dsimp only [T_op, aq, dq]
  ring

theorem extremal_tridiag_system {n k l₁ l₂ : ℕ} {A : Fin n → Finset (Fin n)}
    (hn : 3 ≤ n) (hl : l₁ ≠ l₂) (h : IsExtremalFamily n k l₁ l₂ A)
    (hsmall : 2 * |(l₁ : ℤ) - (l₂ : ℤ)| ≤ (k : ℤ) - (l₂ : ℤ)) :
    let aq : ℚ := (k : ℚ) - (l₂ : ℚ)
    let dq : ℚ := (l₁ : ℚ) - (l₂ : ℚ)
    let m_int : ℤ := ((k : ℤ) - (l₂ : ℤ) + 2 * ((l₁ : ℤ) - (l₂ : ℤ))) -
      ((k : ℤ) ^ 2 - (n : ℤ) * (l₂ : ℤ))
    ∃ y : Fin n → ℚ,
      T_op aq dq y = (fun _ => 1) ∧
      0 < (∑ i : Fin n, y i) ∧
      y ⟨n - 1, by omega⟩ = y ⟨0, by omega⟩ ∧
      (aq + 2 * dq) * (∑ i : Fin n, y i) - 2 * dq * y ⟨0, by omega⟩ = (n : ℚ) ∧
      (m_int : ℚ) * (∑ i : Fin n, y i) = 2 * dq * y ⟨0, by omega⟩ := by
  obtain ⟨_, hk, hP⟩ := h
  let aq : ℚ := (k : ℚ) - (l₂ : ℚ)
  let dq : ℚ := (l₁ : ℚ) - (l₂ : ℚ)
  let m_int : ℤ := ((k : ℤ) - (l₂ : ℤ) + 2 * ((l₁ : ℤ) - (l₂ : ℤ))) -
    ((k : ℤ) ^ 2 - (n : ℤ) * (l₂ : ℤ))
  have hn1 : 1 ≤ n := by omega
  have hdq_ne : dq ≠ 0 := by
    dsimp only [dq]
    intro e
    have hkeq : (l₁ : ℚ) = (l₂ : ℚ) := sub_eq_zero.mp e
    exact hl (Nat.cast_injective hkeq)
  have hsmall_q : 2 * |dq| ≤ aq := by
    have hcast : ((2 * |(l₁ : ℤ) - (l₂ : ℤ)| : ℤ) : ℚ) ≤ (((k : ℤ) - (l₂ : ℤ) : ℤ) : ℚ) :=
      Int.cast_le.mpr hsmall
    push_cast at hcast
    exact hcast
  have hinjT : Function.Injective (T_lin n aq dq) := T_lin_injective hn1 hdq_ne hsmall_q
  have hsurjT : Function.Surjective (T_lin n aq dq) := LinearMap.surjective_of_injective hinjT
  obtain ⟨y, hy⟩ := hsurjT (fun _ => 1)
  change T_op aq dq y = (fun _ => 1) at hy
  have hy_ne : y ≠ 0 := by
    intro hy0
    have h0 : T_op aq dq y ⟨0, by omega⟩ = 1 := congrFun hy ⟨0, by omega⟩
    rw [hy0] at h0
    dsimp only [T_op, adjSum, Pi.zero_apply] at h0
    simp at h0
  let S : ℚ := ∑ i : Fin n, y i
  have hS_pos : 0 < S := by
    have h1 : S = ∑ i : Fin n, y i * T_op aq dq y i := by
      rw [hy]; dsimp only [S]; simp
    rw [h1]
    exact T_op_pos_def hn1 hdq_ne hsmall_q hy_ne
  have hy_rev : y ⟨n - 1, by omega⟩ = y ⟨0, by omega⟩ := by
    have hrev_eq : T_lin n aq dq (y ∘ revEquiv hn1) = T_lin n aq dq y := by
      change T_op aq dq (y ∘ revEquiv hn1) = T_op aq dq y
      rw [T_op_comp_rev hn1 aq dq y, hy]
      rfl
    have heq := hinjT hrev_eq
    have h0 := congrFun heq ⟨0, by omega⟩
    have hidx : revEquiv hn1 ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ :=
      Fin.ext (by dsimp [revEquiv])
    dsimp only [Function.comp_apply] at h0
    rwa [hidx] at h0
  have hbdy : (aq + 2 * dq) * S - 2 * dq * y ⟨0, by omega⟩ = (n : ℚ) := by
    have h1 : (∑ i : Fin n, T_op aq dq y i * (1 : ℚ)) = (n : ℚ) := by
      rw [hy]; simp
    have h2 : (∑ i : Fin n, T_op aq dq y i * (1 : ℚ)) =
        ∑ i : Fin n, y i * T_op aq dq (fun _ => 1) i :=
      (T_op_symm aq dq y (fun _ => 1)).symm
    rw [h2] at h1
    simp_rw [T_op_ones hn aq dq] at h1
    have hexp : (∑ i : Fin n, y i * ((aq + 2 * dq) -
        (if i = ⟨0, by omega⟩ then dq else 0) -
        (if i = ⟨n - 1, by omega⟩ then dq else 0))) =
        (aq + 2 * dq) * S - dq * y ⟨0, by omega⟩ - dq * y ⟨n - 1, by omega⟩ := by
      have hterm : ∀ i : Fin n, y i * ((aq + 2 * dq) -
          (if i = ⟨0, by omega⟩ then dq else 0) -
          (if i = ⟨n - 1, by omega⟩ then dq else 0)) =
          (aq + 2 * dq) * y i -
          (if i = ⟨0, by omega⟩ then dq * y i else 0) -
          (if i = ⟨n - 1, by omega⟩ then dq * y i else 0) := by
        intro i
        by_cases h0 : i = ⟨0, by omega⟩
        · by_cases hn' : i = ⟨n - 1, by omega⟩
          · rw [if_pos h0, if_pos hn', if_pos h0, if_pos hn']; ring
          · rw [if_pos h0, if_neg hn', if_pos h0, if_neg hn']; ring
        · by_cases hn' : i = ⟨n - 1, by omega⟩
          · rw [if_neg h0, if_pos hn', if_neg h0, if_pos hn']; ring
          · rw [if_neg h0, if_neg hn', if_neg h0, if_neg hn']; ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum,
        Finset.sum_ite_eq' Finset.univ ⟨0, by omega⟩ (fun i => dq * y i),
        Finset.sum_ite_eq' Finset.univ ⟨n - 1, by omega⟩ (fun i => dq * y i),
        if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
    rw [hexp, hy_rev] at h1
    linarith
  have hinjMT : Function.Injective (MT_lin A) := by
    intro u v huv
    by_contra hne
    have hw : u - v ≠ 0 := sub_ne_zero.mpr hne
    have hMT0 : MT_op A (u - v) = 0 := by
      change MT_lin A (u - v) = 0
      rw [map_sub, huv, sub_self]
    have hadj0 : (∑ i : Fin n, (u - v) i * M_op A (MT_op A (u - v)) i) = 0 := by
      rw [M_MT_adjoint A (u - v) (MT_op A (u - v)), hMT0]
      simp
    simp_rw [M_op_MT_op hk hP (u - v)] at hadj0
    have hsplit : (∑ i : Fin n, (u - v) i * (T_op aq dq (u - v) i +
        (l₂ : ℚ) * (∑ j : Fin n, (u - v) j))) =
        (∑ i : Fin n, (u - v) i * T_op aq dq (u - v) i) +
        (l₂ : ℚ) * (∑ j : Fin n, (u - v) j) ^ 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_mul]
      ring
    rw [hsplit] at hadj0
    have hTpos := T_op_pos_def hn1 hdq_ne hsmall_q hw
    have hl2_nonneg : 0 ≤ (l₂ : ℚ) * (∑ j : Fin n, (u - v) j) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg l₂) (sq_nonneg _)
    linarith
  have hsurjMT : Function.Surjective (MT_lin A) := LinearMap.surjective_of_injective hinjMT
  let z : Fin n → ℚ := fun x => (k : ℚ) * MT_op A y x - (1 + (l₂ : ℚ) * S)
  have hMz : ∀ i : Fin n, M_op A z i = 0 := by
    intro i
    have hM1 : M_op A (fun _ => 1) i = (k : ℚ) := by
      dsimp only [M_op]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hk i]
    have hMMTy : M_op A (MT_op A y) i = 1 + (l₂ : ℚ) * S := by
      rw [M_op_MT_op hk hP y i]
      have hyi : T_op aq dq y i = 1 := congrFun hy i
      rw [hyi]
    have hexp : M_op A z i = (k : ℚ) * M_op A (MT_op A y) i -
        (1 + (l₂ : ℚ) * S) * M_op A (fun _ => 1) i := by
      dsimp only [M_op, z]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, mul_one]
      ring
    rw [hexp, hMMTy, hM1]
    ring
  obtain ⟨c, hc⟩ := hsurjMT z
  change MT_op A c = z at hc
  have hz_sq : (∑ x : Fin n, (z x) ^ 2) = 0 := by
    calc (∑ x : Fin n, (z x) ^ 2)
        = ∑ x : Fin n, MT_op A c x * z x := by
          rw [hc]; apply Finset.sum_congr rfl; intro x _; ring
      _ = ∑ i : Fin n, c i * M_op A z i := (M_MT_adjoint A c z).symm
      _ = 0 := by simp_rw [hMz, mul_zero, Finset.sum_const_zero]
  have hz0 : ∀ x : Fin n, z x = 0 := by
    intro x
    have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg (z t))).mp hz_sq x (Finset.mem_univ x)
    exact sq_eq_zero_iff.mp hsq0
  have hMTy : ∀ x : Fin n, (k : ℚ) * MT_op A y x = 1 + (l₂ : ℚ) * S :=
    fun x => sub_eq_zero.mp (hz0 x)
  have hsum1 : (∑ x : Fin n, (k : ℚ) * MT_op A y x) = (n : ℚ) * (1 + (l₂ : ℚ) * S) := by
    simp_rw [hMTy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum2 : (∑ x : Fin n, (k : ℚ) * MT_op A y x) = (k : ℚ) ^ 2 * S := by
    rw [← Finset.mul_sum]
    have hMT1 : (∑ x : Fin n, MT_op A y x) = (k : ℚ) * S := by
      calc (∑ x : Fin n, MT_op A y x)
          = ∑ x : Fin n, MT_op A y x * (1 : ℚ) := by simp
        _ = ∑ i : Fin n, y i * M_op A (fun _ => 1) i := (M_MT_adjoint A y (fun _ => 1)).symm
        _ = ∑ i : Fin n, y i * (k : ℚ) := by
            apply Finset.sum_congr rfl
            intro i _
            dsimp only [M_op]
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, hk i]
        _ = (k : ℚ) * S := by dsimp only [S]; rw [← Finset.sum_mul]; ring
    rw [hMT1]; ring
  have hC1 : ((k : ℚ) ^ 2 - (n : ℚ) * (l₂ : ℚ)) * S = (n : ℚ) := by linarith
  have hm_eq : (m_int : ℚ) * S = 2 * dq * y ⟨0, by omega⟩ := by
    have hm_cast : (m_int : ℚ) = (aq + 2 * dq) - ((k : ℚ) ^ 2 - (n : ℚ) * (l₂ : ℚ)) := by
      dsimp only [m_int, aq, dq]
      push_cast
      ring
    rw [hm_cast]
    linarith
  exact ⟨y, hy, hS_pos, hy_rev, hbdy, hm_eq⟩

private theorem exists_leftmost_min {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℚ) :
    ∃ i₁ : Fin n, (∀ j : Fin n, y i₁ ≤ y j) ∧ (∀ j : Fin n, j < i₁ → y i₁ < y j) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨m0, _, hm0⟩ := Finset.exists_min_image Finset.univ y hne
  let Smin : Finset (Fin n) := Finset.univ.filter (fun i => y i = y m0)
  have hSne : Smin.Nonempty := ⟨m0, Finset.mem_filter.mpr ⟨Finset.mem_univ m0, rfl⟩⟩
  let i₁ : Fin n := Smin.min' hSne
  have hi₁_mem : i₁ ∈ Smin := Finset.min'_mem Smin hSne
  have hi₁_eq : y i₁ = y m0 := (Finset.mem_filter.mp hi₁_mem).2
  refine ⟨i₁, fun j => ?_, fun j hj => ?_⟩
  · rw [hi₁_eq]; exact hm0 j (Finset.mem_univ j)
  · have hle : y i₁ ≤ y j := by rw [hi₁_eq]; exact hm0 j (Finset.mem_univ j)
    apply lt_of_le_of_ne hle
    intro heq
    have hj_mem : j ∈ Smin := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.symm.trans hi₁_eq⟩
    exact not_le_of_gt hj (Finset.min'_le Smin j hj_mem)

private theorem exists_leftmost_max {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℚ) :
    ∃ i₂ : Fin n, (∀ j : Fin n, y j ≤ y i₂) ∧ (∀ j : Fin n, j < i₂ → y j < y i₂) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨M0, _, hM0⟩ := Finset.exists_max_image Finset.univ y hne
  let Smax : Finset (Fin n) := Finset.univ.filter (fun i => y i = y M0)
  have hSne : Smax.Nonempty := ⟨M0, Finset.mem_filter.mpr ⟨Finset.mem_univ M0, rfl⟩⟩
  let i₂ : Fin n := Smax.min' hSne
  have hi₂_mem : i₂ ∈ Smax := Finset.min'_mem Smax hSne
  have hi₂_eq : y i₂ = y M0 := (Finset.mem_filter.mp hi₂_mem).2
  refine ⟨i₂, fun j => ?_, fun j hj => ?_⟩
  · rw [hi₂_eq]; exact hM0 j (Finset.mem_univ j)
  · have hle : y j ≤ y i₂ := by rw [hi₂_eq]; exact hM0 j (Finset.mem_univ j)
    apply lt_of_le_of_ne hle
    intro heq
    have hj_mem : j ∈ Smax := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.trans hi₂_eq⟩
    exact not_le_of_gt hj (Finset.min'_le Smax j hj_mem)

private theorem row_zero {n : ℕ} (hn : 3 ≤ n) {a d : ℚ} {y : Fin n → ℚ}
    (hy : T_op a d y = fun _ => 1) :
    a * y ⟨0, by omega⟩ + d * y ⟨1, by omega⟩ = 1 := by
  have h := congrFun hy ⟨0, by omega⟩
  dsimp only [T_op] at h
  rwa [adjSum_zero hn] at h

private theorem row_last {n : ℕ} (hn : 3 ≤ n) {a d : ℚ} {y : Fin n → ℚ}
    (hy : T_op a d y = fun _ => 1) :
    a * y ⟨n - 1, by omega⟩ + d * y ⟨n - 2, by omega⟩ = 1 := by
  have h := congrFun hy ⟨n - 1, by omega⟩
  dsimp only [T_op] at h
  rwa [adjSum_last hn] at h

private theorem row_interior {n : ℕ} {a d : ℚ} {y : Fin n → ℚ}
    (hy : T_op a d y = fun _ => 1) (i : Fin n) (h0 : 0 < (i : ℕ)) (hn1 : (i : ℕ) + 1 < n) :
    a * y i + d * (y ⟨(i : ℕ) - 1, by omega⟩ + y ⟨(i : ℕ) + 1, by omega⟩) = 1 := by
  have h := congrFun hy i
  dsimp only [T_op] at h
  rwa [adjSum_interior y i h0 hn1] at h

private theorem tridiag_bound_pos_d {n : ℕ} (hn : 3 ≤ n) {aq dq : ℚ} {y : Fin n → ℚ}
    (hd1 : 1 ≤ dq) (hsmall : 2 * dq ≤ aq) (h2a : 2 * aq ≤ (n : ℚ))
    (hy : T_op aq dq y = fun _ => 1)
    (hS_pos : 0 < ∑ i : Fin n, y i)
    (hbdy : (aq + 2 * dq) * (∑ i : Fin n, y i) - 2 * dq * y ⟨0, by omega⟩ = (n : ℚ)) :
    0 < 2 * dq * y ⟨0, by omega⟩ ∧ 2 * dq * y ⟨0, by omega⟩ < ∑ i : Fin n, y i := by
  obtain ⟨i₁, hmin, hmin_lt⟩ := exists_leftmost_min (by omega) y
  obtain ⟨i₂, hmax, hmax_lt⟩ := exists_leftmost_max (by omega) y
  let m : ℚ := y i₁
  let M : ℚ := y i₂
  have hM_pos : 0 < M := by
    by_contra hle
    have hM0 : M ≤ 0 := not_lt.mp hle
    have hall0 : ∀ j : Fin n, y j ≤ 0 := fun j => (hmax j).trans hM0
    have hS0 : ∑ j : Fin n, y j ≤ 0 := Finset.sum_nonpos (fun j _ => hall0 j)
    linarith
  have hm_nonneg : 0 ≤ m := by
    by_contra hm_neg
    have hm : m < 0 := not_le.mp hm_neg
    have hne : i₁ ≠ i₂ := by
      intro e
      have heq : m = M := congrArg y e
      linarith
    have c1 : (1 ≤ aq * m + 2 * dq * M) ∧ (i₁ < i₂ → 1 < aq * m + 2 * dq * M) := by
      by_cases h0 : (i₁ : ℕ) = 0
      · have hi : i₁ = ⟨0, by omega⟩ := Fin.ext h0
        have hr := row_zero hn hy
        rw [← hi] at hr
        have hle1 : dq * y ⟨1, by omega⟩ ≤ dq * M :=
          mul_le_mul_of_nonneg_left (hmax _) (by linarith)
        have hdM : 0 < dq * M := mul_pos (by linarith) hM_pos
        exact ⟨by dsimp [m]; linarith, fun _ => by dsimp [m]; linarith⟩
      · by_cases hn1 : (i₁ : ℕ) = n - 1
        · have hi : i₁ = ⟨n - 1, by omega⟩ := Fin.ext hn1
          have hr := row_last hn hy
          rw [← hi] at hr
          have hle1 : dq * y ⟨n - 2, by omega⟩ ≤ dq * M :=
            mul_le_mul_of_nonneg_left (hmax _) (by linarith)
          have hdM : 0 < dq * M := mul_pos (by linarith) hM_pos
          exact ⟨by dsimp [m]; linarith, fun _ => by dsimp [m]; linarith⟩
        · have hilt : (i₁ : ℕ) < n := i₁.isLt
          have h0' : 0 < (i₁ : ℕ) := by omega
          have hn1' : (i₁ : ℕ) + 1 < n := by omega
          have hr := row_interior hy i₁ h0' hn1'
          let il : Fin n := ⟨(i₁ : ℕ) - 1, by omega⟩
          let ir : Fin n := ⟨(i₁ : ℕ) + 1, by omega⟩
          change aq * y i₁ + dq * (y il + y ir) = 1 at hr
          have hle_sum : dq * (y il + y ir) ≤ 2 * dq * M := by
            have := hmax il; have := hmax ir
            have : y il + y ir ≤ 2 * M := by linarith
            have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ dq)
            linarith
          refine ⟨by dsimp [m]; linarith, fun hlt => ?_⟩
          have hil_lt : il < i₂ := lt_trans (show (i₁ : ℕ) - 1 < (i₁ : ℕ) by omega) hlt
          have hyil_lt : y il < M := hmax_lt il hil_lt
          have hyir_le : y ir ≤ M := hmax ir
          have hlt_sum : dq * (y il + y ir) < 2 * dq * M := by
            have : y il + y ir < 2 * M := by linarith
            have := mul_lt_mul_of_pos_left this (by linarith : 0 < dq)
            linarith
          dsimp [m]; linarith
    have c2 : (aq * M + 2 * dq * m ≤ 1) ∧ (i₂ < i₁ → aq * M + 2 * dq * m < 1) := by
      by_cases h0 : (i₂ : ℕ) = 0
      · have hi : i₂ = ⟨0, by omega⟩ := Fin.ext h0
        have hr := row_zero hn hy
        rw [← hi] at hr
        have hge1 : dq * m ≤ dq * y ⟨1, by omega⟩ :=
          mul_le_mul_of_nonneg_left (hmin _) (by linarith)
        have hdm : dq * m < 0 := mul_neg_of_pos_of_neg (by linarith) hm
        exact ⟨by dsimp [M]; linarith, fun _ => by dsimp [M]; linarith⟩
      · by_cases hn1 : (i₂ : ℕ) = n - 1
        · have hi : i₂ = ⟨n - 1, by omega⟩ := Fin.ext hn1
          have hr := row_last hn hy
          rw [← hi] at hr
          have hge1 : dq * m ≤ dq * y ⟨n - 2, by omega⟩ :=
            mul_le_mul_of_nonneg_left (hmin _) (by linarith)
          have hdm : dq * m < 0 := mul_neg_of_pos_of_neg (by linarith) hm
          exact ⟨by dsimp [M]; linarith, fun _ => by dsimp [M]; linarith⟩
        · have hilt : (i₂ : ℕ) < n := i₂.isLt
          have h0' : 0 < (i₂ : ℕ) := by omega
          have hn1' : (i₂ : ℕ) + 1 < n := by omega
          have hr := row_interior hy i₂ h0' hn1'
          let il : Fin n := ⟨(i₂ : ℕ) - 1, by omega⟩
          let ir : Fin n := ⟨(i₂ : ℕ) + 1, by omega⟩
          change aq * y i₂ + dq * (y il + y ir) = 1 at hr
          have hge_sum : 2 * dq * m ≤ dq * (y il + y ir) := by
            have := hmin il; have := hmin ir
            have : 2 * m ≤ y il + y ir := by linarith
            have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ dq)
            linarith
          refine ⟨by dsimp [M]; linarith, fun hlt => ?_⟩
          have hil_lt : il < i₁ := lt_trans (show (i₂ : ℕ) - 1 < (i₂ : ℕ) by omega) hlt
          have hyil_gt : m < y il := hmin_lt il hil_lt
          have hyir_ge : m ≤ y ir := hmin ir
          have hgt_sum : 2 * dq * m < dq * (y il + y ir) := by
            have : 2 * m < y il + y ir := by linarith
            have := mul_lt_mul_of_pos_left this (by linarith : 0 < dq)
            linarith
          dsimp [M]; linarith
    have hgap : 0 ≤ (aq - 2 * dq) * (M - m) := mul_nonneg (by linarith) (by linarith)
    have hexp : (aq - 2 * dq) * (M - m) = (aq * M + 2 * dq * m) - (aq * m + 2 * dq * M) := by ring
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := c1.2 hlt; have := c2.1; linarith
    · have := c1.1; have := c2.2 hgt; linarith
  have hy_nonneg : ∀ j : Fin n, 0 ≤ y j := fun j => hm_nonneg.trans (hmin j)
  have hr0 := row_zero hn hy
  have hdy1 : 0 ≤ dq * y ⟨1, by omega⟩ := mul_nonneg (by linarith) (hy_nonneg _)
  have hay0_le : aq * y ⟨0, by omega⟩ ≤ 1 := by linarith
  have hy0_pos : 0 < y ⟨0, by omega⟩ := by
    apply lt_of_le_of_ne (hy_nonneg _)
    intro heq
    have hy0_z : y ⟨0, by omega⟩ = 0 := heq.symm
    rw [hy0_z, mul_zero, zero_add] at hr0
    have hr1 := row_interior hy ⟨1, by omega⟩ (show 0 < ((⟨1, by omega⟩ : Fin n) : ℕ) by dsimp; omega)
      (show ((⟨1, by omega⟩ : Fin n) : ℕ) + 1 < n by dsimp; omega)
    have h0_eq : (⟨((⟨1, by omega⟩ : Fin n) : ℕ) - 1, by dsimp; omega⟩ : Fin n) = ⟨0, by omega⟩ := rfl
    have h2_eq : (⟨((⟨1, by omega⟩ : Fin n) : ℕ) + 1, by dsimp; omega⟩ : Fin n) = ⟨2, by omega⟩ := rfl
    rw [h0_eq, h2_eq, hy0_z, zero_add] at hr1
    have hmul : aq * (dq * y ⟨1, by omega⟩) + dq ^ 2 * y ⟨2, by omega⟩ = dq := by
      calc aq * (dq * y ⟨1, by omega⟩) + dq ^ 2 * y ⟨2, by omega⟩
          = dq * (aq * y ⟨1, by omega⟩ + dq * y ⟨2, by omega⟩) := by ring
        _ = dq * 1 := by rw [hr1]
        _ = dq := mul_one dq
    rw [hr0, mul_one] at hmul
    have hd2y2 : 0 ≤ dq ^ 2 * y ⟨2, by omega⟩ := mul_nonneg (sq_nonneg dq) (hy_nonneg _)
    linarith
  have h2dy0_pos : 0 < 2 * dq * y ⟨0, by omega⟩ :=
    mul_pos (by linarith) hy0_pos
  have h2dy0_le1 : 2 * dq * y ⟨0, by omega⟩ ≤ 1 := by
    have h1 : 2 * dq * y ⟨0, by omega⟩ ≤ aq * y ⟨0, by omega⟩ :=
      mul_le_mul_of_nonneg_right hsmall (le_of_lt hy0_pos)
    linarith
  refine ⟨h2dy0_pos, ?_⟩
  have hcoeff_nonneg : 0 ≤ aq + 2 * dq - 1 := by linarith
  have hprod_le : (aq + 2 * dq - 1) * (2 * dq * y ⟨0, by omega⟩) ≤ aq + 2 * dq - 1 := by
    have := mul_le_mul_of_nonneg_left h2dy0_le1 hcoeff_nonneg
    linarith
  have hlt_n : (aq + 2 * dq - 1) * (2 * dq * y ⟨0, by omega⟩) < (n : ℚ) := by linarith
  have hmul_lt : (aq + 2 * dq) * (2 * dq * y ⟨0, by omega⟩) < (aq + 2 * dq) * (∑ i : Fin n, y i) := by
    have h1 : (aq + 2 * dq) * (2 * dq * y ⟨0, by omega⟩) =
        (aq + 2 * dq - 1) * (2 * dq * y ⟨0, by omega⟩) + 2 * dq * y ⟨0, by omega⟩ := by ring
    linarith
  exact lt_of_mul_lt_mul_left hmul_lt (by linarith : 0 ≤ aq + 2 * dq)

private theorem tridiag_bound_neg_d {n : ℕ} (hn : 3 ≤ n) {aq bq : ℚ} {y : Fin n → ℚ}
    (hb1 : 1 ≤ bq) (hsmall : 2 * bq ≤ aq) (h2a : 2 * aq ≤ (n : ℚ))
    (hy : T_op aq (-bq) y = fun _ => 1)
    (hS_pos : 0 < ∑ i : Fin n, y i)
    (hy_rev : y ⟨n - 1, by omega⟩ = y ⟨0, by omega⟩) :
    0 < 2 * bq * y ⟨0, by omega⟩ ∧ 2 * bq * y ⟨0, by omega⟩ < ∑ i : Fin n, y i := by
  obtain ⟨i₁, hmin, hmin_lt⟩ := exists_leftmost_min (by omega) y
  obtain ⟨i₂, hmax, _⟩ := exists_leftmost_max (by omega) y
  let m : ℚ := y i₁
  let M : ℚ := y i₂
  have hM_pos : 0 < M := by
    by_contra hle
    have hM0 : M ≤ 0 := not_lt.mp hle
    have hS0 : ∑ j : Fin n, y j ≤ 0 := Finset.sum_nonpos (fun j _ => (hmax j).trans hM0)
    linarith
  have hM_bound : (aq - 2 * bq) * M ≤ 1 := by
    by_cases h0 : (i₂ : ℕ) = 0
    · have hi : i₂ = ⟨0, by omega⟩ := Fin.ext h0
      have hr := row_zero hn hy
      rw [← hi] at hr
      have hle1 : bq * y ⟨1, by omega⟩ ≤ bq * M :=
        mul_le_mul_of_nonneg_left (hmax _) (by linarith)
      have hbM : 0 < bq * M := mul_pos (by linarith) hM_pos
      dsimp [M] at *; linarith
    · by_cases hn1 : (i₂ : ℕ) = n - 1
      · have hi : i₂ = ⟨n - 1, by omega⟩ := Fin.ext hn1
        have hr := row_last hn hy
        rw [← hi] at hr
        have hle1 : bq * y ⟨n - 2, by omega⟩ ≤ bq * M :=
          mul_le_mul_of_nonneg_left (hmax _) (by linarith)
        have hbM : 0 < bq * M := mul_pos (by linarith) hM_pos
        dsimp [M] at *; linarith
      · have hilt : (i₂ : ℕ) < n := i₂.isLt
        have hr := row_interior hy i₂ (by omega) (by omega)
        let il : Fin n := ⟨(i₂ : ℕ) - 1, by omega⟩
        let ir : Fin n := ⟨(i₂ : ℕ) + 1, by omega⟩
        change aq * y i₂ + (-bq) * (y il + y ir) = 1 at hr
        have hle_sum : bq * (y il + y ir) ≤ 2 * bq * M := by
          have := hmax il; have := hmax ir
          have : y il + y ir ≤ 2 * M := by linarith
          have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ bq)
          linarith
        dsimp [M] at *; linarith
  have hi₁_bdy : (i₁ : ℕ) = 0 ∨ (i₁ : ℕ) = n - 1 := by
    by_contra hnot
    have hilt : (i₁ : ℕ) < n := i₁.isLt
    have h0' : 0 < (i₁ : ℕ) := by omega
    have hn1' : (i₁ : ℕ) + 1 < n := by omega
    have hr := row_interior hy i₁ h0' hn1'
    let il : Fin n := ⟨(i₁ : ℕ) - 1, by omega⟩
    let ir : Fin n := ⟨(i₁ : ℕ) + 1, by omega⟩
    change aq * y i₁ + (-bq) * (y il + y ir) = 1 at hr
    have hil_lt : il < i₁ := show (i₁ : ℕ) - 1 < (i₁ : ℕ) by omega
    have hyil_gt : m < y il := hmin_lt il hil_lt
    have hyir_ge : m ≤ y ir := hmin ir
    have hgt_sum : 2 * bq * m < bq * (y il + y ir) := by
      have : 2 * m < y il + y ir := by linarith
      have := mul_lt_mul_of_pos_left this (by linarith : 0 < bq)
      linarith
    have h1_lt : 1 < (aq - 2 * bq) * m := by dsimp [m] at *; linarith
    by_cases hm0 : m ≤ 0
    · have hnp : (aq - 2 * bq) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hm0
      linarith
    · have hleM : (aq - 2 * bq) * m ≤ (aq - 2 * bq) * M :=
        mul_le_mul_of_nonneg_left (hmax i₁) (by linarith)
      linarith
  have hm_eq_y0 : m = y ⟨0, by omega⟩ := by
    rcases hi₁_bdy with h0 | hn1
    · exact congrArg y (Fin.ext h0)
    · have hi : i₁ = ⟨n - 1, by omega⟩ := Fin.ext hn1
      dsimp [m]; rw [hi, hy_rev]
  have hy0_le : ∀ j : Fin n, y ⟨0, by omega⟩ ≤ y j := by
    intro j; rw [← hm_eq_y0]; exact hmin j
  have hy0_pos : 0 < y ⟨0, by omega⟩ := by
    have hr0 := row_zero hn hy
    have hge1 : bq * y ⟨0, by omega⟩ ≤ bq * y ⟨1, by omega⟩ :=
      mul_le_mul_of_nonneg_left (hy0_le _) (by linarith)
    have h1_le : 1 ≤ (aq - bq) * y ⟨0, by omega⟩ := by linarith
    by_contra hnp
    have hle0 : (aq - bq) * y ⟨0, by omega⟩ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.mp hnp)
    linarith
  have hS_ge : (n : ℚ) * y ⟨0, by omega⟩ ≤ ∑ j : Fin n, y j := by
    have hsum : (∑ _j : Fin n, y ⟨0, by omega⟩) ≤ ∑ j : Fin n, y j :=
      Finset.sum_le_sum (fun j _ => hy0_le j)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
  have h4b_le_n : 4 * bq ≤ (n : ℚ) := by linarith
  have h4by0_le : 4 * bq * y ⟨0, by omega⟩ ≤ (n : ℚ) * y ⟨0, by omega⟩ :=
    mul_le_mul_of_nonneg_right h4b_le_n (le_of_lt hy0_pos)
  exact ⟨mul_pos (by linarith) hy0_pos, by linarith⟩

theorem no_extremal_small_ratio {n k l₁ l₂ : ℕ} {A : Fin n → Finset (Fin n)}
    (hn : 3 ≤ n) (hl : l₁ ≠ l₂) (h : IsExtremalFamily n k l₁ l₂ A)
    (h2a : 2 * ((k : ℤ) - (l₂ : ℤ)) ≤ (n : ℤ))
    (hsmall : 2 * |(l₁ : ℤ) - (l₂ : ℤ)| ≤ (k : ℤ) - (l₂ : ℤ)) : False := by
  obtain ⟨y, hy, hS_pos, hy_rev, hbdy, hm_eq⟩ := extremal_tridiag_system hn hl h hsmall
  let aq : ℚ := (k : ℚ) - (l₂ : ℚ)
  let dq : ℚ := (l₁ : ℚ) - (l₂ : ℚ)
  let S : ℚ := ∑ i : Fin n, y i
  let m_int : ℤ := ((k : ℤ) - (l₂ : ℤ) + 2 * ((l₁ : ℤ) - (l₂ : ℤ))) -
    ((k : ℤ) ^ 2 - (n : ℤ) * (l₂ : ℤ))
  have h2a_q : 2 * aq ≤ (n : ℚ) := by
    have hcast : ((2 * ((k : ℤ) - (l₂ : ℤ)) : ℤ) : ℚ) ≤ ((n : ℤ) : ℚ) := Int.cast_le.mpr h2a
    push_cast at hcast
    exact hcast
  have hbounds : 0 < |2 * dq * y ⟨0, by omega⟩| ∧ |2 * dq * y ⟨0, by omega⟩| < S := by
    rcases lt_or_gt_of_ne hl with hlt | hgt
    · -- l₁ < l₂, so dq < 0
      let bq : ℚ := (l₂ : ℚ) - (l₁ : ℚ)
      have hdq_eq : dq = -bq := by dsimp [dq, bq]; ring
      have hb1_z : (1 : ℤ) ≤ (l₂ : ℤ) - (l₁ : ℤ) := by omega
      have hb1 : 1 ≤ bq := by
        have := Int.cast_le (R := ℚ).mpr hb1_z
        push_cast at this; exact this
      have hsmall_b : 2 * bq ≤ aq := by
        have h1 : 2 * ((l₂ : ℤ) - (l₁ : ℤ)) ≤ (k : ℤ) - (l₂ : ℤ) := by
          have habs : |(l₁ : ℤ) - (l₂ : ℤ)| = -((l₁ : ℤ) - (l₂ : ℤ)) :=
            abs_of_neg (by omega)
          linarith
        have := Int.cast_le (R := ℚ).mpr h1
        push_cast at this; exact this
      have hy_neg : T_op aq (-bq) y = fun _ => 1 := by rwa [← hdq_eq]
      obtain ⟨hpos, hltS⟩ := tridiag_bound_neg_d hn hb1 hsmall_b h2a_q hy_neg hS_pos hy_rev
      have habs_eq : |2 * dq * y ⟨0, by omega⟩| = 2 * bq * y ⟨0, by omega⟩ := by
        rw [hdq_eq]
        have : 2 * (-bq) * y ⟨0, by omega⟩ = -(2 * bq * y ⟨0, by omega⟩) := by ring
        rw [this, abs_neg, abs_of_pos hpos]
      rw [habs_eq]
      exact ⟨hpos, hltS⟩
    · -- l₂ < l₁, so dq > 0
      have hd1_z : (1 : ℤ) ≤ (l₁ : ℤ) - (l₂ : ℤ) := by omega
      have hd1 : 1 ≤ dq := by
        have := Int.cast_le (R := ℚ).mpr hd1_z
        push_cast at this; exact this
      have hsmall_d : 2 * dq ≤ aq := by
        have h1 : 2 * ((l₁ : ℤ) - (l₂ : ℤ)) ≤ (k : ℤ) - (l₂ : ℤ) := by
          have habs : |(l₁ : ℤ) - (l₂ : ℤ)| = (l₁ : ℤ) - (l₂ : ℤ) :=
            abs_of_pos (by omega)
          linarith
        have := Int.cast_le (R := ℚ).mpr h1
        push_cast at this; exact this
      obtain ⟨hpos, hltS⟩ := tridiag_bound_pos_d hn hd1 hsmall_d h2a_q hy hS_pos hbdy
      rw [abs_of_pos hpos]
      exact ⟨hpos, hltS⟩
  have habs_m : |(m_int : ℚ)| * S = |2 * dq * y ⟨0, by omega⟩| := by
    have h := congrArg abs hm_eq
    rwa [abs_mul, abs_of_pos hS_pos] at h
  by_cases hm0 : m_int = 0
  · rw [hm0, Int.cast_zero, abs_zero, zero_mul] at habs_m
    linarith [hbounds.1]
  · have hm1_z : (1 : ℤ) ≤ |m_int| := Int.one_le_abs hm0
    have hm1_q : (1 : ℚ) ≤ |(m_int : ℚ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast hm1_z
    have hS_le : S ≤ |(m_int : ℚ)| * S := by
      have := mul_le_mul_of_nonneg_right hm1_q (le_of_lt hS_pos)
      linarith
    linarith [hbounds.2]

theorem marmor_question_5_1_no_mod : ¬ ExceptionalFamilyExists := by
  rintro ⟨n, k, l₁, l₂, A, hn3, hn5, hl, hA⟩
  by_cases hn_eq3 : n = 3
  · subst hn_eq3
    exact hl (no_exceptional_three k l₁ l₂ A hA)
  · have hn4 : 4 ≤ n := by omega
    obtain ⟨ha1, h2a, hd_ne, h_na_le_d, h_2d_le_a, h_2ad_le_n⟩ :=
      extremal_param_bounds hn4 hl hA
    let a : ℤ := (k : ℤ) - (l₂ : ℤ)
    let d : ℤ := (l₁ : ℤ) - (l₂ : ℤ)
    by_cases hsmall : 2 * |d| ≤ a
    · exact no_extremal_small_ratio hn3 hl hA h2a hsmall
    · have hd_neg : d < 0 := by
        by_contra hd_nonneg
        have hd0 : 0 ≤ d := not_lt.mp hd_nonneg
        rw [abs_of_nonneg hd0] at hsmall
        exact hsmall h_2d_le_a
      let b : ℤ := -d
      have hb1 : 1 ≤ b := by dsimp only [b]; omega
      have h2b : a + 1 ≤ 2 * b := by
        rw [abs_of_neg hd_neg] at hsmall
        dsimp only [b]; omega
      have hmn : 2 * (a + b) ≤ (n : ℤ) := by
        dsimp only [b]; omega
      by_cases hn_eq4 : n = 4
      · subst hn_eq4
        have ha_eq : a = 1 := by omega
        have hb_eq : b = 1 := by omega
        have hu01 : 2 * k ≤ 4 + l₁ := by
          obtain ⟨h1, _⟩ := (pathIntersecting_iff A l₁ l₂).mp hA.2.2
          have h01 : (A 0 ∩ A 1).card = l₁ := h1 0 1 rfl
          rw [← h01]
          exact two_k_le_n_add_inter (A 0) (A 1) (hA.2.1 0) (hA.2.1 1)
        have hk2 : k = 2 := by dsimp only [a, b, d] at ha_eq hb_eq; omega
        have hl1_0 : l₁ = 0 := by dsimp only [a, b, d] at ha_eq hb_eq; omega
        have hl2_1 : l₂ = 1 := by dsimp only [a, b, d] at ha_eq hb_eq; omega
        subst hk2; subst hl1_0; subst hl2_1
        exact no_exceptional_four_201 A hA
      · have hn6 : 6 ≤ n := by omega
        have hnonneg := gram_quad_nonneg hn3 hA (v_cubic n) (sum_v_cubic_zero n)
        have hneg := cubic_quad_neg hn6 ha1 h2b hmn
        have hd_eq : (l₁ : ℤ) - (l₂ : ℤ) = -b := by dsimp only [b, d]; ring
        rw [hd_eq] at hnonneg
        linarith

theorem marmor_question_5_1_no : ¬ ExceptionalFamilyExists :=
  marmor_question_5_1_no_mod

end Marmor221011858Q51
