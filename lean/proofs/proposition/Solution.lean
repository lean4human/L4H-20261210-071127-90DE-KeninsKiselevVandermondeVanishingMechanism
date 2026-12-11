import Target

private theorem unchangedColumn {K : Type} [Field K] {d k : ℕ}
    (first : Fin d) (a b : K) (slot : Fin d → ℕ)
    (hk : vandermondeTotalDegree slot ≤ k)
    (hzero : slot ≠ fun _ => 0)
    (hunit : slot ≠ fun i => if i = first then 1 else 0) :
    vandermondeRowValue K k first a b slot = 0 := by
  classical
  by_cases hlarge : 2 ≤ vandermondeTotalDegree slot
  · have hvanish : (∏ l ∈ Finset.Icc 2 k,
        ((vandermondeTotalDegree slot : K) - (l : K))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hlarge, hk⟩) (sub_self _)
    simp only [vandermondeRowValue, hvanish, mul_zero]
  · have hcoord (i : Fin d) : slot i ≤ vandermondeTotalDegree slot :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hdegree : vandermondeTotalDegree slot = 1 := by
      by_contra h
      apply hzero
      funext i
      have := hcoord i
      omega
    have hfirst : slot first = 0 := by
      by_contra h
      have hone : slot first = 1 := by have := hcoord first; omega
      have herase : ∑ i ∈ Finset.univ.erase first, slot i = 0 := by
        have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin d)) slot
          (Finset.mem_univ first)
        change _ + _ = vandermondeTotalDegree slot at hs
        omega
      apply hunit
      funext i
      by_cases hi : i = first
      · simp [hi, hone]
      · have hbound : slot i ≤ ∑ j ∈ Finset.univ.erase first, slot j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
        have hz : slot i = 0 := by omega
        simp [hi, hz]
    simp [vandermondeRowValue, hdegree, hfirst]

private theorem replacementColumns {K : Type} [Field K] {d k : ℕ}
    (first : Fin d) (m n : Fin d → ℕ) (a b : K)
    (hm : vandermondeRowValue K k first a b m = 0)
    (hn : vandermondeRowValue K k first a b n = 0) :
    ∀ slot : Fin d → ℕ, vandermondeTotalDegree slot ≤ k →
      vandermondeRowValue K k first a b (vandermondeReplacement first m n slot) = 0 := by
  intro slot hk
  classical
  by_cases hzero : slot = fun _ => 0
  · simpa only [vandermondeReplacement, ite_eq_left hzero] using hm
  by_cases hunit : slot = fun i => if i = first then 1 else 0
  · simpa only [vandermondeReplacement, ite_eq_right hzero, ite_eq_left hunit] using hn
  · simpa only [vandermondeReplacement, ite_eq_right hzero, ite_eq_right hunit] using
      unchangedColumn first a b slot hk hzero hunit

private theorem columnCases (K : Type) [Field K] (d k : ℕ) (hd : 2 ≤ d) :
    vandermondeVanishingCases K d k hd := by
  unfold vandermondeVanishingCases
  dsimp only
  intro m n
  constructor
  · rintro ⟨hn, hm⟩
    apply replacementColumns
    · simp [vandermondeRowValue, hm]
    · simp [vandermondeRowValue, hn]
  · rintro ⟨hdegree, hfirst⟩
    let first : Fin d := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hd⟩
    let u : K := m first
    let v : K := (vandermondeTotalDegree m : K) - 1
    have common (a b : K) (h : a * u + b * v = 0) :
        ∀ slot : Fin d → ℕ, vandermondeTotalDegree slot ≤ k →
          vandermondeRowValue K k first a b (vandermondeReplacement first m n slot) = 0 := by
      have hm : vandermondeRowValue K k first a b m = 0 := by
        change (a * u + b * v) * _ = 0
        rw [h, zero_mul]
      have hfirst' : n first = m first := hfirst
      apply replacementColumns first m n a b hm
      simpa only [vandermondeRowValue, hdegree, hfirst'] using hm
    by_cases hu : u = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, common 1 0 (by simp [hu])⟩
    · exact ⟨v, -u, Or.inr (neg_ne_zero.mpr hu), common v (-u) (by ring)⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro d k hd _hk
  exact ⟨columnCases ℝ d k hd, columnCases ℂ d k hd⟩
