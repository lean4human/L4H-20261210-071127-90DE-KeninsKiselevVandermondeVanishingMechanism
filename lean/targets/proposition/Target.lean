import Mathlib

open scoped BigOperators

/-- Total degree of the monomial with exponent vector v. -/
def vandermondeTotalDegree {d : ℕ} (v : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, v i

/-- Replace the slot of degree zero by m and the first coordinate slot by n. -/
noncomputable def vandermondeReplacement {d : ℕ} (first : Fin d)
    (m n slot : Fin d → ℕ) : Fin d → ℕ := by
  classical
  exact
    if slot = (fun _ => 0) then m
    else if slot = (fun i => if i = first then 1 else 0) then n
    else slot

/-- Evaluate the row combination a F + b G at the column with exponent vector v. -/
def vandermondeRowValue (K : Type) [Field K] {d : ℕ} (k : ℕ)
    (first : Fin d) (a b : K) (v : Fin d → ℕ) : K :=
  let degree : K := (vandermondeTotalDegree v : K)
  (a * (v first : K) + b * (degree - 1)) *
    ∏ l ∈ Finset.Icc 2 k, (degree - (l : K))

/-- Evaluate the row relation on every column of the two-replacement matrix. -/
def vandermondeVanishingCases (K : Type) [Field K] (d k : ℕ) (hd : 2 ≤ d) : Prop :=
  let first : Fin d := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hd⟩
  ∀ m n : Fin d → ℕ,
    let vanishes (a b : K) : Prop :=
      ∀ slot : Fin d → ℕ, vandermondeTotalDegree slot ≤ k →
        vandermondeRowValue K k first a b (vandermondeReplacement first m n slot) = 0
    ((n first = 0 ∧ m first = 0) → vanishes 1 0) ∧
    ((vandermondeTotalDegree n = vandermondeTotalDegree m ∧ n first = m first) →
      ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ vanishes a b)

/-- Problem 2(i)–(ii) of arXiv:2605.27305v2, in its row-dependence formulation. -/
def wishpool_target_prop : Prop :=
  ∀ d k : ℕ, ∀ hd : 2 ≤ d, 1 ≤ k →
    vandermondeVanishingCases ℝ d k hd ∧ vandermondeVanishingCases ℂ d k hd
