/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Local

@[expose] public section

/-!
# Value implies Total Trust

The converse of `value_of_totalTrust`, and its question-relative forms. The theorem is due
to Dorst, Levinstein, Salow, Husic and Fitelson (2021, Theorem 2.2, right to left, and Lemma 7.1): offer the expert a choice between `X` and the
constant `t`, and follow the strategy that takes `X` exactly when the expert's estimate of `X` is
at least `t`.

* `totalTrustQ_of_valueQMarginal`: Value w.r.t. `Q`, even for strategies that depend only on the
  expert's `Q`-marginal, implies Total Trust w.r.t. `Q`.
* `totalTrustQ_of_valueQ`: the same from full Value w.r.t. `Q`, the direction they call easy.
* `totalTrust_of_value`, `totalTrust_iff_value`: the unrelativised equivalence.
* `totalTrustQ_iff_valueQMarginal_of_two_cells`: the equivalence for two-cell questions.
-/

open Finset

namespace TrustingExpert

variable {Ω : Type*} [Fintype Ω] {κ : Type*}

/-- Value w.r.t. `Q`, for strategies depending only on the expert's `Q`-marginal, implies Total
Trust w.r.t. `Q`. -/
theorem totalTrustQ_of_valueQMarginal {q : Ω → κ} {π : Credence Ω} {P : Frame Ω}
    (h : ValueQMarginal q π P) : TotalTrustQ q π P := by
  classical
  intro X hX t hpos
  let O : Fin 2 → Ω → ℝ := ![fun _ => t, X]
  let S : Ω → Fin 2 := fun w => if t ≤ expect (P w) X then 1 else 0
  have hconst : ∀ c : Credence Ω, expect c (fun _ => t) = t := fun c => by
    simp only [expect, ← sum_mul, c.sum_one, one_mul]
  have hO : ∀ i, QMeasurable q (O i) := by
    intro i
    fin_cases i
    · exact fun _ _ _ => rfl
    · exact hX
  have hS : DependsOnMarginal q P S := fun v w hvw => by
    simp only [S, expect_eq_of_marginal hX hvw]
  have hrec : Recommended P O S := by
    intro w j
    by_cases hc : t ≤ expect (P w) X
    · have e : S w = 1 := by simp [S, hc]
      rw [e]
      fin_cases j
      · exact (hconst (P w)).le.trans hc
      · exact le_rfl
    · have e : S w = 0 := by simp [S, hc]
      rw [e]
      fin_cases j
      · exact le_rfl
      · exact (not_le.1 hc).le.trans (hconst (P w)).ge
  have hv : expect π (fun _ => t) ≤ expect π (follow O S) := h 2 O S hO hS hrec 0
  have hsum : expect π (follow O S) - expect π (fun _ => t) =
      ∑ w ∈ expectAtLeast P X t, π.w w * X w - t * π.pr (expectAtLeast P X t) := by
    unfold expectAtLeast Credence.pr expect follow
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun w _ => ?_
    by_cases hc : t ≤ ∑ ω, (P w).w ω * X ω
    · have e : S w = 1 := by simp [S, expect, hc]
      simp [e, O, hc]; ring
    · have e : S w = 0 := by simp [S, expect, hc]
      simp [e, O, hc]
  unfold condExpect
  rw [le_div_iff₀ hpos]
  linarith

/-- `ValueQ` covers more strategies than `ValueQMarginal`. -/
theorem ValueQ.valueQMarginal {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (h : ValueQ q π P) :
    ValueQMarginal q π P := by
  intro n O S hO hS hrec
  exact h n O S hO (fun v w hvw => hS v w fun u => by rw [hvw]) hrec

/-- Value w.r.t. `Q` implies Total Trust w.r.t. `Q` (the direction Dorst et al. call easy). -/
theorem totalTrustQ_of_valueQ {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} (h : ValueQ q π P) :
    TotalTrustQ q π P :=
  totalTrustQ_of_valueQMarginal h.valueQMarginal

/-- **Value implies Total Trust** (Dorst et al. 2021, Theorem 2.2, right to left). -/
theorem totalTrust_of_value {π : Credence Ω} {P : Frame Ω} (h : Value π P) : TotalTrust π P :=
  (totalTrustQ_id π P).1 (totalTrustQ_of_valueQ ((valueQ_id π P).2 h))

/-- **Total Trust and Value are equivalent** (Dorst et al. 2021, Theorem 2.2). -/
theorem totalTrust_iff_value {π : Credence Ω} {P : Frame Ω} : TotalTrust π P ↔ Value π P :=
  ⟨value_of_totalTrust, totalTrust_of_value⟩

/-- For a two-cell question, Total Trust w.r.t. `Q` and Value w.r.t. `Q` for strategies depending
only on the expert's `Q`-marginal are equivalent. -/
theorem totalTrustQ_iff_valueQMarginal_of_two_cells {q : Ω → Bool} {π : Credence Ω}
    {P : Frame Ω} : TotalTrustQ q π P ↔ ValueQMarginal q π P :=
  ⟨valueQMarginal_of_two_cells, totalTrustQ_of_valueQMarginal⟩

end TrustingExpert
