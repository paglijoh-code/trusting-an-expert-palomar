/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Local

@[expose] public section

/-!
# The marginal as a point

The expert's marginal on a question `q : Ω → κ`, written as a function on the answers. With a finite set
of answers, quantities about the question are functions of the answer, and their expectations are
values `payoff o x` at the marginal `x`.
-/

open Finset

namespace TrustingExpert

variable {Ω : Type*} [Fintype Ω] {κ : Type*}

open Classical in
/-- The marginal of the credence `c` on the question `q`: the credence of each answer. -/
noncomputable def marg (q : Ω → κ) (c : Credence Ω) (t : κ) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => q ω = t), c.w ω

theorem cellCred_eq_marg (q : Ω → κ) (c : Credence Ω) (u : Ω) :
    cellCred q c u = marg q c (q u) := rfl

theorem marg_eq_iff {q : Ω → κ} {c d : Credence Ω} :
    marg q c = marg q d ↔ ∀ u, cellCred q c u = cellCred q d u := by
  classical
  refine ⟨fun h u => congrFun h (q u), fun h => funext fun t => ?_⟩
  by_cases ht : ∃ u, q u = t
  · obtain ⟨u, rfl⟩ := ht
    exact h u
  · have : ∀ e : Credence Ω, marg q e t = 0 := fun e =>
      sum_eq_zero fun ω hω => absurd ⟨ω, (mem_filter.1 hω).2⟩ ht
    rw [this, this]

theorem dependsOnMarginal_iff {q : Ω → κ} {P : Frame Ω} {n : ℕ} {S : Ω → Fin n} :
    DependsOnMarginal q P S ↔ ∀ v w, marg q (P v) = marg q (P w) → S v = S w := by
  simp only [DependsOnMarginal, marg_eq_iff]

theorem QMeasurable.exists_eq {q : Ω → κ} {X : Ω → ℝ} (h : QMeasurable q X) :
    ∃ o : κ → ℝ, X = fun w => o (q w) := by
  classical
  refine ⟨fun t => if ht : ∃ u, q u = t then X ht.choose else 0, funext fun w => ?_⟩
  have hw : ∃ u, q u = q w := ⟨w, rfl⟩
  simp only [hw, dite_true]
  exact h _ _ hw.choose_spec.symm

omit [Fintype Ω] in
theorem qMeasurable_comp (q : Ω → κ) (o : κ → ℝ) : QMeasurable q fun w => o (q w) :=
  fun _ _ h => congrArg o h

variable [Fintype κ]

theorem expect_comp (q : Ω → κ) (c : Credence Ω) (o : κ → ℝ) :
    expect c (fun w => o (q w)) = payoff o (marg q c) := by
  classical
  unfold expect payoff marg
  rw [← sum_fiberwise univ q]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr (by ext; simp) fun w hw => ?_
  change c.w w * o (q w) = _
  rw [(mem_filter.1 hw).2, mul_comm]

omit [Fintype κ] in
theorem marg_nonneg (q : Ω → κ) (c : Credence Ω) (t : κ) : 0 ≤ marg q c t :=
  sum_nonneg fun w _ => c.nonneg w

theorem marg_sum (q : Ω → κ) (c : Credence Ω) : ∑ t, marg q c t = 1 := by
  have h := expect_comp q c fun _ => 1
  simpa [expect, payoff, c.sum_one] using h.symm

theorem payoff_sub (o o' x : κ → ℝ) : payoff (fun t => o t - o' t) x = payoff o x - payoff o' x := by
  simp only [payoff, sub_mul, sum_sub_distrib]

theorem payoff_add (o o' x : κ → ℝ) : payoff (fun t => o t + o' t) x = payoff o x + payoff o' x := by
  simp only [payoff, add_mul, sum_add_distrib]

theorem payoff_mul (a : ℝ) (o x : κ → ℝ) : payoff (fun t => a * o t) x = a * payoff o x := by
  simp only [payoff, mul_assoc, mul_sum]

end TrustingExpert
