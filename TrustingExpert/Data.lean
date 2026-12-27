/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Bounded

@[expose] public section

/-!
# Frames from weighted opinions

A finite family of opinions `x i` on the cells of a question, with weights `v i t` of the pairs "the
expert has opinion `x i`, and the answer is `t`", is turned into an introspective frame: the worlds are
the pairs of an answer and an opinion.
-/

open Finset

namespace TrustingExpert

/-! ### From weighted opinions to frames -/

section Data

variable {κ X : Type*} [Fintype κ] [Fintype X] [DecidableEq X]

/-- The frame of a family of opinions `x i` on the cells of a question: at `(a, i)` the expert has opinion `x i`
and is certain that it does. -/
def dataFrame (x : X → κ → ℝ) (h0 : ∀ i t, 0 ≤ x i t) (h1 : ∀ i, ∑ t, x i t = 1) :
    Frame (κ × X) := fun p =>
  { w := fun v => if v.2 = p.2 then x p.2 v.1 else 0
    nonneg := fun v => by
      split_ifs
      · exact h0 _ _
      · exact le_rfl
    sum_one := by
      rw [Fintype.sum_prod_type]
      simpa using h1 p.2 }

/-- The prior that gives `(a, i)` the weight `v i a`. -/
def dataPrior (v : X → κ → ℝ) (h0 : ∀ i t, 0 ≤ v i t) (h1 : ∑ i, ∑ t, v i t = 1) :
    Credence (κ × X) :=
  { w := fun p => v p.2 p.1
    nonneg := fun p => h0 _ _
    sum_one := by rw [Fintype.sum_prod_type, sum_comm]; exact h1 }

variable {x v : X → κ → ℝ} {h0 : ∀ i t, 0 ≤ x i t} {h1 : ∀ i, ∑ t, x i t = 1}
  {g0 : ∀ i t, 0 ≤ v i t} {g1 : ∑ i, ∑ t, v i t = 1}

theorem expect_dataFrame (o : κ → ℝ) (p : κ × X) :
    expect (dataFrame x h0 h1 p) (fun w => o w.1) = payoff o (x p.2) := by
  unfold expect payoff dataFrame
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  simp [mul_comm]

omit [DecidableEq X] in
theorem expect_dataPrior (o : X → κ → ℝ) :
    expect (dataPrior v g0 g1) (fun w => o w.2 w.1) = ∑ i, payoff (o i) (v i) := by
  unfold expect payoff dataPrior
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => mul_comm _ _

/-- Passing problems with at most `k` options, stated for the data. The strategy may choose differently at
equal opinions with different indices. -/
theorem valueQKBeliefs_data [Nonempty X] [Nonempty κ] {k : ℕ}
    (h : ∀ n ≤ k, ∀ (o : Fin n → κ → ℝ) (s : X → Fin n),
      (∀ i l, payoff (o l) (x i) ≤ payoff (o (s i)) (x i)) →
      ∀ j, ∑ i, payoff (o j) (v i) ≤ ∑ i, payoff (o (s i)) (v i)) :
    ValueQKBeliefs k Prod.fst (dataPrior v g0 g1) (dataFrame x h0 h1) := by
  classical
  intro n hn O S hO hS hrec j
  obtain ⟨i₀⟩ := ‹Nonempty X›
  obtain ⟨a₀⟩ := ‹Nonempty κ›
  let o : Fin n → κ → ℝ := fun l t => O l (t, i₀)
  have hOo : ∀ l, O l = fun w => o l w.1 := fun l => funext fun w => hO l w (w.1, i₀) rfl
  let s : X → Fin n := fun i => S (a₀, i)
  have hSs : ∀ w, S w = s w.2 := fun w => hS w (a₀, w.2) rfl
  have h2 := h n hn o s ?_ j
  · have e1 : expect (dataPrior v g0 g1) (O j) = ∑ i, payoff (o j) (v i) := by
      rw [hOo j]; exact expect_dataPrior (fun _ => o j)
    have e2 : expect (dataPrior v g0 g1) (follow O S) = ∑ i, payoff (o (s i)) (v i) := by
      rw [← expect_dataPrior (g0 := g0) (g1 := g1) (fun i => o (s i))]
      congr 1
      funext w
      simp only [follow, hOo, hSs]
    rw [e1, e2]; exact h2
  · intro i l
    have h3 := hrec (a₀, i) l
    rw [hOo l, hOo (S (a₀, i)), expect_dataFrame, expect_dataFrame] at h3
    exact h3

/-- Trust about the question, stated for the data. -/
theorem totalTrustQ_data [Nonempty X]
    (h : ∀ o : κ → ℝ, 0 ≤ ∑ i, if 0 ≤ payoff o (x i) then payoff o (v i) else 0) :
    TotalTrustQ Prod.fst (dataPrior v g0 g1) (dataFrame x h0 h1) := by
  classical
  intro Y hY t hpos
  obtain ⟨i₀⟩ := ‹Nonempty X›
  let o : κ → ℝ := fun a => Y (a, i₀)
  have hYo : Y = fun w => o w.1 := funext fun w => hY w (w.1, i₀) rfl
  have hs : ∀ y : κ → ℝ, payoff (fun a => o a - t) y = payoff o y - t * ∑ a, y a := fun y => by
    simp only [payoff, sub_mul, sum_sub_distrib, mul_sum]
  have h2 := h fun a => o a - t
  have e1 : ∀ i, (0 ≤ payoff (fun a => o a - t) (x i)) ↔ t ≤ payoff o (x i) := fun i => by
    rw [hs, h1, mul_one, sub_nonneg]
  simp only [e1] at h2
  have e2 : (∑ i, if t ≤ payoff o (x i) then payoff (fun a => o a - t) (v i) else 0) =
      ∑ w ∈ expectAtLeast (dataFrame x h0 h1) Y t, (dataPrior v g0 g1).w w * (Y w - t) := by
    rw [expectAtLeast, sum_filter, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [hYo, expect_dataFrame]
    by_cases hi : t ≤ payoff o (x i)
    · simp only [hi, ite_true]
      simp only [payoff, dataPrior]
      exact sum_congr rfl fun a _ => mul_comm _ _
    · simp only [hi, ite_false, sum_const_zero]
  rw [e2] at h2
  unfold condExpect
  rw [le_div_iff₀ hpos]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h2
  unfold Credence.pr
  linarith

end Data

end TrustingExpert
