/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Marginal
public import TrustingExpert.QRelative
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Hinges do not build every decision problem

A decision problem gives the function `x ↦ max_i (o_i · x)` on the opinions. A single quantity gives a
*hinge* `x ↦ max (0, a · x - t)`. With three answers, the function of the counterexample's problem is not
a pointwise limit of sums of hinges, with nonnegative weights, and affine functions.

The proof uses a test: a weighted sum of the values of a function at seven opinions, which is
nonnegative for hinges, zero for affine functions and `-18` for the problem of the counterexample.
-/

open Finset Filter Topology

namespace TrustingExpert

variable {κ : Type*} [Fintype κ]

/-- What the best option is worth, by the lights of the opinion `x`. -/
noncomputable def bestWorth {n : ℕ} (o : Fin (n + 1) → κ → ℝ) (x : κ → ℝ) : ℝ :=
  univ.sup' ⟨0, mem_univ _⟩ fun i => payoff (o i) x

/-- A hinge. -/
noncomputable def hinge (a : κ → ℝ) (t : ℝ) (x : κ → ℝ) : ℝ := max 0 (payoff a x - t)

/-- On the opinions, `f` is a sum of hinges with nonnegative weights and an affine function. -/
def IsHingeSum (f : (κ → ℝ) → ℝ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℝ) (a : Fin n → κ → ℝ) (t : Fin n → ℝ) (b : κ → ℝ) (d : ℝ),
    (∀ i, 0 ≤ c i) ∧ ∀ x : κ → ℝ, (∀ u, 0 ≤ x u) → ∑ u, x u = 1 →
      f x = ∑ i, c i * hinge (a i) (t i) x + (payoff b x + d)

namespace Hinge

/-- The seven opinions. The first two are the expert's at worlds 0 and 2 of the counterexample. Then come
the expert's at world 1 and a point a little closer to the truth there, the same for world 3, and the
agent's own opinion. -/
noncomputable def point : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 1], ![0, 5/6, 1/6], ![0, 101/120, 19/120], ![3/11, 6/11, 2/11],
    ![57/220, 125/220, 38/220], ![1/5, 2/3, 2/15]]

/-- The seven weights. -/
noncomputable def weight : Fin 7 → ℝ := ![1/5, 2/15, -(76/15), 16/3, -(38/5), 8, -1]

/-- The test. -/
noncomputable def test (f : (Fin 3 → ℝ) → ℝ) : ℝ := ∑ i, weight i * f (point i)

theorem point_nonneg (i : Fin 7) (u : Fin 3) : 0 ≤ point i u := by
  fin_cases i <;> fin_cases u <;> simp [point] <;> norm_num

theorem point_sum (i : Fin 7) : ∑ u, point i u = 1 := by
  fin_cases i <;> simp [point, Fin.sum_univ_three] <;> norm_num

/-- The options of the counterexample, as functions of the answer. -/
def opts : Fin 3 → Fin 3 → ℝ := ![![-228, -117, 693], ![18, -213, 711], ![0, 0, 0]]

theorem opts_eq (i : Fin 3) (w : Fin 4) : QRelative.O i w = opts i (QRelative.q w) := by
  fin_cases i <;> fin_cases w <;> simp [QRelative.O, opts, QRelative.q]

theorem payoff_point (a : Fin 3 → ℝ) (i : Fin 7) : payoff a (point i) =
    (![a 0, a 2, (5 * a 1 + a 2) / 6, (101 * a 1 + 19 * a 2) / 120,
      (3 * a 0 + 6 * a 1 + 2 * a 2) / 11, (57 * a 0 + 125 * a 1 + 38 * a 2) / 220,
      a 0 / 5 + 2 * a 1 / 3 + 2 * a 2 / 15] : Fin 7 → ℝ) i := by
  fin_cases i <;> simp [payoff, point, Fin.sum_univ_three] <;> ring

theorem test_affine (b : Fin 3 → ℝ) (d : ℝ) : test (fun x => payoff b x + d) = 0 := by
  simp only [test, payoff_point, Fin.sum_univ_seven, weight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem hinge_ineq (a b c : ℝ) :
    0 ≤ 1 / 5 * max 0 a + 2 / 15 * max 0 c + -(76 / 15) * max 0 ((5 * b + c) / 6) +
      16 / 3 * max 0 ((101 * b + 19 * c) / 120) +
      -(38 / 5) * max 0 ((3 * a + 6 * b + 2 * c) / 11) +
      8 * max 0 ((57 * a + 125 * b + 38 * c) / 220) +
      -1 * max 0 (a / 5 + 2 * b / 3 + 2 * c / 15) := by
  have a1 := le_max_left 0 a
  have a2 := le_max_right 0 a
  have c1 := le_max_left 0 c
  have c2 := le_max_right 0 c
  have d1 := le_max_left 0 ((101 * b + 19 * c) / 120)
  have d2 := le_max_right 0 ((101 * b + 19 * c) / 120)
  have e1 := le_max_left 0 ((57 * a + 125 * b + 38 * c) / 220)
  have e2 := le_max_right 0 ((57 * a + 125 * b + 38 * c) / 220)
  rcases max_cases 0 ((5 * b + c) / 6) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases max_cases 0 ((3 * a + 6 * b + 2 * c) / 11) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases max_cases 0 (a / 5 + 2 * b / 3 + 2 * c / 15) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  rw [h1, h2, h3] <;> linarith

theorem test_hinge (a : Fin 3 → ℝ) (t : ℝ) : 0 ≤ test (hinge a t) := by
  have h := hinge_ineq (a 0 - t) (a 1 - t) (a 2 - t)
  refine h.trans (le_of_eq ?_)
  simp only [test, hinge, payoff_point, Fin.sum_univ_seven, weight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 3
          ring
        · congr 2
          ring
      · congr 2
        ring
    · congr 2
      ring
  · congr 2
    ring

theorem test_nonneg {f : (Fin 3 → ℝ) → ℝ} (hf : IsHingeSum f) : 0 ≤ test f := by
  obtain ⟨n, c, a, t, b, d, hc, h⟩ := hf
  have e : test f = ∑ i, c i * test (hinge (a i) (t i)) + test fun x => payoff b x + d := by
    simp only [test, mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [h _ (point_nonneg j) (point_sum j), mul_add, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [e, test_affine, add_zero]
  exact sum_nonneg fun i _ => mul_nonneg (hc i) (test_hinge _ _)

theorem bestWorth_point (i : Fin 7) : bestWorth opts (point i) =
    (![18, 711, 18, 45/4, 18, 129/20, 0] : Fin 7 → ℝ) i := by
  have key : ∀ (x : Fin 3 → ℝ) (v : ℝ), (∀ l, payoff (opts l) x ≤ v) →
      (∃ l, payoff (opts l) x = v) → bestWorth opts x = v := by
    rintro x v h ⟨l, rfl⟩
    exact le_antisymm (sup'_le _ _ fun l _ => h l)
      (le_sup' (fun i => payoff (opts i) x) (mem_univ l))
  refine key _ _ (fun l => ?_) ?_
  · rw [payoff_point]
    fin_cases i <;> fin_cases l <;> simp [opts] <;> norm_num
  · refine ⟨(![1, 1, 0, 0, 1, 1, 2] : Fin 7 → Fin 3) i, ?_⟩
    rw [payoff_point]
    fin_cases i <;> simp [opts] <;> norm_num

theorem test_bestWorth : test (bestWorth opts) = -18 := by
  simp only [test, bestWorth_point, Fin.sum_univ_seven, weight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

end Hinge

/-- **Hinges are not enough.** On the opinions about a question with three answers, the function of the
counterexample's decision problem is not a pointwise limit of sums of hinges, with nonnegative
weights, and affine functions. -/
theorem bestWorth_not_limit {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → (Fin 3 → ℝ) → ℝ}
    (hf : ∀ i, IsHingeSum (f i)) :
    ¬ ∀ x : Fin 3 → ℝ, (∀ u, 0 ≤ x u) → ∑ u, x u = 1 →
      Tendsto (fun i => f i x) l (𝓝 (bestWorth Hinge.opts x)) := by
  intro h
  have h1 : Tendsto (fun i => Hinge.test (f i)) l (𝓝 (Hinge.test (bestWorth Hinge.opts))) :=
    tendsto_finsetSum _ fun j _ =>
      (h _ (Hinge.point_nonneg j) (Hinge.point_sum j)).const_mul _
  have h2 := ge_of_tendsto' h1 fun i => Hinge.test_nonneg (hf i)
  rw [Hinge.test_bestWorth] at h2
  linarith

end TrustingExpert
