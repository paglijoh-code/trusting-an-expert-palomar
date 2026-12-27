/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Local

@[expose] public section

/-!
# Ties: why strategies must depend only on the marginal

* `Tie3`: with a two-cell question and three worlds, Total Trust w.r.t. `Q` holds and `ValueQ`
  fails, through a strategy that separates worlds with the same `Q`-marginal. So
  `DependsOnMarginal` cannot be weakened to `RespectsBeliefs` in `valueQMarginal_of_two_cells`.
* `Tie4`: Total Trust w.r.t. `Q` and a `Q`-measurable payoff of following do not suffice for
  belief-respecting strategies. So `DependsOnMarginal` is needed in `follow_ge`.
-/

open Finset

namespace TrustingExpert

namespace Tie3

/-- A credence on `Fin 3` from three weights. -/
def mk3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1) :
    Credence (Fin 3) where
  w := ![a, b, c]
  nonneg := by intro ω; fin_cases ω <;> simpa
  sum_one := by simpa [Fin.sum_univ_three, add_assoc] using hs

/-- The question: cells `{0, 2}` and `{1}`. -/
def q : Fin 3 → Bool := ![true, false, true]

/-- The expert's credence at each world. -/
noncomputable def P : Frame (Fin 3) :=
  ![mk3 (1/2) (1/2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    mk3 0 (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    mk3 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]

/-- The agent's credence. -/
noncomputable def π : Credence (Fin 3) :=
  mk3 (1/4) (1/2) (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Option 0 pays nothing; option 1 pays `1_q - 1/2`. -/
noncomputable def O : Fin 2 → Fin 3 → ℝ := ![![0, 0, 0], ![1/2, -1/2, 1/2]]

/-- Option 0 at world 0, option 1 elsewhere. -/
def S : Fin 3 → Fin 2 := ![0, 1, 1]

theorem totalTrustQ : TotalTrustQ q π P := by
  intro X hX t hpos
  have h2 : X 2 = X 0 := hX 2 0 (by simp [q])
  have e0 : expect (P 0) X = (1/2) * X 0 + (1/2) * X 1 := by
    simp [expect, Fin.sum_univ_three, P, mk3]
  have e1 : expect (P 1) X = (1/2) * X 1 + (1/2) * X 0 := by
    simp [expect, Fin.sum_univ_three, P, mk3, h2]
  have e2 : expect (P 2) X = X 0 := by simp [expect, Fin.sum_univ_three, P, mk3, h2]
  have w0 : π.w 0 = 1/4 := by simp [π, mk3]
  have w1 : π.w 1 = 1/2 := by simp [π, mk3]
  have w2 : π.w 2 = 1/4 := by simp [π, mk3]
  unfold Credence.pr expectAtLeast at hpos
  unfold condExpect Credence.pr expectAtLeast
  simp only [Finset.sum_filter, Fin.sum_univ_three, e0, e1, e2, h2, w0, w1, w2] at hpos ⊢
  rw [le_div_iff₀ hpos]
  by_cases h0 : t ≤ (1/2) * X 0 + (1/2) * X 1 <;>
  by_cases h1 : t ≤ (1/2) * X 1 + (1/2) * X 0 <;>
  by_cases h3 : t ≤ X 0 <;>
  simp only [h0, h1, h3, ite_true, ite_false] at hpos ⊢ <;>
  first
  | (exfalso; linarith)
  | linarith

theorem not_valueQ : ¬ ValueQ q π P := by
  intro h
  have := h 2 O S ?_ ?_ ?_ 1
  · simp [expect, follow, Fin.sum_univ_three, π, mk3, S, O] at this
    norm_num at this
  · intro i v w h
    fin_cases i <;> fin_cases v <;> fin_cases w <;> simp [q, O] at h ⊢
  · intro x y h
    fin_cases x <;> fin_cases y <;>
    first
    | (simp [S]; done)
    | (exfalso; have := congrArg (fun c : Credence (Fin 3) => c.w 0) h
       simp [P, mk3] at this)
  · intro w j
    fin_cases w <;> fin_cases j <;>
      simp [expect, Fin.sum_univ_three, P, mk3, S, O] <;> norm_num

end Tie3

namespace Tie4

open QRelative (mk4)

/-- The question: cells `{2}`, `{3}`, `{0, 1}`. -/
def q : Fin 4 → Fin 3 := ![2, 2, 0, 1]

/-- The expert's credence at each world. Worlds 0, 1 and 2 share one marginal. -/
noncomputable def P : Frame (Fin 4) :=
  ![mk4 (1/4) (1/4) (1/2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    mk4 (1/4) (1/4) (1/2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    mk4 (1/2) 0 (1/2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    mk4 (1/8) (1/8) (1/4) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]

/-- The agent's credence. World 1 has weight 0: it only lets worlds 0 and 2 have different
credences with the same marginal. -/
noncomputable def π : Credence (Fin 4) :=
  mk4 (3/7) 0 (3/7) (1/7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Three options, each determined by the answer to `q`. -/
def O : Fin 3 → Fin 4 → ℝ := ![![0, 0, 2, -1], ![1, 1, 1, -3], ![2, 2, -2, -3]]

/-- Option 1 at world 2, option 0 elsewhere. -/
def S : Fin 4 → Fin 3 := ![0, 0, 1, 0]

theorem totalTrustQ : TotalTrustQ q π P := by
  intro X hX t hpos
  have h10 : X 1 = X 0 := hX 1 0 (by simp [q])
  have e0 : expect (P 0) X = (1/2) * X 0 + (1/2) * X 2 := by
    simp [expect, Fin.sum_univ_four, P, mk4, h10]; ring
  have e1 : expect (P 1) X = (1/2) * X 0 + (1/2) * X 2 := by
    simp [expect, Fin.sum_univ_four, P, mk4, h10]; ring
  have e2 : expect (P 2) X = (1/2) * X 0 + (1/2) * X 2 := by
    simp [expect, Fin.sum_univ_four, P, mk4]
  have e3 : expect (P 3) X = (1/4) * X 0 + (1/4) * X 2 + (1/2) * X 3 := by
    simp [expect, Fin.sum_univ_four, P, mk4, h10]; ring
  have w0 : π.w 0 = 3/7 := by simp [π, mk4]
  have w1 : π.w 1 = 0 := by simp [π, mk4]
  have w2 : π.w 2 = 3/7 := by simp [π, mk4]
  have w3 : π.w 3 = 1/7 := by simp [π, mk4]
  unfold Credence.pr expectAtLeast at hpos
  unfold condExpect Credence.pr expectAtLeast
  simp only [Finset.sum_filter, Fin.sum_univ_four, e0, e1, e2, e3, h10, w0, w1, w2, w3]
    at hpos ⊢
  rw [le_div_iff₀ hpos]
  by_cases h0 : t ≤ (1/2) * X 0 + (1/2) * X 2 <;>
  by_cases h3 : t ≤ (1/4) * X 0 + (1/4) * X 2 + (1/2) * X 3 <;>
  simp only [h0, h3, ite_true, ite_false] at hpos ⊢ <;>
  first
  | (exfalso; linarith)
  | linarith

/-- Following has a `q`-measurable payoff, respects beliefs and is recommended, yet does worse
than option 0. -/
theorem failure :
    (∀ i, QMeasurable q (O i)) ∧ QMeasurable q (follow O S) ∧ RespectsBeliefs P S ∧
      Recommended P O S ∧ expect π (follow O S) < expect π (O 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i v w h
    fin_cases i <;> fin_cases v <;> fin_cases w <;> simp [q, O] at h ⊢
  · intro v w h
    fin_cases v <;> fin_cases w <;> simp [q, O, S, follow] at h ⊢
  · intro x y h
    fin_cases x <;> fin_cases y <;>
    first
    | (simp [S]; done)
    | (exfalso; have := congrArg (fun c : Credence (Fin 4) => c.w 0) h
       simp [P, mk4] at this)
  · intro w j
    fin_cases w <;> fin_cases j <;>
      simp [expect, Fin.sum_univ_four, P, mk4, S, O] <;> norm_num
  · simp [expect, follow, Fin.sum_univ_four, π, mk4, S, O]

end Tie4

end TrustingExpert
