/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Defs

@[expose] public section

/-!
# Trust about a question does not imply Value about it

Dorst, Levinstein, Salow, Husic and Fitelson ("Deference Done Better", 2021, p. 32 and footnotes 63 to
65 of the accepted manuscript) restrict Total Trust and Value to a question, and conjecture that the two
stay equivalent. They note that Value implies trust (`totalTrustQ_of_valueQ`). The other direction is
false.

* `QRelative.conjecture_fails`: a frame with four worlds and a question with three cells where trust about the
  question holds and Value about it fails.
* `QRelative.robust_failure`: at every world the recommended option is the only best one, so the failure
  does not depend on ties.

As in their definition, only the options must be about the question. The strategy, and so the payoff of
following it, need not be: here that payoff differs at worlds 1 and 3, which share a cell.
-/

open Finset

namespace TrustingExpert

variable {Ω : Type*} [Fintype Ω]

/-- Sanity check on the definitions: for the finest question the relativised principles are the
unrelativised ones. -/
theorem totalTrustQ_id (π : Credence Ω) (P : Frame Ω) :
    TotalTrustQ (id : Ω → Ω) π P ↔ TotalTrust π P := by
  constructor
  · intro h X t hp
    exact h X (fun v w hvw => congrArg X hvw) t hp
  · intro h X _ t hp
    exact h X t hp

theorem valueQ_id (π : Credence Ω) (P : Frame Ω) :
    ValueQ (id : Ω → Ω) π P ↔ Value π P := by
  constructor
  · intro h n O S hr hrec j
    exact h n O S (fun i v w hvw => congrArg (O i) hvw) hr hrec j
  · intro h n O S _ hr hrec j
    exact h n O S hr hrec j

namespace QRelative

/-- A credence on `Fin 4` from four weights. -/
def mk4 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a + b + c + d = 1) : Credence (Fin 4) where
  w := ![a, b, c, d]
  nonneg := by intro ω; fin_cases ω <;> simpa
  sum_one := by simpa [Fin.sum_univ_four, add_assoc] using hs

/-- The question: cells `{0}`, `{1, 3}`, `{2}`. -/
def q : Fin 4 → Fin 3 := ![0, 1, 2, 1]

/-- The expert's credence at each world. Worlds 0 and 2 are certain of where they are. -/
noncomputable def P : Frame (Fin 4) :=
  ![mk4 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    mk4 0 (1/3) (1/6) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    mk4 0 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    mk4 (3/11) 0 (2/11) (6/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]

/-- The agent's credence. -/
noncomputable def π : Credence (Fin 4) :=
  mk4 (1/5) (4/15) (2/15) (2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Three options, each determined by the answer to `q` (worlds 1 and 3 agree). -/
def O : Fin 3 → Fin 4 → ℝ := ![![-228, -117, 693, -117], ![18, -213, 711, -213], ![0, 0, 0, 0]]

/-- Option 0 at world 1, option 1 elsewhere. Option 2 is never chosen. -/
def S : Fin 4 → Fin 3 := ![1, 0, 1, 1]

theorem totalTrustQ : TotalTrustQ q π P := by
  intro X hX t hpos
  have h31 : X 3 = X 1 := hX 3 1 (by simp [q])
  have e0 : expect (P 0) X = X 0 := by simp [expect, Fin.sum_univ_four, P, mk4]
  have e1 : expect (P 1) X = (5/6) * X 1 + (1/6) * X 2 := by
    simp [expect, Fin.sum_univ_four, P, mk4, h31]; ring
  have e2 : expect (P 2) X = X 2 := by simp [expect, Fin.sum_univ_four, P, mk4]
  have e3 : expect (P 3) X = (3/11) * X 0 + (6/11) * X 1 + (2/11) * X 2 := by
    simp [expect, Fin.sum_univ_four, P, mk4, h31]; ring
  have w0 : π.w 0 = 1/5 := by simp [π, mk4]
  have w1 : π.w 1 = 4/15 := by simp [π, mk4]
  have w2 : π.w 2 = 2/15 := by simp [π, mk4]
  have w3 : π.w 3 = 2/5 := by simp [π, mk4]
  unfold Credence.pr expectAtLeast at hpos
  unfold condExpect Credence.pr expectAtLeast
  simp only [Finset.sum_filter, Fin.sum_univ_four, e0, e1, e2, e3, h31, w0, w1, w2, w3]
    at hpos ⊢
  rw [le_div_iff₀ hpos]
  by_cases h0 : t ≤ X 0 <;> by_cases h1 : t ≤ (5/6) * X 1 + (1/6) * X 2 <;>
  by_cases h2 : t ≤ X 2 <;>
  by_cases h3 : t ≤ (3/11) * X 0 + (6/11) * X 1 + (2/11) * X 2 <;>
  simp only [h0, h1, h2, h3, ite_true, ite_false] at hpos ⊢ <;>
  first
  | (exfalso; linarith)
  | linarith

theorem robust_failure :
    (∀ i, QMeasurable q (O i)) ∧ RespectsBeliefs P S ∧ StrictlyRecommended P O S ∧
      expect π (follow O S) < expect π (O 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i v w h
    fin_cases i <;> fin_cases v <;> fin_cases w <;> simp [q, O] at h ⊢
  · intro x y h
    fin_cases x <;> fin_cases y <;>
    first
    | (simp [S]; done)
    | (exfalso; have := congrArg (fun c : Credence (Fin 4) => c.w 1) h
       simp [P, mk4] at this)
  · intro w j hj
    fin_cases w <;> fin_cases j <;>
      simp [expect, Fin.sum_univ_four, P, mk4, S, O] at hj ⊢ <;> norm_num
  · simp [expect, follow, Fin.sum_univ_four, π, mk4, S, O]; norm_num

/-- The conjecture that trust about a question implies Value about it is false. -/
theorem conjecture_fails : TotalTrustQ q π P ∧ ¬ ValueQ q π P := by
  refine ⟨totalTrustQ, fun h => ?_⟩
  obtain ⟨hm, hr, hs, hlt⟩ := robust_failure
  have := h 3 O S hm hr (fun w j => by
    by_cases hj : j = S w
    · subst hj; exact le_refl _
    · exact (hs w j hj).le) 2
  linarith

end QRelative

end TrustingExpert
