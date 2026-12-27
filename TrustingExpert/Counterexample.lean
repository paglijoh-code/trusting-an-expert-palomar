/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Flow
public import TrustingExpert.QRelative
public import TrustingExpert.Data
public import TrustingExpert.Converse

@[expose] public section

/-!
# The counterexample in detail

The numbers of the counterexample, the problems with two of its three options, the failure of unrestricted
Total Trust, and the variant in which the expert is certain of their own credences.
-/

open Finset

namespace TrustingExpert

variable {Ω : Type*} [Fintype Ω]

/-- If each world has a unique best option, there is just one recommended strategy. -/
theorem StrictlyRecommended.eq_of_recommended {P : Frame Ω} {n : ℕ} {O : Fin n → Ω → ℝ}
    {S T : Ω → Fin n} (hS : StrictlyRecommended P O S) (hT : Recommended P O T) : T = S := by
  funext w
  by_contra h
  exact absurd (hT w (S w)) (not_le.2 (hS w (T w) h))

/-! ### The introspective variant -/

section Introspective

variable {κ : Type*} [Fintype κ]

/-- The expert is certain of their own credences. -/
def Introspective (P : Frame Ω) : Prop := ∀ v w, 0 < (P w).w v → P v = P w

/-- **Introspection makes no difference.** For every frame there is one in which the expert is certain
of their own credences and the joint distribution of the answer and the expert's opinion about the
question is the same. -/
theorem exists_introspective (q : Ω → κ) (π : Credence Ω) (P : Frame Ω) :
    ∃ (π' : Credence (κ × Ω)) (P' : Frame (κ × Ω)), Introspective P' ∧
      (∀ p, marg Prod.fst (P' p) = marg q (P p.2)) ∧ (∀ w, π'.w (q w, w) = π.w w) ∧
      joint Prod.fst π' P' = joint q π P := by
  classical
  let v : Ω → κ → ℝ := fun w t => if q w = t then π.w w else 0
  have g0 : ∀ i t, 0 ≤ v i t := fun i t => by
    simp only [v]
    split_ifs
    · exact π.nonneg _
    · exact le_rfl
  have g1 : ∑ i, ∑ t, v i t = 1 := by simpa [v] using π.sum_one
  let P' : Frame (κ × Ω) := dataFrame (fun w => marg q (P w)) (fun w => marg_nonneg q (P w))
    fun w => marg_sum q (P w)
  have hm : ∀ p, marg Prod.fst (P' p) = marg q (P p.2) := by
    intro p
    funext t
    have h1 := expect_dataFrame (x := fun w => marg q (P w)) (h0 := fun w => marg_nonneg q (P w))
      (h1 := fun w => marg_sum q (P w)) (Pi.single t 1) p
    have h2 := expect_comp (Prod.fst : κ × Ω → κ) (P' p) (Pi.single t 1)
    rw [payoff_single] at h1 h2
    exact h2.symm.trans h1
  refine ⟨dataPrior v g0 g1, P', ?_, hm, fun w => by simp [dataPrior, v], ?_⟩
  · intro a b h
    have h2 : a.2 = b.2 := by
      by_contra hne
      simp [P', dataFrame, hne] at h
    simp only [P', dataFrame, h2]
  · funext x t
    simp only [joint, sum_filter]
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun w _ => ?_
    simp only [hm]
    by_cases hx : marg q (P w) = x
    · by_cases ht : q w = t
      · simp [hx, ht, dataPrior, v]
      · simp [hx, ht, dataPrior, v]
    · simp [hx]

end Introspective

namespace QRelative

/-- The expert's expectations of the three options at the four worlds. -/
theorem expectations (w : Fin 4) (i : Fin 3) : expect (P w) (O i) =
    (![![-228, 18, 0], ![18, -59, 0], ![693, 711, 0], ![0, 18, 0]] : Fin 4 → Fin 3 → ℝ) w i := by
  fin_cases w <;> fin_cases i <;> simp [expect, Fin.sum_univ_four, P, mk4, O] <;> norm_num

/-- The payoffs of following. -/
theorem payoffs : follow O S = ![18, -117, 711, -213] := by
  funext w
  fin_cases w <;> simp [follow, O, S]

/-- Following is worth `-18`, waiting `0`, and the two treatments `-156/5` and `-218/5`. -/
theorem worths : expect π (follow O S) = -18 ∧ expect π (O 0) = -(156 / 5) ∧
    expect π (O 1) = -(218 / 5) ∧ expect π (O 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [expect, follow, Fin.sum_univ_four, π, mk4, S, O] <;> norm_num

theorem recommended_iff (T : Fin 4 → Fin 3) : Recommended P O T ↔ T = S := by
  refine ⟨fun h => robust_failure.2.2.1.eq_of_recommended h, ?_⟩
  rintro rfl w j
  by_cases hj : j = S w
  · rw [hj]
  · exact (robust_failure.2.2.1 w j hj).le

/-- Offered the first treatment and waiting, the expert waits at world 0, treats at worlds 1 and 2 and is
indifferent at world 3. Following is worth `72/5` or `306/5`, depending on the tie. -/
theorem first_or_wait {T : Fin 4 → Fin 2} (hT : Recommended P ![O 0, O 2] T) :
    T 0 = 1 ∧ T 1 = 0 ∧ T 2 = 0 ∧ expect (P 3) (O 0) = expect (P 3) (O 2) ∧
      expect π (follow ![O 0, O 2] T) = if T 3 = 0 then 72 / 5 else 306 / 5 := by
  have a0 : T 0 = 1 := by
    by_contra h
    have h' : T 0 = 0 := by omega
    have := hT 0 1
    rw [h'] at this
    simp [expectations] at this
    norm_num at this
  have a1 : T 1 = 0 := by
    by_contra h
    have h' : T 1 = 1 := by omega
    have := hT 1 0
    rw [h'] at this
    simp [expectations] at this
    norm_num at this
  have a2 : T 2 = 0 := by
    by_contra h
    have h' : T 2 = 1 := by omega
    have := hT 2 0
    rw [h'] at this
    simp [expectations] at this
    norm_num at this
  refine ⟨a0, a1, a2, by simp [expectations], ?_⟩
  have a3 : T 3 = 0 ∨ T 3 = 1 := by omega
  rcases a3 with a3 | a3 <;>
    simp [expect, follow, Fin.sum_univ_four, π, mk4, O, a0, a1, a2, a3] <;> norm_num

/-- Offered the second treatment and waiting, the expert waits just at world 1, and following is worth
`66/5`. -/
theorem second_or_wait {T : Fin 4 → Fin 2} (hT : Recommended P ![O 1, O 2] T) :
    T = ![0, 1, 0, 0] ∧ expect π (follow ![O 1, O 2] T) = 66 / 5 := by
  have hs : StrictlyRecommended P ![O 1, O 2] ![0, 1, 0, 0] := by
    intro w j hj
    fin_cases w <;> fin_cases j <;> simp [expectations] at hj ⊢
  obtain rfl := hs.eq_of_recommended hT
  refine ⟨rfl, ?_⟩
  simp [expect, follow, Fin.sum_univ_four, π, mk4, O]; norm_num

/-- Offered the two treatments, the expert chooses as with all three options, and following is worth
`-18`. -/
theorem first_or_second {T : Fin 4 → Fin 2} (hT : Recommended P ![O 0, O 1] T) :
    follow ![O 0, O 1] T = follow O S ∧ expect π (follow ![O 0, O 1] T) = -18 := by
  have hs : StrictlyRecommended P ![O 0, O 1] ![1, 0, 1, 1] := by
    intro w j hj
    fin_cases w <;> fin_cases j <;> simp [expectations] at hj ⊢ <;> norm_num
  obtain rfl := hs.eq_of_recommended hT
  have e : follow ![O 0, O 1] ![1, 0, 1, 1] = follow O S := by
    funext w
    fin_cases w <;> simp [follow, S]
  exact ⟨e, by rw [e, worths.1]⟩

/-- Your opinion about the question. It lies on the line through certainty of the first answer and the
expert's opinion at world 1. -/
theorem marg_prior : marg q π = ![1 / 5, 2 / 3, 2 / 15] ∧
    ∀ t, marg q π t = 1 / 5 * marg q (P 0) t + 4 / 5 * marg q (P 1) t := by
  have h : ∀ (c : Credence (Fin 4)), marg q c = ![c.w 0, c.w 1 + c.w 3, c.w 2] := by
    intro c
    funext t
    unfold marg
    rw [sum_filter, Fin.sum_univ_four]
    fin_cases t <;> simp [q]
  constructor
  · rw [h]
    simp only [π, mk4]
    funext t
    fin_cases t <;> simp
    norm_num
  · intro t
    rw [h, h, h]
    fin_cases t <;> simp [π, P, mk4] <;> norm_num

/-- Strict Value about the question fails. -/
theorem not_valueQStrict : ¬ ValueQStrict q π P := fun h =>
  absurd (h 3 O S robust_failure.1 robust_failure.2.2.1 2) (not_le.2 robust_failure.2.2.2)

theorem not_valueQMarginal : ¬ ValueQMarginal q π P := fun h => not_valueQStrict h.valueQStrict

/-- There is no process of the kind Morris and Shin's theorem asks for. -/
theorem no_flow : ¬ ∃ ν lam, IsFlow q π P ν lam := fun h =>
  not_valueQMarginal (valueQMarginal_iff_flow.2 h)

/-- Unrestricted Total Trust fails in the counterexample. -/
theorem not_totalTrust : ¬ TotalTrust π P := fun h =>
  absurd (value_of_totalTrust h 3 O S robust_failure.2.1
    ((recommended_iff S).2 rfl) 2) (not_le.2 robust_failure.2.2.2)

/-- **The introspective variant.** The counterexample can be had with an expert who is certain of their
own credences. -/
theorem introspective_variant : ∃ (π' : Credence (Fin 3 × Fin 4)) (P' : Frame (Fin 3 × Fin 4)),
    Introspective P' ∧ TotalTrustQ Prod.fst π' P' ∧ ¬ ValueQStrict Prod.fst π' P' := by
  obtain ⟨π', P', h1, -, -, h2⟩ := exists_introspective q π P
  obtain ⟨a, -, b, -⟩ := congr_joint h2
  exact ⟨π', P', h1, a.2 totalTrustQ, fun h => not_valueQStrict (b.1 h)⟩

end QRelative

end TrustingExpert
