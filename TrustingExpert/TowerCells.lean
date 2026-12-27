/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Tower
public import TrustingExpert.Cells

@[expose] public section

/-!
# The tower for questions with more cells
-/

open Finset

namespace TrustingExpert

/-- `exists_tower` for a question with any number `N ≥ 3` of cells. -/
theorem exists_tower_cells {k N : ℕ} (hk : 1 ≤ k) (hN : 3 ≤ N) :
    ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → Fin N) (π : Credence Ω) (P : Frame Ω)
      (O : Fin (k + 1) → Ω → ℝ) (S : Ω → Fin (k + 1)) (j : Fin (k + 1)),
      Function.Surjective q ∧ Introspective P ∧ (2 ≤ k → (opinions q π P).card = 2 * k) ∧
      (∀ w, marg q (P w) ∈ opinions q π P) ∧ ValueQKBeliefs k q π P ∧
      (∀ i, QMeasurable q (O i)) ∧
      StrictlyRecommended P O S ∧ (∀ T, Recommended P O T ↔ T = S) ∧
      expect π (follow O S) < expect π (O j) := by
  obtain ⟨Ω, _, q, π, P, O, S, j, -, hI, hc, hm, hV, hO, hS, -, hl⟩ := exists_tower hk
  obtain ⟨w₀⟩ : Nonempty Ω := by
    by_contra hne
    have := not_nonempty_iff.1 hne
    have h1 := π.sum_one
    simp at h1
  choose o ho using fun i => (hO i).exists_eq
  obtain rfl : O = fun i w => o i (q w) := funext ho
  have he : Function.Injective (Fin.castLE hN) := Fin.castLE_injective hN
  have hS' := Cells.strictlyRecommended he hS w₀
  refine ⟨_, inferInstance, Cells.quest (Fin.castLE hN) q, Cells.cred (Fin N) π,
    Cells.frame (Fin N) P w₀,
    fun i p => Cells.opt (Fin.castLE hN) (o i) (Cells.quest (Fin.castLE hN) q p),
    fun p => S (Cells.back (Fin N) w₀ p), j, Cells.quest_surjective _ _, ?_,
    fun h => (Cells.card_opinions he q π P w₀).trans (hc h), Cells.marg_mem_opinions he hm,
    Cells.valueQKBeliefs hV w₀, fun i => qMeasurable_comp _ _, hS', fun T => ⟨fun h => ?_, ?_⟩, ?_⟩
  · rintro (a | a) b h
    · exact congrArg (Cells.cred (Fin N)) (hI a _ h)
    · exact absurd h (lt_irrefl _)
  · exact hS'.eq_of_recommended h
  · rintro rfl w l
    by_cases h : l = S (Cells.back (Fin N) w₀ w)
    · rw [h]
    · exact (hS' w l h).le
  · rw [Cells.expect_opt he, Cells.expect_follow he q π o S w₀]
    exact hl

end TrustingExpert
