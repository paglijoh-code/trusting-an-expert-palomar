/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib

@[expose] public section

/-!
# Farkas's lemma for finitely many linear forms

If a linear form is nonnegative wherever finitely many others are, it is a nonnegative combination of
them. The space may have any dimension. The proof is by induction on the number of forms, after
D. Bartl, "Farkas' lemma, other theorems of the alternative, and linear programming in
infinite-dimensional spaces: a purely linear-algebraic approach" (2007).
-/

open Finset

namespace TrustingExpert

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem farkas_fin (n : ℕ) : ∀ (f : Fin n → V →ₗ[ℝ] ℝ) (g : V →ₗ[ℝ] ℝ),
    (∀ x, (∀ i, 0 ≤ f i x) → 0 ≤ g x) →
    ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ x, g x = ∑ i, c i * f i x := by
  induction n with
  | zero =>
    intro f g h
    refine ⟨fun _ => 0, fun _ => le_rfl, fun x => ?_⟩
    have h1 := h x fun i => i.elim0
    have h2 := h (-x) fun i => i.elim0
    rw [map_neg] at h2
    simp only [univ_eq_empty, sum_empty]
    linarith
  | succ n ih =>
    intro f g h
    by_cases h0 : ∀ x, (∀ i : Fin n, 0 ≤ f i.succ x) → 0 ≤ g x
    · obtain ⟨c, hc, hg⟩ := ih (fun i => f i.succ) g h0
      refine ⟨Fin.cons 0 c, fun i => ?_, fun x => ?_⟩
      · refine Fin.cases le_rfl (fun j => ?_) i
        simpa using hc j
      · rw [Fin.sum_univ_succ, hg x]
        simp
    · push Not at h0
      obtain ⟨y, hy, hgy⟩ := h0
      have hf0 : f 0 y < 0 := by
        by_contra hcon
        exact absurd (h y fun i => Fin.cases (not_lt.1 hcon) hy i) (not_le.2 hgy)
      -- rescale so that the first form takes the value `-1`
      obtain ⟨z, hz, hgz, hz0⟩ : ∃ z, (∀ i : Fin n, 0 ≤ f i.succ z) ∧ g z < 0 ∧ f 0 z = -1 := by
        have ha : 0 < (-(f 0 y))⁻¹ := inv_pos.2 (by linarith)
        refine ⟨(-(f 0 y))⁻¹ • y, fun i => ?_, ?_, ?_⟩
        · rw [map_smul, smul_eq_mul]; exact mul_nonneg ha.le (hy i)
        · rw [map_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg ha hgy
        · rw [map_smul, smul_eq_mul]
          have := hf0.ne
          field_simp
      obtain ⟨c, hc, hg⟩ := ih (fun i => f i.succ + f i.succ z • f 0) (g + g z • f 0) (by
        intro x hx
        have := h (x + f 0 x • z) (fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · rw [map_add, map_smul, hz0, smul_eq_mul]
            linarith
          · have := hx j
            simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
            rw [map_add, map_smul, smul_eq_mul]
            linarith)
        rw [map_add, map_smul, smul_eq_mul] at this
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        linarith)
      refine ⟨Fin.cons (∑ i, c i * f i.succ z - g z) c, fun i => ?_, fun x => ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · have : 0 ≤ ∑ i, c i * f i.succ z := sum_nonneg fun i _ => mul_nonneg (hc i) (hz i)
          simp only [Fin.cons_zero]
          linarith
        · simpa using hc j
      · have := hg x
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, mul_add,
          sum_add_distrib] at this
        have e : ∑ i, c i * (f i.succ z * f 0 x) = (∑ i, c i * f i.succ z) * f 0 x := by
          rw [sum_mul]; exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
        rw [e] at this
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        linarith

/-- **Farkas's lemma.** -/
theorem farkas {ι : Type*} [Fintype ι] (f : ι → V →ₗ[ℝ] ℝ) (g : V →ₗ[ℝ] ℝ)
    (h : ∀ x, (∀ i, 0 ≤ f i x) → 0 ≤ g x) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ x, g x = ∑ i, c i * f i x := by
  have e := Fintype.equivFin ι
  obtain ⟨c, hc, hg⟩ := farkas_fin _ (fun i => f (e.symm i)) g fun x hx =>
    h x fun i => by simpa using hx (e i)
  refine ⟨fun i => c (e i), fun i => hc _, fun x => ?_⟩
  rw [hg x, ← e.sum_comp]
  simp

/-- On a polyhedral cone, a form `r` that vanishes wherever the nonnegative form `b` does is bounded
by a multiple of `b`. -/
theorem exists_le_mul_of_cone {ι : Type*} [Fintype ι] (f : ι → V →ₗ[ℝ] ℝ) (b r : V →ₗ[ℝ] ℝ)
    (h : ∀ x, (∀ i, 0 ≤ f i x) → b x ≤ 0 → r x ≤ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, (∀ i, 0 ≤ f i x) → r x ≤ c * b x := by
  obtain ⟨c, hc, hg⟩ := farkas (fun i : Option ι => i.elim (-b) f) (-r) (by
    intro x hx
    have h1 := hx none
    simp only [Option.elim, LinearMap.neg_apply] at h1
    have := h x (fun i => hx (some i)) (by linarith)
    simpa using this)
  refine ⟨c none, hc none, fun x hx => ?_⟩
  have h1 := hg x
  rw [Fintype.sum_option] at h1
  simp only [Option.elim, LinearMap.neg_apply] at h1
  have h2 : 0 ≤ ∑ i, c (some i) * f i x := sum_nonneg fun i _ => mul_nonneg (hc _) (hx i)
  linarith

end TrustingExpert
