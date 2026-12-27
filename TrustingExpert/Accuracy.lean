/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import TrustingExpert.Marginal

@[expose] public section

/-!
# Marginal Value as a matter of accuracy

A measure of accuracy for opinions about a question gives `a x t`, how accurate the opinion `x` is if the
answer is `t`. It is proper if each opinion expects itself to be at least as accurate as any other.
-/

open Finset

namespace TrustingExpert

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ]

/-- The opinions about a question with answers in `κ`: nonnegative coordinates with sum one. -/
def simplex (κ : Type*) [Fintype κ] : Set (κ → ℝ) := {x | (∀ t, 0 ≤ x t) ∧ ∑ t, x t = 1}

theorem convex_simplex (κ : Type*) [Fintype κ] : Convex ℝ (simplex κ) := by
  intro x hx y hy r s hr hs hrs
  refine ⟨fun t => add_nonneg (mul_nonneg hr (hx.1 t)) (mul_nonneg hs (hy.1 t)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2, hy.2,
    mul_one, hrs]

/-- A proper measure of accuracy, not necessarily strictly proper. -/
def Proper (a : (κ → ℝ) → κ → ℝ) : Prop :=
  ∀ x ∈ simplex κ, ∀ y ∈ simplex κ, payoff (a y) x ≤ payoff (a x) x

/-- The function `φ` has the slope `g x` at every opinion `x`: the affine function with slope `g x` that
touches `φ` at `x` is nowhere above it. -/
def HasSlopes (φ : (κ → ℝ) → ℝ) (g : (κ → ℝ) → κ → ℝ) : Prop :=
  ∀ x ∈ simplex κ, ∀ y ∈ simplex κ, φ x + payoff (g x) (fun t => y t - x t) ≤ φ y

theorem marg_mem (q : Ω → κ) (c : Credence Ω) : marg q c ∈ simplex κ :=
  ⟨marg_nonneg q c, marg_sum q c⟩

theorem payoff_sub_right (o x y : κ → ℝ) :
    payoff o (fun t => x t - y t) = payoff o x - payoff o y := by
  simp only [payoff, mul_sub, sum_sub_distrib]

/-- **Proper measures are given by convex functions**: on the opinions, `a` is proper if and only if
`a x t = φ x + g x · (ε_t - x)` for a convex function `φ` with slopes `g`, where `ε_t` is certainty
of `t`. -/
theorem proper_iff [DecidableEq κ] {a : (κ → ℝ) → κ → ℝ} :
    Proper a ↔ ∃ (φ : (κ → ℝ) → ℝ) (g : (κ → ℝ) → κ → ℝ), ConvexOn ℝ (simplex κ) φ ∧
      HasSlopes φ g ∧ ∀ x ∈ simplex κ, ∀ t,
        a x t = φ x + payoff (g x) (fun u => (Pi.single t 1 : κ → ℝ) u - x u) := by
  have hs : ∀ (o : κ → ℝ) (t : κ), payoff o (Pi.single t 1) = o t := fun o t => by
    simp [payoff, Pi.single_apply]
  constructor
  · intro h
    refine ⟨fun x => payoff (a x) x, a, ⟨convex_simplex κ, ?_⟩, ?_, ?_⟩
    · intro x hx y hy r s hr hs' hrs
      have hz := convex_simplex κ hx hy hr hs' hrs
      have h1 := mul_le_mul_of_nonneg_left (h x hx _ hz) hr
      have h2 := mul_le_mul_of_nonneg_left (h y hy _ hz) hs'
      have e : payoff (a (r • x + s • y)) (r • x + s • y) =
          r * payoff (a (r • x + s • y)) x + s * payoff (a (r • x + s • y)) y := by
        simp only [payoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun t _ => by ring
      simp only [smul_eq_mul]
      rw [e]
      linarith
    · intro x hx y hy
      rw [payoff_sub_right]
      linarith [h y hy x hx]
    · intro x _ t
      rw [payoff_sub_right, hs]
      ring
  · rintro ⟨φ, g, -, hg, ha⟩ x hx y hy
    have key : ∀ y ∈ simplex κ, ∀ x ∈ simplex κ,
        payoff (a y) x = φ y + payoff (g y) (fun t => x t - y t) := by
      intro y hy x hx
      have e : ∀ t, a y t * x t = g y t * x t + (φ y - payoff (g y) y) * x t := fun t => by
        rw [ha y hy t, payoff_sub_right, hs]; ring
      rw [payoff_sub_right]
      unfold payoff at e ⊢
      rw [sum_congr rfl fun t _ => e t, sum_add_distrib, ← mul_sum, hx.2]
      ring
    rw [key y hy x hx, key x hx x hx, payoff_sub_right (g x), sub_self, add_zero]
    exact hg y hy x hx

/-- **Value is a matter of accuracy.** Marginal Value about a question holds if and only if, by every
proper measure of accuracy, `π` expects the expert's opinion about the question to be at least as
accurate as its own. -/
theorem valueQMarginal_iff_accuracy {q : Ω → κ} {π : Credence Ω} {P : Frame Ω} :
    ValueQMarginal q π P ↔ ∀ a : (κ → ℝ) → κ → ℝ, Proper a →
      expect π (fun w => a (marg q π) (q w)) ≤ expect π (fun w => a (marg q (P w)) (q w)) := by
  classical
  constructor
  · intro h a ha
    let T : Finset (κ → ℝ) := insert (marg q π) (univ.image fun w => marg q (P w))
    have hT : ∀ x ∈ T, x ∈ simplex κ := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact marg_mem q π
      · obtain ⟨w, -, rfl⟩ := mem_image.1 hx
        exact marg_mem q _
    have e := Fintype.equivFin T
    let s : Ω → T := fun w =>
      ⟨marg q (P w), mem_insert_of_mem (mem_image_of_mem _ (mem_univ w))⟩
    have h1 := h _ (fun i w => a (e.symm i) (q w)) (fun w => e (s w))
      (fun i => qMeasurable_comp q _)
      (dependsOnMarginal_iff.2 fun v w hvw => congrArg e (Subtype.ext hvw))
      (fun w i => by
        rw [expect_comp, expect_comp, e.symm_apply_apply]
        exact ha _ (marg_mem q _) _ (hT _ (e.symm i).2)) (e ⟨marg q π, mem_insert_self _ _⟩)
    simp only [e.symm_apply_apply] at h1
    refine h1.trans (le_of_eq (congrArg (expect π) (funext fun w => ?_)))
    change a (e.symm (e (s w)) : κ → ℝ) (q w) = _
    rw [e.symm_apply_apply]
  · intro h n O S hO hS hrec j
    choose o ho using fun i => (hO i).exists_eq
    obtain rfl : O = fun i w => o i (q w) := funext ho
    rw [dependsOnMarginal_iff] at hS
    have : Nonempty (Fin n) := ⟨j⟩
    choose b hb using fun x : κ → ℝ => Finite.exists_max fun i => payoff (o i) x
    let s : (κ → ℝ) → Fin n := fun x =>
      if hx : ∃ w, marg q (P w) = x then S hx.choose else b x
    have hs : ∀ w, S w = s (marg q (P w)) := fun w => by
      have hw : ∃ v, marg q (P v) = marg q (P w) := ⟨w, rfl⟩
      simp only [s, hw, dite_true]
      exact hS _ _ hw.choose_spec.symm
    have hbest : ∀ x l, payoff (o l) x ≤ payoff (o (s x)) x := by
      intro x l
      by_cases hx : ∃ w, marg q (P w) = x
      · obtain ⟨w, rfl⟩ := hx
        rw [← hs w, ← expect_comp, ← expect_comp]
        exact hrec w l
      · simp only [s, hx, dite_false]
        exact hb x l
    have h1 := h (fun x => o (s x)) fun x _ y _ => hbest x (s y)
    have h2 := hbest (marg q π) j
    rw [← expect_comp, ← expect_comp] at h2
    refine h2.trans (h1.trans (le_of_eq (congrArg (expect π) (funext fun w => ?_))))
    change _ = o (S w) (q w)
    rw [hs w]

end TrustingExpert
