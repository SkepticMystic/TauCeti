/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Analysis.ODE.RungeKutta.AlgebraicStability
public import TauCeti.NumericalAnalysis.VolterraCollocation.Superconvergence

/-!
# Collocation moments and nodal orders for one and two parameters

The orthogonality integrals `J(ν)` of three sets of collocation parameters, the nodes `c` of the
Butcher tableaux `TauCeti.Examples.ButcherTableau.gaussLegendre`,
`TauCeti.Examples.ButcherTableau.radauIIA` and `TauCeti.implicitMidpoint`, and the order that
`TauCeti.volterraCollocation_nodal_error_le` gives for them on the test equation
`y(t) = 1 - ∫₀ᵗ y(s) ds` on `[0, 1]`, whose solution is `y(t) = e^(-t)`.

* The two Gauss points `1/2 ∓ √3/6` have `J(0) = J(1) = 0` and `J(2) = 1/180`: the iterated
  collocation solution has order `4` at the mesh points.
* The two Radau II points `1/3, 1` have `J(0) = 0`, `J(1) = -1/36` and `J(2) = -1/45`: the
  collocation solution itself has order `3` at the mesh points.
* The midpoint `1/2` has `J(0) = 0` and `J(1) = 1/12`: the iterated collocation solution has order
  `2` at the mesh points.
-/

public section

namespace TauCeti.Examples.VolterraCollocation

open Polynomial Set TauCeti.Examples.ButcherTableau

/-- For the two Gauss points `J(0), J(1), J(2) = 0, 0, 1/180`. -/
theorem collocationMoment_gauss : collocationMoment gaussLegendre.c 0 = 0 ∧
    collocationMoment gaussLegendre.c 1 = 0 ∧
    collocationMoment gaussLegendre.c 2 = 1 / 180 := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> rw [gaussLegendre_c, collocationMoment_fin_two_of] <;> push_cast
  · linear_combination (-1 / 36 : ℝ) * h
  · linear_combination (-1 / 72 : ℝ) * h
  · linear_combination (-1 / 108 : ℝ) * h

/-- For the two Radau II points `J(0), J(1), J(2) = 0, -1/36, -1/45`. -/
theorem collocationMoment_radau : collocationMoment radauIIA.c 0 = 0 ∧
    collocationMoment radauIIA.c 1 = -1 / 36 ∧ collocationMoment radauIIA.c 2 = -1 / 45 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [radauIIA_c, collocationMoment_fin_two_of] <;> norm_num

/-- For the midpoint `J(0), J(1) = 0, 1/12`. -/
theorem collocationMoment_midpoint : collocationMoment implicitMidpoint.c 0 = 0 ∧
    collocationMoment implicitMidpoint.c 1 = 1 / 12 := by
  refine ⟨?_, ?_⟩ <;> rw [implicitMidpoint_c, collocationMoment_fin_one_of] <;> norm_num

/-- `e^(-t)` solves the test equation `y(t) = 1 - ∫₀ᵗ y(s) ds`. -/
theorem exp_neg_eq (t : ℝ) :
    Real.exp (-t) = 1 + ∫ s in (0 : ℝ)..t, (-1 : ℝ) * Real.exp (-s) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_neg (fun s ↦ Real.exp s), integral_exp]
  simp

/-- With the two Gauss points, the iterated collocation solution of the test equation has order `4`
at the mesh points. -/
example : ∃ hbar > 0, ∃ C : ℝ, ∀ (N : ℕ) (t : Fin (N + 1) → ℝ) (h : ℝ), IsVolterraMesh 1 h t →
    h < hbar → ∀ p : Fin N → ℝ[X],
      IsVolterraCollocation t gaussLegendre.c (fun _ _ ↦ -1) (fun _ ↦ 1) p →
      ∀ n : Fin N, |Real.exp (-t n.succ) - (1 + ∑ k ∈ Finset.univ.filter (· ≤ n),
        ∫ s in t k.castSucc..t k.succ, (-1) * (p k).eval s)| ≤ C * h ^ 4 := by
  have h3 : 0 < √3 := by positivity
  have h3' : √3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨hbar, h0, C, hC⟩ := volterraCollocation_nodal_error_le (T := 1)
    (c := gaussLegendre.c) (κ := 2) (K := fun _ _ ↦ -1) (g := fun _ ↦ 1)
    (y := fun t ↦ Real.exp (-t))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | (simp at hij; linarith))
    (fun j ↦ by fin_cases j <;> simp <;> constructor <;> linarith)
    (fun ν hν ↦ by
      interval_cases ν
      exacts [collocationMoment_gauss.1, collocationMoment_gauss.2.1])
    contDiffOn_const contDiffOn_const (by fun_prop) fun t _ ↦ exp_neg_eq t
  exact ⟨hbar, h0, C, fun N t h ht hh p hp ↦ (hC N t h ht hh p hp).1⟩

/-- With the two Radau II points, the collocation solution of the test equation has order `3` at the
mesh points. -/
example : ∃ hbar > 0, ∃ C : ℝ, ∀ (N : ℕ) (t : Fin (N + 1) → ℝ) (h : ℝ), IsVolterraMesh 1 h t →
    h < hbar → ∀ p : Fin N → ℝ[X],
      IsVolterraCollocation t radauIIA.c (fun _ _ ↦ -1) (fun _ ↦ 1) p →
      ∀ n : Fin N, |Real.exp (-t n.succ) - (p n).eval (t n.succ)| ≤ C * h ^ 3 := by
  obtain ⟨hbar, h0, C, hC⟩ := volterraCollocation_nodal_error_le (T := 1)
    (c := radauIIA.c) (κ := 1) (K := fun _ _ ↦ -1) (g := fun _ ↦ 1)
    (y := fun t ↦ Real.exp (-t))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij)
    (fun j ↦ by fin_cases j <;> norm_num)
    (fun ν hν ↦ by
      interval_cases ν
      exact collocationMoment_radau.1)
    contDiffOn_const contDiffOn_const (by fun_prop) fun t _ ↦ exp_neg_eq t
  exact ⟨hbar, h0, C, fun N t h ht hh p hp ↦ (hC N t h ht hh p hp).2 ⟨1, by simp⟩⟩

/-- With the midpoint, the iterated collocation solution of the test equation has order `2` at the
mesh points. -/
example : ∃ hbar > 0, ∃ C : ℝ, ∀ (N : ℕ) (t : Fin (N + 1) → ℝ) (h : ℝ), IsVolterraMesh 1 h t →
    h < hbar → ∀ p : Fin N → ℝ[X],
      IsVolterraCollocation t implicitMidpoint.c (fun _ _ ↦ -1) (fun _ ↦ 1) p →
      ∀ n : Fin N, |Real.exp (-t n.succ) - (1 + ∑ k ∈ Finset.univ.filter (· ≤ n),
        ∫ s in t k.castSucc..t k.succ, (-1) * (p k).eval s)| ≤ C * h ^ 2 := by
  obtain ⟨hbar, h0, C, hC⟩ := volterraCollocation_nodal_error_le (T := 1)
    (c := implicitMidpoint.c) (κ := 1) (K := fun _ _ ↦ -1) (g := fun _ ↦ 1)
    (y := fun t ↦ Real.exp (-t))
    (Function.injective_of_subsingleton _) (fun j ↦ by fin_cases j; norm_num)
    (fun ν hν ↦ by
      interval_cases ν
      exact collocationMoment_midpoint.1)
    contDiffOn_const contDiffOn_const (by fun_prop) fun t _ ↦ exp_neg_eq t
  exact ⟨hbar, h0, C, fun N t h ht hh p hp ↦ (hC N t h ht hh p hp).1⟩

end TauCeti.Examples.VolterraCollocation
