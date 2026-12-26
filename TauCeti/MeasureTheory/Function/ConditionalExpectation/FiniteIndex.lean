/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Conditional expectation along a finite index

Let `Y` be a random index with finitely many values and let each branch `h y` be integrable and
measurable for a sub-σ-algebra `m`. The function `ω ↦ h (Y ω) ω`, which follows the branch
selected by `Y`, is the sum over `y` of `h y` on the event `{Y = y}`. So its conditional expectation
given `m` is the sum of the branches weighted by the conditional probabilities of these events.
In stochastic algorithms `Y` is a state sampled at the current step and `h y` is a function of the
past, evaluated at that state.

## Main results

* `MeasureTheory.condExp_eval_ae_eq_sum`:
  `μ[fun ω ↦ h (Y ω) ω | m] = ∑ y, μ[(Y ⁻¹' {y}).indicator 1 | m] • h y` almost everywhere.
-/

public section

namespace MeasureTheory

/-- **The conditional expectation along a finite index.** Let `Y` take finitely many values and let
each `h y` be integrable and almost everywhere strongly `m`-measurable. Given `m`, the function
`ω ↦ h (Y ω) ω`, which follows the branch `h y` selected by `Y`, has conditional expectation the
sum of the branches weighted by the conditional probabilities of the events `{Y = y}`. -/
theorem condExp_eval_ae_eq_sum {Ω β E : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {Y : Ω → β} (hY : AEMeasurable Y μ)
    {h : β → Ω → E} (hh : ∀ y, AEStronglyMeasurable[m] (h y) μ)
    (hint : ∀ y, Integrable (h y) μ) :
    μ[fun ω ↦ h (Y ω) ω | m] =ᵐ[μ]
      fun ω ↦ ∑ y, μ[(Y ⁻¹' {y}).indicator (1 : Ω → ℝ) | m] ω • h y ω := by
  classical
  have hmeas (y : β) : NullMeasurableSet (Y ⁻¹' {y}) μ :=
    hY.nullMeasurableSet_preimage (measurableSet_singleton y)
  have heq (y : β) : (Y ⁻¹' {y}).indicator (1 : Ω → ℝ) • h y = (Y ⁻¹' {y}).indicator (h y) := by
    ext ω
    by_cases hω : Y ω = y <;> simp [hω]
  have hsum : (fun ω ↦ h (Y ω) ω) = ∑ y, (Y ⁻¹' {y}).indicator (1 : Ω → ℝ) • h y := by
    ext ω
    simp [heq, Set.indicator_apply]
  have hprod (y : β) : Integrable ((Y ⁻¹' {y}).indicator (1 : Ω → ℝ) • h y) μ :=
    heq y ▸ (hint y).indicator₀ (hmeas y)
  rw [hsum]
  filter_upwards [condExp_finsetSum (fun y _ ↦ hprod y) m,
    ae_all_iff.2 fun y ↦ condExp_smul_of_aestronglyMeasurable_right (m := m)
      ((integrable_const (1 : ℝ)).indicator₀ (hmeas y)) (hprod y) (hh y)] with ω h₁ h₂
  rw [h₁, Finset.sum_apply]
  exact Finset.sum_congr rfl fun y _ ↦ h₂ y

end MeasureTheory
