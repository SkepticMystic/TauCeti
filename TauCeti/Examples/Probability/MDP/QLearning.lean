/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.QLearning
import TauCeti.Examples.Probability.StochasticApproximation.Asynchronous

/-!
# Checks for Q-learning

* On one state and one action with the reward `c`, Q-learning with the steps `1 / (t + 1)` and the
  exact reward converges to `c / (1 - γ)` from every initial value.
* For `γ = 0` Q-learning converges to the mean rewards.
* A pair whose steps are all `0` keeps its initial value, so the steps of every pair must have a
  divergent sum.
* The sampled next states must have the right law. On two states where the action chooses the next
  state and the state `true` has reward `1`, the optimal Q-function is `γ / (1 - γ)` at
  `(false, true)`. If the sampled next state is always the current state, Q-learning from `0` stays
  at `0` there.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Topology
open scoped NNReal

namespace TauCeti.Examples.MDPQLearning

open TauCeti.MDP

/-- One state and one action with the reward `c`. -/
def oneState (c : ℝ) : MDP Unit Unit where
  trans _ _ := PMF.pure ()
  reward _ _ := c
  rewardBound := |c|
  abs_reward_le _ _ := le_rfl

/-- For `γ < 1` the optimal Q-function of `oneState c` is `c / (1 - γ)`. -/
theorem optimalQ_oneState (c : ℝ) {γ : ℝ≥0} (hγ : γ < 1) (sa : Unit × Unit) :
    (oneState c).optimalQ γ sa = c / (1 - γ) := by
  have h := (oneState c).qBellman_apply γ ((oneState c).optimalQ γ) () ()
  rw [qBellman_optimalQ _ hγ, expect_eq_of_trans_eq_pure _ rfl, maxQ_apply, ciSup_unique] at h
  rw [eq_div_iff (sub_pos.2 (NNReal.coe_lt_one.2 hγ)).ne']
  have h' : (oneState c).optimalQ γ sa = c + γ * (oneState c).optimalQ γ sa := h
  linarith

/-- On one state and one action, exact samples with the steps `1 / (t + 1)` satisfy the hypotheses
of Q-learning. -/
theorem isQLearningSample_oneState (c : ℝ) :
    (oneState c).IsQLearningSample (Measure.dirac ()) (Filtration.const ℕ ⊤ le_rfl)
      (fun t _ _ ↦ 1 / (t + 1)) (fun _ _ _ ↦ c) (fun _ _ _ ↦ ()) (c ^ 2) where
  adapted_step _ := measurable_const
  step_nonneg t _ _ := (AsyncSA.step_mem t).1
  step_not_summable _ := .of_forall fun _ ↦ AsyncSA.not_summable_step
  step_sq_summable _ := .of_forall fun _ ↦ AsyncSA.summable_step_sq
  measurable_next _ := measurable_const
  condExp_next t _ _ := .of_forall fun _ _ ↦ by
    rw [Set.preimage_const_of_mem (Set.mem_singleton_iff.2 (Subsingleton.elim _ _)),
      Set.indicator_univ, Pi.one_def, condExp_const (Filtration.le _ t)]
    simp [oneState]
  measurable_reward _ := measurable_const
  memLp_reward _ _ := memLp_const c
  condExp_reward t _ := .of_forall fun _ _ ↦ by rw [condExp_const (Filtration.le _ t)]; rfl
  condExp_reward_sq t _ := .of_forall fun _ _ ↦ by rw [condExp_const (Filtration.le _ t)]

/-- On one state and one action with the reward `c`, Q-learning with the steps `1 / (t + 1)` and the
exact reward converges to `c / (1 - γ)` from every initial value. -/
example (c : ℝ) {γ : ℝ≥0} (hγ : γ < 1) {q : ℕ → BoundedFn (Unit × Unit)}
    (hq : ∀ t sa, q (t + 1) sa = q t sa + 1 / (t + 1) * (c + γ * maxQ (q t) () - q t sa)) :
    Tendsto (fun t ↦ q t ((), ())) atTop (𝓝 (c / (1 - γ))) := by
  have h := qLearning_ae_tendsto hγ (isQLearningSample_oneState c) (q := fun t _ ↦ q t)
    fun t _ sa ↦ hq t sa
  rw [ae_dirac_eq, eventually_pure] at h
  rw [← optimalQ_oneState c hγ ((), ())]
  exact lp.infty_tendsto_apply h continuous_of_discreteTopology.continuousAt tendsto_const_nhds

section General

variable {S A : Type*} [Nonempty A] [MeasurableSpace S]

/-- For `γ = 0` Q-learning converges to the mean rewards. -/
example [Finite S] [Finite A] [MeasurableSingletonClass S] {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ m₀} {M : MDP S A}
    {α rew : ℕ → Ω → S × A → ℝ} {snext : ℕ → Ω → S × A → S} {C : ℝ}
    (h : M.IsQLearningSample P ℱ α rew snext C) {q : ℕ → Ω → BoundedFn (S × A)}
    (hq : ∀ t ω sa, q (t + 1) ω sa = q t ω sa + α t ω sa * (rew t ω sa - q t ω sa)) (s : S)
    (a : A) : ∀ᵐ ω ∂P, Tendsto (fun t ↦ q t ω (s, a)) atTop (𝓝 (M.reward s a)) := by
  filter_upwards [qLearning_ae_tendsto zero_lt_one h (q := q) (by simpa using hq)] with ω hω
  rw [← M.qBellman_zero_apply (M.optimalQ 0) s a, M.qBellman_optimalQ zero_lt_one]
  exact ((lp.lipschitzWith_one_eval _ (s, a)).continuous.tendsto _).comp hω

omit [MeasurableSpace S] in
/-- A pair whose steps are all `0` keeps its initial value. -/
example {γ : ℝ≥0} {α rew : ℕ → S × A → ℝ} {snext : ℕ → S × A → S} {q : ℕ → BoundedFn (S × A)}
    (hq : ∀ t sa, q (t + 1) sa = q t sa +
      α t sa * (rew t sa + γ * maxQ (q t) (snext t sa) - q t sa))
    {sa : S × A} (hα : ∀ t, α t sa = 0) (t : ℕ) : q t sa = q 0 sa := by
  induction t with
  | zero => rfl
  | succ t ih => rw [hq, hα, zero_mul, add_zero, ih]

end General

/-- Two states and two actions: the action is the next state, and the state `true` has
reward `1`. -/
def rewardTrue : MDP Bool Bool where
  trans _ a := PMF.pure a
  reward s _ := if s then 1 else 0
  rewardBound := 1
  abs_reward_le s _ := by cases s <;> simp

/-- For `γ < 1` the optimal Q-function of `rewardTrue` is `γ / (1 - γ)` at `(false, true)`. -/
theorem optimalQ_rewardTrue {γ : ℝ≥0} (hγ : γ < 1) :
    rewardTrue.optimalQ γ (false, true) = γ / (1 - γ) := by
  have hγ' : 0 < 1 - (γ : ℝ) := sub_pos.2 (NNReal.coe_lt_one.2 hγ)
  set v : Bool → ℝ := fun s ↦ if s then 1 / (1 - γ) else γ / (1 - γ) with hv
  set q : BoundedFn (Bool × Bool) :=
    ⟨fun sa ↦ (if sa.1 then 1 else 0) + γ * v sa.2, Memℓp.all _⟩
  have hq_apply (s a : Bool) : q (s, a) = (if s then 1 else 0) + γ * v a := rfl
  have hmax (s : Bool) : maxQ q s = v s := by
    refine le_antisymm ((maxQ_le_iff q s _).2 fun a ↦ ?_) (le_trans ?_ (le_maxQ q s true))
    · rw [hq_apply]
      cases s <;> cases a <;> simp only [hv, ite_true, Bool.false_eq_true, ite_false] <;>
        field_simp <;> nlinarith [γ.coe_nonneg]
    · rw [hq_apply]
      cases s <;> simp only [hv, ite_true, Bool.false_eq_true, ite_false] <;> field_simp <;>
        linarith
  have hfix : rewardTrue.qBellman γ q = q := lp.ext <| funext fun ⟨s, a⟩ ↦ by
    rw [qBellman_apply, expect_eq_of_trans_eq_pure _ rfl, hmax, hq_apply]
    rfl
  rw [← (rewardTrue.qBellman_eq_self_iff hγ).1 hfix, hq_apply]
  simp [hv, div_eq_mul_inv]

/-- **The sampled next states must have the right law.** If on `rewardTrue` the sampled next state
is always the current state, then Q-learning with exact rewards from `0` stays at `0` at the pairs
of the state `false`. For `0 < γ < 1` the optimal Q-function is positive at `(false, true)`. -/
example {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ : γ < 1) {α : ℕ → Bool × Bool → ℝ}
    {q : ℕ → BoundedFn (Bool × Bool)} (hq0 : q 0 = 0)
    (hq : ∀ t sa, q (t + 1) sa = q t sa +
      α t sa * (rewardTrue.reward sa.1 sa.2 + γ * maxQ (q t) sa.1 - q t sa)) :
    (∀ t a, q t (false, a) = 0) ∧ 0 < rewardTrue.optimalQ γ (false, true) := by
  refine ⟨fun t ↦ ?_, ?_⟩
  · induction t with
    | zero => simp [hq0]
    | succ t ih =>
      intro a
      have hmax : maxQ (q t) false = 0 := by simp [maxQ_apply, ih]
      simp [hq, ih, hmax, rewardTrue]
  · rw [optimalQ_rewardTrue hγ]
    exact div_pos (NNReal.coe_pos.2 hγ0) (sub_pos.2 (NNReal.coe_lt_one.2 hγ))

end TauCeti.Examples.MDPQLearning
