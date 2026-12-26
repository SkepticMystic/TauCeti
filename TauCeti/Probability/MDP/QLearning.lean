/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.QFunction
public import Mathlib.Probability.Process.Adapted
import TauCeti.Probability.StochasticApproximation.Asynchronous
import TauCeti.Probability.Process.Filtration.Comp
import TauCeti.MeasureTheory.Function.ConditionalExpectation.FiniteIndex
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Q-learning

Tabular **Q-learning** estimates the optimal Q-function of a finite discounted Markov decision
process `M` from samples, without knowledge of its transition law. At time `t` every pair `(s, a)`
has a step size `α t (s, a)`, a sampled reward `rew t (s, a)` and a sampled next state
`snext t (s, a)`, and the estimate moves by

`q (t + 1) (s, a) = q t (s, a)
  + α t (s, a) * (rew t (s, a) + γ * maxQ (q t) (snext t (s, a)) - q t (s, a))`.

The structure `MDP.IsQLearningSample` collects the hypotheses on the steps and the samples. They
only constrain the samples of a pair at the times when it is updated, that is when
`α t (s, a) ≠ 0`, so learning along a single trajectory is included.

The main result, `MDP.qLearning_ae_tendsto`, says that for `γ < 1` the estimates converge almost
surely to the optimal Q-function `M.optimalQ γ`. For a deterministic initial Q-function and steps in
`[0, 1]`, Q-learning is an asynchronous stochastic approximation of the Q-Bellman operator, which is
a `γ`-contraction of the sup norm. The noise is the difference between the sampled and the
expected one-step lookahead. Its conditional mean is `0` and its conditional second moment grows
at most quadratically with `‖q t‖`, so `TauCeti.ae_tendsto_asyncSA` applies.

Neither restriction is needed. The steps are eventually at most `1`, since their squares are
summable. Two runs with the same steps in `[0, 1]` and the same samples do not move apart, so it
suffices that almost surely the runs restarted at every time from every rational Q-function
converge. In particular the initial Q-function may be random and depend on the samples.

If the sampled rewards are the mean rewards, the estimates are bounded by
`max ‖q 0‖ (rewardBound / (1 - γ))` on every path, for every sequence of sampled states
(`MDP.norm_qLearning_le`).

## Main definitions

* `MDP.IsQLearningSample`: the hypotheses on the steps and the samples of Q-learning.

## Main results

* `MDP.qLearning_ae_tendsto`: almost-sure convergence of Q-learning to the optimal Q-function.
* `MDP.norm_qLearning_le`: the bound of the iterates for exact rewards.

## References

* C. J. C. H. Watkins and P. Dayan, *Q-learning*, Machine Learning **8** (1992), 279–292, the
  Theorem of Section 2, for bounded rewards.
* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning
  **16** (1994), 185–202, Theorem 4(a).
* T. Jaakkola, M. I. Jordan and S. P. Singh, *On the convergence of stochastic iterative dynamic
  programming algorithms*, Neural Computation **6** (1994), 1185–1201, Theorem 2.
-/

public section

open Filter Finset Topology MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.MDP

variable {S A : Type*}

/-! ### Bounds along a path -/

section Path

variable [Nonempty A] {γ : ℝ≥0} {α : ℕ → S × A → ℝ} {snext : ℕ → S × A → S}

/-- **Q-learning with exact rewards is bounded.** If the sampled rewards are the mean rewards and
the steps lie in `[0, 1]`, then for `γ < 1` the iterates of Q-learning are of norm at most
`max ‖q 0‖ (rewardBound / (1 - γ))`, for every sequence of sampled states. The state space may be
infinite, and the statement is about a single path. -/
theorem norm_qLearning_le (M : MDP S A) (hγ : γ < 1) {q : ℕ → BoundedFn (S × A)}
    (hα : ∀ t sa, α t sa ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ t sa, q (t + 1) sa = q t sa +
      α t sa * (M.reward sa.1 sa.2 + γ * maxQ (q t) (snext t sa) - q t sa)) (t : ℕ) :
    ‖q t‖ ≤ max ‖q 0‖ (M.rewardBound / (1 - γ)) := by
  set K := max ‖q 0‖ (M.rewardBound / (1 - γ))
  have hK : M.rewardBound + γ * K ≤ K := by
    have := (div_le_iff₀ (sub_pos.2 (NNReal.coe_lt_one.2 hγ))).1
      (le_max_right ‖q 0‖ (M.rewardBound / (1 - γ)))
    linarith
  induction t with
  | zero => exact le_max_left _ _
  | succ t ih =>
    refine lp.norm_le_of_forall_le ((norm_nonneg _).trans ih) fun sa ↦ ?_
    have h₁ := (lp.infty_abs_apply_le_norm (q t) sa).trans ih
    have h₂ : |M.reward sa.1 sa.2 + γ * maxQ (q t) (snext t sa)| ≤ K :=
      (abs_add_le _ _).trans <| (add_le_add (M.abs_reward_le _ _) (by
        rw [abs_mul, NNReal.abs_eq]
        exact mul_le_mul_of_nonneg_left (((lp.infty_abs_apply_le_norm _ _).trans
          (norm_maxQ_le _)).trans ih) γ.coe_nonneg)).trans hK
    rw [Real.norm_eq_abs, hq, abs_le]
    rw [abs_le] at h₁ h₂
    obtain ⟨h0, h1⟩ := hα t sa
    constructor <;> nlinarith

/-- Two runs of Q-learning with the same steps in `[0, 1]` and the same samples do not move apart
when `γ ≤ 1`. -/
private lemma norm_sub_le_of_update (hγ : γ ≤ 1) {rew : ℕ → S × A → ℝ}
    {q q' : ℕ → BoundedFn (S × A)} (hα : ∀ t sa, α t sa ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ t sa, q (t + 1) sa = q t sa +
      α t sa * (rew t sa + γ * maxQ (q t) (snext t sa) - q t sa))
    (hq' : ∀ t sa, q' (t + 1) sa = q' t sa +
      α t sa * (rew t sa + γ * maxQ (q' t) (snext t sa) - q' t sa)) (t : ℕ) :
    ‖q t - q' t‖ ≤ ‖q 0 - q' 0‖ := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    refine lp.norm_le_of_forall_le (norm_nonneg _) fun sa ↦ ?_
    have h₁ := (lp.infty_abs_apply_sub_le_norm (q t) (q' t) sa).trans ih
    have h₂ : |γ * (maxQ (q t) (snext t sa) - maxQ (q' t) (snext t sa))| ≤ ‖q 0 - q' 0‖ := by
      rw [abs_mul, NNReal.abs_eq]
      exact (mul_le_of_le_one_left (abs_nonneg _) (NNReal.coe_le_one.2 hγ)).trans <|
        ((lp.infty_abs_apply_sub_le_norm _ _ _).trans (norm_maxQ_sub_le _ _)).trans ih
    rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, hq, hq', abs_le]
    rw [abs_le] at h₁ h₂
    obtain ⟨h0, h1⟩ := hα t sa
    constructor <;> nlinarith

end Path

/-! ### The hypotheses of Q-learning -/

/-- The hypotheses on the steps `α`, the sampled rewards `rew` and the sampled next states `snext`
of **Q-learning** for the Markov decision process `M`, on a filtered measure space. The steps are
adapted and nonnegative, and for every pair `(s, a)` they almost surely have a divergent sum and
summable squares. The samples of time `t` are `ℱ (t + 1)`-measurable and the rewards are
square-integrable. Almost surely, whenever the pair `(s, a)` is updated at time `t`, that is
`α t (s, a) ≠ 0`, given `ℱ t` the next state has the law `M.trans s a` and the reward has the mean
`M.reward s a` and second moment at most `C`.

Learning along one trajectory is the case where `α t (s, a) = 0` unless `(s, a)` is the pair visited
at time `t`. -/
structure IsQLearningSample {Ω : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace S]
    (M : MDP S A) (P : Measure Ω) (ℱ : Filtration ℕ m₀) (α rew : ℕ → Ω → S × A → ℝ)
    (snext : ℕ → Ω → S × A → S) (C : ℝ) : Prop where
  /-- The steps are adapted. -/
  adapted_step : Adapted ℱ α
  /-- The steps are nonnegative. -/
  step_nonneg : ∀ t ω sa, 0 ≤ α t ω sa
  /-- The steps of every pair almost surely have a divergent sum. -/
  step_not_summable : ∀ sa, ∀ᵐ ω ∂P, ¬Summable fun t ↦ α t ω sa
  /-- The squared steps of every pair are almost surely summable. -/
  step_sq_summable : ∀ sa, ∀ᵐ ω ∂P, Summable fun t ↦ α t ω sa ^ 2
  /-- The next states sampled at time `t` are `ℱ (t + 1)`-measurable. -/
  measurable_next : ∀ t, Measurable[ℱ (t + 1)] (snext t)
  /-- When a pair is updated, the next state has the conditional law `M.trans`. -/
  condExp_next : ∀ t sa s', ∀ᵐ ω ∂P, α t ω sa ≠ 0 →
    P[((fun ω ↦ snext t ω sa) ⁻¹' {s'}).indicator (1 : Ω → ℝ) | ℱ t] ω =
      (M.trans sa.1 sa.2 s').toReal
  /-- The rewards sampled at time `t` are `ℱ (t + 1)`-measurable. -/
  measurable_reward : ∀ t, Measurable[ℱ (t + 1)] (rew t)
  /-- The sampled rewards are square-integrable. -/
  memLp_reward : ∀ t sa, MemLp (fun ω ↦ rew t ω sa) 2 P
  /-- When a pair is updated, the reward has the conditional mean `M.reward`. -/
  condExp_reward : ∀ t sa, ∀ᵐ ω ∂P, α t ω sa ≠ 0 →
    P[fun ω ↦ rew t ω sa | ℱ t] ω = M.reward sa.1 sa.2
  /-- When a pair is updated, the reward has conditional second moment at most `C`. -/
  condExp_reward_sq : ∀ t sa, ∀ᵐ ω ∂P, α t ω sa ≠ 0 → P[fun ω ↦ rew t ω sa ^ 2 | ℱ t] ω ≤ C

section Shift

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ m₀}
  {α rew : ℕ → Ω → S × A → ℝ} {snext : ℕ → Ω → S × A → S} [MeasurableSpace S] {M : MDP S A} {C : ℝ}

/-- The samples from time `T` on, with the steps cut off at `1`, satisfy the hypotheses of
Q-learning for the shifted filtration. -/
private lemma IsQLearningSample.shift (h : M.IsQLearningSample P ℱ α rew snext C) (T : ℕ) :
    M.IsQLearningSample P (ℱ.comp (add_right_mono (a := T)))
      (fun t ω sa ↦ min (α (T + t) ω sa) 1) (fun t ↦ rew (T + t)) (fun t ↦ snext (T + t)) C := by
  have h0 {t : ℕ} {ω : Ω} {sa : S × A} (hω : min (α (T + t) ω sa) 1 ≠ 0) : α (T + t) ω sa ≠ 0 :=
    fun h' ↦ hω (by simp [h'])
  exact
    { adapted_step := fun t ↦ by
        rw [Filtration.comp_apply]
        exact (@measurable_pi_iff _ _ _ (ℱ (T + t)) _ _).2 fun sa ↦
          ((measurable_pi_apply sa).comp (h.adapted_step (T + t))).min measurable_const
      step_nonneg := fun t ω sa ↦ le_min (h.step_nonneg _ _ _) zero_le_one
      step_not_summable := fun sa ↦ by
        filter_upwards [h.step_not_summable sa, h.step_sq_summable sa] with ω hω hω₂ hs
        refine hω ((summable_nat_add_iff T).1 ((summable_congr_atTop ?_).1 hs))
        filter_upwards [(tendsto_add_atTop_nat T).eventually
          (hω₂.tendsto_atTop_zero.eventually (ge_mem_nhds zero_lt_one))] with t ht
        rw [add_comm T t]
        exact min_eq_left ((le_abs_self _).trans ((sq_le_one_iff_abs_le_one _).1 ht))
      step_sq_summable := fun sa ↦ (h.step_sq_summable sa).mono fun ω hω ↦
        .of_nonneg_of_le (fun t ↦ sq_nonneg _) (fun t ↦ by
          rw [add_comm T t]
          exact pow_le_pow_left₀ (le_min (h.step_nonneg _ _ _) zero_le_one) (min_le_left _ _) 2)
          ((summable_nat_add_iff T).2 hω)
      measurable_next := fun t ↦ by
        rw [Filtration.comp_apply]
        exact h.measurable_next (T + t)
      condExp_next := fun t sa s' ↦ by
        simp only [Filtration.comp_apply]
        exact (h.condExp_next (T + t) sa s').mono fun ω hω hα ↦ hω (h0 hα)
      measurable_reward := fun t ↦ by
        rw [Filtration.comp_apply]
        exact h.measurable_reward (T + t)
      memLp_reward := fun t ↦ h.memLp_reward (T + t)
      condExp_reward := fun t sa ↦ by
        simp only [Filtration.comp_apply]
        exact (h.condExp_reward (T + t) sa).mono fun ω hω hα ↦ hω (h0 hα)
      condExp_reward_sq := fun t sa ↦ by
        simp only [Filtration.comp_apply]
        exact (h.condExp_reward_sq (T + t) sa).mono fun ω hω hα ↦ hω (h0 hα) }

end Shift

/-! ### The noise of one update -/

section Noise

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω} [Finite S] [MeasurableSpace S]
  [MeasurableSingletonClass S] (M : MDP S A) (γ : ℝ≥0) {s : S} {a : A} {e r V : Ω → ℝ} {X : Ω → S}
  {v : Ω → BoundedFn S} {C : ℝ}

/-- The noise of one update of Q-learning at the pair `(s, a)`, on the event that the step `e` is
nonzero: the sampled reward `r` minus its mean, plus `γ` times the value of `v` at the sampled
next state `X` minus its mean. -/
private noncomputable def noise (s : S) (a : A) (e r : Ω → ℝ) (X : Ω → S)
    (v : Ω → BoundedFn S) : Ω → ℝ :=
  {ω | e ω ≠ 0}.indicator fun ω ↦
    r ω - M.reward s a + γ * (v ω (X ω) - M.expect (v ω) s a)

private lemma measurableSet_ne_zero (he : Measurable[m] e) : MeasurableSet[m] {ω | e ω ≠ 0} :=
  (he (measurableSet_singleton 0)).compl

private lemma measurable_expect (hv : ∀ s', Measurable[m] fun ω ↦ v ω s') :
    Measurable[m] fun ω ↦ M.expect (v ω) s a := by
  have := Fintype.ofFinite S
  simp only [expect_eq_sum]
  exact Finset.measurable_fun_sum _ fun s' _ ↦ (hv s').const_mul _

private lemma measurable_noise {m' : MeasurableSpace Ω} (hm : m ≤ m') (he : Measurable[m] e)
    (hr : Measurable[m'] r) (hX : Measurable[m'] X) (hv : ∀ s', Measurable[m] fun ω ↦ v ω s') :
    Measurable[m'] (noise M γ s a e r X v) := by
  have hvX : Measurable[m'] fun ω ↦ v ω (X ω) :=
    (stronglyMeasurable_eval_of_countable (h := fun s' ω ↦ v ω s') hX
      fun s' ↦ ((hv s').mono hm le_rfl).stronglyMeasurable).measurable
  exact ((hr.sub_const _).add ((hvX.sub ((measurable_expect M hv).mono hm le_rfl)).const_mul _)
    ).indicator (hm _ (measurableSet_ne_zero he))

private lemma memLp_expect (hv₂ : ∀ s', MemLp (fun ω ↦ v ω s') 2 P) :
    MemLp (fun ω ↦ M.expect (v ω) s a) 2 P := by
  have := Fintype.ofFinite S
  simp only [expect_eq_sum]
  exact memLp_finsetSum _ fun s' _ ↦ (hv₂ s').const_mul _

private lemma memLp_noise [IsFiniteMeasure P] (hm : m ≤ m₀) (he : Measurable[m] e)
    (hr₂ : MemLp r 2 P) (hX : Measurable X) (hv₂ : ∀ s', MemLp (fun ω ↦ v ω s') 2 P) :
    MemLp (noise M γ s a e r X v) 2 P :=
  ((hr₂.sub (memLp_const _)).add (((memLp_eval_of_finite (h := fun s' ω ↦ v ω s') hX.aemeasurable
    hv₂).sub (memLp_expect M hv₂)).const_mul _)).indicator
      (hm _ (measurableSet_ne_zero he)).nullMeasurableSet

/-- The noise of one update has conditional mean `0`. -/
private lemma condExp_noise [IsFiniteMeasure P] (he : Measurable[m] e)
    (hr₂ : MemLp r 2 P) (hX : Measurable X) (hv : ∀ s', Measurable[m] fun ω ↦ v ω s')
    (hv₂ : ∀ s', MemLp (fun ω ↦ v ω s') 2 P)
    (htrans : ∀ s', ∀ᵐ ω ∂P, e ω ≠ 0 →
      P[(X ⁻¹' {s'}).indicator (1 : Ω → ℝ) | m] ω = (M.trans s a s').toReal)
    (hmean : ∀ᵐ ω ∂P, e ω ≠ 0 → P[r | m] ω = M.reward s a) :
    P[noise M γ s a e r X v | m] =ᵐ[P] 0 := by
  by_cases hm : m ≤ m₀
  swap
  · rw [condExp_of_not_le hm]
  have := Fintype.ofFinite S
  have hr₁ := hr₂.integrable one_le_two
  have hv₁ (s' : S) := (hv₂ s').integrable one_le_two
  have hvX : Integrable (fun ω ↦ v ω (X ω)) P :=
    (memLp_eval_of_finite (h := fun s' ω ↦ v ω s') hX.aemeasurable hv₂).integrable one_le_two
  have hE : Integrable (fun ω ↦ M.expect (v ω) s a) P :=
    (memLp_expect M hv₂).integrable one_le_two
  have hc : Integrable (fun _ : Ω ↦ M.reward s a) P := integrable_const _
  have hd := (hvX.sub hE).smul (γ : ℝ)
  have h₀ := condExp_indicator (m := m) ((hr₁.sub hc).add hd) (measurableSet_ne_zero he)
  filter_upwards [h₀, condExp_add (hr₁.sub hc) hd m, condExp_sub hr₁ hc m,
    condExp_smul (γ : ℝ) ((fun ω ↦ v ω (X ω)) - fun ω ↦ M.expect (v ω) s a) m,
    condExp_sub hvX hE m, condExp_eval_ae_eq_sum (m := m) (h := fun s' ω ↦ v ω s') hX.aemeasurable
      (fun s' ↦ (hv s').stronglyMeasurable.aestronglyMeasurable) hv₁, ae_all_iff.2 htrans, hmean]
    with ω h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  refine Eq.trans h₀ ?_
  by_cases hω : e ω = 0
  · exact Set.indicator_of_notMem (by simpa using hω) _
  rw [Set.indicator_of_mem (by simpa using hω), h₁, Pi.add_apply, h₂, h₃, Pi.sub_apply,
    Pi.smul_apply, h₄, Pi.sub_apply, h₅, h₇ hω, condExp_const hm,
    condExp_of_stronglyMeasurable hm (measurable_expect M hv).stronglyMeasurable hE]
  simp [h₆ _ hω, expect_eq_sum]

/-- The conditional second moment of the noise of one update is bounded in terms of a bound `V`
of the values and a bound `C` of the conditional second moment of the reward. -/
private lemma condExp_noise_sq_le [IsFiniteMeasure P] (he : Measurable[m] e)
    (hr₂ : MemLp r 2 P) (hX : Measurable X) (hv₂ : ∀ s', MemLp (fun ω ↦ v ω s') 2 P)
    (hV : Measurable[m] V) (hV₂ : MemLp V 2 P) (hvV : ∀ ω, ‖v ω‖ ≤ V ω)
    (hvar : ∀ᵐ ω ∂P, e ω ≠ 0 → P[fun ω ↦ r ω ^ 2 | m] ω ≤ C) :
    P[fun ω ↦ noise M γ s a e r X v ω ^ 2 | m] ≤ᵐ[P]
      fun ω ↦ 4 * |C| + 4 * M.rewardBound ^ 2 + 8 * γ ^ 2 * V ω ^ 2 := by
  by_cases hm : m ≤ m₀
  swap
  · rw [condExp_of_not_le hm]
    exact ae_of_all _ fun ω ↦ by simp only [Pi.zero_apply]; positivity
  set b : Ω → ℝ := fun ω ↦ 4 * M.reward s a ^ 2 + 8 * γ ^ 2 * V ω ^ 2 with hb_def
  have hb : Integrable b P := (integrable_const _).add (hV₂.integrable_sq.const_mul _)
  have hbm : StronglyMeasurable[m] b :=
    (((hV.pow_const 2).const_mul _).const_add _).stronglyMeasurable
  have hr4 : Integrable ((4 : ℝ) • fun ω ↦ r ω ^ 2) P := hr₂.integrable_sq.smul 4
  have hle (ω : Ω) : noise M γ s a e r X v ω ^ 2 ≤
      {ω | e ω ≠ 0}.indicator (((4 : ℝ) • fun ω ↦ r ω ^ 2) + b) ω := by
    by_cases hω : ω ∈ {ω | e ω ≠ 0}
    · rw [noise, Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      have hd : (v ω (X ω) - M.expect (v ω) s a) ^ 2 ≤ (2 * V ω) ^ 2 := by
        refine sq_le_sq' ?_ ?_ <;>
          linarith [abs_le.1 (lp.infty_abs_apply_le_norm (v ω) (X ω)),
            abs_le.1 (M.abs_expect_le (v ω) s a), hvV ω]
      have := mul_le_mul_of_nonneg_left hd (sq_nonneg (γ : ℝ))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb_def]
      nlinarith [sq_nonneg (r ω + M.reward s a),
        sq_nonneg (r ω - M.reward s a - γ * (v ω (X ω) - M.expect (v ω) s a))]
    · rw [noise, Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_pow two_ne_zero]
  filter_upwards [condExp_mono (m := m) (memLp_noise M γ hm he hr₂ hX hv₂).integrable_sq
      ((hr4.add hb).indicator (hm _ (measurableSet_ne_zero he))) (ae_of_all _ hle),
    condExp_indicator (hr4.add hb) (measurableSet_ne_zero he), condExp_add hr4 hb m,
    condExp_smul (4 : ℝ) (fun ω ↦ r ω ^ 2) m, hvar] with ω h₁ h₂ h₃ h₄ h₅
  refine (h₁.trans_eq h₂).trans ?_
  by_cases hω : ω ∈ {ω | e ω ≠ 0}
  · have hR : M.reward s a ^ 2 ≤ M.rewardBound ^ 2 := sq_le_sq.2 <|
      (M.abs_reward_le s a).trans (le_abs_self _)
    rw [Set.indicator_of_mem hω, h₃, Pi.add_apply, h₄, condExp_of_stronglyMeasurable hm hbm hb,
      Pi.smul_apply, smul_eq_mul]
    linarith [h₅ hω, le_abs_self C]
  · rw [Set.indicator_of_notMem hω]
    positivity

end Noise

/-! ### Convergence -/

section Convergence

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ m₀} [Finite A]
  [Nonempty A] {γ : ℝ≥0} {α rew : ℕ → Ω → S × A → ℝ} {snext : ℕ → Ω → S × A → S}
  {q : ℕ → Ω → BoundedFn (S × A)}

private lemma measurable_maxQ {m : MeasurableSpace Ω} {f : Ω → BoundedFn (S × A)}
    (hf : ∀ sa, Measurable fun ω ↦ f ω sa) (s : S) : Measurable fun ω ↦ maxQ (f ω) s := by
  simp only [maxQ_apply]
  exact .iSup fun b ↦ hf (s, b)

private lemma measurable_norm {ι : Type*} [Finite ι] {m : MeasurableSpace Ω} {f : Ω → BoundedFn ι}
    (hf : ∀ i, Measurable fun ω ↦ f ω i) : Measurable fun ω ↦ ‖f ω‖ := by
  have := Fintype.ofFinite ι
  simp only [← lp.infty_norm_coeFn]
  exact (measurable_pi_iff.2 hf).norm

variable [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] {M : MDP S A} {C : ℝ}

/-- From a deterministic initial Q-function, the iterates of Q-learning are adapted. -/
private lemma measurable_of_update {q₀ : BoundedFn (S × A)}
    (h : M.IsQLearningSample P ℱ α rew snext C) (hq0 : ∀ ω, q 0 ω = q₀)
    (hq : ∀ t ω sa, q (t + 1) ω sa = q t ω sa +
      α t ω sa * (rew t ω sa + γ * maxQ (q t ω) (snext t ω sa) - q t ω sa)) (t : ℕ) (sa : S × A) :
    Measurable[ℱ t] fun ω ↦ q t ω sa := by
  induction t generalizing sa with
  | zero => simp only [hq0, measurable_const]
  | succ t ih =>
    have hmono := ℱ.mono t.le_succ
    have hmax : Measurable[ℱ (t + 1)] fun ω ↦ maxQ (q t ω) (snext t ω sa) :=
      (stronglyMeasurable_eval_of_countable (h := fun s ω ↦ maxQ (q t ω) s)
        ((measurable_pi_apply sa).comp (h.measurable_next t))
        fun s ↦ ((measurable_maxQ ih s).mono hmono le_rfl).stronglyMeasurable).measurable
    simp only [hq]
    exact ((ih sa).mono hmono le_rfl).add
      ((((measurable_pi_apply sa).comp (h.adapted_step t)).mono hmono le_rfl).mul
        ((((measurable_pi_apply sa).comp (h.measurable_reward t)).add (hmax.const_mul _)).sub
          ((ih sa).mono hmono le_rfl)))

/-- From a deterministic initial Q-function, the iterates of Q-learning with steps in `[0, 1]` are
square-integrable. -/
private lemma memLp_of_update [IsFiniteMeasure P] {q₀ : BoundedFn (S × A)}
    (h : M.IsQLearningSample P ℱ α rew snext C) (hα1 : ∀ t ω sa, α t ω sa ≤ 1)
    (hq0 : ∀ ω, q 0 ω = q₀)
    (hq : ∀ t ω sa, q (t + 1) ω sa = q t ω sa +
      α t ω sa * (rew t ω sa + γ * maxQ (q t ω) (snext t ω sa) - q t ω sa)) (t : ℕ) :
    MemLp (fun ω ↦ ‖q t ω‖) 2 P := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite A
  induction t with
  | zero => simpa only [hq0] using memLp_const _
  | succ t ih =>
    have hmeas := measurable_norm fun sa ↦
      (measurable_of_update h hq0 hq (t + 1) sa).mono (ℱ.le _) le_rfl
    refine ((memLp_finsetSum univ fun sa _ ↦ (h.memLp_reward t sa).norm).add
      (ih.const_mul (2 + γ))).mono hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [norm_norm]
    refine le_trans ?_ (le_abs_self _)
    refine lp.norm_le_of_forall_le (add_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)
      (mul_nonneg (by positivity) (norm_nonneg _))) fun sa ↦ ?_
    have h₁ := lp.infty_abs_apply_le_norm (q t ω) sa
    have h₂ : |γ * maxQ (q t ω) (snext t ω sa)| ≤ γ * ‖q t ω‖ := by
      rw [abs_mul, NNReal.abs_eq]
      exact mul_le_mul_of_nonneg_left
        ((lp.infty_abs_apply_le_norm _ _).trans (norm_maxQ_le _)) γ.coe_nonneg
    have h₃ := single_le_sum (f := fun sa ↦ ‖rew t ω sa‖) (fun _ _ ↦ norm_nonneg _) (mem_univ sa)
    have h₄ : |α t ω sa * (rew t ω sa + γ * maxQ (q t ω) (snext t ω sa) - q t ω sa)| ≤
        |rew t ω sa + γ * maxQ (q t ω) (snext t ω sa) - q t ω sa| := by
      rw [abs_mul, abs_of_nonneg (h.step_nonneg t ω sa)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hα1 t ω sa)
    rw [hq, Real.norm_eq_abs]
    simp only [Pi.add_apply, Real.norm_eq_abs] at h₃ ⊢
    linarith [abs_add_le (q t ω sa)
        (α t ω sa * (rew t ω sa + γ * maxQ (q t ω) (snext t ω sa) - q t ω sa)),
      abs_sub (rew t ω sa + γ * maxQ (q t ω) (snext t ω sa)) (q t ω sa),
      abs_add_le (rew t ω sa) (γ * maxQ (q t ω) (snext t ω sa))]

/-- From a deterministic initial Q-function, Q-learning with steps in `[0, 1]` is the asynchronous
stochastic approximation of the Q-Bellman operator without delays. -/
private lemma isAsyncSA_of_update [Fintype S] [Fintype A] [IsFiniteMeasure P]
    {q₀ : BoundedFn (S × A)} (h : M.IsQLearningSample P ℱ α rew snext C)
    (hα1 : ∀ t ω sa, α t ω sa ≤ 1) (hq0 : ∀ ω, q 0 ω = q₀)
    (hq : ∀ t ω sa, q (t + 1) ω sa = q t ω sa +
      α t ω sa * (rew t ω sa + γ * maxQ (q t ω) (snext t ω sa) - q t ω sa)) :
    IsAsyncSA P ℱ (fun y ↦ M.qBellman γ ⟨y, Memℓp.all y⟩) (fun t ω ↦ q t ω) α
      (fun t ω sa ↦ noise M γ sa.1 sa.2 (fun ω ↦ α t ω sa) (fun ω ↦ rew t ω sa)
        (fun ω ↦ snext t ω sa) (fun ω ↦ maxQ (q t ω)) ω) (fun t _ _ _ ↦ t)
      (4 * |C| + 4 * M.rewardBound ^ 2) (8 * γ ^ 2) := by
  have hqm := measurable_of_update h hq0 hq
  have hqn := memLp_of_update h hα1 hq0 hq
  have hαi (t : ℕ) (sa : S × A) : Measurable[ℱ t] fun ω ↦ α t ω sa :=
    (measurable_pi_apply sa).comp (h.adapted_step t)
  have hsni (t : ℕ) (sa : S × A) : Measurable[ℱ (t + 1)] fun ω ↦ snext t ω sa :=
    (measurable_pi_apply sa).comp (h.measurable_next t)
  have hvm (t : ℕ) (s : S) : Measurable[ℱ t] fun ω ↦ maxQ (q t ω) s := measurable_maxQ (hqm t) s
  have hv₂ (t : ℕ) (s : S) : MemLp (fun ω ↦ maxQ (q t ω) s) 2 P :=
    (hqn t).mono ((hvm t s).mono (ℱ.le t) le_rfl).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [norm_norm]
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero _ s).trans (norm_maxQ_le _))
  exact
    { adapted_x := fun t ↦ (@measurable_pi_iff _ _ _ (ℱ t) _ _).2 (hqm t)
      adapted_step := h.adapted_step
      step_mem := fun t ω sa ↦ ⟨h.step_nonneg t ω sa, hα1 t ω sa⟩
      step_not_summable := h.step_not_summable
      step_sq_summable := h.step_sq_summable
      delay_le := fun _ _ _ _ ↦ le_rfl
      delay_tendsto := fun _ _ ↦ ae_of_all _ fun _ ↦ tendsto_id
      measurable_noise := fun t ↦ (@measurable_pi_iff _ _ _ (ℱ (t + 1)) _ _).2 fun sa ↦
        measurable_noise M γ (ℱ.mono t.le_succ) (hαi t sa)
          ((measurable_pi_apply sa).comp (h.measurable_reward t)) (hsni t sa) (hvm t)
      memLp_noise := fun t sa ↦ memLp_noise M γ (ℱ.le t) (hαi t sa) (h.memLp_reward t sa)
        ((hsni t sa).mono (ℱ.le _) le_rfl) (hv₂ t)
      condExp_noise := fun t sa ↦ condExp_noise M γ (hαi t sa) (h.memLp_reward t sa)
        ((hsni t sa).mono (ℱ.le _) le_rfl) (hvm t) (hv₂ t) (h.condExp_next t sa)
        (h.condExp_reward t sa)
      condExp_noise_sq := fun t sa ↦ (condExp_noise_sq_le M γ (hαi t sa)
        (h.memLp_reward t sa) ((hsni t sa).mono (ℱ.le _) le_rfl) (hv₂ t) (measurable_norm (hqm t))
        (hqn t) (fun ω ↦ norm_maxQ_le _) (h.condExp_reward_sq t sa)).trans (ae_of_all _ fun ω ↦ by
          have := le_sup' (fun s ↦ ‖(q s ω : S × A → ℝ)‖) (self_mem_range_succ t)
          rw [lp.infty_norm_coeFn] at this
          dsimp only
          gcongr)
      update := fun t ω sa ↦ by
        have hself : (⟨fun j ↦ q t ω j, Memℓp.all _⟩ : BoundedFn (S × A)) = q t ω := lp.ext rfl
        by_cases hω : α t ω sa = 0
        · simp [hq, hω]
        · rw [hq, noise, Set.indicator_of_mem (by simpa using hω), hself, qBellman_apply]
          ring }

/-- Convergence of Q-learning from a deterministic initial Q-function with steps in `[0, 1]`. -/
private lemma ae_tendsto_of_update [IsFiniteMeasure P] (hγ : γ < 1) {q₀ : BoundedFn (S × A)}
    (h : M.IsQLearningSample P ℱ α rew snext C) (hα1 : ∀ t ω sa, α t ω sa ≤ 1)
    (hq0 : ∀ ω, q 0 ω = q₀)
    (hq : ∀ t ω sa, q (t + 1) ω sa = q t ω sa +
      α t ω sa * (rew t ω sa + γ * maxQ (q t ω) (snext t ω sa) - q t ω sa)) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ q t ω) atTop (𝓝 (M.optimalQ γ)) := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite A
  have hF (y : S × A → ℝ) : weightedMaxNorm 1 (⇑(M.qBellman γ ⟨y, Memℓp.all y⟩) -
      ⇑(M.optimalQ γ)) ≤ γ * weightedMaxNorm 1 (y - ⇑(M.optimalQ γ)) := by
    have h := (M.lipschitzWith_qBellman γ).dist_le_mul ⟨y, Memℓp.all y⟩ (M.optimalQ γ)
    rwa [M.qBellman_optimalQ hγ, dist_eq_norm, dist_eq_norm, ← lp.infty_norm_coeFn,
      ← lp.infty_norm_coeFn, FunLike.coe_sub, FunLike.coe_sub, ← weightedMaxNorm_one,
      ← weightedMaxNorm_one] at h
  filter_upwards [ae_tendsto_asyncSA (fun _ ↦ one_ne_zero) (NNReal.coe_lt_one.2 hγ) hF
    (isAsyncSA_of_update h hα1 hq0 hq)] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero] at hω ⊢
  simpa only [← FunLike.coe_sub, lp.infty_norm_coeFn] using hω

/-- The iterates of Q-learning along a path, from the initial Q-function `q₀`. -/
private noncomputable def iterate (γ : ℝ≥0) (α rew : ℕ → S × A → ℝ) (snext : ℕ → S × A → S)
    (q₀ : BoundedFn (S × A)) : ℕ → BoundedFn (S × A)
  | 0 => q₀
  | t + 1 => ⟨fun sa ↦ iterate γ α rew snext q₀ t sa + α t sa * (rew t sa +
      γ * maxQ (iterate γ α rew snext q₀ t) (snext t sa) - iterate γ α rew snext q₀ t sa),
      Memℓp.all _⟩

/-- **Convergence of Q-learning.** On a finite state space and a finite action space, let the steps
and the samples satisfy the hypotheses `MDP.IsQLearningSample` for the Markov decision process
`M`, and let the Q-functions `q t` follow the update

`q (t + 1) (s, a) = q t (s, a)
  + α t (s, a) * (rew t (s, a) + γ * maxQ (q t) (snext t (s, a)) - q t (s, a))`.

For `γ < 1` they converge almost surely to the optimal Q-function. The initial Q-function `q 0` is
arbitrary: it may be random, depend on all the samples, and need not be measurable. -/
theorem qLearning_ae_tendsto [IsFiniteMeasure P] (hγ : γ < 1)
    (h : M.IsQLearningSample P ℱ α rew snext C)
    (hq : ∀ t ω sa, q (t + 1) ω sa = q t ω sa +
      α t ω sa * (rew t ω sa + γ * maxQ (q t ω) (snext t ω sa) - q t ω sa)) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ q t ω) atTop (𝓝 (M.optimalQ γ)) := by
  -- Restart at each time `T` from each rational Q-function, with the steps cut off at `1`.
  have hrat (T : ℕ) (r : S × A → ℚ) : ∀ᵐ ω ∂P, Tendsto
      (iterate γ (fun t sa ↦ min (α (T + t) ω sa) 1) (fun t ↦ rew (T + t) ω)
        (fun t ↦ snext (T + t) ω) ⟨fun sa ↦ r sa, Memℓp.all _⟩) atTop (𝓝 (M.optimalQ γ)) :=
    ae_tendsto_of_update hγ (h.shift T) (fun _ _ _ ↦ min_le_right _ _) (fun _ ↦ rfl)
      fun _ _ _ ↦ rfl
  filter_upwards [ae_all_iff.2 fun T ↦ ae_all_iff.2 (hrat T), ae_all_iff.2 h.step_sq_summable]
    with ω hω hω₂
  obtain ⟨T, hT⟩ := eventually_atTop.1 <| eventually_all.2 fun sa ↦
    (hω₂ sa).tendsto_atTop_zero.eventually (ge_mem_nhds zero_lt_one)
  refine (tendsto_add_atTop_iff_nat T).1 (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
  -- Compare `q` from the time `T` on with the run restarted from a rational Q-function near
  -- `q T ω`.
  choose r hr using fun sa ↦ exists_rat_near (q T ω sa) (half_pos hε)
  have hclose := norm_sub_le_of_update hγ.le (q := fun t ↦ q (T + t) ω)
    (q' := iterate γ (fun t sa ↦ min (α (T + t) ω sa) 1) (fun t ↦ rew (T + t) ω)
      (fun t ↦ snext (T + t) ω) ⟨fun sa ↦ r sa, Memℓp.all _⟩)
    (fun t sa ↦ ⟨le_min (h.step_nonneg _ _ _) zero_le_one, min_le_right _ _⟩)
    (fun t sa ↦ by
      rw [min_eq_left ((le_abs_self _).trans
        ((sq_le_one_iff_abs_le_one _).1 (hT (T + t) (Nat.le_add_right T t) sa)))]
      exact hq (T + t) ω sa) fun _ _ ↦ rfl
  have hinit : ‖q (T + 0) ω - ⟨fun sa ↦ (r sa : ℝ), Memℓp.all _⟩‖ ≤ ε / 2 :=
    lp.norm_le_of_forall_le (half_pos hε).le fun sa ↦ (hr sa).le
  filter_upwards [Metric.tendsto_nhds.1 (hω T r) (ε / 2) (half_pos hε)] with t ht
  rw [add_comm t T]
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt ?_ ht).trans_eq (add_halves ε))
  rw [dist_eq_norm]
  exact (hclose t).trans hinit

end Convergence

end TauCeti.MDP
