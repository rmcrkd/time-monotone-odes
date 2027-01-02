/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.RandomArrivals.GridChain

/-!
# Arrivals on a Brownian zero path

In the motivating example, `f t x = v + κ (θ t - x) + σ w x`, let `w` be a Brownian path on the
levels `x ≥ 0`. Then solutions arrive on the zero path in every interval of levels if
`2 κ θ < σ²`, and otherwise at no level `ξ > 0`. This is Feller's condition, but his theorem is not
used.

`B` is any Brownian motion in the sense of Mathlib (`IsBrownianReal`). Below the level `0`, the path
is held constant; this choice plays no part, as the levels in the statements are positive.

## Main statements

* `ae_exists_arrivesFromBelow_of_brownian`: if `2 κ θ < σ²`, then almost surely a solution arrives
  on the zero path in every interval of levels.
* `ae_not_arrivesFromBelow_of_brownian`: if `σ² ≤ 2 κ θ`, then almost surely none does at any level
  `ξ > 0`.

## References

* `maths/appendices/f-random-arrivals.md`
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace TimeMonotoneODEs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {v κ θ σ : ℝ}

/-- The increments of a Brownian path over a grid of levels are independent and Gaussian. -/
theorem gridIncrement_brownian (hB : IsBrownianReal B P) (hσ : 0 < σ) {x₀ h : ℝ} (hx₀ : 0 ≤ x₀)
    (hh : 0 ≤ h) :
    iIndepFun (fun n ω ↦ gridIncrement (fun x ↦ B x.toNNReal ω) σ x₀ h n) P ∧
      ∀ n, HasLaw (fun ω ↦ gridIncrement (fun x ↦ B x.toNNReal ω) σ x₀ h n)
        (gaussianReal 0 ((σ * √h).toNNReal ^ 2)) P := by
  have hmono : Monotone fun n : ℕ ↦ (x₀ + n * h).toNNReal := fun m n hmn ↦ by
    simp only
    gcongr
  refine ⟨(hB.hasIndepIncrements.nat hmono).comp (fun _ x ↦ σ * x) fun _ ↦ by fun_prop,
    fun n ↦ ?_⟩
  have hlaw := gaussianReal_const_mul
    (hB.hasLaw_sub (x₀ + (n + 1 : ℕ) * h).toNNReal (x₀ + n * h).toNNReal) σ
  have hvar : NNReal.mk (σ ^ 2) (sq_nonneg _) * nnDist ((x₀ + (n + 1 : ℕ) * h).toNNReal : ℝ)
      ((x₀ + n * h).toNNReal : ℝ) = (σ * √h).toNNReal ^ 2 := by
    refine NNReal.eq ?_
    rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_pow, Real.coe_toNNReal (σ * √h) (by positivity),
      mul_pow, Real.sq_sqrt hh, coe_nnDist, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity), Real.dist_eq]
    congr 1
    rw [abs_of_nonneg] <;> push_cast <;> linarith
  rw [mul_zero] at hlaw
  exact (congrArg (fun u ↦ HasLaw _ (gaussianReal 0 u) P) hvar).mp hlaw

/-- A bound that holds for every large `m` holds for the event that `s m` occurs for every large
`m`. No measurability is needed. -/
theorem measure_eventually_mem_le {s : ℕ → Set Ω} {c : ℝ≥0∞} (h : ∀ᶠ m in atTop, P (s m) ≤ c) :
    P {ω | ∀ᶠ m in atTop, ω ∈ s m} ≤ c := by
  have hU : {ω | ∀ᶠ m in atTop, ω ∈ s m} = ⋃ k : ℕ, {ω | ∀ m ≥ k, ω ∈ s m} := by
    ext ω
    simp [eventually_atTop]
  have hmono : Monotone fun k : ℕ ↦ {ω | ∀ m ≥ k, ω ∈ s m} :=
    fun j k hjk ω (hω : ∀ m ≥ j, ω ∈ s m) m hm ↦ hω m (hjk.trans hm)
  rw [hU, hmono.measure_iUnion]
  refine iSup_le fun k ↦ ?_
  obtain ⟨m, hm, hkm⟩ := (h.and (eventually_ge_atTop k)).exists
  refine le_trans (measure_mono ?_) hm
  exact fun ω hω ↦ hω m hkm

/-- **Arrivals below Feller's threshold.** Let `2 κ θ < σ²`. Almost surely, in every interval of
levels there is one at which a solution arrives on the zero path from below. -/
theorem ae_exists_arrivesFromBelow_of_brownian (hB : IsBrownianReal B P) (hκ : 0 < κ) (hθ : 0 < θ)
    (hσ : 0 < σ) (hF : 2 * (κ * θ) < σ ^ 2) :
    ∀ᵐ ω ∂P, ∀ x x' : ℝ, 0 ≤ x → x < x' → ∃ ξ ∈ Ioo x x', ∃ τ,
      v + κ * (θ * τ - ξ) + σ * B ξ.toNNReal ω = 0 ∧
        ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * B x.toNNReal ω) τ ξ := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hκθ := mul_pos hκ hθ
  -- a ratio `q > 1` for the lower polygon that keeps the inequality
  obtain ⟨q, hq, hqF⟩ : ∃ q > 1, 2 * (κ * θ * q) < σ ^ 2 := by
    obtain ⟨q, hq, hq'⟩ := exists_between ((one_lt_div (by positivity)).mpr hF)
    refine ⟨q, hq, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hq'
    linarith
  -- it is enough to consider rational intervals, one at a time
  suffices h : ∀ x₀ X : ℚ, 0 ≤ x₀ → 0 < X → ∀ᵐ ω ∂P, ∃ ξ ∈ Ioc (x₀ : ℝ) (x₀ + X), ∃ τ,
      v + κ * (θ * τ - ξ) + σ * B ξ.toNNReal ω = 0 ∧
        ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * B x.toNNReal ω) τ ξ by
    have h' : ∀ᵐ ω ∂P, ∀ x₀ X : ℚ, 0 ≤ x₀ → 0 < X → ∃ ξ ∈ Ioc (x₀ : ℝ) (x₀ + X), ∃ τ,
        v + κ * (θ * τ - ξ) + σ * B ξ.toNNReal ω = 0 ∧
          ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * B x.toNNReal ω) τ ξ := by
      simp only [ae_all_iff]
      exact h
    filter_upwards [h'] with ω hω x x' hx hxx'
    obtain ⟨x₀, hx₀, hx₀'⟩ := exists_rat_btwn hxx'
    obtain ⟨x₁, hx₁, hx₁'⟩ := exists_rat_btwn hx₀'
    obtain ⟨ξ, hξ, hτ⟩ := hω x₀ (x₁ - x₀) (by exact_mod_cast hx.trans hx₀.le)
      (sub_pos.mpr (by exact_mod_cast hx₁))
    push_cast at hξ
    exact ⟨ξ, ⟨hx₀.trans hξ.1, by linarith [hξ.2]⟩, hτ⟩
  intro x₀ X hx₀ hX
  have hx₀' : (0 : ℝ) ≤ x₀ := by exact_mod_cast hx₀
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  obtain ⟨p, hp, K, hK, hbound⟩ := measure_lt_gridValue_le (P := P) (mul_pos hκθ (by linarith)) hσ
    hX' hqF le_rfl
  -- the event that no solution arrives has a probability of order `r₀ ^ p`, for every `r₀ > 0`
  obtain ⟨N, hN⟩ : ∃ N : Set Ω, N = {ω | Continuous (B · ω) ∧ ∀ ξ ∈ Ioc (x₀ : ℝ) (x₀ + X), ∀ τ,
      v + κ * (θ * τ - ξ) + σ * B ξ.toNNReal ω = 0 →
        ¬ ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * B x.toNNReal ω) τ ξ} := ⟨_, rfl⟩
  have hNr : ∀ r₀ > 0, P N ≤ ENNReal.ofReal (K * r₀ ^ p) := fun r₀ hr₀ ↦ by
    obtain ⟨E, hE⟩ : ∃ E : ℕ → Set Ω, E = fun j : ℕ ↦ {ω | ∀ᶠ m : ℕ in atTop, ω ∈ {ω | ∀ n ≤ m,
        1 / ((j : ℝ) + 1) < gridValue (κ * θ * q) κ (X / m) r₀
          (gridIncrement (fun x ↦ B x.toNNReal ω) σ x₀ (X / m)) n}} := ⟨_, rfl⟩
    have hmono : Monotone E := fun i j hij ω hω ↦ by
      rw [hE] at hω ⊢
      exact hω.mono fun m hm n hn ↦ (one_div_le_one_div_of_le (by positivity)
        (by gcongr)).trans_lt (hm n hn)
    calc P N ≤ P (⋃ j, E j) := measure_mono fun ω hω ↦ by
          rw [hN] at hω
          obtain ⟨δ, hδ, hev⟩ := exists_lt_gridValue (hω.1.comp continuous_real_toNNReal) hκ hθ hσ
            hq hX' hr₀ hω.2
          obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
          rw [mem_iUnion, hE]
          exact ⟨j, hev.mono fun m hm n hn ↦ hj.trans (hm n hn)⟩
      _ = ⨆ j, P (E j) := hmono.measure_iUnion
      _ ≤ _ := iSup_le fun j ↦ by
          rw [hE]
          refine measure_eventually_mem_le ?_
          filter_upwards [hbound κ (by linarith) r₀ hr₀ (1 / ((j : ℝ) + 1)) (by positivity)]
            with m hm
          obtain ⟨h₁, h₂⟩ := gridIncrement_brownian hB hσ hx₀' (h := X / m) (by positivity)
          exact hm _ h₁ h₂
  have hN₀ : P N = 0 := by
    have hlim : Tendsto (fun r₀ : ℝ ↦ ENNReal.ofReal (K * r₀ ^ p)) (𝓝[>] 0) (𝓝 0) := by
      have h₁ : Tendsto (fun r₀ : ℝ ↦ K * r₀ ^ p) (𝓝 0) (𝓝 (K * 0 ^ p)) :=
        ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto).const_mul K
      rw [Real.zero_rpow hp.ne', mul_zero] at h₁
      simpa using (ENNReal.tendsto_ofReal h₁).mono_left nhdsWithin_le_nhds
    exact le_antisymm (ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hNr)) zero_le
  filter_upwards [hB.cont, measure_eq_zero_iff_ae_notMem.mp hN₀] with ω hω hωN
  by_contra! hcon
  exact hωN (hN ▸ ⟨hω, hcon⟩)

/-- **No arrivals at or above Feller's threshold.** Let `σ² ≤ 2 κ θ`. Almost surely, no solution
arrives on the zero path from below, at any level `ξ > 0`. -/
theorem ae_not_arrivesFromBelow_of_brownian (hB : IsBrownianReal B P) (hκ : 0 < κ) (hθ : 0 < θ)
    (hσ : 0 < σ) (hF : σ ^ 2 ≤ 2 * (κ * θ)) :
    ∀ᵐ ω ∂P, ∀ τ ξ : ℝ, 0 < ξ → v + κ * (θ * τ - ξ) + σ * B ξ.toNNReal ω = 0 →
      ¬ ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * B x.toNNReal ω) τ ξ := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hκθ := mul_pos hκ hθ
  -- from one rational start, the upper polygon almost surely does not come close to the zero path
  have h (x₀ r₀ : ℚ) (X : ℕ) (hx₀ : 0 ≤ x₀) (hr₀ : 0 < r₀) (hX : 0 < X) :
      ∀ᵐ ω ∂P, ¬ ∀ δ > 0, ∀ q > 1, ∀ᶠ m : ℕ in atTop, ∃ n ≤ m,
        gridValue (κ * θ / q) κ (X / m) r₀
          (gridIncrement (fun x ↦ B x.toNNReal ω) σ x₀ (X / m)) n ≤ δ := by
    refine (measure_eq_zero_iff_ae_notMem (μ := P) (s := {ω | ∀ δ > 0, ∀ q > 1,
      ∀ᶠ m : ℕ in atTop, ∃ n ≤ m, gridValue (κ * θ / q) κ (X / m) r₀
        (gridIncrement (fun x ↦ B x.toNNReal ω) σ x₀ (X / m)) n ≤ δ})).mp (le_antisymm ?_ zero_le)
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    obtain ⟨δ, hδ, q, hq, hbound⟩ := measure_gridValue_le_le (P := P) (X := X) (r₀ := r₀) (η := η)
      hκθ hκ hσ (by exact_mod_cast hX) hF (by exact_mod_cast hr₀) (by exact_mod_cast hη)
    rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
    refine le_trans (measure_mono ?_) (measure_eventually_mem_le (s := fun m : ℕ ↦ {ω | ∃ n ≤ m,
      gridValue (κ * θ / q) κ (X / m) r₀
        (gridIncrement (fun x ↦ B x.toNNReal ω) σ x₀ (X / m)) n ≤ δ}) ?_)
    · exact fun ω hω ↦ hω δ hδ q hq
    filter_upwards [hbound] with m hm
    obtain ⟨h₁, h₂⟩ := gridIncrement_brownian hB hσ (x₀ := x₀) (h := X / m)
      (by exact_mod_cast hx₀) (by positivity)
    exact hm _ h₁ h₂
  have h' : ∀ᵐ ω ∂P, ∀ (x₀ r₀ : ℚ) (X : ℕ), 0 ≤ x₀ → 0 < r₀ → 0 < X →
      ¬ ∀ δ > 0, ∀ q > 1, ∀ᶠ m : ℕ in atTop, ∃ n ≤ m, gridValue (κ * θ / q) κ (X / m) r₀
        (gridIncrement (fun x ↦ B x.toNNReal ω) σ x₀ (X / m)) n ≤ δ := by
    simp only [ae_all_iff]
    exact h
  filter_upwards [hB.cont, h'] with ω hω hωh τ ξ hξ hτ harr
  obtain ⟨x₀, r₀, hx₀, hx₀ξ, hr₀, hstart⟩ := exists_start_gridValue_le
    (hω.comp continuous_real_toNNReal) hκ hθ hσ hξ hτ harr
  obtain ⟨X, hX⟩ := exists_nat_ge (ξ - x₀)
  have hX₀ : 0 < X := by
    have : (0 : ℝ) < X := by linarith
    exact_mod_cast this
  exact hωh x₀ r₀ X hx₀ hr₀ hX₀ (hstart X hX)

end TimeMonotoneODEs
