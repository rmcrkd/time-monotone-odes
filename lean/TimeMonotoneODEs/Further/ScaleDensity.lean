/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import Mathlib

/-!
# The density of the scale function

For the drift `a / u - κ` and the noise `σ`, a function `s` stays constant in the mean if
`(a / u - κ) s' + σ² s'' / 2 = 0`, that is, if `s'` is a multiple of
`scaleDensity a κ σ u = u ^ (-2 a / σ²) exp (2 κ u / σ²)`. Its integrals give the probabilities in
`Odds.lean`.

## Main statements

* `hasDerivAt_scaleDensity`: the equation above.
* `tendsto_integral_scaleDensity_div`: as `r → 0`, the integrals over `[r / 2, r]` and `[r, 2 r]`
  have the ratio `2 ^ (2 a / σ² - 1)`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeMonotoneODEs

variable {a κ σ r₀ u : ℝ}

/-- The density of the scale function of the chain, in the limit of a fine grid: its integral has
mean change `0`. -/
noncomputable def scaleDensity (a κ σ u : ℝ) : ℝ :=
  u ^ (-(2 * a / σ ^ 2)) * Real.exp (2 * κ / σ ^ 2 * u)

theorem scaleDensity_pos (hu : 0 < u) : 0 < scaleDensity a κ σ u :=
  mul_pos (Real.rpow_pos_of_pos hu _) (Real.exp_pos _)

/-- The drift `a / u - κ` and the noise `σ` balance on `scaleDensity`. -/
theorem hasDerivAt_scaleDensity (hu : 0 < u) : HasDerivAt (scaleDensity a κ σ)
    ((2 * κ / σ ^ 2 - 2 * a / σ ^ 2 / u) * scaleDensity a κ σ u) u := by
  have h₁ := Real.hasDerivAt_rpow_const (p := -(2 * a / σ ^ 2)) (Or.inl hu.ne')
  have h₂ := ((hasDerivAt_id' u).const_mul (2 * κ / σ ^ 2)).exp
  refine (h₁.mul h₂).congr_deriv ?_
  rw [scaleDensity, Real.rpow_sub_one hu.ne']
  ring

theorem hasDerivAt_deriv_scaleDensity (hu : 0 < u) :
    HasDerivAt (fun u ↦ (2 * κ / σ ^ 2 - 2 * a / σ ^ 2 / u) * scaleDensity a κ σ u)
      ((2 * a / σ ^ 2 / u ^ 2 + (2 * κ / σ ^ 2 - 2 * a / σ ^ 2 / u) ^ 2) *
        scaleDensity a κ σ u) u := by
  have h₁ := ((hasDerivAt_inv hu.ne').const_mul (2 * a / σ ^ 2)).const_sub (2 * κ / σ ^ 2)
  simp only [← div_eq_mul_inv] at h₁
  refine (h₁.mul (hasDerivAt_scaleDensity hu)).congr_deriv ?_
  field_simp

theorem continuousOn_scaleDensity : ContinuousOn (scaleDensity a κ σ) (Ioi 0) := fun _ hu ↦
  (hasDerivAt_scaleDensity hu).continuousAt.continuousWithinAt

theorem intervalIntegrable_scaleDensity {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (scaleDensity a κ σ) volume x y :=
  (continuousOn_scaleDensity.mono fun u (hu : u ∈ uIcc x y) ↦
    (lt_min hx hy).trans_le hu.1).intervalIntegrable

/-- The integral of `scaleDensity`, as a function of its end. -/
theorem hasDerivAt_integral_scaleDensity {x : ℝ} (hx : 0 < x) (hu : 0 < u) :
    HasDerivAt (fun y ↦ ∫ s in x..y, scaleDensity a κ σ s) (scaleDensity a κ σ u) u :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_scaleDensity hx hu)
    (continuousOn_scaleDensity.stronglyMeasurableAtFilter isOpen_Ioi u hu)
    (hasDerivAt_scaleDensity hu).continuousAt

theorem integral_scaleDensity_pos {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    0 < ∫ s in x..y, scaleDensity a κ σ s :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_scaleDensity hx (hx.trans hxy))
    (fun _ hs ↦ scaleDensity_pos (hx.trans hs.1)) hxy

theorem integral_scaleDensity_mono {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) :
    ∫ s in x..y, scaleDensity a κ σ s ≤ ∫ s in x..z, scaleDensity a κ σ s := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := y) (c := z)
    (intervalIntegrable_scaleDensity hx (hx.trans_le hxy))
    (intervalIntegrable_scaleDensity (hx.trans_le hxy) (hx.trans_le (hxy.trans hyz)))]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hyz fun s hs ↦
    (scaleDensity_pos ((hx.trans_le hxy).trans_le hs.1)).le)

theorem strictMonoOn_integral_scaleDensity (hr₀ : 0 < r₀) :
    StrictMonoOn (fun y ↦ ∫ s in r₀..y, scaleDensity a κ σ s) (Ioi 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
    (fun _ hu ↦ (hasDerivAt_integral_scaleDensity hr₀ hu).continuousAt.continuousWithinAt)
    (fun _ hu ↦ (hasDerivAt_integral_scaleDensity hr₀
      (interior_subset hu)).hasDerivWithinAt)
    fun _ hu ↦ scaleDensity_pos (interior_subset hu)

theorem continuousOn_deriv_deriv_scaleDensity : ContinuousOn (fun u ↦
    (2 * a / σ ^ 2 / u ^ 2 + (2 * κ / σ ^ 2 - 2 * a / σ ^ 2 / u) ^ 2) * scaleDensity a κ σ u)
      (Ioi 0) := by
  have hne : ∀ u ∈ Ioi (0 : ℝ), u ≠ 0 := fun u hu ↦ (mem_Ioi.mp hu).ne'
  exact ((continuousOn_const.div (continuousOn_id.pow 2) fun u hu ↦ pow_ne_zero 2 (hne u hu)).add
    ((continuousOn_const.sub (continuousOn_const.div continuousOn_id hne)).pow 2)).mul
      continuousOn_scaleDensity

/-- As `r → 0`, the integrals of `scaleDensity` over `[r / 2, r]` and `[r, 2 r]` have the ratio
`2 ^ (2 a / σ² - 1)`. -/
theorem tendsto_integral_scaleDensity_div (a κ σ : ℝ) :
    Tendsto (fun r ↦ (∫ s in (r / 2)..r, scaleDensity a κ σ s) /
      ∫ s in r..(2 * r), scaleDensity a κ σ s) (𝓝[>] 0) (𝓝 (2 ^ (2 * a / σ ^ 2 - 1))) := by
  obtain ⟨p, hp⟩ : ∃ p, p = 2 * a / σ ^ 2 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * κ / σ ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 ^ (p - 1) := ⟨_, rfl⟩
  have hC₀ : 0 < C := hC ▸ Real.rpow_pos_of_pos two_pos _
  -- on `[r / 2, r]`, substitute `s / 2` for `s`
  have hsub : ∀ s > 0, scaleDensity a κ σ (s / 2) / 2 =
      C * Real.exp (-(k / 2 * s)) * scaleDensity a κ σ s := fun s hs ↦ by
    rw [scaleDensity, scaleDensity, ← hp, ← hk, Real.div_rpow hs.le two_pos.le,
      Real.rpow_neg two_pos.le, hC, Real.rpow_sub_one two_ne_zero,
      show k * (s / 2) = -(k / 2 * s) + k * s by ring, Real.exp_add]
    field_simp
  have hhalf : ∀ r > 0, ∫ s in (r / 2)..r, scaleDensity a κ σ s =
      ∫ s in r..(2 * r), C * Real.exp (-(k / 2 * s)) * scaleDensity a κ σ s := fun r hr ↦ by
    have h := intervalIntegral.integral_comp_div (a := r) (b := 2 * r) (scaleDensity a κ σ)
      (two_ne_zero (α := ℝ))
    rw [mul_div_cancel_left₀ _ two_ne_zero, smul_eq_mul] at h
    rw [← mul_div_cancel_left₀ (∫ s in (r / 2)..r, scaleDensity a κ σ s) (two_ne_zero (α := ℝ)),
      ← h, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun s hs ↦ hsub s ?_
    rw [uIcc_of_le (by linarith)] at hs
    exact hr.trans_le hs.1
  -- the factor is close to `C` for small `r`
  have hlim : ∀ K : ℝ, Tendsto (fun r : ℝ ↦ C * Real.exp (K * r)) (𝓝[>] 0) (𝓝 C) := fun K ↦ by
    have : Continuous fun r : ℝ ↦ C * Real.exp (K * r) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hbound : ∀ r > 0, ∀ s ∈ Icc r (2 * r), C * Real.exp (-|k| * r) ≤
      C * Real.exp (-(k / 2 * s)) ∧ C * Real.exp (-(k / 2 * s)) ≤ C * Real.exp (|k| * r) :=
    fun r hr s hs ↦ by
      have h : |k / 2 * s| ≤ |k| * r := by
        rw [abs_mul, abs_div, abs_two, abs_of_pos (hr.trans_le hs.1)]
        nlinarith [abs_nonneg k, hs.2]
      have h' := abs_le.mp h
      constructor <;> gcongr <;> linarith
  rw [← hp, ← hC]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (-|k|)) (hlim |k|) ?_ ?_
  all_goals
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hpos := integral_scaleDensity_pos (a := a) (κ := κ) (σ := σ) hr (by linarith : r < 2 * r)
    have hint := intervalIntegrable_scaleDensity (a := a) (κ := κ) (σ := σ) hr
      (by linarith : 0 < 2 * r)
    have hint' : IntervalIntegrable
        (fun s ↦ C * Real.exp (-(k / 2 * s)) * scaleDensity a κ σ s) volume r (2 * r) :=
      hint.continuousOn_mul (by fun_prop)
    rw [hhalf r hr]
  · rw [le_div_iff₀ hpos, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) (hint.const_mul _) hint' fun s hs ↦
      mul_le_mul_of_nonneg_right (hbound r hr s hs).1 (scaleDensity_pos (hr.trans_le hs.1)).le
  · rw [div_le_iff₀ hpos, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) hint' (hint.const_mul _) fun s hs ↦
      mul_le_mul_of_nonneg_right (hbound r hr s hs).2 (scaleDensity_pos (hr.trans_le hs.1)).le
end TimeMonotoneODEs
