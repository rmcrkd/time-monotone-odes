/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.ForMathlib.FractionalIntegral

/-!
# The fractional derivative as a derivative

The fractional derivative in the form of Marchaud, `fracDeriv α g`, is that of Riemann and
Liouville: the derivative of the fractional integral of `g` of order `1 - α`
(`hasDerivAt_fracIntegral`), if `g` is Hölder continuous with an exponent above `α` and `g 0 = 0`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeMonotoneODEs

theorem rpow_neg_sub_rpow_neg_le {α s t : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (hst : s ≤ t) :
    s ^ (-α) - t ^ (-α) ≤ α * s ^ (-α - 1) * (t - s) := by
  have ht : 0 < t := hs.trans_le hst
  have hq : 0 < t / s := by positivity
  have h₁ : 1 - α * (t / s - 1) ≤ (t / s) ^ (-α) := by
    rw [Real.rpow_def_of_pos hq]
    have h₂ := Real.add_one_le_exp (Real.log (t / s) * -α)
    have h₃ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq) hα
    linarith
  have h₄ : t ^ (-α) = s ^ (-α) * (t / s) ^ (-α) := by
    rw [← Real.mul_rpow hs.le hq.le, mul_div_cancel₀ _ hs.ne']
  have h₅ : s ^ (-α - 1) * (t - s) = s ^ (-α) * (t / s - 1) := by
    rw [Real.rpow_sub_one hs.ne']
    field_simp
  rw [h₄, mul_assoc, h₅]
  have h₆ := mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hs.le (-α))
  linarith

theorem continuousOn_of_abs_sub_le {g : ℝ → ℝ} {δ K : ℝ} {s : Set ℝ} (hδ : 0 < δ)
    (h : ∀ x ∈ s, ∀ y ∈ s, |g x - g y| ≤ K * |x - y| ^ δ) : ContinuousOn g s := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun y ↦ K * |y - x| ^ δ) (𝓝[s] x) (𝓝 0) := by
    have h₁ : Continuous fun y ↦ K * |y - x| ^ δ :=
      continuous_const.mul ((by fun_prop : Continuous fun y ↦ |y - x|).rpow_const
        fun _ ↦ Or.inr hδ.le)
    have h₂ := (h₁.tendsto x).mono_left (nhdsWithin_le_nhds (s := s))
    simpa [Real.zero_rpow hδ.ne'] using h₂
  exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun y hy ↦ h y hy x hx) hlim

section deriv

variable {g : ℝ → ℝ} {α θ C R x : ℝ}

/-- The right derivative of a fractional integral of order `1 - α`. -/
theorem hasDerivWithinAt_fracIntegral (hg : ContinuousOn g (Icc 0 R)) (hα₀ : 0 < α) (hα : α < θ)
    (hθ : θ ≤ 1) (hC₀ : 0 ≤ C)
    (hC : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |g x - g y| ≤ C * |x - y| ^ θ) (hx : x ∈ Ioo 0 R) :
    HasDerivWithinAt (fracIntegral (1 - α) g) (fracDeriv α g x) (Ioi x) x := by
  have hβ : 0 < 1 - α := by linarith
  have hxR : x ∈ Icc 0 R := ⟨hx.1.le, hx.2.le⟩
  have hk : ∀ z a b : ℝ, IntervalIntegrable (fun u ↦ (z - u) ^ (-α)) volume a b := fun z a b ↦
    intervalIntegrable_sub_rpow (by linarith) a b z
  have hkg : ∀ z, ∀ a ∈ Icc 0 R, ∀ b ∈ Icc 0 R,
      IntervalIntegrable (fun u ↦ (g u - g x) * (z - u) ^ (-α)) volume a b := fun z a ha b hb ↦
    (hk z a b).continuousOn_mul ((hg.mono (uIcc_subset_Icc ha hb)).sub continuousOn_const)
  have h₀ : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hx.1.le.trans hx.2.le⟩
  -- the integral, less its value for the constant `g x`
  have hJ : ∀ y ∈ Icc 0 R, ∫ u in 0..y, (y - u) ^ (1 - α - 1) * g u =
      g x * (y ^ (1 - α) / (1 - α)) + ∫ u in 0..y, (g u - g x) * (y - u) ^ (-α) := fun y hy ↦ by
    have h₁ := integral_sub_rpow (r := -α) (by linarith) 0 y
    rw [sub_zero, neg_add_eq_sub] at h₁
    rw [← h₁, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hk y 0 y).const_mul _) (hkg y 0 h₀ y hy)]
    congr 1
    ext u
    rw [show 1 - α - 1 = -α by ring]
    ring
  suffices h : HasDerivWithinAt (fun y ↦ ∫ u in 0..y, (y - u) ^ (1 - α - 1) * g u)
      (x ^ (-α) * g x + α * ∫ u in 0..x, (g x - g u) * (x - u) ^ (-α - 1)) (Ioi x) x from
    h.const_mul _
  have hmem : ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x R := Ioo_mem_nhdsGT hx.2
  -- the part of the constant
  have h₁ : HasDerivWithinAt (fun y : ℝ ↦ g x * (y ^ (1 - α) / (1 - α))) (x ^ (-α) * g x)
      (Ioi x) x := by
    have h₂ := ((Real.hasDerivAt_rpow_const (x := x) (p := 1 - α) (Or.inl hx.1.ne')).div_const
      (1 - α)).const_mul (g x)
    refine (h₂.congr_deriv ?_).hasDerivWithinAt
    rw [show 1 - α - 1 = -α by ring]
    field_simp
  -- the part up to `x`, by dominated convergence
  have h₂ : Tendsto (fun y ↦ ∫ u in 0..x, (g u - g x) * ((y - x)⁻¹ *
      ((y - u) ^ (-α) - (x - u) ^ (-α)))) (𝓝[>] x)
        (𝓝 (∫ u in 0..x, (g u - g x) * (-α * (x - u) ^ (-α - 1)))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ C * α * (x - u) ^ (θ - α - 1)) ?_ ?_
      ((intervalIntegrable_sub_rpow (by linarith) 0 x x).const_mul _) ?_
    · filter_upwards [hmem] with y hy
      have h₃ := ((hkg y 0 h₀ x hxR).sub (hkg x 0 h₀ x hxR)).const_mul (y - x)⁻¹
      refine (intervalIntegrable_iff.mp h₃).aestronglyMeasurable.congr (.of_forall fun u ↦ ?_)
      simp only
      ring
    · filter_upwards [hmem] with y hy
      filter_upwards [Measure.ae_ne volume x] with u hux hu
      rw [uIoc_of_le hx.1.le] at hu
      have hs : 0 < x - u := sub_pos.mpr (hu.2.lt_of_ne hux)
      have hyx : 0 < y - x := sub_pos.mpr hy.1
      have h₃ := hC u ⟨hu.1.le, hu.2.trans hx.2.le⟩ x hxR
      rw [abs_sub_comm u, abs_of_pos hs] at h₃
      have h₄ := rpow_neg_sub_rpow_neg_le hα₀.le hs (by linarith : x - u ≤ y - u)
      rw [sub_sub_sub_cancel_right] at h₄
      have h₅ : (y - u) ^ (-α) ≤ (x - u) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hs (by linarith) (by linarith)
      have h₆ : |(y - x)⁻¹ * ((y - u) ^ (-α) - (x - u) ^ (-α))| ≤ α * (x - u) ^ (-α - 1) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hyx), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h₅),
          inv_mul_le_iff₀ hyx]
        linarith
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ C * (x - u) ^ θ * (α * (x - u) ^ (-α - 1)) := by gcongr
        _ = C * α * ((x - u) ^ θ * (x - u) ^ (-α - 1)) := by ring
        _ = _ := by rw [← Real.rpow_add hs]; congr 2; ring
    · filter_upwards [Measure.ae_ne volume x] with u hux hu
      rw [uIoc_of_le hx.1.le] at hu
      have hs : 0 < x - u := sub_pos.mpr (hu.2.lt_of_ne hux)
      have h₃ : HasDerivAt (fun y ↦ (y - u) ^ (-α)) (-α * (x - u) ^ (-α - 1)) x := by
        have h₄ := ((hasDerivAt_id x).sub_const u).rpow_const (p := -α) (Or.inl hs.ne')
        simpa using h₄
      have h₅ := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
        (h₃.hasDerivWithinAt (s := Ioi x))
      refine (h₅.const_mul (g u - g x)).congr fun y ↦ ?_
      rw [slope_def_field, div_eq_inv_mul]
  -- the part beyond `x` is of a lower order
  have h₃ : Tendsto (fun y ↦ (y - x)⁻¹ * ∫ u in x..y, (g u - g x) * (y - u) ^ (-α)) (𝓝[>] x)
      (𝓝 0) := by
    have hlim : Tendsto (fun y ↦ C / (1 - α) * (y - x) ^ (θ - α)) (𝓝[>] x) (𝓝 0) := by
      have h₄ : Continuous fun y ↦ C / (1 - α) * (y - x) ^ (θ - α) :=
        continuous_const.mul ((by fun_prop : Continuous fun y ↦ y - x).rpow_const
          fun _ ↦ Or.inr (by linarith))
      have h₅ := (h₄.tendsto x).mono_left (nhdsWithin_le_nhds (s := Ioi x))
      simpa [Real.zero_rpow (by linarith : θ - α ≠ 0)] using h₅
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hmem] with y hy
    have hyx : 0 < y - x := sub_pos.mpr hy.1
    have h₄ := intervalIntegral.norm_integral_le_of_norm_le hy.1.le (.of_forall fun u hu ↦ ?_)
      ((hk y x y).const_mul (C * (y - x) ^ θ)) (f := fun u ↦ (g u - g x) * (y - u) ^ (-α))
    · rw [intervalIntegral.integral_const_mul, integral_sub_rpow (by linarith),
        neg_add_eq_sub] at h₄
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hyx), inv_mul_le_iff₀ hyx]
      refine h₄.trans (le_of_eq ?_)
      have h₅ : (y - x) ^ θ * (y - x) ^ (1 - α) = (y - x) * (y - x) ^ (θ - α) := by
        nth_rewrite 3 [← Real.rpow_one (y - x)]
        rw [← Real.rpow_add hyx, ← Real.rpow_add hyx]
        congr 1
        ring
      calc _ = C / (1 - α) * ((y - x) ^ θ * (y - x) ^ (1 - α)) := by ring
        _ = _ := by rw [h₅]; ring
    · have hs : 0 ≤ (y - u) ^ (-α) := Real.rpow_nonneg (sub_nonneg.mpr hu.2) _
      have h₅ := hC u ⟨hx.1.le.trans hu.1.le, hu.2.trans hy.2.le⟩ x hxR
      rw [abs_of_pos (sub_pos.mpr hu.1)] at h₅
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs]
      refine mul_le_mul_of_nonneg_right (h₅.trans ?_) hs
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hu.1.le)
        (sub_le_sub_right hu.2 x) (by linarith)) hC₀
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at h₁ ⊢
  have h₄ := (h₁.add h₂).add h₃
  have h₅ : ∫ u in 0..x, (g u - g x) * (-α * (x - u) ^ (-α - 1)) =
      α * ∫ u in 0..x, (g x - g u) * (x - u) ^ (-α - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext u
    ring
  rw [h₅, add_zero] at h₄
  refine h₄.congr' ?_
  filter_upwards [hmem] with y hy
  have hyR : y ∈ Icc 0 R := ⟨hx.1.le.trans hy.1.le, hy.2.le⟩
  rw [slope_def_field, slope_def_field, hJ y hyR, hJ x hxR,
    ← intervalIntegral.integral_add_adjacent_intervals (hkg y 0 h₀ x hxR) (hkg y x hxR y hyR)]
  have h₆ : ∫ u in 0..x, (g u - g x) * ((y - x)⁻¹ * ((y - u) ^ (-α) - (x - u) ^ (-α))) =
      (y - x)⁻¹ * ((∫ u in 0..x, (g u - g x) * (y - u) ^ (-α)) -
        ∫ u in 0..x, (g u - g x) * (x - u) ^ (-α)) := by
    rw [← intervalIntegral.integral_sub (hkg y 0 h₀ x hxR) (hkg x 0 h₀ x hxR),
      ← intervalIntegral.integral_const_mul]
    congr 1
    ext u
    ring
  rw [h₆]
  ring

/-- The fractional derivative in the form of Marchaud is that of Riemann and Liouville: the
derivative of the fractional integral of order `1 - α`. -/
theorem hasDerivAt_fracIntegral (hg : ContinuousOn g (Icc 0 R)) (hg₀ : g 0 = 0) (hα₀ : 0 < α)
    (hα : α < θ) (hθ : θ ≤ 1) (hC₀ : 0 ≤ C)
    (hC : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |g x - g y| ≤ C * |x - y| ^ θ) (hx : x ∈ Ioo 0 R) :
    HasDerivAt (fracIntegral (1 - α) g) (fracDeriv α g x) x := by
  have h₀ : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hx.1.le.trans hx.2.le⟩
  have hxR : x ∈ Icc 0 R := ⟨hx.1.le, hx.2.le⟩
  have hdc : ContinuousOn (fracDeriv α g) (Icc 0 R) := by
    obtain ⟨K, hK⟩ := abs_fracDeriv_sub_le (α := α) hg hg₀ (by linarith) rfl (by linarith)
      (by linarith) hC₀ hC
    exact continuousOn_of_abs_sub_le (by linarith : 0 < θ - α) hK
  have hic : ContinuousOn (fracIntegral (1 - α) g) (Icc 0 R) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    obtain ⟨K, hK⟩ := abs_fracDeriv_sub_le (α := -(1 - α)) (C := 2 * M) (θ := 0) hg hg₀ le_rfl
      rfl (by linarith) (by linarith)
      (by linarith [(norm_nonneg _).trans (hM 0 h₀)]) fun a ha b hb ↦ by
        rw [Real.rpow_zero, mul_one]
        have h₁ := hM a ha
        have h₂ := hM b hb
        rw [Real.norm_eq_abs] at h₁ h₂
        linarith [abs_sub (g a) (g b)]
    refine (continuousOn_of_abs_sub_le (by linarith : 0 < 0 - -(1 - α)) hK).congr fun y hy ↦ ?_
    exact fracIntegral_eq_fracDeriv (by linarith) hy.1 (hg.mono (Icc_subset_Icc_right hy.2))
  -- the integral of the right derivative, which is continuous
  have heq : ∀ y ∈ Icc 0 R, (∫ u in 0..y, fracDeriv α g u) + fracIntegral (1 - α) g 0 =
      fracIntegral (1 - α) g y := fun y hy ↦ by
    have hsub : uIcc 0 y ⊆ Icc 0 R := uIcc_subset_Icc h₀ hy
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right (hic.mono hsub) (fun z hz ↦ ?_)
      (hdc.mono hsub).intervalIntegrable, sub_add_cancel]
    rw [min_eq_left hy.1, max_eq_right hy.1] at hz
    exact hasDerivWithinAt_fracIntegral hg hα₀ hα hθ hC₀ hC ⟨hz.1, hz.2.trans_le hy.2⟩
  have hnhds : Icc 0 R ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have h := intervalIntegral.integral_hasDerivAt_right
    ((hdc.mono (uIcc_subset_Icc h₀ hxR)).intervalIntegrable)
    (hdc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x |>.filter_mono
      (by rw [nhdsWithin_eq_nhds.mpr hnhds])) (hdc.continuousAt hnhds)
  refine (h.add_const (fracIntegral (1 - α) g 0)).congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with y hy
  exact (heq y hy).symm

end deriv

end TimeMonotoneODEs
