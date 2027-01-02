/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import Mathlib

/-!
# A profile that vanishes on a closed null set

Let `B ⊆ ℝ` be closed, and let `δₖ > 0` be radii. The profile is the continuous function
`h (y) = ∑ₖ 2⁻ᵏ min (1, d (y) / δₖ)`, where `d` is the distance to `B`. It vanishes exactly on `B`.
If `B` is null in `[a, b]` and the `δₖ` are chosen small (`exists_radius`), then `1 / h` is
integrable on `[a, b]` (`integrableOn_inv_profile`). So a solution of `y' = h (y)` passes the
levels of `B`, at which `h = 0`, in finite time (`Sharpness/BlockedLevel.lean`).

With `B = {0}`, the profile grows from `0` as slowly as we like: it is at least `2⁻ᵏ` at distance
`δₖ` (`pow_le_profile`), and the `δₖ` may be as small as we like (`Sharpness/BlockedBelow.lean`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory Function Metric
open scoped ENNReal

namespace TimeMonotoneODEs

section profile

variable (B : Set ℝ) (δ : ℕ → ℝ)

/-- The `k`-th term of the profile: `2⁻ᵏ min (1, d / δₖ)`, where `d` is the distance to `B`. -/
noncomputable def profileTerm (k : ℕ) (y : ℝ) : ℝ := (1 / 2) ^ k * min 1 (infDist y B / δ k)

/-- The profile: the sum of its terms. It is continuous and vanishes exactly on the closed set
`B`. -/
noncomputable def profile (y : ℝ) : ℝ := ∑' k, profileTerm B δ k y

variable {B δ}

theorem profileTerm_nonneg (hδ : ∀ k, 0 < δ k) (k : ℕ) (y : ℝ) : 0 ≤ profileTerm B δ k y :=
  mul_nonneg (by positivity) (le_min zero_le_one (div_nonneg infDist_nonneg (hδ k).le))

theorem profileTerm_le (k : ℕ) (y : ℝ) : profileTerm B δ k y ≤ (1 / 2) ^ k :=
  mul_le_of_le_one_right (by positivity) (min_le_left _ _)

theorem summable_profileTerm (hδ : ∀ k, 0 < δ k) (y : ℝ) :
    Summable fun k ↦ profileTerm B δ k y :=
  summable_geometric_two.of_nonneg_of_le (profileTerm_nonneg hδ · y) (profileTerm_le · y)

theorem continuous_profileTerm (k : ℕ) : Continuous (profileTerm B δ k) :=
  continuous_const.mul (continuous_const.min ((continuous_infDist_pt B).div_const _))

theorem continuous_profile (hδ : ∀ k, 0 < δ k) : Continuous (profile B δ) :=
  continuous_tsum continuous_profileTerm summable_geometric_two fun k y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (profileTerm_nonneg hδ k y)]
    exact profileTerm_le k y

theorem profile_nonneg (hδ : ∀ k, 0 < δ k) (y : ℝ) : 0 ≤ profile B δ y :=
  tsum_nonneg (profileTerm_nonneg hδ · y)

theorem profile_le_two (hδ : ∀ k, 0 < δ k) (y : ℝ) : profile B δ y ≤ 2 :=
  ((summable_profileTerm hδ y).tsum_le_tsum (profileTerm_le · y)
    summable_geometric_two).trans_eq tsum_geometric_two

theorem profile_eq_zero {y : ℝ} (hy : y ∈ B) : profile B δ y = 0 := by
  simp [profile, profileTerm, infDist_zero_of_mem hy]

/-- Off the closed set `B`, the profile is positive. -/
theorem profile_pos (hδ : ∀ k, 0 < δ k) (hB : IsClosed B) (hne : B.Nonempty) {y : ℝ}
    (hy : y ∉ B) : 0 < profile B δ y := by
  have hd : 0 < infDist y B := lt_of_le_of_ne infDist_nonneg fun h ↦
    hy ((hB.mem_iff_infDist_zero hne).mpr h.symm)
  refine (summable_profileTerm hδ y).tsum_pos (profileTerm_nonneg hδ · y) 0 ?_
  simp only [profileTerm, pow_zero, one_mul]
  exact lt_min one_pos (div_pos hd (hδ 0))

/-- The profile does not decrease with the distance to `B`. -/
theorem profile_le_profile (hδ : ∀ k, 0 < δ k) {y z : ℝ} (h : infDist y B ≤ infDist z B) :
    profile B δ y ≤ profile B δ z :=
  (summable_profileTerm hδ y).tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (div_le_div_of_nonneg_right h (hδ k).le)) (by positivity))
    (summable_profileTerm hδ z)

/-- At distance `δₘ` or more from `B`, the profile is at least `2⁻ᵐ`. -/
theorem pow_le_profile (hδ : ∀ k, 0 < δ k) {m : ℕ} {y : ℝ} (hm : δ m ≤ infDist y B) :
    (1 / 2) ^ m ≤ profile B δ y := by
  refine le_trans (le_of_eq ?_)
    ((summable_profileTerm hδ y).le_tsum m fun k _ ↦ profileTerm_nonneg hδ k y)
  rw [profileTerm, min_eq_left ((one_le_div (hδ m)).mpr hm), mul_one]

/-- For a closed set `B` that is null in `[a, b]`: a radius `d ≤ 2⁻ᵏ` such that the levels of
`[a, b]` within `d` of `B` have measure at most `4⁻ᵏ`. -/
theorem exists_radius (hB : IsClosed B) {a b : ℝ} (hnull : volume (B ∩ Icc a b) = 0) (k : ℕ) :
    ∃ d, 0 < d ∧ d ≤ (1 / 2) ^ k ∧
      volume (thickening d B ∩ Icc a b) ≤ (2 ^ k)⁻¹ * (2 ^ k)⁻¹ := by
  have hlim := tendsto_measure_thickening_of_isClosed (μ := volume.restrict (Icc a b))
    ⟨1, one_pos, ((measure_mono (subset_univ _)).trans_lt (by
      rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top)).ne⟩ hB
  rw [Measure.restrict_apply hB.measurableSet, hnull] at hlim
  have hc : (0 : ℝ≥0∞) < (2 ^ k)⁻¹ * (2 ^ k)⁻¹ := by
    have : (0 : ℝ≥0∞) < (2 ^ k)⁻¹ := ENNReal.inv_pos.mpr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    exact ENNReal.mul_pos this.ne' this.ne'
  obtain ⟨d, hd1, hd2⟩ := ((hlim.eventually (gt_mem_nhds hc)).and
    (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (1 / 2) ^ k))).exists
  refine ⟨d, hd2.1, hd2.2.le, ?_⟩
  rw [← Measure.restrict_apply isOpen_thickening.measurableSet]
  exact hd1.le

/-- If the levels of `[a, b]` within `δₖ` of `B` have measure at most `4⁻ᵏ`, then `1 / h` is
integrable on `[a, b]`: pointwise, `1 / h ≤ 1 + ∑ₖ 2ᵏ 1[d < δₖ]`. -/
theorem integrableOn_inv_profile (hδ : ∀ k, 0 < δ k) (hδ2 : ∀ k, δ k ≤ (1 / 2) ^ k)
    (hne : B.Nonempty) {a b : ℝ}
    (hvol : ∀ k, volume (thickening (δ k) B ∩ Icc a b) ≤ (2 ^ k)⁻¹ * (2 ^ k)⁻¹) :
    IntegrableOn (fun y ↦ 1 / profile B δ y) (Icc a b) := by
  have hmeas : ∀ k, MeasurableSet (thickening (δ k) B) := fun k ↦
    isOpen_thickening.measurableSet
  have hpt : ∀ y, ENNReal.ofReal (1 / profile B δ y) ≤
      1 + ∑' k, 2 ^ k * (thickening (δ k) B).indicator 1 y := by
    intro y
    by_cases hy : infDist y B = 0
    · simp [profile, profileTerm, hy]
    have hd : 0 < infDist y B := lt_of_le_of_ne infDist_nonneg (Ne.symm hy)
    -- the first `m` with `δₘ ≤ d`; then `h ≥ 2⁻ᵐ`, and `d < δₖ` for `k < m`
    have hex : ∃ m, δ m ≤ infDist y B := by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨m, (hδ2 m).trans hm.le⟩
    classical
    obtain ⟨m, hm, hmin⟩ : ∃ m, δ m ≤ infDist y B ∧ ∀ k < m, ¬ δ k ≤ infDist y B :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk ↦ Nat.find_min hex hk⟩
    have hh : (1 / 2) ^ m ≤ profile B δ y := pow_le_profile hδ hm
    have hgeom : ∀ m : ℕ, (2 : ℝ≥0∞) ^ m ≤ 1 + ∑ k ∈ Finset.range m, 2 ^ k := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ, mul_two, ← add_assoc]
        exact add_le_add_left ih _
    calc ENNReal.ofReal (1 / profile B δ y) ≤ ENNReal.ofReal (2 ^ m) := by
          refine ENNReal.ofReal_le_ofReal ((one_div_le_one_div_of_le (by positivity) hh).trans ?_)
          rw [one_div_pow, one_div_one_div]
      _ = 2 ^ m := by rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      _ ≤ 1 + ∑ k ∈ Finset.range m, 2 ^ k := hgeom m
      _ = 1 + ∑ k ∈ Finset.range m, 2 ^ k * (thickening (δ k) B).indicator 1 y := by
          refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
          rw [indicator_of_mem ((mem_thickening_iff_infDist_lt hne).mpr
            (not_le.mp (hmin k (Finset.mem_range.mp hk))))]
          simp
      _ ≤ 1 + ∑' k, 2 ^ k * (thickening (δ k) B).indicator 1 y := by
          gcongr; exact sum_le_tsum _
  refine ⟨(measurable_const.div (continuous_profile hδ).measurable).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y ↦
      one_div_nonneg.mpr (profile_nonneg hδ y))).mpr ?_⟩
  have htsum : ∑' k : ℕ, (2 : ℝ≥0∞) ^ k * ((2 ^ k)⁻¹ * (2 ^ k)⁻¹) < ⊤ := by
    have h1 : ∀ k : ℕ, (2 : ℝ≥0∞) ^ k * ((2 ^ k)⁻¹ * (2 ^ k)⁻¹) = 2⁻¹ ^ k := fun k ↦ by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul, ENNReal.inv_pow]
    simp_rw [h1]
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_lt_top
  calc ∫⁻ y in Icc a b, ENNReal.ofReal (1 / profile B δ y)
      ≤ ∫⁻ y in Icc a b, (1 + ∑' k, 2 ^ k * (thickening (δ k) B).indicator 1 y) :=
        lintegral_mono hpt
    _ = volume (Icc a b) + ∑' k, 2 ^ k * volume (thickening (δ k) B ∩ Icc a b) := by
        rw [lintegral_add_left measurable_const, lintegral_tsum fun k ↦
          ((measurable_one.indicator (hmeas k)).const_mul _).aemeasurable]
        simp only [lintegral_const, Measure.restrict_apply_univ, one_mul]
        congr 1
        refine tsum_congr fun k ↦ ?_
        rw [lintegral_const_mul _ (measurable_one.indicator (hmeas k)),
          lintegral_indicator_one (hmeas k), Measure.restrict_apply (hmeas k)]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨measure_Icc_lt_top,
        (tsum_le_tsum fun k ↦ by gcongr; exact hvol k).trans_lt htsum⟩

end profile

end TimeMonotoneODEs
