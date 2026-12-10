/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Basic
public import TimeMonotoneODEs.ForMathlib.Crossing

/-!
# Every solution is within the bounds under (P) and (Z)

If `f` is positive just below the start, every solution stays at or above `ξ`
(`ge_start_of_positiveBelowStart`). If moreover (Z) holds, no solution rises above a zero level
(`IsSolution.belowZeroLevels`): a solution above the zero level `y` at time `t₁` is above it at an
earlier time `m`, and every level near `y` at which `f m ·` is not positive is a critical value
of the solution on `[τ, m]`, a level `φ u` with `f u (φ u) = 0`. The critical values form a null
set (`volume_critical_values`), against (Z). The barrier need not be finite.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

variable {T : ℝ} {φ : ℝ → ℝ}

/-- A solution which is at the level `z` at a time `u`, and not above it on `[a, u]`, has
`f u z ≥ 0`: otherwise it would have been above `z` just before `u`. -/
theorem nonneg_of_arrives_from_below (hφ : IsSolution f τ ξ T φ)
    {a u z : ℝ} (hu : u ∈ Ico τ T) (haτ : τ ≤ a) (hau : a < u) (hφu : φ u = z)
    (hbelow : ∀ t ∈ Icc a u, φ t ≤ z) : 0 ≤ f u z := by
  by_contra hneg
  have hd : HasDerivWithinAt φ (f u (φ u)) (Icc a u) u :=
    (hφ.deriv u hu).mono fun t ht ↦ ⟨haτ.trans ht.1, ht.2.trans_lt hu.2⟩
  rw [hφu] at hd
  obtain ⟨ε, hε, hgt⟩ := gt_left_of_deriv_neg hd (not_le.mp hneg)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = max a (u - ε / 2) := ⟨_, rfl⟩
  have hat : a ≤ t := by rw [ht]; exact le_max_left _ _
  have htu : t < u := by rw [ht]; exact max_lt hau (by linarith)
  have htε : u - ε / 2 ≤ t := by rw [ht]; exact le_max_right _ _
  have h1 : φ u < φ t := hgt t ⟨hat, htu⟩ (by linarith)
  have h2 := hbelow t ⟨hat, htu.le⟩
  linarith

/-- The critical values of a solution on `[a, b]`, the levels `φ t` at times where
`f t (φ t) = 0`, form a null set: a one-dimensional Sard lemma. -/
theorem volume_critical_values (hφ : IsSolution f τ ξ T φ) {a b : ℝ}
    (hab : Icc a b ⊆ Ico τ T) : volume (φ '' {t | t ∈ Icc a b ∧ f t (φ t) = 0}) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (f t (φ t))) ?_ ?_
  · intro t ht
    exact (hφ.deriv t (hab ht.1)).mono fun u hu ↦ hab hu.1
  · intro t ht
    rw [ContinuousLinearMap.det_toSpanSingleton]
    exact ht.2

/-- If `f` is positive just below the start, every solution stays at or above `ξ`. -/
theorem ge_start_of_positiveBelowStart (hf : TimeMonotone f) (hP : PositiveBelowStart f τ ξ)
    (hφ : IsSolution f τ ξ T φ) {t₁ : ℝ} (ht₁ : t₁ ∈ Ico τ T) : ξ ≤ φ t₁ := by
  by_contra hcon
  have hlt : φ t₁ < ξ := not_le.mp hcon
  obtain ⟨δ, hδ, hpos⟩ := positiveBelowStart_iff.mp hP
  have cφ : ContinuousOn φ (Ico τ T) := fun t ht ↦ (hφ.deriv t ht).continuousWithinAt
  have hsub : Icc τ t₁ ⊆ Ico τ T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt ht₁.2⟩
  have hgc : ContinuousOn (fun t ↦ φ t - ξ) (Icc τ t₁) := (cφ.mono hsub).sub continuousOn_const
  have hgτ : 0 ≤ φ τ - ξ := by rw [hφ.init]; linarith
  have hgt₁ : φ t₁ - ξ < 0 := by linarith
  obtain ⟨r, hr, hgr, hafter⟩ := exists_last_crossing hgc hgτ hgt₁ ht₁.1
  have hφr : φ r = ξ := by
    have h : φ r - ξ = 0 := hgr
    linarith
  have hrT : r ∈ Ico τ T := ⟨hr.1, hr.2.trans ht₁.2⟩
  -- `φ > ξ - δ` just after `r`
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((cφ r hrT).eventually (lt_mem_nhds (show ξ - δ < φ r by rw [hφr]; linarith)))
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = min t₁ (r + ε / 2) := ⟨_, rfl⟩
  have hrb : r < b := by rw [hb]; exact lt_min hr.2 (by linarith)
  have hbt₁ : b ≤ t₁ := by rw [hb]; exact min_le_left _ _
  have hbε : b ≤ r + ε / 2 := by rw [hb]; exact min_le_right _ _
  have hsub' : Icc r b ⊆ Ico τ T := fun t ht ↦
    ⟨hr.1.trans ht.1, (ht.2.trans hbt₁).trans_lt ht₁.2⟩
  -- there `φ` lies in `[ξ - δ, ξ)`, where `f` is positive, so `φ` is non-decreasing
  have hmono : MonotoneOn φ (Icc r b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r b) (cφ.mono hsub')
      (f' := fun t ↦ f t (φ t)) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht ⊢
      exact (hφ.deriv t (hsub' (Ioo_subset_Icc_self ht))).mono
        (Ioo_subset_Icc_self.trans hsub')
    · intro t ht
      rw [interior_Icc] at ht
      have h1 : φ t < ξ := by
        have h : φ t - ξ < 0 := hafter t ⟨ht.1, ht.2.le.trans hbt₁⟩
        linarith
      have hmem : t ∈ Metric.ball r ε ∩ Ico τ T := by
        refine ⟨?_, hsub' (Ioo_subset_Icc_self ht)⟩
        rw [Metric.mem_ball, Real.dist_eq]
        exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2 : ξ - δ < φ t := hball hmem
      have h3 : 0 < f τ (φ t) := hpos (φ t) ⟨h2.le, h1⟩
      have h4 : f τ (φ t) ≤ f t (φ t) := hf.mono (φ t) (hr.1.trans ht.1.le)
      linarith
  have h5 : φ r ≤ φ b := hmono ⟨le_rfl, hrb.le⟩ ⟨hrb.le, le_rfl⟩ hrb.le
  have h6 : φ b - ξ < 0 := hafter b ⟨hrb, hbt₁⟩
  linarith

/-- Under (Z), at a level `x ≥ ξ` with `f t x ≤ 0` for a time `t > τ`, and for every earlier time
`s < t`, the levels near `x` at which `f s ·` is not positive have positive measure. -/
theorem ConditionZ.volume_pos (hZ : ConditionZ f τ ξ) (hf : TimeMonotone f) {x s t : ℝ}
    (hx : ξ ≤ x) (hτt : τ < t) (hst : s < t) (ht : f t x ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    0 < volume {y | y ∈ Ioo (x - ε) (x + ε) ∧ f s y ≤ 0} := by
  have hζ : (t : EReal) ≤ zeroPath f x := (le_zeroPath_iff hf).mpr ht
  have hess : (s : EReal) < essLimsup (zeroPath f) x :=
    (EReal.coe_lt_coe_iff.mpr hst).trans_le
      (hζ.trans (hZ x hx ((EReal.coe_lt_coe_iff.mpr hτt).trans_le hζ)).le)
  -- frequently along `𝓝[≠] x ⊓ ae volume` the zero path exceeds `s`
  have hfreq : ∃ᶠ y in 𝓝[≠] x ⊓ ae volume, (s : EReal) < zeroPath f y :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) hess
  refine pos_iff_ne_zero.mpr fun h0 ↦ hfreq ?_
  have h1 : ∀ᶠ y in 𝓝[≠] x, y ∈ Ioo (x - ε) (x + ε) :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  have h2 : ∀ᵐ y, y ∉ {y | y ∈ Ioo (x - ε) (x + ε) ∧ f s y ≤ 0} :=
    measure_eq_zero_iff_ae_notMem.mp h0
  filter_upwards [h1.filter_mono inf_le_left, h2.filter_mono inf_le_right] with y hy hy'
  exact not_lt.mpr ((zeroPath_lt_iff hf).mpr (not_le.mp fun h ↦ hy' ⟨hy, h⟩)).le

/-- Under (P) and (Z), a solution lies at or below every zero level at every time of its
domain. -/
theorem IsSolution.belowZeroLevels (hf : TimeMonotone f) (hP : PositiveBelowStart f τ ξ)
    (hZ : ConditionZ f τ ξ) (hφ : IsSolution f τ ξ T φ) {t₁ : ℝ} (ht₁ : t₁ ∈ Ico τ T) :
    BelowZeroLevels f ξ t₁ (φ t₁) := by
  intro y hy
  by_contra hcon
  have hyφ : y < φ t₁ := not_le.mp hcon
  have cφ : ContinuousOn φ (Ico τ T) := fun t ht ↦ (hφ.deriv t ht).continuousWithinAt
  -- a time `m < t₁` at which the solution is already above `y`
  obtain ⟨m, hm, hφm, -⟩ := exists_first_reach (z := (y + φ t₁) / 2)
    (cφ.mono fun t ht ↦ ⟨ht.1, ht.2.trans_lt ht₁.2⟩) (by rw [hφ.init]; linarith [hy.1])
    (by linarith) ht₁.1
  have hmt₁ : m < t₁ := lt_of_le_of_ne hm.2 (by rintro rfl; linarith)
  have hsub : Icc τ m ⊆ Ico τ T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt (hmt₁.trans ht₁.2)⟩
  obtain ⟨δ, hδ, hpos⟩ := positiveBelowStart_iff.mp hP
  set ε := min δ (φ m - y) with hε
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεφ : ε ≤ φ m - y := min_le_right _ _
  -- the levels near `y` at which `f m ·` is not positive are critical values on `[τ, m]`
  have hnull : volume {z | z ∈ Ioo (y - ε) (y + ε) ∧ f m z ≤ 0} = 0 := by
    refine measure_mono_null (fun z hz ↦ ?_) (volume_critical_values hφ hsub)
    rcases lt_trichotomy z ξ with hzξ | hzξ | hξz
    · -- below the start `f m z ≥ f τ z > 0`
      have := hpos z ⟨by linarith [hz.1.1, hy.1], hzξ⟩
      linarith [hf.mono z hm.1.le, hz.2]
    · -- the start is a critical value at `τ`
      rw [hzξ] at hz
      refine ⟨τ, ⟨⟨le_rfl, hm.1.le⟩, ?_⟩, hφ.init.trans hzξ.symm⟩
      rw [hφ.init]
      linarith [hf.mono ξ hm.1.le, hz.2, hP.nonneg hf]
    · -- above the start, at the first time the solution reaches `z`
      obtain ⟨u, hu, hφu, hbelow⟩ := exists_first_reach (cφ.mono hsub)
        (by rw [hφ.init]; exact hξz) (by linarith [hz.1.2]) hm.1.le
      refine ⟨u, ⟨⟨hu.1.le, hu.2⟩, ?_⟩, hφu⟩
      rw [hφu]
      linarith [hf.mono z hu.2, hz.2,
        nonneg_of_arrives_from_below hφ (hsub ⟨hu.1.le, hu.2⟩) le_rfl hu.1 hφu hbelow]
  exact (hZ.volume_pos hf hy.1 (hm.1.trans hmt₁) hmt₁ hy.2 (lt_min hδ (by linarith))).ne' hnull

/-- Under (P) and (Z) every solution is within the bounds. -/
theorem IsSolution.withinBounds (hf : TimeMonotone f) (hP : PositiveBelowStart f τ ξ)
    (hZ : ConditionZ f τ ξ) (hφ : IsSolution f τ ξ T φ) : WithinBounds f τ ξ T φ := fun _ ht ↦
  ⟨ge_start_of_positiveBelowStart hf hP hφ ht, hφ.belowZeroLevels hf hP hZ ht⟩

end TimeMonotoneODEs
