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

Under (P), every solution stays at or above `ξ` (`IsSolution.ge_start`): it could leave
downward no faster than horizontally, and would meet the line of points at which `f > 0`. Under (P)
and (Z), no solution rises above a zero level `y` (`IsSolution.le_barrier`): it would be above
`y` at an earlier time `m`, and every level of `(ξ, φ m)` at which `f m ·` is not positive is a
critical value of the solution, a level `φ u` with `f u (φ u) = 0`. The critical values form a null
set (`volume_critical_values`), against (Z) at `y > ξ`, and against (P), blocked above, at `y = ξ`.
The barrier need not be finite.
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

/-- A solution which is at the level `z` at a time `u`, and not below it on `[a, u]`, has
`f u z ≤ 0`: otherwise it would have been below `z` just before `u`. -/
theorem nonpos_of_arrives_from_above (hφ : IsSolution f τ ξ T φ)
    {a u z : ℝ} (hu : u ∈ Ico τ T) (haτ : τ ≤ a) (hau : a < u) (hφu : φ u = z)
    (habove : ∀ t ∈ Icc a u, z ≤ φ t) : f u z ≤ 0 := by
  by_contra hpos
  have hd : HasDerivWithinAt (fun t ↦ -φ t) (-f u (φ u)) (Icc a u) u :=
    ((hφ.deriv u hu).mono fun t (ht : t ∈ Icc a u) ↦ ⟨haτ.trans ht.1, ht.2.trans_lt hu.2⟩).neg
  rw [hφu] at hd
  obtain ⟨ε, hε, hgt⟩ := gt_left_of_deriv_neg hd (by linarith [not_le.mp hpos])
  have h1 := hgt (max a (u - ε / 2)) ⟨le_max_left _ _, max_lt hau (by linarith)⟩
    (by linarith [le_max_right a (u - ε / 2)])
  linarith [habove (max a (u - ε / 2)) ⟨le_max_left _ _, (max_lt hau (by linarith)).le⟩]

/-- Under (P), every solution stays at or above `ξ`. To fall to a level `ξ - s`, it must first reach
it from above, at a time `u` with `f u (ξ - s) ≤ 0`. As `f τ ξ ≥ 0`, `u > τ + c s` for small `s`,
so `f (τ + c s) (ξ - s) ≤ 0`, against (P). -/
theorem IsSolution.ge_start (hf : TimeMonotone f) (hP : BlockedBelowAbove f τ ξ)
    (hφ : IsSolution f τ ξ T φ) {t₁ : ℝ} (ht₁ : t₁ ∈ Ico τ T) : ξ ≤ φ t₁ := by
  by_contra hcon
  have h0 : 0 ≤ f τ ξ := hP.nonneg hf
  obtain ⟨c, hc, hfreq⟩ := hP.blocked_below
  have hc1 : 0 < c + 1 := by linarith
  have hsub : Icc τ t₁ ⊆ Ico τ T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt ht₁.2⟩
  have cφ : ContinuousOn (fun t ↦ -φ t) (Icc τ t₁) :=
    fun t ht ↦ ((hφ.deriv t (hsub ht)).continuousWithinAt.mono hsub).neg
  -- as `φ' τ = f τ ξ ≥ 0`, the solution stays above the line of slope `-1 / (c + 1)` just after `τ`
  obtain ⟨η, hη, hnear⟩ := gt_right_of_deriv_gt (k := -1 / (c + 1))
    (hφ.deriv τ ⟨le_rfl, ht₁.1.trans_lt ht₁.2⟩)
    (by rw [hφ.init]; exact (div_neg_of_neg_of_pos (by norm_num) hc1).trans_le h0)
    (ht₁.1.trans_lt ht₁.2)
  refine hfreq ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr (not_le.mp hcon)) (div_pos hη hc1))]
    with s hs hpos
  have hs₁ := hs.2.trans_le (min_le_left _ _)
  have hs₂ := (lt_div_iff₀ hc1).mp (hs.2.trans_le (min_le_right _ _))
  -- the first time `u` at which the solution reaches `ξ - s`, from above
  obtain ⟨u, hu, hφu, habove⟩ := exists_first_reach cφ (z := -(ξ - s))
    (by rw [hφ.init]; linarith [hs.1]) (by linarith) ht₁.1
  have hfu := nonpos_of_arrives_from_above (z := ξ - s) hφ (hsub ⟨hu.1.le, hu.2⟩) le_rfl hu.1
    (by linarith) fun t ht ↦ by linarith [habove t ht]
  -- `u ≥ τ + c s`: by the line if `u < τ + η`, and as `c s < η` otherwise
  have hcs : s * (c + 1) = c * s + s := by ring
  have hus : τ + c * s ≤ u := by
    by_cases huη : u < τ + η
    · have h := hnear u ⟨hu.1, huη⟩
      rw [hφ.init] at h
      have h' : s * (c + 1) < u - τ := by
        have : -1 / (c + 1) * (u - τ) = -((u - τ) / (c + 1)) := by ring
        exact (lt_div_iff₀ hc1).mp (by linarith)
      linarith [hs.1]
    · linarith [hs.1]
  linarith [hf.mono (ξ - s) hus]

/-- At a level `x` where `ζ x` equals its essential upper limit and `f t x ≤ 0`, for every earlier
time `s < t`, the levels near `x` at which `f s ·` is not positive have positive measure. -/
theorem volume_pos_of_eq_essLimsup (hf : TimeMonotone f) {x s t : ℝ}
    (hx : zeroPath f x = essLimsup (zeroPath f) x) (hst : s < t) (ht : f t x ≤ 0) {ε : ℝ}
    (hε : 0 < ε) : 0 < volume {y | y ∈ Ioo (x - ε) (x + ε) ∧ f s y ≤ 0} := by
  have hess : (s : EReal) < essLimsup (zeroPath f) x :=
    (EReal.coe_lt_coe_iff.mpr hst).trans_le (((le_zeroPath_iff hf).mpr ht).trans hx.le)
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

/-- The levels of `(ξ, φ m)` at which `f m ·` is not positive form a null set: each is a critical
value of the solution, as `0 ≤ f u z ≤ f m z ≤ 0` where it first reaches `z`. -/
theorem IsSolution.volume_nonpos_levels (hf : TimeMonotone f) (hφ : IsSolution f τ ξ T φ) {m : ℝ}
    (hm : m ∈ Ico τ T) : volume {z | z ∈ Ioo ξ (φ m) ∧ f m z ≤ 0} = 0 := by
  have hsub : Icc τ m ⊆ Ico τ T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hm.2⟩
  have cφ : ContinuousOn φ (Icc τ m) :=
    fun t ht ↦ (hφ.deriv t (hsub ht)).continuousWithinAt.mono hsub
  refine measure_mono_null (fun z hz ↦ ?_) (volume_critical_values hφ hsub)
  obtain ⟨u, hu, hφu, hbelow⟩ :=
    exists_first_reach cφ (by rw [hφ.init]; exact hz.1.1) hz.1.2.le hm.1
  refine ⟨u, ⟨⟨hu.1.le, hu.2⟩, ?_⟩, hφu⟩
  rw [hφu]
  linarith [hf.mono z hu.2, hz.2,
    nonneg_of_arrives_from_below hφ (hsub ⟨hu.1.le, hu.2⟩) le_rfl hu.1 hφu hbelow]

/-- Under (P) and (Z), a solution lies at or below every zero level `y`. Otherwise, at an earlier
time `m`, it is above `y`, and `f m ·` is positive at almost every level of `(ξ, φ m)`: against (Z)
if `y > ξ`, and against (P), blocked above, if `y = ξ`. -/
theorem IsSolution.le_barrier (hf : TimeMonotone f) (hP : BlockedBelowAbove f τ ξ)
    (hZ : ZeroPathEqEssLimsup f τ ξ) (hφ : IsSolution f τ ξ T φ) {t₁ : ℝ} (ht₁ : t₁ ∈ Ico τ T) :
    (φ t₁ : EReal) ≤ barrier f ξ t₁ := by
  refine coe_le_barrier_iff.mpr fun y hy ↦ ?_
  by_contra hcon
  have hyφ : y < φ t₁ := not_le.mp hcon
  have cφ : ContinuousOn φ (Ico τ T) := fun t ht ↦ (hφ.deriv t ht).continuousWithinAt
  -- a time `m < t₁` at which the solution is already above `y`
  obtain ⟨m, hm, hφm, -⟩ := exists_first_reach (z := (y + φ t₁) / 2)
    (cφ.mono fun t ht ↦ ⟨ht.1, ht.2.trans_lt ht₁.2⟩) (by rw [hφ.init]; linarith [hy.1])
    (by linarith) ht₁.1
  have hmt₁ : m < t₁ := lt_of_le_of_ne hm.2 (by rintro rfl; linarith)
  have hnull := hφ.volume_nonpos_levels hf ⟨hm.1.le, hmt₁.trans ht₁.2⟩
  have hζ : (t₁ : EReal) ≤ zeroPath f y := (le_zeroPath_iff hf).mpr hy.2
  have hτ : (τ : EReal) < t₁ := EReal.coe_lt_coe_iff.mpr (hm.1.trans hmt₁)
  rcases hy.1.lt_or_eq with hξy | hξy
  · -- above `ξ`: against (Z) at `y`
    have hε : 0 < min (y - ξ) (φ m - y) := lt_min (by linarith) (by linarith)
    refine (volume_pos_of_eq_essLimsup hf (hZ y hξy (hτ.trans_le hζ)) hmt₁ hy.2 hε).ne'
      (measure_mono_null ?_ hnull)
    intro z hz
    exact ⟨⟨by linarith [hz.1.1, min_le_left (y - ξ) (φ m - y)],
      by linarith [hz.1.2, min_le_right (y - ξ) (φ m - y)]⟩, hz.2⟩
  · -- at `ξ`: against (P), blocked above
    rw [← hξy] at hζ hφm
    refine (hP.blocked_above (hτ.trans_le hζ) m
      ((EReal.coe_lt_coe_iff.mpr hmt₁).trans_le hζ) (φ m - ξ) (by linarith)).ne'
      (measure_mono_null ?_ hnull)
    intro z hz
    exact ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩

/-- Under (P) and (Z) every solution is within the bounds. -/
theorem IsSolution.withinBounds (hf : TimeMonotone f) (hP : BlockedBelowAbove f τ ξ)
    (hZ : ZeroPathEqEssLimsup f τ ξ) (hφ : IsSolution f τ ξ T φ) : WithinBounds f τ ξ T φ :=
  fun _ ht ↦ ⟨hφ.ge_start hf hP ht, hφ.le_barrier hf hP hZ ht⟩

end TimeMonotoneODEs
