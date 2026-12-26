/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Further.ZeroPath
public import TimeMonotoneODEs.Uniqueness

/-!
# Other starts: the condition (P)

Result 1 is about starts where the field is positive, or where a solution arrives from below. This
file is about all starts. (P), `BlockedBelowAbove`, is a condition on the zero path near the start.
It holds at the starts of Result 1, and it is sharp (`sharpness_start`, in
`Further/Sharpness.lean`).

## Main statements

* `uniqueness_of_blocked`: under (P) and (Z), two solutions agree wherever both are defined, and a
  solution is non-decreasing.
* `blockedBelowAbove_iff`: the two forms of (P), in terms of `f` and of the zero path, agree.
* `BlockedBelowAbove.of_pos`: (P) holds where the field is positive.
* `positiveBelowStart_of_arrives`: at every start where a solution arrives from below, `f τ ·` is
  positive at almost every level just below `ξ`; with (Z) at `ξ`, this gives (P)
  (`PositiveBelowStart.blockedBelowAbove`).
* `StrictInTime.uniqueness_of_ge`: if the field is strictly increasing in time, then from every
  start, solutions that stay at or above it are unique, with no condition.

## References

* `maths/c-other-starts.md`
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeMonotoneODEs

section definitions

variable (f : ℝ → ℝ → ℝ) (τ ξ : ℝ)

/-- (P): the start is blocked below, and blocked above if `τ < ζ ξ`. On paper both parts are limits
of `ζ`; here they are stated in terms of `f`. Blocked below: some line going down from the start has
points arbitrarily close to it at which `f > 0`. Blocked above: at every time `s < ζ ξ`, `f s ·` is
not positive on a set of positive measure in every interval `(ξ, ξ + ε)`. -/
structure BlockedBelowAbove : Prop where
  blocked_below : ∃ c ≥ 0, ∃ᶠ s in 𝓝[>] (0 : ℝ), 0 < f (τ + c * s) (ξ - s)
  blocked_above : (τ : EReal) < zeroPath f ξ → ∀ s : ℝ, (s : EReal) < zeroPath f ξ →
    ∀ ε > 0, 0 < volume {y | y ∈ Ioo ξ (ξ + ε) ∧ f s y ≤ 0}

/-- (P) as on paper, in terms of the zero path. Blocked below: at enough levels just below `ξ`, the
zero path is at most linearly later than `τ`. Blocked above: the essential upper limit of `ζ` at `ξ`
from above is `ζ ξ`. The two forms agree (`blockedBelowAbove_iff`). -/
structure BlockedZeroPath : Prop where
  blocked_below : liminf (fun y ↦ (zeroPath f y - (τ : EReal)) / ((ξ - y : ℝ) : EReal))
    (𝓝[<] ξ ⊓ ae volume) < ⊤
  blocked_above : (τ : EReal) < zeroPath f ξ →
    limsup (zeroPath f) (𝓝[>] ξ ⊓ ae volume) = zeroPath f ξ

/-- `f τ ·` is positive at almost every level just below the start: the conclusion of Proposition 1,
at a start where a solution arrives from below. Under (Z) at `ξ`, it gives (P)
(`PositiveBelowStart.blockedBelowAbove`). -/
def PositiveBelowStart : Prop := ∀ᶠ x in 𝓝[<] ξ ⊓ ae volume, 0 < f τ x

/-- (Z), at the levels that `uniqueness_of_blocked` uses: at every level `x > ξ`
whose zero path is past `τ`, the zero path equals its essential upper limit. -/
def ZeroPathEqEssLimsup : Prop :=
  ∀ x, ξ < x → (τ : EReal) < zeroPath f x → zeroPath f x = essLimsup (zeroPath f) x

end definitions

variable {f : ℝ → ℝ → ℝ} {τ ξ T T₁ T₂ : ℝ} {φ φ₁ φ₂ : ℝ → ℝ}

/-- The two forms of (P), in terms of the field and of the zero path, agree. -/
theorem blockedBelowAbove_iff (hf : TimeMonotone f) :
    BlockedBelowAbove f τ ξ ↔ BlockedZeroPath f τ ξ := by
  -- below a line of slope `-1 / c` through the start, the zero path is at most linearly late
  have hslope (c : ℝ) {y : ℝ} (hy : y < ξ) :
      (zeroPath f y - (τ : EReal)) / ((ξ - y : ℝ) : EReal) < c ↔ 0 < f (τ + c * (ξ - y)) y := by
    rw [EReal.div_lt_iff (by exact_mod_cast sub_pos.mpr hy) (EReal.coe_ne_top _),
      EReal.sub_lt_iff (.inl (EReal.coe_ne_bot τ)) (.inl (EReal.coe_ne_top τ)),
      ← zeroPath_lt_iff hf, add_comm τ, EReal.coe_add, EReal.coe_mul]
  have hflip : Tendsto (fun s : ℝ ↦ ξ - s) (𝓝[>] 0) (𝓝[<] ξ) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      ((by fun_prop : Continuous fun s : ℝ ↦ ξ - s).tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun s hs ↦ sub_lt_self ξ hs⟩
  have hflip' : Tendsto (fun y : ℝ ↦ ξ - y) (𝓝[<] ξ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      ((by fun_prop : Continuous fun y : ℝ ↦ ξ - y).tendsto ξ).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun y hy ↦ sub_pos.mpr hy⟩
  have hbelow : (∃ c ≥ 0, ∃ᶠ s in 𝓝[>] (0 : ℝ), 0 < f (τ + c * s) (ξ - s)) ↔
      liminf (fun y ↦ (zeroPath f y - (τ : EReal)) / ((ξ - y : ℝ) : EReal))
        (𝓝[<] ξ ⊓ ae volume) < ⊤ := by
    constructor
    · rintro ⟨c, -, h⟩
      refine lt_of_le_of_lt (liminf_le_of_frequently_le (a := (c : EReal)) fun hev ↦ ?_)
        (EReal.coe_lt_top c)
      obtain ⟨s, hs, t, ht, hst⟩ := eventually_inf.mp hev
      obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
      -- the levels at which the field is positive on the line form an open set
      have hopen : IsOpen {y | 0 < f (τ + c * (ξ - y)) y} :=
        isOpen_lt continuous_const (hf.continuous.comp (by fun_prop : Continuous fun y : ℝ ↦
          (τ + c * (ξ - y), y)))
      obtain ⟨y, hy, hyI⟩ := ((hflip.frequently (p := fun y ↦ 0 < f (τ + c * (ξ - y)) y)
        (h.mono fun s hs ↦ by simpa using hs)).and_eventually (Ioo_mem_nhdsLT hl)).exists
      refine ((hopen.inter isOpen_Ioo).measure_pos volume ⟨y, hy, hyI⟩).ne'
        (measure_mono_null ?_ (mem_ae_iff.mp ht))
      exact fun z hz hzt ↦ hst z ⟨hsub hz.2, hzt⟩ ((hslope c hz.2.2).mpr hz.1).le
    · intro h
      obtain ⟨c, hc, -⟩ := EReal.lt_iff_exists_real_btwn.mp h
      refine ⟨max c 0, le_max_right _ _, ?_⟩
      have h₁ := ((frequently_lt_of_liminf_lt (h := hc)).filter_mono inf_le_left).and_eventually
        eventually_mem_nhdsWithin
      refine hflip'.frequently (p := fun s ↦ 0 < f (τ + max c 0 * s) (ξ - s))
        (h₁.mono fun y ⟨hy, hyξ⟩ ↦ ?_)
      rw [sub_sub_cancel]
      refine ((hslope c hyξ).mp hy).trans_le (hf.mono y ?_)
      gcongr
      · exact (sub_pos.mpr hyξ).le
      · exact le_max_left _ _
  have habove : (∀ s : ℝ, (s : EReal) < zeroPath f ξ →
      ∀ ε > 0, 0 < volume {y | y ∈ Ioo ξ (ξ + ε) ∧ f s y ≤ 0}) ↔
        limsup (zeroPath f) (𝓝[>] ξ ⊓ ae volume) = zeroPath f ξ := by
    constructor
    · intro H
      refine le_antisymm ((limsup_le_limsup_of_le (inf_le_left.trans nhdsWithin_le_nhds)).trans
        ((upperSemicontinuous_zeroPath hf).limsup_le ξ)) (le_of_forall_lt fun a ha ↦ ?_)
      obtain ⟨s, has, hs⟩ := EReal.lt_iff_exists_real_btwn.mp ha
      refine has.trans_le (le_limsup_of_frequently_le fun hev ↦ ?_)
      obtain ⟨u, hu, t, ht, hut⟩ := eventually_inf.mp hev
      obtain ⟨r, hr, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hu
      refine (H s hs (r - ξ) (sub_pos.mpr hr)).ne' (measure_mono_null ?_ (mem_ae_iff.mp ht))
      exact fun y hy hyt ↦ hut y ⟨hsub (by simpa using hy.1), hyt⟩ (le_zeroPath hy.2)
    · intro H s hs ε hε
      have h₁ : ∃ᶠ y in 𝓝[>] ξ ⊓ ae volume, (s : EReal) < zeroPath f y :=
        frequently_lt_of_lt_limsup (h := H.symm ▸ hs)
      refine pos_iff_ne_zero.mpr fun h₀ ↦ h₁ (eventually_inf.mpr ⟨Ioo ξ (ξ + ε),
        Ioo_mem_nhdsGT (by linarith), _, compl_mem_ae_iff.mpr h₀, fun y hy hlt ↦ ?_⟩)
      exact hy.2 ⟨hy.1, (le_zeroPath_iff hf).mp hlt.le⟩
  exact ⟨fun h ↦ ⟨hbelow.mp h.blocked_below, fun hτ ↦ habove.mp (h.blocked_above hτ)⟩,
    fun h ↦ ⟨hbelow.mpr h.blocked_below, fun hτ ↦ habove.mpr (h.blocked_above hτ)⟩⟩

/-- The same as an interval: for some `δ > 0`, `f τ ·` is positive at almost every level of
`(ξ - δ, ξ)`. -/
theorem positiveBelowStart_iff :
    PositiveBelowStart f τ ξ ↔ ∃ δ > 0, ∀ᵐ x, x ∈ Ioo (ξ - δ) ξ → 0 < f τ x := by
  rw [PositiveBelowStart, eventually_inf]
  constructor
  · rintro ⟨s, hs, t, ht, h⟩
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
    refine ⟨ξ - l, by linarith [mem_Iio.mp hl], ?_⟩
    filter_upwards [ht] with x hx hxI
    exact h x ⟨hsub (by simpa using hxI), hx⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨Ioo (ξ - δ) ξ, Ioo_mem_nhdsLT (by linarith), _, h, fun x hx ↦ hx.2 hx.1⟩

/-- It is enough that `f τ ·` is positive at every level just below the start. -/
theorem PositiveBelowStart.of_forall (h : ∀ᶠ x in 𝓝[<] ξ, 0 < f τ x) :
    PositiveBelowStart f τ ξ :=
  h.filter_mono inf_le_left

/-- Then levels at which `f τ ·` is positive lie arbitrarily close below `ξ`. -/
theorem PositiveBelowStart.exists_pos (hP : PositiveBelowStart f τ ξ) {a : ℝ} (ha : a < ξ) :
    ∃ y ∈ Ioo a ξ, 0 < f τ y := by
  obtain ⟨δ, hδ, h⟩ := positiveBelowStart_iff.mp hP
  have hne : volume (Ioo (max a (ξ - δ)) ξ) ≠ 0 := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by simp [ha, hδ]) |>.ne'
  obtain ⟨y, hy, hpos⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne
    (p := fun y ↦ 0 < f τ y) ((ae_restrict_iff' measurableSet_Ioo).mpr
      (h.mono fun x hx hxI ↦ hx ⟨(le_max_right _ _).trans_lt hxI.1, hxI.2⟩))
  exact ⟨y, ⟨(le_max_left _ _).trans_lt hy.1, hy.2⟩, hpos⟩

/-- Then `f τ ξ ≥ 0`, by continuity from the levels just below `ξ`. -/
theorem PositiveBelowStart.nonneg (hP : PositiveBelowStart f τ ξ) (hf : TimeMonotone f) :
    0 ≤ f τ ξ := by
  by_contra hneg
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hf.continuous_level τ).continuousAt.eventually (gt_mem_nhds (not_le.mp hneg)))
  obtain ⟨y, hy, hpos⟩ := hP.exists_pos (show ξ - ε < ξ by linarith)
  exact (hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])).not_gt hpos

/-- Positivity at almost every level just below the start makes the start blocked below, with
`c = 0`. -/
theorem PositiveBelowStart.blocked_below (hP : PositiveBelowStart f τ ξ) :
    ∃ c ≥ 0, ∃ᶠ s in 𝓝[>] (0 : ℝ), 0 < f (τ + c * s) (ξ - s) := by
  refine ⟨0, le_rfl, frequently_iff.mpr fun {U} hU ↦ ?_⟩
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨y, hy, hpos⟩ := hP.exists_pos (show ξ - u < ξ by linarith [mem_Ioi.mp hu])
  exact ⟨ξ - y, hsub ⟨by linarith [hy.2], by linarith [hy.1]⟩, by simpa using hpos⟩

/-- (P) gives `f τ ξ ≥ 0`, by continuity along the line. -/
theorem BlockedBelowAbove.nonneg (hP : BlockedBelowAbove f τ ξ) (hf : TimeMonotone f) :
    0 ≤ f τ ξ := by
  obtain ⟨c, -, hfreq⟩ := hP.blocked_below
  by_contra hneg
  have hline : Tendsto (fun s : ℝ ↦ ((τ + c * s, ξ - s) : ℝ × ℝ)) (𝓝 0) (𝓝 (τ, ξ)) := by
    simpa using ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
      (continuous_const.sub continuous_id)).tendsto (0 : ℝ)
  have hlim : Tendsto (fun s : ℝ ↦ f (τ + c * s) (ξ - s)) (𝓝[>] 0) (𝓝 (f τ ξ)) :=
    ((hf.continuous.tendsto (τ, ξ)).comp hline).mono_left nhdsWithin_le_nhds
  exact hfreq ((hlim.eventually (gt_mem_nhds (not_le.mp hneg))).mono fun s hs ↦ hs.not_gt)

/-- (P) holds if `f τ ξ > 0`: the start is blocked below by continuity, and `τ > ζ ξ`. -/
theorem BlockedBelowAbove.of_pos (hf : TimeMonotone f) (h : 0 < f τ ξ) :
    BlockedBelowAbove f τ ξ :=
  ⟨(PositiveBelowStart.of_forall (nhdsWithin_le_nhds
    ((hf.continuous_level τ).continuousAt.eventually (lt_mem_nhds h)))).blocked_below,
    fun hτ ↦ absurd hτ (not_lt.mpr ((zeroPath_lt_iff hf).mpr h).le)⟩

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

/-- Under (P) and (Z), a solution lies at or below every zero level `y`. Above `ξ`, this is (Z). At
`y = ξ`, the field would be positive at almost every level just above `ξ` at an earlier time,
against (P), blocked above. -/
theorem IsSolution.le_barrier (hf : TimeMonotone f) (hP : BlockedBelowAbove f τ ξ)
    (hZ : ZeroPathEqEssLimsup f τ ξ) (hφ : IsSolution f τ ξ T φ) {t₁ : ℝ} (ht₁ : t₁ ∈ Ico τ T) :
    (φ t₁ : EReal) ≤ barrier f ξ t₁ := by
  refine coe_le_barrier_iff.mpr fun y hy ↦ ?_
  rcases ht₁.1.eq_or_lt with rfl | hτt
  · exact hφ.init.le.trans hy.1
  have hζ : (t₁ : EReal) ≤ zeroPath f y := (le_zeroPath_iff hf).mpr hy.2
  have hτ : (τ : EReal) < t₁ := EReal.coe_lt_coe_iff.mpr hτt
  rcases hy.1.lt_or_eq with hξy | rfl
  · exact hφ.le_of_nonpos hf ht₁ hξy (hZ y hξy (hτ.trans_le hζ)) hy.2
  · by_contra hcon
    obtain ⟨m, hm, hφm, hnull⟩ := hφ.exists_volume_nonpos_levels hf ht₁ le_rfl (not_le.mp hcon)
    refine (hP.blocked_above (hτ.trans_le hζ) m
      ((EReal.coe_lt_coe_iff.mpr hm.2).trans_le hζ) (φ m - ξ) (by linarith)).ne'
      (measure_mono_null (fun z hz ↦ ?_) hnull)
    exact ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩

/-- Under (P) and (Z) every solution is within the bounds. -/
theorem IsSolution.withinBounds (hf : TimeMonotone f) (hP : BlockedBelowAbove f τ ξ)
    (hZ : ZeroPathEqEssLimsup f τ ξ) (hφ : IsSolution f τ ξ T φ) : WithinBounds f τ ξ T φ :=
  fun _ ht ↦ ⟨hφ.ge_start hf hP ht, hφ.le_barrier hf hP hZ ht⟩

/-- **Uniqueness under (P).** Under (P) and (Z), two solutions agree wherever both are defined, and
a solution is non-decreasing. -/
theorem uniqueness_of_blocked (hf : TimeMonotone f) (hP : BlockedBelowAbove f τ ξ)
    (hZ : ZeroPathEqEssLimsup f τ ξ) (h₁ : IsSolution f τ ξ T₁ φ₁) (h₂ : IsSolution f τ ξ T₂ φ₂) :
    EqOn φ₁ φ₂ (Ico τ (min T₁ T₂)) ∧ MonotoneOn φ₁ (Ico τ T₁) :=
  ⟨eqOn_of_withinBounds hf (hP.nonneg hf) h₁ (h₁.withinBounds hf hP hZ) h₂
    (h₂.withinBounds hf hP hZ),
    monotoneOn_of_withinBounds hf (hP.nonneg hf) h₁ (h₁.withinBounds hf hP hZ)⟩

/-- Below a start where a solution arrives, the field is positive at almost every level: if a
solution from `(t₀, x₀)` is above `x₀` at a later time `τ`, then `f τ ·` is positive at almost every
level just below `φ τ`. -/
theorem positiveBelowStart_of_arrives (hf : TimeMonotone f) {t₀ x₀ : ℝ}
    (hφ : IsSolution f t₀ x₀ T φ) (hτ : τ ∈ Ioo t₀ T) (hx₀ : x₀ < φ τ) :
    PositiveBelowStart f τ (φ τ) := by
  have hsub : Icc t₀ τ ⊆ Ico t₀ T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hτ.2⟩
  have cφ : ContinuousOn φ (Icc t₀ τ) :=
    fun t ht ↦ (hφ.deriv t (hsub ht)).continuousWithinAt.mono hsub
  -- a level `y` with `f τ y ≤ 0` is a critical value: where the solution first comes to `y`,
  -- `0 ≤ f u y ≤ f τ y ≤ 0`
  have hnull : volume {y | y ∈ Ioo x₀ (φ τ) ∧ f τ y ≤ 0} = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (volume_critical_values hφ hsub)
    obtain ⟨u, hu, hφu, hbelow⟩ :=
      exists_first_reach cφ (by rw [hφ.init]; exact hy.1.1) hy.1.2.le hτ.1.le
    have h0 := nonneg_of_arrives_from_below hφ (hsub ⟨hu.1.le, hu.2⟩) le_rfl hu.1 hφu hbelow
    refine ⟨u, ⟨⟨hu.1.le, hu.2⟩, ?_⟩, hφu⟩
    rw [hφu]
    linarith [hf.mono y hu.2, hy.2]
  refine positiveBelowStart_iff.mpr ⟨φ τ - x₀, by linarith, ?_⟩
  rw [sub_sub_cancel]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy hyI
  exact not_le.mp fun hle ↦ hy ⟨hyI, hle⟩

/-- Just below a start where a solution arrives from below, the field is non-negative at every
level: where the solution first comes to the level `y`, `0 ≤ f u y ≤ f τ y`. -/
theorem ArrivesFromBelow.eventually_nonneg (hf : TimeMonotone f) (h : ArrivesFromBelow f τ ξ) :
    ∀ᶠ y in 𝓝[<] ξ, 0 ≤ f τ y := by
  obtain ⟨t₀, x₀, T, φ, hφ, hτ, hx₀, hφτ⟩ := h
  have hsub : Icc t₀ τ ⊆ Ico t₀ T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hτ.2⟩
  filter_upwards [Ioo_mem_nhdsLT hx₀] with y hy
  obtain ⟨u, hu, hφu, hbelow⟩ := exists_first_reach
    (fun t ht ↦ (hφ.deriv t (hsub ht)).continuousWithinAt.mono hsub)
    (by rw [hφ.init]; exact hy.1) (by rw [hφτ]; exact hy.2.le) hτ.1.le
  exact (nonneg_of_arrives_from_below hφ (hsub ⟨hu.1.le, hu.2⟩) le_rfl hu.1 hφu hbelow).trans
    (hf.mono y hu.2)

/-- Under (Z) at `ξ`, positivity at almost every level just below the start gives (P): the levels
that keep `ζ ξ` an essential upper limit lie above `ξ`. -/
theorem PositiveBelowStart.blockedBelowAbove (hf : TimeMonotone f)
    (hP : PositiveBelowStart f τ ξ) (hZ : zeroPath f ξ = essLimsup (zeroPath f) ξ) :
    BlockedBelowAbove f τ ξ := by
  refine ⟨hP.blocked_below, fun hτ s hs ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hpos⟩ := positiveBelowStart_iff.mp hP
  -- a time `t` after `s` and `τ` at which `ξ` is a zero level
  obtain ⟨t, hst, hτt, htζ⟩ : ∃ t : ℝ, s < t ∧ τ < t ∧ (t : EReal) < zeroPath f ξ := by
    rcases le_total s τ with h | h
    · obtain ⟨t, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp hτ
      exact ⟨t, h.trans_lt (EReal.coe_lt_coe_iff.mp h1), EReal.coe_lt_coe_iff.mp h1, h2⟩
    · obtain ⟨t, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp hs
      exact ⟨t, EReal.coe_lt_coe_iff.mp h1, h.trans_lt (EReal.coe_lt_coe_iff.mp h1), h2⟩
  have hA : volume {z | z ∈ Ioo (ξ - δ) ξ ∧ f τ z ≤ 0} = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (hpos.mono fun z hz hz' ↦ (hz hz'.1).not_ge hz'.2)
  -- near `ξ`, the levels at which `f (max s τ) ·` is not positive lie above `ξ`, up to null sets
  refine pos_iff_ne_zero.mpr fun hR ↦ (volume_pos_of_eq_essLimsup hf hZ (max_lt hst hτt)
    ((le_zeroPath_iff hf).mp htζ.le) (lt_min hε hδ)).ne' (measure_mono_null (fun z hz ↦ ?_)
      (measure_union_null (measure_union_null hA (measure_singleton ξ)) hR))
  rcases lt_trichotomy z ξ with hz' | hz' | hz'
  · exact Or.inl (Or.inl ⟨⟨by linarith [hz.1.1, min_le_right ε δ], hz'⟩,
      by linarith [hf.mono z (le_max_right s τ), hz.2]⟩)
  · exact Or.inl (Or.inr hz')
  · exact Or.inr ⟨⟨hz', by linarith [hz.1.2, min_le_left ε δ]⟩,
      by linarith [hf.mono z (le_max_left s τ), hz.2]⟩

/-- If the field is strictly increasing in time, then from every start, two solutions that stay at
or above it agree wherever both are defined. Another solution may fall below it
(`not_uniqueFrom_pathField`). -/
theorem StrictInTime.uniqueness_of_ge (hs : StrictInTime f) (hf : TimeMonotone f)
    (h₁ : IsSolution f τ ξ T₁ φ₁) (hge₁ : ∀ t ∈ Ico τ T₁, ξ ≤ φ₁ t)
    (h₂ : IsSolution f τ ξ T₂ φ₂) (hge₂ : ∀ t ∈ Ico τ T₂, ξ ≤ φ₂ t) :
    EqOn φ₁ φ₂ (Ico τ (min T₁ T₂)) ∧ MonotoneOn φ₁ (Ico τ T₁) := by
  rcases le_or_gt T₁ τ with hT | hT
  · rw [Ico_eq_empty (not_lt.mpr hT), Ico_eq_empty (not_lt.mpr ((min_le_left T₁ T₂).trans hT))]
    exact ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  exact TimeMonotoneODEs.uniqueness_of_ge hf (fun x _ ↦ hs.eq_essLimsup hf x)
    (fun t ht ↦ (h₁.nonneg_start hT hge₁).trans_lt (hs ξ ht)) h₁ hge₁ h₂ hge₂

end TimeMonotoneODEs
