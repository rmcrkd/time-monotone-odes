/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.Conditions
public import TimeMonotoneODEs.Appendices.Existence
public import TimeMonotoneODEs.Appendices.LimitSharpness
public import TimeMonotoneODEs.Appendices.Stability
public import TimeMonotoneODEs.Appendices.Starts

/-!
# From which starts the singular limit holds

Result 2 assumes (Z) and (C) at every level. This file gives the exact conditions on the field for
the limit to hold, for every family of fields, from two sets of starts.

## Main statements

* `singularLimit_iff_localMax`: from every start where the field is positive or where a solution
  arrives from below, the limit holds if and only if (Z) holds and (C) holds at the levels where the
  zero path is larger than at all levels just below. An example is `exists_limit_not_closure`.
* `singularLimit_iff_above`: from every start where the field is not negative, the limit holds if
  and only if the zero path is the upper limit of the strict one over the same level and those
  above. Then there is also exactly one non-decreasing solution
  (`existsUnique_monotone_of_above`). It holds if the field is strictly increasing in time
  (`StrictInTime.limsup_above`).
* `exists_closure_not_strictBarrierEqRightLim`: where the field is zero at the start, (Z) and (C)
  are not enough.

## References

* `maths/appendices/i-conditions.md`
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- Between a level `ξ` and a level `y₀` with a later zero path, there is a level at which the zero
path is at least as late as at `y₀`, and larger than at all levels just below. -/
theorem exists_localMax (hf : TimeMonotone f) {y₀ : ℝ} (hξ : ξ ≤ y₀)
    (h : zeroPath f ξ < zeroPath f y₀) : ∃ y ∈ Ioc ξ y₀, zeroPath f y₀ ≤ zeroPath f y ∧
      ∀ᶠ z in 𝓝[<] y, zeroPath f z < zeroPath f y := by
  have hu := upperSemicontinuous_zeroPath hf
  obtain ⟨m, hm, hmax⟩ := (hu.upperSemicontinuousOn (Icc ξ y₀)).exists_isMaxOn
    (nonempty_Icc.mpr hξ) isCompact_Icc
  -- the first level of `[ξ, y₀]` with the largest zero path
  obtain ⟨y, ⟨hy, hym⟩, hmin⟩ := (isCompact_Icc.inter_right
    (hu.isClosed_preimage (zeroPath f m))).exists_isLeast ⟨m, hm, le_refl (zeroPath f m)⟩
  have hy₀ : zeroPath f y₀ ≤ zeroPath f y := (hmax ⟨hξ, le_rfl⟩).trans hym
  have hξy : ξ < y := hy.1.lt_of_ne fun e ↦ (h.trans_le hy₀).ne (by rw [e])
  refine ⟨y, ⟨hξy, hy.2⟩, hy₀, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hξy] with z hz
  exact not_le.mp fun hle ↦ hz.2.not_ge (hmin ⟨⟨hz.1.le, hz.2.le.trans hy.2⟩, hym.trans hle⟩)

/-- If `ζ y` is the upper limit of the strict zero path along a filter `l`, then before the time
`ζ y` the field is negative at levels arbitrarily far along `l`. -/
theorem frequently_neg_of_lt (hf : TimeMonotone f) {l : Filter ℝ} {y s : ℝ}
    (h : zeroPath f y ≤ limsup (strictZeroPath f) l) (hs : (s : EReal) < zeroPath f y) :
    ∃ᶠ z in l, f s z < 0 :=
  (frequently_lt_of_lt_limsup (h := hs.trans_le h)).mono fun _ ↦ (lt_strictZeroPath_iff hf).mp

/-- The converse. -/
theorem zeroPath_le_limsup_of_frequently (hf : TimeMonotone f) {l : Filter ℝ} {y : ℝ}
    (h : ∀ s : ℝ, (s : EReal) < zeroPath f y → ∃ᶠ z in l, f s z < 0) :
    zeroPath f y ≤ limsup (strictZeroPath f) l := by
  refine le_of_forall_lt fun b hb ↦ ?_
  obtain ⟨s, hs, hsy⟩ := EReal.lt_iff_exists_real_btwn.mp hb
  exact hs.trans_le (le_limsup_of_frequently_le
    ((h s hsy).mono fun z hz ↦ ((lt_strictZeroPath_iff hf).mpr hz).le))

/-- (Z) holds if the zero path equals its essential upper limit at the levels where it is larger
than at all levels just below. -/
theorem zeroPathEqEssLimsup_of_localMax (hf : TimeMonotone f)
    (h : ∀ y, (∀ᶠ z in 𝓝[<] y, zeroPath f z < zeroPath f y) →
      zeroPath f y = essLimsup (zeroPath f) y) : ZeroPathEqEssLimsup f := by
  refine (zeroPathEqEssLimsup_iff_supEqEssSup hf).mpr fun τ ξ hp ↦
    (supEqEssSup_iff hf).mpr fun y₀ hy₀ s hs hsy x hx ↦ ?_
  have h₁ : zeroPath f ξ < s := (zeroPath_lt_iff hf).mpr (hp.trans_le (hf.mono ξ hs))
  obtain ⟨y, hy, hle, hlt⟩ := exists_localMax hf hy₀ (h₁.trans hsy)
  obtain ⟨t, hst, hty⟩ := EReal.lt_iff_exists_real_btwn.mp (hsy.trans_le hle)
  have h₃ := min_le_left (y - ξ) (x - y)
  have h₄ := min_le_right (y - ξ) (x - y)
  exact (volume_pos_of_eq_essLimsup hf (h y hlt) (EReal.coe_lt_coe_iff.mp hst)
    ((le_zeroPath_iff hf).mp hty.le) (lt_min (sub_pos.mpr hy.1)
      (sub_pos.mpr (hy.2.trans_lt hx)))).trans_le
    (measure_mono fun z hz ↦ ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩)

/-- The barriers agree from every start where the field is positive or where a solution arrives from
below, if and only if (Z) holds and (C) holds at the levels where the zero path is larger than at
all levels just below. -/
theorem strictBarrierEqRightLim_iff_localMax (hf : TimeMonotone f) :
    (ZeroPathEqEssLimsup f ∧ ∀ y, (∀ᶠ z in 𝓝[<] y, zeroPath f z < zeroPath f y) →
      essLimsup (zeroPath f) y = limsup (strictZeroPath f) (𝓝 y)) ↔
    ∀ τ ξ, 0 < f τ ξ ∨ ArrivesFromBelow f τ ξ → StrictBarrierEqRightLim f τ ξ := by
  constructor
  · rintro ⟨hZ, hC⟩ τ ξ hs
    -- from a level `η ≤ ξ` with `f τ η > 0`, such that `f τ ≥ 0` on `[η, ξ)`
    obtain ⟨η, hηξ, hη, hnn⟩ : ∃ η ≤ ξ, 0 < f τ η ∧ ∀ z ∈ Ico η ξ, 0 ≤ f τ z := by
      obtain hpos | harr := hs
      · exact ⟨ξ, le_rfl, hpos, by simp⟩
      · obtain ⟨a, ha, hnn⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (harr.eventually_nonneg hf)
        obtain ⟨η, hη, hpos⟩ := (positiveBelowStart_of_arrives hf harr).exists_pos ha
        exact ⟨η, hη.2.le, hpos, fun z hz ↦ hnn ⟨hη.1.trans_le hz.1, hz.2⟩⟩
    refine (strictBarrierEqRightLim_iff hf).mpr fun y₀ hy₀ s hs hsy x hx ↦ ?_
    obtain ⟨y, hy, hle, hlt⟩ := exists_localMax hf (hηξ.trans hy₀)
      (((zeroPath_lt_iff hf).mpr (hη.trans_le (hf.mono η hs))).trans hsy)
    obtain ⟨z, hneg, hz⟩ := ((frequently_neg_of_lt hf ((hZ y).trans (hC y hlt)).le
      (hsy.trans_le hle)).and_eventually (Ioo_mem_nhds hy.1 (hy.2.trans_lt hx))).exists
    exact ⟨z, ⟨not_lt.mp fun h ↦
      ((hnn z ⟨hz.1.le, h⟩).trans (hf.mono z hs)).not_gt hneg, hz.2⟩, hneg⟩
  · intro h
    have key (y : ℝ) (hy : ∀ᶠ z in 𝓝[<] y, zeroPath f z < zeroPath f y) :
        zeroPath f y ≤ limsup (strictZeroPath f) (𝓝 y) := by
      refine zeroPath_le_limsup_of_frequently hf fun s hs ↦
        frequently_iff.mpr fun {U} hU ↦ ?_
      obtain ⟨a, b, hyI, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
      obtain ⟨ξ, hξ, hξy⟩ := (hy.and (Ioo_mem_nhdsLT hyI.1)).exists
      -- a time `r ≥ s` between the zero paths of `ξ` and `y`
      obtain ⟨r, hr, hry⟩ := EReal.lt_iff_exists_real_btwn.mp (max_lt hs hξ)
      obtain ⟨z, hz, hneg⟩ := (strictBarrierEqRightLim_iff hf).mp (h r ξ (.inl
        ((zeroPath_lt_iff hf).mp ((le_max_right _ _).trans_lt hr)))) y hξy.2.le r le_rfl hry b hyI.2
      exact ⟨z, hab ⟨hξy.1.trans_le hz.1, hz.2⟩, (hf.mono z (EReal.coe_le_coe_iff.mp
        ((le_max_left _ _).trans hr.le))).trans_lt hneg⟩
    have hc := limsup_le_essLimsup_le hf
    exact ⟨zeroPathEqEssLimsup_of_localMax hf fun y hy ↦
      le_antisymm ((key y hy).trans (hc y).1) (hc y).2,
      fun y hy ↦ le_antisymm ((hc y).2.trans (key y hy)) (hc y).1⟩

/-- **The limit from the starts of Result 2.** For all families of fields, and from every start
where the field is positive or where a solution arrives from below, the solutions tend to the
barrier wherever it is continuous, if and only if (Z) holds and (C) holds at the levels where the
zero path is larger than at all levels just below. -/
theorem singularLimit_iff_localMax (hf : TimeMonotone f) :
    (ZeroPathEqEssLimsup f ∧ ∀ y, (∀ᶠ z in 𝓝[<] y, zeroPath f z < zeroPath f y) →
      essLimsup (zeroPath f) y = limsup (strictZeroPath f) (𝓝 y)) ↔
    ∀ τ ξ, 0 < f τ ξ ∨ ArrivesFromBelow f τ ξ → ∀ g φ, SingularFamily f τ ξ g φ →
      ∀ t > τ, ContinuousAt (barrier f ξ) t →
        Tendsto (fun ε ↦ φ ε t) (𝓝[>] 0) (𝓝 (barrier f ξ t)) := by
  rw [strictBarrierEqRightLim_iff_localMax hf]
  exact forall₃_congr fun τ ξ h ↦ strictBarrierEqRightLim_iff_tendsto hf
    (h.elim le_of_lt fun h ↦ (positiveBelowStart_of_arrives hf h).nonneg hf)

/-- If the zero path of each level `x` is the upper limit of the strict one at the levels `y ≥ x`,
then (Z) and (C) hold. -/
theorem zeroPathEqEssLimsup_and_of_above (hf : TimeMonotone f)
    (h : ∀ x, zeroPath f x = limsup (strictZeroPath f) (𝓝[≥] x)) :
    ZeroPathEqEssLimsup f ∧ EssLimsupEqLimsupStrict f := by
  have hle (x : ℝ) : zeroPath f x ≤ limsup (strictZeroPath f) (𝓝 x) :=
    (h x).le.trans (limsup_le_limsup_of_le nhdsWithin_le_nhds)
  have hc := limsup_le_essLimsup_le hf
  exact ⟨fun x ↦ le_antisymm ((hle x).trans (hc x).1) (hc x).2,
    fun x ↦ le_antisymm ((hc x).2.trans (hle x)) (hc x).1⟩

/-- The barriers agree from every start where the field is not negative, if and only if the zero
path of each level `x` is the upper limit of the strict one at the levels `y ≥ x`. -/
theorem strictBarrierEqRightLim_iff_above (hf : TimeMonotone f) :
    (∀ x, zeroPath f x = limsup (strictZeroPath f) (𝓝[≥] x)) ↔
      ∀ τ ξ, 0 ≤ f τ ξ → StrictBarrierEqRightLim f τ ξ := by
  simp only [strictBarrierEqRightLim_iff hf]
  constructor
  · intro h τ ξ _ y hy s _ hsy x hx
    obtain ⟨z, hneg, hz⟩ := ((frequently_neg_of_lt hf (h y).le hsy).and_eventually
      (Ico_mem_nhdsGE hx)).exists
    exact ⟨z, ⟨hy.trans hz.1, hz.2⟩, hneg⟩
  · intro h y
    refine le_antisymm ?_ ((limsup_le_limsup_of_le nhdsWithin_le_nhds).trans
      ((limsup_le_essLimsup_le hf y).1.trans (limsup_le_essLimsup_le hf y).2))
    refine zeroPath_le_limsup_of_frequently hf fun s hs ↦ frequently_iff.mpr fun {U} hU ↦ ?_
    by_cases hneg : f s y < 0
    · exact ⟨y, mem_of_mem_nhdsWithin self_mem_Ici hU, hneg⟩
    obtain ⟨x, hx, hxU⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hU
    obtain ⟨z, hz, hz'⟩ := h s y (not_lt.mp hneg) y le_rfl s le_rfl hs x hx
    exact ⟨z, hxU hz, hz'⟩

/-- **The limit from every start.** For all families of fields, and from every start where the field
is not negative, the solutions tend to the barrier wherever it is continuous, if and only if the
zero path of each level `x` is the upper limit of the strict one at the levels `y ≥ x`. -/
theorem singularLimit_iff_above (hf : TimeMonotone f) :
    (∀ x, zeroPath f x = limsup (strictZeroPath f) (𝓝[≥] x)) ↔
    ∀ τ ξ, 0 ≤ f τ ξ → ∀ g φ, SingularFamily f τ ξ g φ →
      ∀ t > τ, ContinuousAt (barrier f ξ) t →
        Tendsto (fun ε ↦ φ ε t) (𝓝[>] 0) (𝓝 (barrier f ξ t)) := by
  rw [strictBarrierEqRightLim_iff_above hf]
  exact forall₃_congr fun τ ξ h ↦ strictBarrierEqRightLim_iff_tendsto hf h

/-- If the field is strictly increasing in time, the zero path is the upper limit of the strict one
over the same level and those above. -/
theorem StrictInTime.limsup_above (hs : StrictInTime f) (hf : TimeMonotone f) (x : ℝ) :
    zeroPath f x = limsup (strictZeroPath f) (𝓝[≥] x) := by
  rw [hs.strictZeroPath_eq hf]
  exact ((hs.continuous_zeroPath hf).continuousWithinAt.limsup_eq).symm

/-- **Uniqueness from every start.** If the zero path of each level `x` is the upper limit of the
strict one at the levels `y ≥ x`, then from every start where the field is not negative there is a
non-decreasing maximal solution, and any two non-decreasing solutions agree wherever both are
defined. -/
theorem existsUnique_monotone_of_above (hf : TimeMonotone f)
    (h : ∀ x, zeroPath f x = limsup (strictZeroPath f) (𝓝[≥] x)) (h₀ : 0 ≤ f τ ξ) :
    (∃ φ, IsMaximalSolution f τ ξ φ ∧ MonotoneOn φ (Ici τ)) ∧
      ∀ T₁ T₂ φ₁ φ₂, IsSolution f τ ξ T₁ φ₁ → IsSolution f τ ξ T₂ φ₂ →
        MonotoneOn φ₁ (Ico τ T₁) → MonotoneOn φ₂ (Ico τ T₂) → EqOn φ₁ φ₂ (Ico τ (min T₁ T₂)) := by
  have hab (x : ℝ) : BlockedAbove f x := by
    intro s hs ε hε
    obtain ⟨z, hneg, hz⟩ := ((frequently_neg_of_lt hf (h x).le hs).and_eventually
      (Ico_mem_nhdsGE (lt_add_of_pos_right x hε))).exists
    obtain ⟨v, hv, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp <| nhdsWithin_le_nhds <|
      inter_mem ((hf.continuous_level s).continuousAt.eventually (gt_mem_nhds hneg))
        (Iio_mem_nhds hz.2)
    exact (show 0 < volume (Ioo z v) by simpa using hv).trans_le (measure_mono fun u hu ↦
      ⟨⟨hz.1.trans_lt hu.1, (hsub hu).2⟩, (hsub hu).1.le⟩)
  have hw {T : ℝ} {φ : ℝ → ℝ} (hφ : IsSolution f τ ξ T φ) (hm : MonotoneOn φ (Ico τ T)) :
      WithinBounds f τ ξ T φ := fun t ht ↦ by
    have hge : ξ ≤ φ t := hφ.init ▸ hm ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht ht.1
    refine ⟨hge, coe_le_barrier_iff.mpr fun y hy ↦ not_lt.mp fun hlt ↦ ?_⟩
    obtain ⟨m, hmt, hym, hnull⟩ := hφ.exists_volume_nonpos_levels hf ht hy.1 hlt
    refine (hab y m ((EReal.coe_lt_coe_iff.mpr hmt.2).trans_le (le_zeroPath hy.2)) (φ m - y)
      (sub_pos.mpr hym)).ne' (measure_mono_null (fun z hz ↦ ?_) hnull)
    exact ⟨⟨hy.1.trans_lt hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩
  obtain ⟨φ, hφ, hb⟩ := exists_isMaximalSolution (τ := τ) (ξ := ξ) hf h₀
  exact ⟨⟨φ, hφ, hφ.monotoneOn hf hb⟩, fun T₁ T₂ φ₁ φ₂ h₁ h₂ m₁ m₂ ↦
    eqOn_of_withinBounds hf h₀ h₁ (hw h₁ m₁) h₂ (hw h₂ m₂)⟩

/-- For the field `max t 0`, (C) fails at every level, but the barriers agree from every start where
the field is positive, as both are infinite there. -/
theorem exists_limit_not_closure : ∃ f : ℝ → ℝ → ℝ, TimeMonotone f ∧
    (∀ x, essLimsup (zeroPath f) x ≠ limsup (strictZeroPath f) (𝓝 x)) ∧
      ∀ τ ξ, 0 < f τ ξ → StrictBarrierEqRightLim f τ ξ := by
  have hf : TimeMonotone fun t _ : ℝ ↦ max t 0 :=
    ⟨by unfold Function.uncurry; fun_prop, fun s t h x ↦ max_le_max_right _ h⟩
  have hζ : zeroPath (fun t _ : ℝ ↦ max t 0) = fun _ ↦ 0 := funext fun x ↦
    le_antisymm (iSup₂_le fun t ht ↦ by exact_mod_cast (max_le_iff.mp ht).1)
      (le_zeroPath (f := fun t _ ↦ max t 0) (t := 0) (by simp))
  have hζ' : strictZeroPath (fun t _ : ℝ ↦ max t 0) = fun _ ↦ ⊥ := funext fun x ↦
    iSup₂_eq_bot.mpr fun t ht ↦ absurd ht (le_max_right _ _).not_gt
  refine ⟨_, hf, fun x ↦ ?_, fun τ ξ hp ↦ (strictBarrierEqRightLim_iff hf).mpr
    fun y _ s hs hsy ↦ ?_⟩
  · have hZ : ZeroPathEqEssLimsup fun t _ : ℝ ↦ max t 0 :=
      zeroPathEqEssLimsup_of_antitone hf fun t ↦ antitone_const
    rw [← hZ x, hζ, hζ', limsup_const]
    exact EReal.zero_ne_bot
  · rw [hζ] at hsy
    have hτ : 0 < τ := by simpa using hp
    exact absurd (EReal.coe_lt_coe_iff.mp hsy) (hτ.trans_le hs).le.not_gt

/-- For the field `max (t - 1) x`, (Z) and (C) hold, but not the limit for every family from
`(0, 0)`, where the field is zero. -/
theorem exists_closure_not_strictBarrierEqRightLim : ∃ f : ℝ → ℝ → ℝ, TimeMonotone f ∧
    ZeroPathEqEssLimsup f ∧ EssLimsupEqLimsupStrict f ∧ f 0 0 = 0 ∧
      ¬ StrictBarrierEqRightLim f 0 0 := by
  have hf : TimeMonotone fun t x : ℝ ↦ max (t - 1) x :=
    ⟨by unfold Function.uncurry; fun_prop, fun s t h x ↦ max_le_max_right _ (by linarith)⟩
  refine ⟨fun t x ↦ max (t - 1) x, hf, and_assoc.mp ⟨(zeroPathEqEssLimsup_and_iff_closure hf).mpr <|
    Subset.antisymm (fun p hp ↦ ?_) (closure_neg_subset hf), by norm_num, fun h ↦ ?_⟩⟩
  · obtain ⟨h1, h2⟩ := max_le_iff.mp (show max (p.1 - 1) p.2 ≤ 0 from hp)
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ⟨(p.1 - ε / 2, p.2 - ε / 2), ?_, ?_⟩
    · have h3 : max (p.1 - ε / 2 - 1) (p.2 - ε / 2) < 0 := max_lt (by linarith) (by linarith)
      exact h3
    · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (by rw [abs_lt]; constructor <;> linarith)
        (by rw [abs_lt]; constructor <;> linarith)
  · have h0 := h 0 le_rfl
    have h1 : strictBarrier (fun t x : ℝ ↦ max (t - 1) x) 0 0 = ⊤ := iInf₂_eq_top.mpr fun x hx ↦
      absurd (hx.2.trans_le' (le_max_right _ _)) (not_lt.mpr hx.1)
    have h2 : Function.rightLim (barrier (fun t x : ℝ ↦ max (t - 1) x) 0) 0 ≤ (0 : ℝ) :=
      ((monotone_barrier hf).rightLim_le (by norm_num : (0 : ℝ) < 1)).trans
        (barrier_le le_rfl (by norm_num))
    rw [← h0, h1] at h2
    exact absurd h2 (by simp)

end TimeMonotoneODEs
