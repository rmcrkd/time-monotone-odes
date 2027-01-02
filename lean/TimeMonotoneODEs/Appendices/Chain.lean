/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.EssLimsup

/-!
# The chain at one level

(Z) and (C) are the two equalities in the chain `lim sup ζ* ≤ ess lim sup ζ ≤ ζ`
(`limsup_le_essLimsup_le`), where `ζ` is the zero path and `ζ*` the strict one.

## Main statements

* `exists_chain`: all triples `a ≤ b ≤ c` occur, so (Z) does not give (C), nor (C) (Z).
* `strictZeroPath_le_limsup`, `limsup_strictZeroPath_le_limsup_liminf`,
  `limsup_liminf_le_essLimsup`, `essLimsup_le_limsup_nhdsNE`, `limsup_nhdsNE_le_zeroPath`: a longer
  chain of six quantities.
* `essLimsup_strictZeroPath`: for the strict zero path, null sets make no difference.

## References

* `maths/appendices/b-ess-lim-sup.md`
-/

@[expose] public section

open Set Filter Topology MeasureTheory Function

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ}

/-- The strict zero path is at most the zero path. -/
theorem strictZeroPath_le_zeroPath (x : ℝ) : strictZeroPath f x ≤ zeroPath f x :=
  iSup₂_le fun _ ht ↦ le_zeroPath ht.le

/-- The strict zero path is lower semicontinuous. -/
theorem lowerSemicontinuous_strictZeroPath (hf : TimeMonotone f) :
    LowerSemicontinuous (strictZeroPath f) := fun x c hc ↦ by
  obtain ⟨s, hcs, hs⟩ := EReal.lt_iff_exists_real_btwn.mp hc
  filter_upwards [(hf.continuous_level s).continuousAt.eventually
    (gt_mem_nhds ((lt_strictZeroPath_iff hf).mp hs))] with y hy
  exact hcs.trans ((lt_strictZeroPath_iff hf).mpr hy)

theorem strictZeroPath_le_limsup (x : ℝ) :
    strictZeroPath f x ≤ limsup (strictZeroPath f) (𝓝 x) :=
  (by simp [limsup, limsSup_pure] : strictZeroPath f x ≤ limsup (strictZeroPath f) (pure x)).trans
    (limsup_le_limsup_of_le (pure_le_nhds x))

theorem limsup_strictZeroPath_le_limsup_liminf (hf : TimeMonotone f) (x : ℝ) :
    limsup (strictZeroPath f) (𝓝 x) ≤ limsup (fun y ↦ liminf (zeroPath f) (𝓝 y)) (𝓝 x) :=
  limsup_le_limsup (.of_forall fun y ↦ ((lowerSemicontinuous_strictZeroPath hf).le_liminf y).trans
    (liminf_le_liminf (.of_forall strictZeroPath_le_zeroPath)))

theorem essLimsup_le_limsup_nhdsNE (ζ : ℝ → EReal) (x : ℝ) :
    essLimsup ζ x ≤ limsup ζ (𝓝[≠] x) :=
  limsup_le_limsup_of_le inf_le_left

theorem limsup_nhdsNE_le_zeroPath (hf : TimeMonotone f) (x : ℝ) :
    limsup (zeroPath f) (𝓝[≠] x) ≤ zeroPath f x :=
  (limsup_le_limsup_of_le nhdsWithin_le_nhds).trans ((upperSemicontinuous_zeroPath hf).limsup_le x)

/-- For the strict zero path, the upper limit and the essential upper limit are the same. -/
theorem essLimsup_strictZeroPath (hf : TimeMonotone f) (x : ℝ) :
    essLimsup (strictZeroPath f) x = limsup (strictZeroPath f) (𝓝 x) :=
  le_antisymm (limsup_le_limsup_of_le (inf_le_left.trans nhdsWithin_le_nhds))
    ((limsup_le_limsup (.of_forall (lowerSemicontinuous_strictZeroPath hf).le_liminf)).trans
      (limsup_liminf_le_essLimsup _ x))

/-- **Every triple `a ≤ b ≤ c` occurs** in the chain, here at the level `0`. -/
theorem exists_chain {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : ∃ f : ℝ → ℝ → ℝ, TimeMonotone f ∧
    limsup (strictZeroPath f) (𝓝 0) = a ∧ essLimsup (zeroPath f) 0 = b ∧ zeroPath f 0 = c := by
  obtain ⟨f, hfd⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun t x ↦
      min (t - a) 0 + max (max (t - c) (min (t - b) |x|)) 0 := ⟨_, rfl⟩
  have hf : TimeMonotone f := by
    subst hfd
    exact ⟨by unfold uncurry; fun_prop, fun s t h x ↦ by dsimp only; gcongr⟩
  have hneg (t x : ℝ) : f t x < 0 ↔ t < a := by
    simp only [hfd]
    constructor
    · intro h
      by_contra! hta
      rw [min_eq_right (by linarith)] at h
      linarith [le_max_right (max (t - c) (min (t - b) |x|)) 0]
    · intro h
      have : max (t - c) (min (t - b) |x|) ≤ 0 :=
        max_le (by linarith) ((min_le_left _ _).trans (by linarith))
      rw [max_eq_right this, min_eq_left (by linarith)]
      linarith
  have hpos (t x : ℝ) (hx : x ≠ 0) : f t x ≤ 0 ↔ t ≤ b := by
    have hx' := abs_pos.mpr hx
    simp only [hfd]
    constructor
    · intro h
      by_contra! htb
      have h1 : 0 < min (t - b) |x| := lt_min (by linarith) hx'
      rw [min_eq_right (by linarith : 0 ≤ t - a)] at h
      linarith [le_max_right (t - c) (min (t - b) |x|),
        le_max_left (max (t - c) (min (t - b) |x|)) 0]
    · intro h
      have : max (t - c) (min (t - b) |x|) ≤ 0 :=
        max_le (by linarith) ((min_le_left _ _).trans (by linarith))
      rw [max_eq_right this]
      linarith [min_le_right (t - a) 0]
  have hzero (t : ℝ) : f t 0 ≤ 0 ↔ t ≤ c := by
    simp only [hfd, abs_zero]
    constructor
    · intro h
      by_contra! htc
      rw [min_eq_right (by linarith : 0 ≤ t - a)] at h
      linarith [le_max_left (t - c) (min (t - b) 0), le_max_left (max (t - c) (min (t - b) 0)) 0]
    · intro h
      have : max (t - c) (min (t - b) 0) ≤ 0 := max_le (by linarith) (min_le_right _ _)
      rw [max_eq_right this]
      linarith [min_le_right (t - a) 0]
  have h₁ : strictZeroPath f = fun _ ↦ (a : EReal) := funext fun x ↦ by
    refine le_antisymm (iSup₂_le fun t ht ↦ EReal.coe_le_coe_iff.mpr ((hneg t x).mp ht).le)
      (EReal.ge_of_forall_gt_iff_ge.mp fun z hz ↦ ?_)
    exact ((lt_strictZeroPath_iff hf).mpr ((hneg z x).mpr (EReal.coe_lt_coe_iff.mp hz))).le
  have h₂ (x : ℝ) (hx : x ≠ 0) : zeroPath f x = b :=
    le_antisymm (iSup₂_le fun t ht ↦ EReal.coe_le_coe_iff.mpr ((hpos t x hx).mp ht))
      (le_zeroPath ((hpos b x hx).mpr le_rfl))
  refine ⟨f, hf, by rw [h₁]; exact limsup_const _, ?_,
    le_antisymm (iSup₂_le fun t ht ↦ EReal.coe_le_coe_iff.mpr ((hzero t).mp ht))
      (le_zeroPath ((hzero c).mpr le_rfl))⟩
  have hne : (𝓝[≠] (0 : ℝ) ⊓ ae volume).NeBot := by
    refine ⟨fun h ↦ ?_⟩
    have h3 := (limsup_le_essLimsup_le hf 0).1
    rw [h₁, limsup_const, essLimsup, h, limsup_bot] at h3
    exact (EReal.coe_ne_bot a) (le_bot_iff.mp h3)
  rw [essLimsup, limsup_congr (v := fun _ ↦ (b : EReal)) ?_, limsup_const]
  exact (eventually_mem_nhdsWithin.filter_mono inf_le_left).mono fun x hx ↦ h₂ x hx

end TimeMonotoneODEs
