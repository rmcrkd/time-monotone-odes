module

public import Mathlib

/-!
# Time-monotone ODEs: the objects

The field is `f t x`, at time `t` and level `x`; the start is `(τ, ξ)`, and a solution of
`x' = f (t, x)`, `x (τ) = ξ` lives on `[τ, T)`. This file defines time-monotone fields (continuous
and non-decreasing in time), positivity just below the start, the barrier (the first level at or
above `ξ` at which `f t ·` is not positive), solutions and the bounds `ξ ≤ φ ≤ barrier`, and the
zero path `ζ x = sup {t | f t x ≤ 0}`. It proves the basic facts about the barrier and the zero
path, and that a solution within the bounds is non-decreasing.
-/

@[expose] public section

open Set Filter Topology

namespace TimeMonotoneODEs

section definitions

variable (f : ℝ → ℝ → ℝ) (τ ξ : ℝ)

/-- A time-monotone field: `f` is continuous, and non-decreasing in time, (N). In the pointwise
order on `ℝ → ℝ`, `Monotone f` says `f s x ≤ f t x` for `s ≤ t` and every level `x`. -/
structure TimeMonotone : Prop where
  continuous : Continuous (Function.uncurry f)
  monotone : Monotone f

/-- (P): `f τ ·` is positive just below the start: at every level `x < ξ` close enough to `ξ`. -/
def PositiveBelowStart : Prop := ∀ᶠ x in 𝓝[<] ξ, 0 < f τ x
/-- The zero levels at time `t`: the levels at or above `ξ` at which `f t ·` is not positive. -/
def zeroLevels (t : ℝ) : Set ℝ := {x | ξ ≤ x ∧ f t x ≤ 0}

/-- The barrier: the first zero level at time `t`. Where there is no zero level the barrier is
`+∞`; in Lean `sInf ∅ = 0`, so statements about its value assume `FiniteBarrier`. -/
noncomputable def barrier (t : ℝ) : ℝ := sInf (zeroLevels f ξ t)

/-- The barrier is finite: at every time `t ≥ τ` some zero level exists. -/
def FiniteBarrier : Prop := ∀ t ≥ τ, (zeroLevels f ξ t).Nonempty

/-- A solution of `x' = f (t, x)`, `x (τ) = ξ` on `[τ, T)`; the derivative at `τ` is one-sided. -/
structure IsSolution (T : ℝ) (φ : ℝ → ℝ) : Prop where
  init : φ τ = ξ
  deriv : ∀ t ∈ Ico τ T, HasDerivWithinAt φ (f t (φ t)) (Ico τ T) t

/-- The level `x` lies at or below every zero level at time `t`: `x ≤ barrier t`, read so that it
holds vacuously where the barrier is `+∞`. -/
def BelowZeroLevels (t x : ℝ) : Prop := ∀ y ∈ zeroLevels f ξ t, x ≤ y

/-- A solution is within the bounds if `ξ ≤ φ` and `φ` lies below every zero level, at every time
of its domain. This reads `ξ ≤ φ ≤ barrier` without assuming the barrier finite. -/
def WithinBounds (T : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ico τ T, ξ ≤ φ t ∧ BelowZeroLevels f ξ t (φ t)

/-- The zero path: the last time at which `f · x` is not positive, in the extended reals;
`-∞` if `f · x` is positive throughout and `+∞` if it is never positive. -/
noncomputable def zeroPath (x : ℝ) : EReal :=
  sSup ((fun t : ℝ ↦ (t : EReal)) '' {t | f t x ≤ 0})

end definitions

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

section barrier

theorem TimeMonotone.continuous_level (hf : TimeMonotone f) (t : ℝ) :
    Continuous fun x ↦ f t x :=
  hf.continuous.comp (continuous_const.prodMk continuous_id)

theorem TimeMonotone.continuous_time (hf : TimeMonotone f) (x : ℝ) : Continuous fun t ↦ f t x :=
  hf.continuous.comp (continuous_id.prodMk continuous_const)

/-- At each level `x`, the field is non-decreasing in time. -/
theorem TimeMonotone.mono (hf : TimeMonotone f) (x : ℝ) : Monotone fun t ↦ f t x :=
  fun _ _ hst ↦ hf.monotone hst x

/-- (P) as an interval: `f τ ·` is positive on `[ξ - δ, ξ)` for some `δ > 0`. -/
theorem positiveBelowStart_iff :
    PositiveBelowStart f τ ξ ↔ ∃ δ > 0, ∀ x ∈ Ico (ξ - δ) ξ, 0 < f τ x := by
  rw [PositiveBelowStart, Filter.Eventually, mem_nhdsLT_iff_exists_Ico_subset]
  constructor
  · rintro ⟨l, hl, hsub⟩
    exact ⟨ξ - l, by simpa using hl, fun x hx ↦ hsub (by simpa using hx)⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨ξ - δ, by simpa using hδ, fun x hx ↦ h x hx⟩

/-- (P) gives `f τ ξ ≥ 0`, by continuity from the levels just below `ξ`. -/
theorem PositiveBelowStart.nonneg (hP : PositiveBelowStart f τ ξ) (hf : TimeMonotone f) :
    0 ≤ f τ ξ :=
  ge_of_tendsto ((hf.continuous_level τ).tendsto ξ |>.mono_left nhdsWithin_le_nhds)
    (hP.mono fun _ hx ↦ hx.le)

theorem isClosed_zeroLevels (hf : TimeMonotone f) (t : ℝ) : IsClosed (zeroLevels f ξ t) :=
  isClosed_Ici.inter (isClosed_le (hf.continuous_level t) continuous_const)

theorem bddBelow_zeroLevels (t : ℝ) : BddBelow (zeroLevels f ξ t) :=
  ⟨ξ, fun _ hx ↦ hx.1⟩

/-- Where some zero level exists, the barrier is one. -/
theorem barrier_mem_of_nonempty (hf : TimeMonotone f) {t : ℝ}
    (hne : (zeroLevels f ξ t).Nonempty) : barrier f ξ t ∈ zeroLevels f ξ t :=
  (isClosed_zeroLevels hf t).csInf_mem hne (bddBelow_zeroLevels t)

theorem barrier_mem (hf : TimeMonotone f) (hB : FiniteBarrier f τ ξ) {t : ℝ} (ht : τ ≤ t) :
    barrier f ξ t ∈ zeroLevels f ξ t :=
  barrier_mem_of_nonempty hf (hB t ht)

theorem le_barrier (hf : TimeMonotone f) (hB : FiniteBarrier f τ ξ) {t : ℝ} (ht : τ ≤ t) :
    ξ ≤ barrier f ξ t :=
  (barrier_mem hf hB ht).1

/-- Below the barrier the field is positive: `f t x > 0` for `ξ ≤ x < barrier t`. -/
theorem pos_of_lt_barrier {t x : ℝ} (hx : ξ ≤ x) (hxb : x < barrier f ξ t) : 0 < f t x := by
  by_contra h
  exact absurd (csInf_le (bddBelow_zeroLevels t) ⟨hx, not_lt.mp h⟩) (not_le.mpr hxb)

/-- Below every zero level, `f t ·` is positive at the levels in `[ξ, x)`. -/
theorem pos_of_lt_of_belowZeroLevels {t x y : ℝ} (hx : BelowZeroLevels f ξ t x) (hy : ξ ≤ y)
    (hyx : y < x) : 0 < f t y := by
  by_contra h
  exact absurd (hx y ⟨hy, not_lt.mp h⟩) (not_le.mpr hyx)

/-- At a level at or above `ξ` which lies below every zero level, `f t ·` is non-negative: by
continuity from the positive levels below it, or at `ξ` itself from `f τ ξ ≥ 0`. -/
theorem nonneg_of_belowZeroLevels (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ) {t x : ℝ} (ht : τ ≤ t)
    (hξx : ξ ≤ x) (hx : BelowZeroLevels f ξ t x) : 0 ≤ f t x := by
  rcases eq_or_lt_of_le hξx with h | h
  · rw [← h]
    exact le_trans h₀ (hf.mono ξ ht)
  · by_contra hneg
    have hev : ∀ᶠ y in 𝓝 x, f t y < 0 :=
      (hf.continuous_level t).continuousAt.eventually (gt_mem_nhds (not_le.mp hneg))
    obtain ⟨y, ⟨hyneg, hyξ⟩, hyx⟩ :=
      (((hev.and (eventually_gt_nhds h)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Iio x))).exists
    exact absurd (pos_of_lt_of_belowZeroLevels hx hyξ.le hyx) (not_lt.mpr hyneg.le)

/-- The field vanishes on the barrier, wherever the barrier is finite. -/
theorem apply_barrier_eq_zero (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ) (hB : FiniteBarrier f τ ξ)
    {t : ℝ} (ht : τ ≤ t) : f t (barrier f ξ t) = 0 := by
  have hmem := barrier_mem hf hB ht
  exact le_antisymm hmem.2 (nonneg_of_belowZeroLevels hf h₀ ht hmem.1
    (fun y hy ↦ csInf_le (bddBelow_zeroLevels t) hy))

/-- The barrier is non-decreasing: a zero level at a time is one at every earlier time. -/
theorem monotoneOn_barrier (hf : TimeMonotone f) (hB : FiniteBarrier f τ ξ) :
    MonotoneOn (barrier f ξ) (Ici τ) := fun _ _ t ht hst ↦
  csInf_le_csInf (bddBelow_zeroLevels _) (hB t ht) fun x hx ↦
    ⟨hx.1, (hf.mono x hst).trans hx.2⟩

end barrier

section bounds

variable {T : ℝ} {φ : ℝ → ℝ}

/-- Where the barrier is finite, a solution within the bounds is at or below it. -/
theorem WithinBounds.le_barrier (hW : WithinBounds f τ ξ T φ) (hf : TimeMonotone f)
    (hB : FiniteBarrier f τ ξ) {t : ℝ} (ht : t ∈ Ico τ T) : φ t ≤ barrier f ξ t :=
  (hW t ht).2 _ (barrier_mem hf hB ht.1)

/-- Along a solution within the bounds the field is non-negative. -/
theorem nonneg_of_withinBounds (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ)
    (hW : WithinBounds f τ ξ T φ) {t : ℝ} (ht : t ∈ Ico τ T) : 0 ≤ f t (φ t) :=
  nonneg_of_belowZeroLevels hf h₀ ht.1 (hW t ht).1 (hW t ht).2

/-- A solution of `x' = g (t, x)` that does not fall below its start `ξ` has `g τ ξ ≥ 0`. -/
theorem IsSolution.nonneg_start {g : ℝ → ℝ → ℝ} (hφ : IsSolution g τ ξ T φ) (hT : τ < T)
    (hge : ∀ t ∈ Ico τ T, ξ ≤ φ t) : 0 ≤ g τ ξ := by
  have hd := ((hφ.deriv τ ⟨le_rfl, hT⟩).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hT)).Ioi_of_Ici
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl τ), hφ.init] at hd
  refine ge_of_tendsto hd ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  rw [slope_def_field, hφ.init]
  exact div_nonneg (sub_nonneg.mpr (hge t ⟨ht.1.le, ht.2⟩)) (sub_nonneg.mpr ht.1.le)

/-- A solution along which the field is non-negative is non-decreasing. -/
theorem IsSolution.monotoneOn (hφ : IsSolution f τ ξ T φ)
    (hnn : ∀ t ∈ Ico τ T, 0 ≤ f t (φ t)) : MonotoneOn φ (Ico τ T) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico τ T)
    (fun t ht ↦ (hφ.deriv t ht).continuousWithinAt) (f' := fun t ↦ f t (φ t)) ?_ ?_
  · intro t ht
    rw [interior_Ico] at ht ⊢
    exact (hφ.deriv t (Ioo_subset_Ico_self ht)).mono Ioo_subset_Ico_self
  · intro t ht
    rw [interior_Ico] at ht
    exact hnn t (Ioo_subset_Ico_self ht)

/-- A solution within the bounds is non-decreasing. -/
theorem monotoneOn_of_withinBounds (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ)
    (hφ : IsSolution f τ ξ T φ) (hW : WithinBounds f τ ξ T φ) : MonotoneOn φ (Ico τ T) :=
  hφ.monotoneOn fun _ ht ↦ nonneg_of_withinBounds hf h₀ hW ht

end bounds

section zeroPath

theorem le_zeroPath {x t : ℝ} (h : f t x ≤ 0) : (t : EReal) ≤ zeroPath f x :=
  le_sSup ⟨t, h, rfl⟩

/-- `f t x > 0` exactly when `t` is past the zero path of `x`. -/
theorem zeroPath_lt_iff (hf : TimeMonotone f) {x t : ℝ} : zeroPath f x < t ↔ 0 < f t x := by
  constructor
  · intro h
    by_contra hle
    exact absurd (le_zeroPath (not_lt.mp hle)) (not_le.mpr h)
  · intro hpos
    -- `f · x` is already positive at a time `t' < t`, and stays so after it
    obtain ⟨t', ht'pos, ht't⟩ :=
      ((((hf.continuous_time x).continuousAt.eventually (lt_mem_nhds hpos)).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio t))).exists
    refine lt_of_le_of_lt (sSup_le ?_) (EReal.coe_lt_coe_iff.mpr ht't)
    rintro _ ⟨s, hs, rfl⟩
    refine EReal.coe_le_coe_iff.mpr (le_of_not_ge fun hts ↦ ?_)
    linarith [hf.mono x hts, show f s x ≤ 0 from hs]

/-- `f t x ≤ 0` exactly when `t` is not past the zero path of `x`. -/
theorem le_zeroPath_iff (hf : TimeMonotone f) {x t : ℝ} :
    (t : EReal) ≤ zeroPath f x ↔ f t x ≤ 0 := by
  rw [← not_lt, zeroPath_lt_iff hf, not_lt]

/-- The zero path is upper semicontinuous. -/
theorem upperSemicontinuous_zeroPath (hf : TimeMonotone f) :
    UpperSemicontinuous (zeroPath f) := by
  intro x y hy
  obtain ⟨y', hy'₁, hy'₂⟩ := EReal.lt_iff_exists_real_btwn.mp hy
  have hev : ∀ᶠ x' in 𝓝 x, 0 < f y' x' :=
    (hf.continuous_level y').continuousAt.eventually (lt_mem_nhds ((zeroPath_lt_iff hf).mp hy'₁))
  exact hev.mono fun x' hx' ↦ lt_trans ((zeroPath_lt_iff hf).mpr hx') hy'₂

end zeroPath

end TimeMonotoneODEs
