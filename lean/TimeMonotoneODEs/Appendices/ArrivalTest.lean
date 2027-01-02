/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.Existence

/-!
# The arrival test

At which points `(τ, ξ)` does a solution of `x' = f (t, x)` arrive from below? The answer is read
from the field just below the point.

## Main statements

* `ArrivesFromBelow.mono`: if a solution arrives at a point, one arrives at every later time at the
  same level.
* `arrivesFromBelow_iff_lowerSolution`: a solution arrives if and only if a lower solution does.
* `ArrivesFromBelow.of_finiteClimb`, `ArrivesFromBelow.finiteClimb`: with time frozen, a finite
  climb to `ξ` at a time before `τ` is sufficient, and one at the time `τ` is necessary.

## References

* `maths/appendices/e-arrival-test.md`, Theorem 3 and Proposition 3
-/

@[expose] public section

open Set Filter Topology MeasureTheory Function

open scoped ENNReal NNReal

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- A lower solution on `[a, b]`: it is Lipschitz, and its slope is at most the field at almost
every time. -/
structure IsLowerSolution (f : ℝ → ℝ → ℝ) (a b : ℝ) (ψ : ℝ → ℝ) : Prop where
  lipschitz : ∃ K : ℝ≥0, LipschitzOnWith K ψ (Icc a b)
  deriv_le : ∀ᵐ t, t ∈ Icc a b → deriv ψ t ≤ f t (ψ t)

/-- With time frozen at `s`, the climb to `ξ` is finite: `1 / f s ·` has a finite integral just
below `ξ`, where `1 / f` is infinite if `f ≤ 0`. -/
def FiniteClimb (f : ℝ → ℝ → ℝ) (s ξ : ℝ) : Prop :=
  ∃ δ > 0, ∫⁻ x in Ioo (ξ - δ) ξ, (ENNReal.ofReal (f s x))⁻¹ < ∞

section basic

/-- To arrive at `(τ, ξ)`, a solution need only be defined up to the time `τ`. -/
theorem arrivesFromBelow_iff (hf : Continuous (uncurry f)) :
    ArrivesFromBelow f τ ξ ↔ ∃ t₀ < τ, ∃ φ : ℝ → ℝ, φ t₀ < ξ ∧ φ τ = ξ ∧
      ∀ t ∈ Icc t₀ τ, HasDerivWithinAt φ (f t (φ t)) (Icc t₀ τ) t := by
  constructor
  · rintro ⟨t₀, x₀, T, φ, hφ, hτ, hx₀, hφτ⟩
    exact ⟨t₀, hτ.1, φ, hφ.init.trans_lt hx₀, hφτ, fun t ht ↦
      (hφ.deriv t ⟨ht.1, ht.2.trans_lt hτ.2⟩).mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt hτ.2⟩⟩
  · rintro ⟨t₀, ht₀, φ, hφ₀, hφτ, hφ⟩
    obtain ⟨r, hr, u, huτ, hu⟩ := exists_solution_near hf τ ξ
    have hsub : Icc τ (τ + r) ⊆ Icc (τ - r) (τ + r) := Icc_subset_Icc_left (by linarith)
    obtain ⟨χ, hχφ, -, hχ⟩ := exists_solution_join (G := f) (b := τ + r)
      ⟨ht₀.le, by linarith⟩ (hφτ.trans huτ.symm) hφ fun t ht ↦ (hu t (hsub ht)).mono hsub
    exact ⟨t₀, φ t₀, τ + r, χ, ⟨hχφ ⟨le_rfl, ht₀.le⟩, fun t ht ↦
      (hχ t (Ico_subset_Icc_self ht)).mono Ico_subset_Icc_self⟩, ⟨ht₀, by linarith⟩, hφ₀,
      (hχφ ⟨ht₀.le, le_rfl⟩).trans hφτ⟩

/-- The field is non-negative at a point where a solution arrives from below. -/
theorem ArrivesFromBelow.nonneg (hf : TimeMonotone f) (h : ArrivesFromBelow f τ ξ) :
    0 ≤ f τ ξ := by
  obtain ⟨t₀, ht₀, φ, hφ₀, hφτ, hφ⟩ := (arrivesFromBelow_iff hf.continuous).mp h
  by_contra hneg
  -- at the level `ξ` the field is negative up to the time `τ`, so `φ` does not climb to `ξ`
  have hcont : ContinuousOn φ (Icc t₀ τ) := fun t ht ↦ (hφ t ht).continuousWithinAt
  obtain ⟨u, hu, huξ, hle⟩ := exists_first_reach hcont hφ₀ hφτ.ge ht₀.le
  have hd : HasDerivWithinAt φ (f u ξ) (Icc t₀ u) u := by
    simpa only [huξ] using (hφ u ⟨hu.1.le, hu.2⟩).mono (Icc_subset_Icc_right hu.2)
  obtain ⟨ε, hε, hgt⟩ := gt_left_of_deriv_neg hd ((hf.mono ξ hu.2).trans_lt (not_le.mp hneg))
  obtain ⟨t, ht, htu⟩ := exists_between (max_lt hu.1 (sub_lt_self u hε))
  have ht' : t₀ < t := (le_max_left _ _).trans_lt ht
  linarith [hgt t ⟨ht'.le, htu⟩ ((le_max_right _ _).trans_lt ht), hle t ⟨ht'.le, htu.le⟩]

/-- If a solution arrives at `(s, ξ)` from below, then one arrives at every later time at the same
level: it stays there while the field vanishes, and otherwise the field is positive. -/
theorem ArrivesFromBelow.mono (hf : TimeMonotone f) {s : ℝ} (hs : s ≤ τ)
    (h : ArrivesFromBelow f s ξ) : ArrivesFromBelow f τ ξ := by
  by_cases hpos : 0 < f τ ξ
  · exact .of_pos hf.continuous hpos
  have hzero : ∀ t ∈ Icc s τ, f t ξ = 0 := fun t ht ↦
    le_antisymm ((hf.mono ξ ht.2).trans (not_lt.mp hpos)) ((h.nonneg hf).trans (hf.mono ξ ht.1))
  obtain ⟨t₀, ht₀, φ, hφ₀, hφs, hφ⟩ := (arrivesFromBelow_iff hf.continuous).mp h
  obtain ⟨χ, hχφ, hχξ, hχ⟩ := exists_solution_join (G := f) (v := fun _ ↦ ξ) ⟨ht₀.le, hs⟩ hφs hφ
    fun t ht ↦ by simpa only [hzero t ht] using hasDerivWithinAt_const t _ ξ
  exact (arrivesFromBelow_iff hf.continuous).mpr ⟨t₀, ht₀.trans_le hs, χ,
    (hχφ ⟨le_rfl, ht₀.le⟩).trans_lt hφ₀, hχξ ⟨hs, le_rfl⟩, hχ⟩

end basic

section lowerSolution

/-- A Lipschitz function on `[a, b]` whose derivative is at most `0` almost everywhere does not end
above its start. -/
theorem le_of_ae_deriv_nonpos {g : ℝ → ℝ} {a b : ℝ} {K : ℝ≥0} (hab : a ≤ b)
    (hg : LipschitzOnWith K g (Icc a b)) (hd : ∀ᵐ t, t ∈ Icc a b → deriv g t ≤ 0) : g b ≤ g a := by
  have hac : AbsolutelyContinuousOnInterval g a b :=
    LipschitzOnWith.absolutelyContinuousOnInterval (K := K) (by rwa [uIcc_of_le hab])
  have h := intervalIntegral.integral_mono_ae_restrict hab hac.intervalIntegrable_deriv
    (intervalIntegrable_const (c := (0 : ℝ))) ((ae_restrict_iff' measurableSet_Icc).mpr hd)
  rw [hac.integral_deriv_eq_sub] at h
  simpa using h

/-- A solution on `[a, b]` of a bounded field is a Lipschitz function. -/
theorem exists_lipschitzOnWith {φ φ' : ℝ → ℝ} {a b L : ℝ}
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t) (hL : ∀ t ∈ Icc a b, |φ' t| ≤ L) :
    ∃ K : ℝ≥0, LipschitzOnWith K φ (Icc a b) :=
  ⟨L.toNNReal, (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hφ fun t ht ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact (hL t ht).trans (Real.le_coe_toNNReal L)⟩

/-- A solution, up to the time at which it arrives, is a lower solution. -/
theorem isLowerSolution_of_hasDerivWithinAt (hf : Continuous (uncurry f)) {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (f t (φ t)) (Icc a b) t) : IsLowerSolution f a b φ := by
  have hcont : ContinuousOn (fun t ↦ f t (φ t)) (Icc a b) := hf.comp_continuousOn
    (continuousOn_id.prodMk fun t ht ↦ (hφ t ht).continuousWithinAt)
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨exists_lipschitzOnWith hφ hL, ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) a),
    compl_mem_ae_iff.mpr (measure_singleton (μ := volume) b)] with t hta htb ht
  exact ((hφ t ht).hasDerivAt (Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm hta))
    (lt_of_le_of_ne ht.2 htb))).deriv.le

/-- **Theorem 3, the arrival test.** A solution arrives at `(τ, ξ)` from below if and only if a
lower solution does. -/
theorem arrivesFromBelow_iff_lowerSolution (hf : TimeMonotone f) :
    ArrivesFromBelow f τ ξ ↔ ∃ t₀ < τ, ∃ ψ, IsLowerSolution f t₀ τ ψ ∧ ψ t₀ < ξ ∧ ψ τ = ξ := by
  constructor
  · intro h
    obtain ⟨t₀, ht₀, φ, hφ₀, hφτ, hφ⟩ := (arrivesFromBelow_iff hf.continuous).mp h
    exact ⟨t₀, ht₀, φ, isLowerSolution_of_hasDerivWithinAt hf.continuous hφ, hφ₀, hφτ⟩
  rintro ⟨t₀, ht₀, ψ, ⟨⟨K, hK⟩, hψ⟩, hψ₀, hψτ⟩
  by_cases hpos : 0 < f τ ξ
  · exact .of_pos hf.continuous hpos
  -- `t₁` is the first time at which `ψ` comes to `ξ`
  obtain ⟨t₁, ht₁, hψ₁, hψle⟩ := exists_first_reach hK.continuousOn hψ₀ hψτ.ge ht₀.le
  have hsub : Icc t₀ t₁ ⊆ Icc t₀ τ := Icc_subset_Icc_right ht₁.2
  refine ArrivesFromBelow.mono hf ht₁.2 ((arrivesFromBelow_iff hf.continuous).mpr ?_)
  -- solve for the field held constant outside the region between `ψ` and `ξ`
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : ℝ → ℝ, ψ' = IccExtend ht₁.1.le ((Icc t₀ t₁).domRestrict ψ) := ⟨_, rfl⟩
  have hψ'c : Continuous ψ' := hψ' ▸ (hK.continuousOn.mono hsub).domRestrict.Icc_extend'
  have hψ'eq : ∀ t ∈ Icc t₀ t₁, ψ' t = ψ t := fun t ht ↦ by
    rw [hψ', IccExtend_of_mem _ _ ht, domRestrict_apply]
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℝ, ∀ t x, G t x = f t (max (ψ' t) (min x ξ)) := ⟨_, fun _ _ ↦ rfl⟩
  have hGc : Continuous (uncurry G) := by
    have : uncurry G = uncurry f ∘ fun p : ℝ × ℝ ↦ (p.1, max (ψ' p.1) (min p.2 ξ)) :=
      funext fun p ↦ hG _ _
    rw [this]
    exact hf.continuous.comp (continuous_fst.prodMk
      ((hψ'c.comp continuous_fst).max (continuous_snd.min continuous_const)))
  obtain ⟨m, hm⟩ := (isCompact_Icc.image hψ'c : IsCompact (ψ' '' Icc t₀ t₁)).bddBelow
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc t₀ t₁ ×ˢ Icc m ξ))
    |>.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hGL : ∀ t ∈ Icc t₀ t₁, ∀ x, |G t x| ≤ L := fun t ht x ↦ by
    rw [hG]
    exact hL (t, _) ⟨ht, (hm (mem_image_of_mem _ ht)).trans (le_max_left _ _),
      max_le ((hψ'eq t ht).trans_le (hψle t ht)) (min_le_right _ _)⟩
  obtain ⟨φ, hφ₀, hφ, -⟩ := exists_solution_of_bounded hGc ht₁.1.le hGL (ψ t₀)
  -- the level `ξ` is an upper solution
  have hφξ : ∀ t ∈ Icc t₀ t₁, φ t ≤ ξ := fun t ht ↦
    le_const_of_deriv_nonpos hφ (hφ₀.trans_le hψ₀.le) (fun s hs hlt ↦ by
      rw [hG, min_eq_right hlt.le, max_eq_right ((hψ'eq s hs).trans_le (hψle s hs))]
      exact (hf.mono ξ (hs.2.trans ht₁.2)).trans (not_lt.mp hpos)) ht
  -- `ψ` is a lower solution
  have hψφ : ∀ t ∈ Icc t₀ t₁, ψ t ≤ φ t := by
    intro t ht
    by_contra hcon
    obtain ⟨K', hK'⟩ := exists_lipschitzOnWith hφ fun s hs ↦ hGL s hs _
    have hlip := (hK.mono hsub).sub hK'
    obtain ⟨r, hr, hr0, hafter⟩ := exists_last_crossing (g := fun s ↦ φ s - ψ s)
      ((hK'.continuousOn.sub (hK.continuousOn.mono hsub)).mono (Icc_subset_Icc_right ht.2))
      (by simp [hφ₀]) (by linarith) ht.1
    have hrt : Icc r t ⊆ Icc t₀ t₁ := Icc_subset_Icc hr.1 ht.2
    have := le_of_ae_deriv_nonpos (g := ψ - φ) hr.2.le (hlip.mono hrt) ?_
    · simp only [Pi.sub_apply] at this
      linarith
    filter_upwards [hψ, (hK.mono (hrt.trans hsub)).ae_differentiableWithinAt_of_mem,
      compl_mem_ae_iff.mpr (measure_singleton (μ := volume) r),
      compl_mem_ae_iff.mpr (measure_singleton (μ := volume) t)] with s hs hdiff hsr hst hsI
    have hs' : s ∈ Ioo r t := ⟨lt_of_le_of_ne hsI.1 (Ne.symm hsr), lt_of_le_of_ne hsI.2 hst⟩
    have hd := (hφ s (hrt hsI)).hasDerivAt
      (Icc_mem_nhds (hr.1.trans_lt hs'.1) (hs'.2.trans_le ht.2))
    have hlt := hafter s ⟨hs'.1, hs'.2.le⟩
    rw [deriv_sub ((hdiff hsI).differentiableAt (Icc_mem_nhds hs'.1 hs'.2)) hd.differentiableAt,
      hd.deriv, hG, hψ'eq s (hrt hsI), max_eq_left ((min_le_left _ _).trans (by linarith))]
    linarith [hs (hsub (hrt hsI))]
  refine ⟨t₀, ht₁.1, φ, hφ₀.trans_lt hψ₀, ?_, fun t ht ↦ ?_⟩
  · exact le_antisymm (hφξ t₁ ⟨ht₁.1.le, le_rfl⟩) (hψ₁.ge.trans (hψφ t₁ ⟨ht₁.1.le, le_rfl⟩))
  · have h := hφ t ht
    rwa [hG, min_eq_left (hφξ t ht), hψ'eq t ht, max_eq_right (hψφ t ht)] at h

end lowerSolution

section finiteClimb

/-- **Proposition 3, part 1.** If the climb to `ξ` is finite at some time `s < τ`, then a solution
arrives at `(τ, ξ)` from below. -/
theorem ArrivesFromBelow.of_finiteClimb (hf : TimeMonotone f) {s : ℝ} (hs : s < τ)
    (h : FiniteClimb f s ξ) : ArrivesFromBelow f τ ξ := by
  by_cases hpos : 0 < f τ ξ
  · exact .of_pos hf.continuous hpos
  obtain ⟨δ, hδ, hfin⟩ := h
  have hfs := hf.continuous_level s
  -- `f s ·` is positive almost everywhere on `(ξ - δ, ξ)`, so it is non-negative on `[ξ - δ, ξ]`
  have hae : ∀ᵐ x ∂volume.restrict (Icc (ξ - δ) ξ), 0 < f s x := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_lt_top (hfs.measurable.ennreal_ofReal.inv) hfin.ne] with x hx
    simpa using hx
  have hnn : ∀ x ∈ Icc (ξ - δ) ξ, 0 ≤ f s x := fun x hx ↦ by
    have := Measure.eqOn_Icc_of_ae_eq volume (by linarith : ξ - δ ≠ ξ)
      (hae.mono fun x hx ↦ (abs_of_pos hx).symm) hfs.continuousOn hfs.abs.continuousOn hx
    exact this ▸ abs_nonneg _
  have hξ : ∀ t ∈ Icc s τ, f t ξ = 0 := fun t ht ↦ le_antisymm
    ((hf.mono ξ ht.2).trans (not_lt.mp hpos)) ((hnn ξ ⟨by linarith, le_rfl⟩).trans (hf.mono ξ ht.1))
  have hint : IntegrableOn (fun x ↦ 1 / f s x) (Icc (ξ - δ) ξ) := by
    refine ⟨(measurable_const.div hfs.measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← restrict_Ioo_eq_restrict_Icc]
    refine (lintegral_congr_ae ?_).trans_lt hfin
    rw [restrict_Ioo_eq_restrict_Icc]
    filter_upwards [hae] with x hx
    rw [Real.eNorm_of_nonneg (by positivity), one_div, ENNReal.ofReal_inv_of_pos hx]
  -- start so close to `ξ` that the climb takes less than the time `τ - s`
  obtain ⟨x₀, hx₀, hlt⟩ : ∃ x₀ ∈ Ioo (ξ - δ) ξ, ∫ x in x₀..ξ, 1 / f s x < τ - s := by
    have hle : ξ - δ ≤ ξ := by linarith
    have hc := intervalIntegral.continuousOn_primitive_interval_left
      (by rwa [uIcc_of_le hle] : IntegrableOn (fun x ↦ 1 / f s x) (uIcc (ξ - δ) ξ))
      ξ right_mem_uIcc
    have hev := hc.eventually (gt_mem_nhds (by simpa using hs : ∫ x in ξ..ξ, 1 / f s x < τ - s))
    rw [uIcc_of_le hle, nhdsWithin_Icc_eq_nhdsLE (by linarith)] at hev
    obtain ⟨x₀, h₁, h₂⟩ := ((hev.filter_mono (nhdsWithin_mono ξ Iio_subset_Iic_self)).and
      (Ioo_mem_nhdsLT (by linarith : ξ - δ < ξ))).exists
    exact ⟨x₀, h₂, h₁⟩
  have hmem (x : ℝ) : max x₀ (min x ξ) ∈ Icc x₀ ξ :=
    ⟨le_max_left _ _, max_le hx₀.2.le (min_le_right _ _)⟩
  have hsub : Icc x₀ ξ ⊆ Icc (ξ - δ) ξ := Icc_subset_Icc_left hx₀.1.le
  have hclamp : ∀ x ∈ Icc x₀ ξ, max x₀ (min x ξ) = x := fun x hx ↦ by
    rw [min_eq_left hx.2, max_eq_right hx.1]
  -- the field held constant outside `[x₀, ξ]` is at least the one with time frozen at `s`
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc s τ ×ˢ Icc x₀ ξ))
    |>.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hcl : Continuous fun x : ℝ ↦ max x₀ (min x ξ) := by fun_prop
  obtain ⟨φ, hφ₀, hφ, hφlt⟩ := exists_solution_le_integral_inv
    (G := fun t x ↦ f t (max x₀ (min x ξ))) (k := fun x ↦ f s (max x₀ (min x ξ)))
    (x₀ := x₀) (x₁ := ξ) (hf.continuous.comp (continuous_fst.prodMk (hcl.comp continuous_snd)))
    (left_mem_Icc.mpr hs.le) (fun t ht x ↦ hL (t, _) ⟨ht, hmem x⟩)
    (fun t ht x ↦ (hnn _ (hsub (hmem x))).trans (hf.mono _ ht.1)) (hfs.comp hcl)
    (fun x ↦ hnn _ (hsub (hmem x))) (fun t ht x ↦ hf.mono _ ht.1)
    ((hint.mono_set hsub).congr_fun (fun x hx ↦ by simp only [hclamp x hx]) measurableSet_Icc)
    (by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with x hx hxI
      rw [hclamp x hxI]
      exact (hx (hsub hxI)).ne')
  have hφξ : ∀ t ∈ Icc s τ, φ t ≤ ξ := fun t ht ↦
    le_const_of_deriv_nonpos hφ (hφ₀.trans_le hx₀.2.le) (fun r hr hlt ↦ by
      rw [min_eq_right hlt.le, max_eq_right hx₀.2.le, hξ r hr]) ht
  have hφx₀ : ∀ t ∈ Icc s τ, x₀ ≤ φ t := fun t ht ↦
    const_le_of_deriv_nonneg hφ hφ₀.ge (fun r hr _ ↦
      (hnn _ (hsub (hmem _))).trans (hf.mono _ hr.1)) ht
  refine (arrivesFromBelow_iff hf.continuous).mpr ⟨s, hs, φ, hφ₀.trans_lt hx₀.2, ?_, fun t ht ↦ ?_⟩
  · refine le_antisymm (hφξ τ ⟨hs.le, le_rfl⟩) (not_lt.mp fun hcon ↦ ?_)
    have h := hφlt τ ⟨hs.le, le_rfl⟩ ξ ⟨hx₀.2.le, le_rfl⟩ hcon
    rw [intervalIntegral.integral_congr (g := fun x ↦ 1 / f s x) fun x hx ↦ by
      rw [uIcc_of_le hx₀.2.le] at hx
      simp only [hclamp x hx]] at h
    linarith
  · simpa only [hclamp _ ⟨hφx₀ t ht, hφξ t ht⟩] using hφ t ht

/-- **Proposition 3, part 2.** If a solution arrives at `(τ, ξ)` from below, then the climb to `ξ`
is finite at the time `τ`. -/
theorem ArrivesFromBelow.finiteClimb (hf : TimeMonotone f) (h : ArrivesFromBelow f τ ξ) :
    FiniteClimb f τ ξ := by
  obtain ⟨t₀, ht₀, φ, hφ₀, hφτ, hφ⟩ := (arrivesFromBelow_iff hf.continuous).mp h
  have hfτ := hf.continuous_level τ
  -- with `η > 0` added to the field at the time `τ`, the climb is faster than that of `φ`
  have hkey : ∀ η > 0, ∫⁻ x in Ioo (φ t₀) ξ, (ENNReal.ofReal (max (f τ x) 0 + η))⁻¹ ≤
      ENNReal.ofReal (τ - t₀) := by
    intro η hη
    have hk : ∀ x, 0 < max (f τ x) 0 + η := fun x ↦ by positivity
    have hkc : Continuous fun x ↦ 1 / (max (f τ x) 0 + η) :=
      continuous_const.div ((hfτ.max continuous_const).add continuous_const) fun x ↦ (hk x).ne'
    have hd : ∀ t ∈ Icc t₀ τ, HasDerivWithinAt
        (fun t ↦ (∫ x in φ t₀..φ t, 1 / (max (f τ x) 0 + η)) - t)
        (1 / (max (f τ (φ t)) 0 + η) * f t (φ t) - 1) (Icc t₀ τ) t := fun t ht ↦
      ((hkc.integral_hasStrictDerivAt _ _).hasDerivAt.comp_hasDerivWithinAt t (hφ t ht)).sub
        (hasDerivWithinAt_id t _)
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ τ)
      (fun t ht ↦ (hd t ht).continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) fun t ht ↦ by
        rw [sub_nonpos, one_div, inv_mul_le_one₀ (hk _)]
        linarith [hf.mono (φ t) (interior_subset ht).2, le_max_left (f τ (φ t)) 0]
    have hle := hanti (left_mem_Icc.mpr ht₀.le) (right_mem_Icc.mpr ht₀.le) ht₀.le
    simp only [intervalIntegral.integral_same, hφτ] at hle
    rw [intervalIntegral.integral_of_le hφ₀.le, integral_Ioc_eq_integral_Ioo] at hle
    calc ∫⁻ x in Ioo (φ t₀) ξ, (ENNReal.ofReal (max (f τ x) 0 + η))⁻¹
        = ∫⁻ x in Ioo (φ t₀) ξ, ENNReal.ofReal (1 / (max (f τ x) 0 + η)) :=
          lintegral_congr fun x ↦ by rw [one_div, ENNReal.ofReal_inv_of_pos (hk x)]
      _ = ENNReal.ofReal (∫ x in Ioo (φ t₀) ξ, 1 / (max (f τ x) 0 + η)) :=
          (ofReal_integral_eq_lintegral_ofReal
            ((hkc.integrableOn_Icc (a := φ t₀) (b := ξ)).mono_set Ioo_subset_Icc_self)
            (ae_of_all _ fun x ↦ (one_div_pos.mpr (hk x)).le)).symm
      _ ≤ ENNReal.ofReal (τ - t₀) := ENNReal.ofReal_le_ofReal (by linarith)
  -- let `η → 0`, by Fatou's lemma
  refine ⟨ξ - φ t₀, by linarith, lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := τ - t₀))⟩
  rw [sub_sub_cancel]
  have hlim (x : ℝ) : Tendsto (fun n : ℕ ↦ (ENNReal.ofReal (max (f τ x) 0 + 1 / ((n : ℝ) + 1)))⁻¹)
      atTop (𝓝 (ENNReal.ofReal (f τ x))⁻¹) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (max (f τ x) 0)
    simpa using (ENNReal.tendsto_ofReal h).inv
  calc ∫⁻ x in Ioo (φ t₀) ξ, (ENNReal.ofReal (f τ x))⁻¹
      = ∫⁻ x in Ioo (φ t₀) ξ,
          liminf (fun n : ℕ ↦ (ENNReal.ofReal (max (f τ x) 0 + 1 / ((n : ℝ) + 1)))⁻¹) atTop :=
        lintegral_congr fun x ↦ (hlim x).liminf_eq.symm
    _ ≤ liminf (fun n : ℕ ↦ ∫⁻ x in Ioo (φ t₀) ξ,
          (ENNReal.ofReal (max (f τ x) 0 + 1 / ((n : ℝ) + 1)))⁻¹) atTop :=
        lintegral_liminf_le fun n ↦
          ((hfτ.max continuous_const).add continuous_const).measurable.ennreal_ofReal.inv
    _ ≤ ENNReal.ofReal (τ - t₀) :=
        liminf_le_of_le (h := fun b hb ↦ by
          obtain ⟨n, hn⟩ := hb.exists
          exact hn.trans (hkey _ (by positivity)))

end finiteClimb

end TimeMonotoneODEs
