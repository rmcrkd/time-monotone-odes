module

public import TimeMonotoneODEs.ConditionZ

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

section crossings

/-- A continuous function on `[a, b]` which is non-negative at `a` and negative at `b` has a
last zero `r < b`, after which it is negative. -/
theorem exists_last_crossing {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Icc a b))
    (ha : 0 ≤ g a) (hb : g b < 0) (hab : a ≤ b) :
    ∃ r ∈ Ico a b, g r = 0 ∧ ∀ t ∈ Ioc r b, g t < 0 := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, ∀ t, t ∈ S ↔ (t ∈ Icc a b ∧ 0 ≤ g t) :=
    ⟨{t | t ∈ Icc a b ∧ 0 ≤ g t}, fun t ↦ Iff.rfl⟩
  have hSne : S.Nonempty := ⟨a, (hS a).mpr ⟨⟨le_rfl, hab⟩, ha⟩⟩
  have hSbdd : BddAbove S := ⟨b, fun t ht ↦ ((hS t).mp ht).1.2⟩
  have hScl : IsClosed S := by
    have h : S = Icc a b ∩ g ⁻¹' Ici 0 := by ext t; exact hS t
    rw [h]; exact hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hrS : sSup S ∈ S := hScl.csSup_mem hSne hSbdd
  have hrI : sSup S ∈ Icc a b := ((hS _).mp hrS).1
  have h2 : 0 ≤ g (sSup S) := ((hS _).mp hrS).2
  have hrb : sSup S < b := lt_of_le_of_ne hrI.2 (fun h ↦ by rw [h] at h2; linarith)
  have hafter : ∀ t ∈ Ioc (sSup S) b, g t < 0 := by
    intro t ht
    by_contra hneg
    have htS : t ∈ S := (hS t).mpr ⟨⟨hrI.1.trans ht.1.le, ht.2⟩, not_lt.mp hneg⟩
    exact absurd (le_csSup hSbdd htS) (not_le.mpr ht.1)
  have h1 : g (sSup S) ≤ 0 := by
    have hcl : IsClosed (Icc a b ∩ g ⁻¹' Iic 0) :=
      hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hsub : Ioc (sSup S) b ⊆ Icc a b ∩ g ⁻¹' Iic 0 := fun t ht ↦
      ⟨⟨hrI.1.trans ht.1.le, ht.2⟩, (hafter t ht).le⟩
    have hmem : sSup S ∈ closure (Ioc (sSup S) b) := by
      rw [closure_Ioc hrb.ne]; exact ⟨le_rfl, hrb.le⟩
    exact (closure_minimal hsub hcl hmem).2
  exact ⟨sSup S, ⟨hrI.1, hrb⟩, le_antisymm h1 h2, hafter⟩

/-- A function with a negative derivative from the left at `u` exceeds its value at `u` just
before `u`. -/
theorem gt_left_of_deriv_neg {g : ℝ → ℝ} {d a u : ℝ} (hg : HasDerivWithinAt g d (Icc a u) u)
    (hd : d < 0) : ∃ ε > 0, ∀ t ∈ Ico a u, u - ε < t → g u < g t := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hg).eventually (gt_mem_nhds hd)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hslope
  refine ⟨ε, hε, fun t ht htε ↦ ?_⟩
  have hmem : t ∈ Metric.ball u ε ∩ (Icc a u \ {u}) := by
    refine ⟨?_, ⟨⟨ht.1, ht.2.le⟩, ne_of_lt ht.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith [ht.2]⟩
  have hneg : slope g u t < 0 := hball hmem
  rw [slope_def_field] at hneg
  have hnum := mul_pos_of_neg_of_neg hneg (sub_neg.mpr ht.2)
  rw [div_mul_cancel₀ _ (sub_neg.mpr ht.2).ne] at hnum
  linarith

/-- A continuous function on `[a, b]` which is below `z` at `a` and not below it at `b` first
reaches `z` at a time `u > a`, before which it stays below `z`. -/
theorem exists_first_reach {g : ℝ → ℝ} {a b z : ℝ} (hg : ContinuousOn g (Icc a b))
    (ha : g a < z) (hb : z ≤ g b) (hab : a ≤ b) :
    ∃ u ∈ Ioc a b, g u = z ∧ ∀ t ∈ Icc a u, g t ≤ z := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, ∀ t, t ∈ S ↔ (t ∈ Icc a b ∧ z ≤ g t) :=
    ⟨{t | t ∈ Icc a b ∧ z ≤ g t}, fun t ↦ Iff.rfl⟩
  have hSne : S.Nonempty := ⟨b, (hS b).mpr ⟨⟨hab, le_rfl⟩, hb⟩⟩
  have hSbdd : BddBelow S := ⟨a, fun t ht ↦ ((hS t).mp ht).1.1⟩
  have hScl : IsClosed S := by
    have h : S = Icc a b ∩ g ⁻¹' Ici z := by ext t; exact hS t
    rw [h]; exact hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have huS : sInf S ∈ S := hScl.csInf_mem hSne hSbdd
  have huI : sInf S ∈ Icc a b := ((hS _).mp huS).1
  have hzu : z ≤ g (sInf S) := ((hS _).mp huS).2
  have hau : a < sInf S := lt_of_le_of_ne huI.1 (fun h ↦ by rw [← h] at hzu; linarith)
  have hbefore : ∀ t ∈ Ico a (sInf S), g t < z := by
    intro t ht
    by_contra hneg
    have htS : t ∈ S := (hS t).mpr ⟨⟨ht.1, ht.2.le.trans huI.2⟩, not_lt.mp hneg⟩
    exact absurd (csInf_le hSbdd htS) (not_le.mpr ht.2)
  -- `g ≤ z` at the infimum, a limit of points where `g < z`
  have hle : g (sInf S) ≤ z := by
    have hcl : IsClosed (Icc a b ∩ g ⁻¹' Iic z) :=
      hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hsub : Ico a (sInf S) ⊆ Icc a b ∩ g ⁻¹' Iic z := fun t ht ↦
      ⟨⟨ht.1, ht.2.le.trans huI.2⟩, (hbefore t ht).le⟩
    have hmem : sInf S ∈ closure (Ico a (sInf S)) := by
      rw [closure_Ico hau.ne]; exact ⟨hau.le, le_rfl⟩
    exact (closure_minimal hsub hcl hmem).2
  refine ⟨sInf S, ⟨hau, huI.2⟩, le_antisymm hle hzu, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with h | h
  · rw [h]; exact hle
  · exact (hbefore t ⟨ht.1, h⟩).le

end crossings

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
