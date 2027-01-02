/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.ArrivalTest

/-!
# The parabola test

The field `f` is compared with `a (t - ζ x)`, and its zero path `ζ` with a parabola that has its top
at the point `(τ, ξ)`.

## Main statements

* `ArrivesFromBelow.of_parabola`: if `ζ` is behind the parabola `τ - √(8 (ξ - x) / a)`, a solution
  arrives at `(τ, ξ)` from below.
* `not_arrivesFromBelow_of_parabola`: if `ζ` is in front of a steeper parabola `τ - C √(ξ - x)`,
  with `C < √(8 / a)`, none does.
* `ArrivesFromBelow.of_sqrt_le`, `not_arrivesFromBelow_of_le_sqrt`,
  `not_arrivesFromBelow_of_holderOnWith`: the test for the field `v + κ (θ t - x) + σ w x`, with any
  continuous path `w`.

## References

* `maths/appendices/e-arrival-test.md`, Proposition 4
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ a δ : ℝ}

/-- The core of part 1, for the field in place of its zero path. -/
theorem ArrivesFromBelow.of_parabola_le (hf : TimeMonotone f) (ha : 0 < a) (hδ : 0 < δ)
    (hfa : ∀ x ∈ Ioo (ξ - δ) ξ, ∀ t ∈ Ioo (τ - δ) τ, τ - √(8 * (ξ - x) / a) ≤ t →
      a * (t - τ + √(8 * (ξ - x) / a)) ≤ f t x) : ArrivesFromBelow f τ ξ := by
  -- the lower solution is a steeper parabola, `ξ - a / 2 (τ - t) ^ 2`, over a short time `h`
  obtain ⟨h, hh, hhδ, hha⟩ : ∃ h > 0, h < δ ∧ a / 2 * h ^ 2 < δ := by
    have hc : Tendsto (fun h : ℝ ↦ a / 2 * h ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun h : ℝ ↦ a / 2 * h ^ 2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨h, h₁, h₂⟩ := ((hc.eventually (gt_mem_nhds hδ)).and (Ioo_mem_nhdsGT hδ)).exists
    exact ⟨h, h₂.1, h₂.2, h₁⟩
  have hd (t : ℝ) : HasDerivAt (fun t ↦ ξ - a / 2 * (τ - t) ^ 2) (a * (τ - t)) t := by
    have := ((((hasDerivAt_id t).const_sub τ).pow 2).const_mul (a / 2)).const_sub ξ
    convert! this using 1
    simp only [id]
    ring
  refine (arrivesFromBelow_iff_lowerSolution hf).mpr ⟨τ - h, by linarith,
    fun t ↦ ξ - a / 2 * (τ - t) ^ 2, ⟨exists_lipschitzOnWith (L := a * h)
      (fun t _ ↦ (hd t).hasDerivWithinAt) fun t ht ↦ ?_, ?_⟩, ?_, by simp⟩
  · rw [abs_of_nonneg (mul_nonneg ha.le (by linarith [ht.2]))]
    exact mul_le_mul_of_nonneg_left (by linarith [ht.1]) ha.le
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) τ)] with t htτ ht
    have htτ' : 0 < τ - t := sub_pos.mpr (lt_of_le_of_ne ht.2 htτ)
    rw [(hd t).deriv]
    have hsq : (τ - t) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ htτ'.le (by linarith [ht.1]) 2
    have hx : ξ - a / 2 * (τ - t) ^ 2 ∈ Ioo (ξ - δ) ξ :=
      ⟨by nlinarith, by linarith [show 0 < a / 2 * (τ - t) ^ 2 by positivity]⟩
    -- on the curve, the square root is `2 (τ - t)`
    have hfx := hfa _ hx t ⟨by linarith [ht.1], by linarith⟩
    rw [show 8 * (ξ - (ξ - a / 2 * (τ - t) ^ 2)) / a = (2 * (τ - t)) ^ 2 by field_simp; ring,
      Real.sqrt_sq (by linarith)] at hfx
    exact (le_of_eq (by ring)).trans (hfx (by linarith))
  · simp only [sub_sub_cancel]
    linarith [show 0 < a / 2 * h ^ 2 by positivity]

/-- **Proposition 4, the parabola test, part 1.** The conditions are for `x < ξ` and `t < τ` close
to `ξ` and `τ`. If `f t x ≥ a (t - ζ x)` where `t ≥ ζ x`, and the zero path is behind the parabola
`τ - √(8 (ξ - x) / a)`, then a solution arrives at `(τ, ξ)` from below. -/
theorem ArrivesFromBelow.of_parabola (hf : TimeMonotone f) (ha : 0 < a) (hδ : 0 < δ)
    (hfa : ∀ x ∈ Ioo (ξ - δ) ξ, ∀ t ∈ Ioo (τ - δ) τ, zeroPath f x ≤ t →
      (a : EReal) * (t - zeroPath f x) ≤ f t x)
    (hζ : ∀ x ∈ Ioo (ξ - δ) ξ, zeroPath f x ≤ (τ - √(8 * (ξ - x) / a) : ℝ)) :
    ArrivesFromBelow f τ ξ := by
  refine .of_parabola_le hf ha hδ fun x hx t ht hle ↦ ?_
  have h := (mul_le_mul_of_nonneg_left (EReal.sub_le_sub le_rfl (hζ x hx))
    (EReal.coe_nonneg.mpr ha.le)).trans (hfa x hx t ht
      ((hζ x hx).trans (EReal.coe_le_coe_iff.mpr hle)))
  rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff] at h
  linarith

/-- The core of part 2, for the field in place of its zero path. -/
theorem not_arrivesFromBelow_of_le_parabola (hf : TimeMonotone f) (ha : 0 < a) (hδ : 0 < δ)
    {C : ℝ} (hC : a * C ^ 2 < 8)
    (hfa : ∀ x ∈ Ioc (ξ - δ) ξ, ∀ t ∈ Ioo (τ - δ) τ, f t x ≤ a * (t - τ + C * √(ξ - x))) :
    ¬ ArrivesFromBelow f τ ξ := by
  intro harr
  obtain ⟨t₀, ht₀, φ, hφ₀, hφτ, hφ⟩ := (arrivesFromBelow_iff hf.continuous).mp harr
  have hcont : ContinuousOn φ (Icc t₀ τ) := fun t ht ↦ (hφ t ht).continuousWithinAt
  -- `φ` is below `ξ` before `τ`: at that level the field is negative
  have hneg : ∀ t < τ, f t ξ < 0 := fun t ht ↦ by
    obtain ⟨s, hs, hsτ⟩ := exists_between (max_lt ht (sub_lt_self τ hδ))
    have h := hfa ξ ⟨by linarith, le_rfl⟩ s ⟨(le_max_right _ _).trans_lt hs, hsτ⟩
    simp only [sub_self, Real.sqrt_zero, mul_zero, add_zero] at h
    exact ((hf.mono ξ ((le_max_left _ _).trans hs.le)).trans h).trans_lt
      (mul_neg_of_pos_of_neg ha (by linarith))
  have hφlt : ∀ t ∈ Ico t₀ τ, φ t < ξ := fun t ht ↦ by
    by_contra hcon
    have hle : ∀ s ∈ Icc t₀ t, HasDerivWithinAt φ (f s (φ s)) (Icc t₀ t) s := fun s hs ↦
      (hφ s ⟨hs.1, hs.2.trans ht.2.le⟩).mono (Icc_subset_Icc_right ht.2.le)
    obtain ⟨u, hu, huξ, -⟩ := exists_first_reach (fun s hs ↦ (hle s hs).continuousWithinAt)
      hφ₀ (not_lt.mp hcon) ht.1
    have := ArrivesFromBelow.nonneg hf ((arrivesFromBelow_iff hf.continuous).mpr
      ⟨t₀, hu.1, φ, hφ₀, huξ, fun s hs ↦
        (hle s ⟨hs.1, hs.2.trans hu.2⟩).mono (Icc_subset_Icc_right hu.2)⟩)
    exact absurd this (not_le.mpr (hneg u (hu.2.trans_lt ht.2)))
  -- from some time `t₁` on, the solution is where the condition holds
  obtain ⟨t₁, ht₁, hnear⟩ : ∃ t₁ ∈ Ioo t₀ τ, ∀ t ∈ Ico t₁ τ, τ - δ < t ∧ ξ - δ < φ t := by
    have hev : ∀ᶠ t in 𝓝[<] τ, ξ - δ < φ t :=
      (((hφ τ ⟨ht₀.le, le_rfl⟩).continuousWithinAt.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE ht₀)).mono Iio_subset_Iic_self).eventually
          (lt_mem_nhds (by linarith))
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
    obtain ⟨t₁, h₁, h₂⟩ := exists_between (max_lt (max_lt hl ht₀) (sub_lt_self τ hδ))
    have h₃ := (le_max_left _ _).trans_lt h₁
    refine ⟨t₁, ⟨(le_max_right _ _).trans_lt h₃, h₂⟩, fun t ht ↦
      ⟨((le_max_right _ _).trans_lt h₁).trans_le ht.1,
        hsub ⟨((le_max_left _ _).trans_lt h₃).trans_le ht.1, ht.2⟩⟩⟩
  have hd : ∀ t ∈ Ico t₁ τ, HasDerivAt φ (f t (φ t)) t := fun t ht ↦
    (hφ t ⟨ht₁.1.le.trans ht.1, ht.2.le⟩).hasDerivAt
      (Icc_mem_nhds (ht₁.1.trans_le ht.1) ht.2)
  have hfφ : ∀ t ∈ Ico t₁ τ, f t (φ t) ≤ a * (t - τ + C * √(ξ - φ t)) := fun t ht ↦
    hfa _ ⟨(hnear t ht).2, (hφlt t ⟨ht₁.1.le.trans ht.1, ht.2⟩).le⟩ t ⟨(hnear t ht).1, ht.2⟩
  have hu : ∀ t ∈ Ico t₁ τ, 0 < ξ - φ t := fun t ht ↦
    sub_pos.mpr (hφlt t ⟨ht₁.1.le.trans ht.1, ht.2⟩)
  -- first, `√(ξ - φ t) ≤ a C / 2 (τ - t)`
  have hupper : ∀ t ∈ Ico t₁ τ, √(ξ - φ t) ≤ a * C / 2 * (τ - t) := by
    intro t ht
    have hsub : Icc t τ ⊆ Icc t₀ τ := Icc_subset_Icc_left (ht₁.1.le.trans ht.1)
    have hmono : MonotoneOn (fun s ↦ √(ξ - φ s) - a * C / 2 * (τ - s)) (Icc t τ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t τ)
        ((continuousOn_const.sub (hcont.mono hsub)).sqrt.sub (by fun_prop)) ?_ ?_ <;>
      · rw [interior_Icc]
        intro s hs
        have hs' : s ∈ Ico t₁ τ := ⟨ht.1.trans hs.1.le, hs.2⟩
        have hds := (((hd s hs').const_sub ξ).sqrt (hu s hs').ne').sub
          (((hasDerivAt_id s).const_sub τ).const_mul (a * C / 2))
        first
        | exact hds.differentiableAt.differentiableWithinAt
        | have hsq : 0 < √(ξ - φ s) := Real.sqrt_pos.mpr (hu s hs')
          have h1 : f s (φ s) ≤ a * C * √(ξ - φ s) := by
            nlinarith [hfφ s hs', mul_pos ha (sub_pos.mpr hs.2)]
          refine (hds.deriv).symm ▸ ?_
          have h2 : f s (φ s) / (2 * √(ξ - φ s)) ≤ a * C / 2 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          rw [neg_div]
          linarith
    have := hmono (left_mem_Icc.mpr ht.2.le) (right_mem_Icc.mpr ht.2.le) ht.2.le
    simp only [hφτ, sub_self, Real.sqrt_zero, mul_zero] at this
    linarith
  -- second, `(ξ - φ t) / (τ - t) ^ 2` grows at least like `- c log (τ - t)`
  obtain ⟨c, hc, hc₀⟩ : ∃ c, c = a * (1 - a * C ^ 2 / 8) ∧ 0 < c :=
    ⟨_, rfl, mul_pos ha (by linarith)⟩
  have hlower : MonotoneOn (fun s ↦ (ξ - φ s) / (τ - s) ^ 2 + c * Real.log (τ - s))
      (Ico t₁ τ) := by
    have hds : ∀ s ∈ Ico t₁ τ, HasDerivAt
        (fun s ↦ (ξ - φ s) / (τ - s) ^ 2 + c * Real.log (τ - s))
        ((-f s (φ s) * (τ - s) ^ 2 - (ξ - φ s) * (2 * (τ - s) * -1)) / ((τ - s) ^ 2) ^ 2 +
          c * (-1 / (τ - s))) s := fun s hs ↦ by
      have hτs : τ - s ≠ 0 := (sub_pos.mpr hs.2).ne'
      have h1 := (hasDerivAt_id s).const_sub τ
      have h2 := (((hd s hs).const_sub ξ).div (h1.pow 2) (pow_ne_zero 2 hτs)).add
        ((h1.log hτs).const_mul c)
      convert! h2 using 1
      simp
    refine monotoneOn_of_deriv_nonneg (convex_Ico t₁ τ)
      (fun s hs ↦ (hds s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hds s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs := interior_subset hs
    rw [(hds s hs).deriv]
    obtain ⟨r, hr⟩ : ∃ r, r = τ - s := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, p = √(ξ - φ s) := ⟨_, rfl⟩
    have hr₀ : 0 < r := hr ▸ sub_pos.mpr hs.2
    have hp2 : ξ - φ s = p ^ 2 := by rw [hp, Real.sq_sqrt (hu s hs).le]
    have hF : f s (φ s) ≤ a * (C * p - r) := by
      have := hfφ s hs
      rw [← hp] at this
      rw [hr]
      linarith
    rw [← hr, hp2]
    have hpos : c * r ^ 2 ≤ -f s (φ s) * r + 2 * p ^ 2 := by
      have := mul_le_mul_of_nonneg_right hF hr₀.le
      rw [hc]
      nlinarith [sq_nonneg (p - a * C * r / 4)]
    have : (-f s (φ s) * r ^ 2 - p ^ 2 * (2 * r * -1)) / (r ^ 2) ^ 2 + c * (-1 / r) =
        (-f s (φ s) * r + 2 * p ^ 2 - c * r ^ 2) / r ^ 3 := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (by linarith) (by positivity)
  -- the first bound is constant and the second is unbounded
  have hlog : Tendsto (fun t ↦ (ξ - φ t₁) / (τ - t₁) ^ 2 + c * Real.log (τ - t₁) -
      c * Real.log (τ - t)) (𝓝[<] τ) atTop := by
    have h1 : Tendsto (fun t ↦ τ - t) (𝓝[<] τ) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun t ht ↦
        sub_pos.mpr ht⟩
      have : Continuous fun t : ℝ ↦ τ - t := by fun_prop
      simpa using (this.tendsto τ).mono_left nhdsWithin_le_nhds
    have h2 := (Real.tendsto_log_nhdsGT_zero.comp h1).const_mul_atBot hc₀
    simpa only [sub_eq_add_neg, Function.comp_def] using
      tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp h2)
  obtain ⟨t, ht, htI⟩ := ((hlog.eventually (eventually_gt_atTop ((a * C / 2) ^ 2))).and
    (Ioo_mem_nhdsLT ht₁.2)).exists
  have htI' : t ∈ Ico t₁ τ := ⟨htI.1.le, htI.2⟩
  have h1 := hlower ⟨le_rfl, ht₁.2⟩ htI' htI.1.le
  have hτt : 0 < τ - t := sub_pos.mpr htI.2
  have h2 : (ξ - φ t) / (τ - t) ^ 2 ≤ (a * C / 2) ^ 2 := by
    rw [div_le_iff₀ (by positivity), ← mul_pow, ← Real.sq_sqrt (hu t htI').le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hupper t htI') 2
  simp only at h1
  linarith

/-- **Proposition 4, the parabola test, part 2.** The conditions are for `x < ξ` and `t < τ` close
to `ξ` and `τ`. Let `ζ ξ = τ`. If `f t x ≤ a (t - ζ x)`, also at `x = ξ`, and the zero path is in
front of a parabola `τ - C √(ξ - x)` with `C < √(8 / a)`, then no solution arrives at `(τ, ξ)` from
below. -/
theorem not_arrivesFromBelow_of_parabola (hf : TimeMonotone f) (ha : 0 < a) (hδ : 0 < δ)
    (hξ : zeroPath f ξ = τ) {C : ℝ} (hC : C < √(8 / a))
    (hfa : ∀ x ∈ Ioc (ξ - δ) ξ, ∀ t ∈ Ioo (τ - δ) τ, (f t x : EReal) ≤ a * (t - zeroPath f x))
    (hζ : ∀ x ∈ Ioo (ξ - δ) ξ, ((τ - C * √(ξ - x) : ℝ) : EReal) ≤ zeroPath f x) :
    ¬ ArrivesFromBelow f τ ξ := by
  -- a larger constant only weakens the condition, so it may be positive
  obtain ⟨C', hC', hC'8⟩ := exists_between (max_lt hC (Real.sqrt_pos.mpr (by positivity)))
  have hC'₀ : 0 < C' := (le_max_right _ _).trans_lt hC'
  refine not_arrivesFromBelow_of_le_parabola (C := C') hf ha hδ ?_ fun x hx t ht ↦ ?_
  · have := (Real.lt_sqrt hC'₀.le).mp hC'8
    rwa [lt_div_iff₀ ha, mul_comm] at this
  have hle : ((τ - C' * √(ξ - x) : ℝ) : EReal) ≤ zeroPath f x := by
    rcases eq_or_lt_of_le hx.2 with rfl | h
    · simp [hξ]
    · refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (hζ x ⟨hx.1, h⟩)
      linarith [mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hC'.le)
        (Real.sqrt_nonneg (ξ - x))]
  have h := (hfa x hx t ht).trans (mul_le_mul_of_nonneg_left (EReal.sub_le_sub le_rfl hle)
    (EReal.coe_nonneg.mpr ha.le))
  rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff] at h
  linarith

section path

/-! ### The motivating example

The field `v + κ (θ t - x) + σ w x`, for any continuous path `w`. -/

variable {v κ θ σ C : ℝ} {w : ℝ → ℝ}

theorem timeMonotone_pathField (hw : Continuous w) (hκθ : 0 < κ * θ) :
    TimeMonotone fun t x ↦ v + κ * (θ * t - x) + σ * w x :=
  ⟨by unfold Function.uncurry; fun_prop, fun s t hst x ↦ by
    linarith [mul_le_mul_of_nonneg_left hst hκθ.le]⟩

/-- A solution arrives at a point `(τ, ξ)` of the zero path if `w (ξ - u) - w ξ ≥ C √u` for small
`u > 0`, with `σ² C² ≥ 8 κ θ`. -/
theorem ArrivesFromBelow.of_sqrt_le (hw : Continuous w) (hκ : 0 < κ) (hθ : 0 < θ) (hσ : 0 < σ)
    (hC₀ : 0 < C) (hC : 8 * (κ * θ) ≤ σ ^ 2 * C ^ 2) (hτ : v + κ * (θ * τ - ξ) + σ * w ξ = 0)
    (hδ : 0 < δ) (h : ∀ u ∈ Ioo 0 δ, C * √u ≤ w (ξ - u) - w ξ) :
    ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * w x) τ ξ := by
  have hκθ := mul_pos hκ hθ
  refine .of_parabola_le (timeMonotone_pathField hw hκθ) hκθ hδ fun x hx t _ _ ↦ ?_
  have hu := h (ξ - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [sub_sub_cancel] at hu
  have hsq : κ * θ * √(8 * (ξ - x) / (κ * θ)) ≤ σ * C * √(ξ - x) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hx' : 0 ≤ ξ - x := by linarith [hx.2]
    rw [mul_pow (κ * θ), mul_pow (σ * C), Real.sq_sqrt (by positivity), Real.sq_sqrt hx',
      mul_pow σ]
    calc (κ * θ) ^ 2 * (8 * (ξ - x) / (κ * θ)) = 8 * (κ * θ) * (ξ - x) := by field_simp
      _ ≤ σ ^ 2 * C ^ 2 * (ξ - x) := mul_le_mul_of_nonneg_right hC hx'
  linarith [mul_le_mul_of_nonneg_left hu hσ.le, mul_pos hκ (sub_pos.mpr hx.2)]

/-- No solution arrives at a point `(τ, ξ)` of the zero path if `w (ξ - u) - w ξ ≤ C √u` for small
`u > 0`, with `σ² C² < 8 κ θ`. -/
theorem not_arrivesFromBelow_of_le_sqrt (hw : Continuous w) (hκ : 0 < κ) (hθ : 0 < θ)
    (hσ : 0 < σ) (hC₀ : 0 < C) (hC : σ ^ 2 * C ^ 2 < 8 * (κ * θ))
    (hτ : v + κ * (θ * τ - ξ) + σ * w ξ = 0) (hδ : 0 < δ)
    (h : ∀ u ∈ Ioo 0 δ, w (ξ - u) - w ξ ≤ C * √u) :
    ¬ ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * w x) τ ξ := by
  have hκθ := mul_pos hκ hθ
  -- a slightly larger constant `D` absorbs the term `- κ x`
  obtain ⟨D, hCD, hD⟩ : ∃ D, σ * C < κ * θ * D ∧ κ * θ * D ^ 2 < 8 := by
    obtain ⟨D, h₁, h₂⟩ := exists_between (show σ * C / (κ * θ) < √(8 / (κ * θ)) by
      rw [Real.lt_sqrt (by positivity), div_pow, div_lt_div_iff₀ (by positivity) hκθ]
      nlinarith)
    have hD₀ : 0 ≤ D := (div_nonneg (by positivity) hκθ.le).trans h₁.le
    refine ⟨D, by rwa [div_lt_iff₀' hκθ] at h₁, ?_⟩
    rwa [Real.lt_sqrt hD₀, lt_div_iff₀' hκθ] at h₂
  obtain ⟨d, hd⟩ : ∃ d, d = (κ * θ * D - σ * C) / κ := ⟨_, rfl⟩
  have hd₀ : 0 < d := hd ▸ div_pos (sub_pos.mpr hCD) hκ
  refine not_arrivesFromBelow_of_le_parabola (timeMonotone_pathField hw hκθ) hκθ
    (lt_min hδ (sq_pos_of_pos hd₀)) hD fun x hx t _ ↦ ?_
  rcases eq_or_lt_of_le hx.2 with rfl | hxξ
  · simp only [sub_self, Real.sqrt_zero]
    linarith
  have hx₀ : 0 < ξ - x := sub_pos.mpr hxξ
  have hu := h (ξ - x) ⟨hx₀, by linarith [hx.1, min_le_left δ (d ^ 2)]⟩
  rw [sub_sub_cancel] at hu
  have hroot : √(ξ - x) ≤ d := Real.sqrt_le_iff.mpr
    ⟨hd₀.le, by linarith [hx.1, min_le_right δ (d ^ 2)]⟩
  have hlin : κ * (ξ - x) ≤ (κ * θ * D - σ * C) * √(ξ - x) := by
    calc κ * (ξ - x) = κ * √(ξ - x) * √(ξ - x) := by rw [mul_assoc, Real.mul_self_sqrt hx₀.le]
      _ ≤ κ * d * √(ξ - x) := by gcongr
      _ = _ := by rw [hd]; field_simp
  linarith [mul_le_mul_of_nonneg_left hu hσ.le]

/-- Paths smoother than a Brownian one: if `w` is Hölder continuous just below the level `ξ`, with
an exponent above `1 / 2`, no solution arrives at the point `(τ, ξ)` of the zero path. -/
theorem not_arrivesFromBelow_of_holderOnWith (hw : Continuous w) (hκ : 0 < κ) (hθ : 0 < θ)
    (hσ : 0 < σ) (hτ : v + κ * (θ * τ - ξ) + σ * w ξ = 0) (hδ : 0 < δ) {K r : NNReal}
    (hr : 1 / 2 < r) (h : HolderOnWith K r w (Icc (ξ - δ) ξ)) :
    ¬ ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * w x) τ ξ := by
  have hr' : (0 : ℝ) < r - 1 / 2 := sub_pos.mpr (by exact_mod_cast hr)
  -- for small `u`, `K u ^ r ≤ C √u`, for any `C > 0`
  obtain ⟨C, hC₀, hC⟩ : ∃ C > 0, σ ^ 2 * C ^ 2 < 8 * (κ * θ) := by
    refine ⟨√(κ * θ) / σ, by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
    linarith [mul_pos hκ hθ]
  have hlim : Tendsto (fun u : ℝ ↦ K * u ^ ((r : ℝ) - 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 _ (Or.inr hr'.le)).tendsto.const_mul (K : ℝ))
    rw [Real.zero_rpow hr'.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hlim.eventually (gt_mem_nhds hC₀))
  refine not_arrivesFromBelow_of_le_sqrt hw hκ hθ hσ hC₀ hC hτ (lt_min hδ hη) fun u hu ↦ ?_
  have hu₁ : u < δ := hu.2.trans_le (min_le_left _ _)
  have hdist := h.dist_le ⟨by linarith, by linarith [hu.1]⟩ (right_mem_Icc.mpr (by linarith))
    (x := ξ - u)
  rw [Real.dist_eq, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hu.1] at hdist
  refine (le_abs_self _).trans (hdist.trans ?_)
  rw [show (r : ℝ) = (r - 1 / 2) + 1 / 2 by ring, Real.rpow_add hu.1, ← mul_assoc,
    ← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_right
    (le_of_lt (hsub ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩)) (Real.sqrt_nonneg u)

end path

end TimeMonotoneODEs
