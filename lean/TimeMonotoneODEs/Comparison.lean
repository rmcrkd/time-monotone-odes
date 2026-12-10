module

public import TimeMonotoneODEs.Basic

/-!
# Uniqueness within the bounds

Two solutions within the bounds agree wherever both are defined; the barrier need not be finite.
The proof is a comparison: a solution `φ` is compared with a time-advanced copy `t ↦ ψ (c t)` of
another solution `ψ`, where `c t = t + η (1 + (t - τ))` runs ahead of time and faster than it. At
the first time the copy falls below `φ`, either the copy is strictly faster there, or `f` vanishes
along the common level up to the copy's time; then the bounds keep `φ` at or below that level
while the copy, being non-decreasing, stays at or above it.
-/

@[expose] public section

open Set Filter Topology

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- A continuous function on `[a, b]` which is non-negative at `a` and negative at `b` has a
zero `r < b` after which it is negative at points arbitrarily close to `r`. -/
theorem exists_first_crossing {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Icc a b))
    (ha : 0 ≤ g a) (hb : g b < 0) (hab : a ≤ b) :
    ∃ r ∈ Ico a b, g r = 0 ∧ ∀ δ > 0, ∃ t ∈ Ioc r b, t < r + δ ∧ g t < 0 := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, ∀ t, t ∈ S ↔ (t ∈ Icc a b ∧ g t < 0) :=
    ⟨{t | t ∈ Icc a b ∧ g t < 0}, fun t ↦ Iff.rfl⟩
  have hSne : S.Nonempty := ⟨b, (hS b).mpr ⟨⟨hab, le_rfl⟩, hb⟩⟩
  have hSbdd : BddBelow S := ⟨a, fun t ht ↦ ((hS t).mp ht).1.1⟩
  have hra : a ≤ sInf S := le_csInf hSne fun t ht ↦ ((hS t).mp ht).1.1
  have hrb : sInf S ≤ b := csInf_le hSbdd ((hS b).mpr ⟨⟨hab, le_rfl⟩, hb⟩)
  -- `g ≤ 0` at the infimum, a limit of points where `g < 0`
  have h1 : g (sInf S) ≤ 0 := by
    have hcl : IsClosed (Icc a b ∩ g ⁻¹' Iic 0) :=
      hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hsub : S ⊆ Icc a b ∩ g ⁻¹' Iic 0 := fun t ht ↦
      ⟨((hS t).mp ht).1, le_of_lt ((hS t).mp ht).2⟩
    exact (closure_minimal hsub hcl (csInf_mem_closure hSne hSbdd)).2
  -- `0 ≤ g` at the infimum, since `0 ≤ g` before it
  have h2 : 0 ≤ g (sInf S) := by
    rcases eq_or_lt_of_le hra with h | h
    · rw [← h]; exact ha
    · have hcl : IsClosed (Icc a b ∩ g ⁻¹' Ici 0) :=
        hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hsub : Ico a (sInf S) ⊆ Icc a b ∩ g ⁻¹' Ici 0 := by
        intro t ht
        refine ⟨⟨ht.1, ht.2.le.trans hrb⟩, ?_⟩
        by_contra hneg
        have htS : t ∈ S := (hS t).mpr ⟨⟨ht.1, ht.2.le.trans hrb⟩, not_le.mp hneg⟩
        exact absurd (csInf_le hSbdd htS) (not_le.mpr ht.2)
      have hmem : sInf S ∈ closure (Ico a (sInf S)) := by
        rw [closure_Ico h.ne]; exact ⟨hra, le_rfl⟩
      exact (closure_minimal hsub hcl hmem).2
  have h0 : g (sInf S) = 0 := le_antisymm h1 h2
  have hrltb : sInf S < b := lt_of_le_of_ne hrb (fun h ↦ by rw [h] at h0; linarith)
  refine ⟨sInf S, ⟨hra, hrltb⟩, h0, fun δ hδ ↦ ?_⟩
  obtain ⟨t, ht, htδ⟩ := exists_lt_of_csInf_lt hSne (show sInf S < sInf S + δ by linarith)
  have hgt : g t < 0 := ((hS t).mp ht).2
  have hlt : sInf S < t :=
    lt_of_le_of_ne (csInf_le hSbdd ht) (fun h ↦ by rw [h] at h0; linarith)
  exact ⟨t, ⟨hlt, ((hS t).mp ht).1.2⟩, htδ, hgt⟩

/-- A solution within the bounds lies at or below any other solution within the bounds, wherever
both are defined. -/
theorem le_of_withinBounds (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ) {T₁ T₂ : ℝ}
    {φ ψ : ℝ → ℝ} (hφ : IsSolution f τ ξ T₁ φ) (bφ : WithinBounds f τ ξ T₁ φ)
    (hψ : IsSolution f τ ξ T₂ ψ) (bψ : WithinBounds f τ ξ T₂ ψ) {t₁ : ℝ}
    (ht₁ : t₁ ∈ Ico τ (min T₁ T₂)) : φ t₁ ≤ ψ t₁ := by
  by_contra hcon
  have hlt : ψ t₁ < φ t₁ := not_le.mp hcon
  have hτt₁ : τ ≤ t₁ := ht₁.1
  have ht₁T₁ : t₁ < T₁ := ht₁.2.trans_le (min_le_left _ _)
  have ht₁T₂ : t₁ < T₂ := ht₁.2.trans_le (min_le_right _ _)
  have cφ : ContinuousOn φ (Ico τ T₁) := fun t ht ↦ (hφ.deriv t ht).continuousWithinAt
  have cψ : ContinuousOn ψ (Ico τ T₂) := fun t ht ↦ (hψ.deriv t ht).continuousWithinAt
  have mψ : MonotoneOn ψ (Ico τ T₂) := monotoneOn_of_withinBounds hf h₀ hψ bψ
  -- `ψ < φ t₁` just after `t₁` as well
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((cψ t₁ ⟨hτt₁, ht₁T₂⟩).eventually (gt_mem_nhds hlt))
  -- the advance `η`: the copy's time at `t₁` stays within `ε` of `t₁` and before `T₂`
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 + (t₁ - τ) := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hD]; linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min ε (T₂ - t₁) := ⟨_, rfl⟩
  have hmpos : 0 < m := by rw [hm]; exact lt_min hε (by linarith)
  have hmε : m ≤ ε := by rw [hm]; exact min_le_left _ _
  have hmT : m ≤ T₂ - t₁ := by rw [hm]; exact min_le_right _ _
  obtain ⟨η, hηpos, hηD⟩ : ∃ η > 0, η * D < m := by
    refine ⟨m / (2 * D), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hmpos hDpos]
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, ∀ t, c t = t + η * (1 + (t - τ)) :=
    ⟨fun t ↦ t + η * (1 + (t - τ)), fun t ↦ rfl⟩
  have hc_gt : ∀ t, τ ≤ t → t < c t := by
    intro t ht
    rw [hc]
    nlinarith [mul_pos hηpos (show 0 < 1 + (t - τ) by linarith)]
  have hc_mono : ∀ s t, s ≤ t → c s ≤ c t := by
    intro s t hst
    rw [hc, hc]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 + (s - τ) ≤ 1 + (t - τ) by linarith) hηpos.le]
  have hcd : ∀ t, HasDerivAt c (1 + η) t := by
    intro t
    have h := ((hasDerivAt_id t).const_mul (1 + η)).add_const (η * (1 - τ))
    have hfun : c = fun y ↦ (1 + η) * id y + η * (1 - τ) := by
      funext y; rw [hc]; simp only [id]; ring
    rw [hfun]
    convert h using 1
    ring
  have hcc : Continuous c := continuous_iff_continuousAt.mpr fun t ↦ (hcd t).continuousAt
  have hct₁ : c t₁ < t₁ + m := by rw [hc, ← hD]; linarith
  have hcT₂ : c t₁ < T₂ := by linarith
  have hψc : ψ (c t₁) < φ t₁ := by
    have hmem : c t₁ ∈ Metric.ball t₁ ε ∩ Ico τ T₂ := by
      refine ⟨?_, ⟨by linarith [hc_gt t₁ hτt₁], hcT₂⟩⟩
      rw [Metric.mem_ball, Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [hc_gt t₁ hτt₁], by linarith⟩
    exact hball hmem
  have hmaps : ∀ t ∈ Icc τ t₁, c t ∈ Ico τ T₂ := fun t ht ↦
    ⟨ht.1.trans (hc_gt t ht.1).le, (hc_mono t t₁ ht.2).trans_lt hcT₂⟩
  have hsubφ : Icc τ t₁ ⊆ Ico τ T₁ := fun t ht ↦ ⟨ht.1, ht.2.trans_lt ht₁T₁⟩
  -- the copy minus `φ`: non-negative at `τ`, negative at `t₁`
  have hgc : ContinuousOn (fun t ↦ ψ (c t) - φ t) (Icc τ t₁) :=
    (cψ.comp hcc.continuousOn hmaps).sub (cφ.mono hsubφ)
  have hgτ : 0 ≤ ψ (c τ) - φ τ := by
    rw [hφ.init]
    linarith [(bψ (c τ) (hmaps τ ⟨le_rfl, hτt₁⟩)).1]
  have hgt₁ : ψ (c t₁) - φ t₁ < 0 := by linarith
  obtain ⟨r, hr, hgr, hclose⟩ := exists_first_crossing hgc hgτ hgt₁ hτt₁
  have hgr' : ψ (c r) = φ r := by
    have h : ψ (c r) - φ r = 0 := hgr
    linarith
  have hrT₁ : r ∈ Ico τ T₁ := ⟨hr.1, hr.2.trans ht₁T₁⟩
  have hcr : c r ∈ Ico τ T₂ := hmaps r ⟨hr.1, hr.2.le⟩
  have hx : ξ ≤ φ r := (bφ r hrT₁).1
  have hF0 : 0 ≤ f r (φ r) := nonneg_of_withinBounds hf h₀ bφ hrT₁
  have hmono : f r (φ r) ≤ f (c r) (φ r) := hf.mono (φ r) (hc_gt r hr.1).le
  -- the derivative of the difference at `r`, from the right
  have hφd : HasDerivWithinAt φ (f r (φ r)) (Icc r t₁) r :=
    (hφ.deriv r hrT₁).mono fun t ht ↦ ⟨hr.1.trans ht.1, ht.2.trans_lt ht₁T₁⟩
  have hψd : HasDerivWithinAt (ψ ∘ c) (f (c r) (ψ (c r)) * (1 + η)) (Icc r t₁) r :=
    (hψ.deriv (c r) hcr).comp r (hcd r).hasDerivWithinAt
      fun t ht ↦ hmaps t ⟨hr.1.trans ht.1, ht.2⟩
  have hgd : HasDerivWithinAt (fun t ↦ ψ (c t) - φ t)
      (f (c r) (ψ (c r)) * (1 + η) - f r (φ r)) (Icc r t₁) r := hψd.sub hφd
  rw [hgr'] at hgd
  rcases lt_or_ge 0 (f (c r) (φ r) * (1 + η) - f r (φ r)) with hd | hd
  · -- the copy is strictly faster at `r`: it is above `φ` just after `r`
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hgd).eventually (lt_mem_nhds hd)
    obtain ⟨ε', hε', hb'⟩ := Metric.mem_nhdsWithin_iff.mp hslope
    obtain ⟨t, ht, htδ, hgt⟩ := hclose ε' hε'
    have hmem : t ∈ Metric.ball r ε' ∩ (Icc r t₁ \ {r}) := by
      refine ⟨?_, ⟨⟨ht.1.le, ht.2⟩, ne_of_gt ht.1⟩⟩
      rw [Metric.mem_ball, Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [ht.1], by linarith⟩
    have hpos : 0 < slope (fun t ↦ ψ (c t) - φ t) r t := hb' hmem
    rw [slope_def_field] at hpos
    have hnum := mul_pos hpos (sub_pos.mpr ht.1)
    rw [div_mul_cancel₀ _ (sub_pos.mpr ht.1).ne'] at hnum
    have hnum' : 0 < (ψ (c t) - φ t) - (ψ (c r) - φ r) := hnum
    have hgt' : ψ (c t) - φ t < 0 := hgt
    linarith
  · -- otherwise `f` vanishes along the level `φ r` from `r` to the copy's time `c r`
    have hF1 : f (c r) (φ r) ≤ 0 := by
      by_contra h
      have hprod := mul_pos hηpos (not_le.mp h)
      nlinarith
    -- so the level `φ r` is a zero level at every time up to `c r`, and `φ` stays below it
    have hbar : ∀ s, s ≤ c r → φ r ∈ zeroLevels f ξ s := by
      intro s hs
      have h : f s (φ r) ≤ f (c r) (φ r) := hf.mono (φ r) hs
      exact ⟨hx, by linarith⟩
    obtain ⟨t, ht, htδ, hgt⟩ := hclose (c r - r) (by linarith [hc_gt r hr.1])
    have htT₁ : t ∈ Ico τ T₁ := ⟨hr.1.trans ht.1.le, ht.2.trans_lt ht₁T₁⟩
    have h1 : φ t ≤ φ r := (bφ t htT₁).2 _ (hbar t (by linarith))
    have h2 : ψ (c r) ≤ ψ (c t) :=
      mψ hcr (hmaps t ⟨hr.1.trans ht.1.le, ht.2⟩) (hc_mono r t ht.1.le)
    have hgt' : ψ (c t) - φ t < 0 := hgt
    linarith

/-- Uniqueness within the bounds: two solutions within the bounds agree wherever both are
defined. -/
theorem eqOn_of_withinBounds (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ) {T₁ T₂ : ℝ}
    {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsSolution f τ ξ T₁ φ₁) (b₁ : WithinBounds f τ ξ T₁ φ₁)
    (h₂ : IsSolution f τ ξ T₂ φ₂) (b₂ : WithinBounds f τ ξ T₂ φ₂) :
    EqOn φ₁ φ₂ (Ico τ (min T₁ T₂)) := fun _ ht ↦
  le_antisymm (le_of_withinBounds hf h₀ h₁ b₁ h₂ b₂ ht)
    (le_of_withinBounds hf h₀ h₂ b₂ h₁ b₁ (by rwa [min_comm]))

end TimeMonotoneODEs
