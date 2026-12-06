module

public import TimeMonotoneODEs.Basic

/-!
# The condition (Z)

(Z) is a condition on the zero path `ζ = zeroPath f`: at every level `x ≥ ξ` with `ζ x > τ`, the
value `ζ x` equals the essential upper limit of `ζ` at `x`, the upper limit as `y → x`, `y ≠ x`,
in which null sets of levels are ignored. Since `ζ` is upper semicontinuous, the essential upper
limit is always at most `ζ x`, so only `ζ x ≤ essLimsup ζ x` carries content
(`conditionZ_iff_le`). The consequence used for uniqueness is `ConditionZ.volume_pos`: for every
time `s` before `ζ x`, the levels near `x` at which `f s ·` is not positive have positive measure.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- The essential upper limit of `ζ` at `x`: the upper limit of `ζ y` as `y → x`, `y ≠ x`, in
which null sets of levels are ignored. -/
noncomputable def essLimsup (ζ : ℝ → EReal) (x : ℝ) : EReal :=
  limsup ζ (𝓝[≠] x ⊓ ae volume)

/-- The essential upper limit is the larger of the two one-sided ones. -/
theorem essLimsup_eq_sup (ζ : ℝ → EReal) (x : ℝ) :
    essLimsup ζ x = limsup ζ (𝓝[<] x ⊓ ae volume) ⊔ limsup ζ (𝓝[>] x ⊓ ae volume) := by
  rw [essLimsup, ← nhdsLT_sup_nhdsGT, inf_sup_right, limsup_sup_filter]

/-- (Z): at every level `x ≥ ξ` whose zero path is past `τ`, the zero path equals its essential
upper limit. -/
def ConditionZ (f : ℝ → ℝ → ℝ) (τ ξ : ℝ) : Prop :=
  ∀ x, ξ ≤ x → (τ : EReal) < zeroPath f x → zeroPath f x = essLimsup (zeroPath f) x

/-- The essential upper limit of an upper semicontinuous function is at most its value. -/
theorem essLimsup_le_of_upperSemicontinuous {ζ : ℝ → EReal} (hζ : UpperSemicontinuous ζ)
    (x : ℝ) : essLimsup ζ x ≤ ζ x :=
  (limsup_le_limsup_of_le (inf_le_left.trans nhdsWithin_le_nhds)).trans (hζ.limsup_le x)

/-- The zero path being upper semicontinuous, (Z) is the inequality `ζ x ≤ essLimsup ζ x`. -/
theorem conditionZ_iff_le (hf : InClass f τ ξ) :
    ConditionZ f τ ξ ↔ ∀ x, ξ ≤ x → (τ : EReal) < zeroPath f x →
      zeroPath f x ≤ essLimsup (zeroPath f) x :=
  forall₃_congr fun x _ _ => ⟨Eq.le, fun h => le_antisymm h
    (essLimsup_le_of_upperSemicontinuous (upperSemicontinuous_zeroPath hf) x)⟩

/-- Under (Z), at a level `x ≥ ξ` with `f t x ≤ 0` for a time `t > τ`, and for every earlier time
`s < t`, the levels near `x` at which `f s ·` is not positive have positive measure. -/
theorem ConditionZ.volume_pos (hZ : ConditionZ f τ ξ) (hf : InClass f τ ξ) {x s t : ℝ}
    (hx : ξ ≤ x) (hτt : τ < t) (hst : s < t) (ht : f t x ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    0 < volume {y | y ∈ Ioo (x - ε) (x + ε) ∧ f s y ≤ 0} := by
  have hζ : (t : EReal) ≤ zeroPath f x := (le_zeroPath_iff hf).mpr ht
  have hess : (s : EReal) < essLimsup (zeroPath f) x :=
    (EReal.coe_lt_coe_iff.mpr hst).trans_le
      (hζ.trans (hZ x hx ((EReal.coe_lt_coe_iff.mpr hτt).trans_le hζ)).le)
  -- frequently along `𝓝[≠] x ⊓ ae volume` the zero path exceeds `s`
  have hfreq : ∃ᶠ y in 𝓝[≠] x ⊓ ae volume, (s : EReal) < zeroPath f y :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) hess
  refine pos_iff_ne_zero.mpr fun h0 => hfreq ?_
  have h1 : ∀ᶠ y in 𝓝[≠] x, y ∈ Ioo (x - ε) (x + ε) :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  have h2 : ∀ᵐ y, y ∉ {y | y ∈ Ioo (x - ε) (x + ε) ∧ f s y ≤ 0} :=
    measure_eq_zero_iff_ae_notMem.mp h0
  filter_upwards [h1.filter_mono inf_le_left, h2.filter_mono inf_le_right] with y hy hy'
  exact not_lt.mpr ((zeroPath_lt_iff hf).mpr (not_le.mp fun h => hy' ⟨hy, h⟩)).le

end TimeMonotoneODEs
