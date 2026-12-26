/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Further.ParabolaTest
public import TimeMonotoneODEs.Further.Starts

/-!
# Arrivals on a rough zero path

In the motivating example, `f t x = v + κ (θ t - x) + σ w x`, let `w` be a random path that is
rougher than a Brownian path, such as a fractional Brownian path with `H < 1 / 2`. Then almost
surely solutions arrive on the zero path in every interval of levels, for all parameters.

Mathlib has no fractional Brownian motion. So the theorem is about any random path with two
estimates, `RoughEstimates`: a theorem of Molchan, on how long the path stays above a level just
below its present value, and a bound on its oscillation. A fractional Brownian path has both; this
is cited, not proved here.

## Main statements

* `exists_newMinimum_rpow_le`: without probability: if almost every depth of a path is bad at only
  finitely many scales, then at some new minimum `ξ`, `w (ξ - u) - w ξ ≥ (u / 2) ^ γ` for small `u`.
* `ae_ae_eventually_notMem_badDepths`: for a path with the estimates, this holds almost surely.
* `ae_exists_arrivesFromBelow_of_rough`: solutions arrive in every interval of levels.
* `ae_not_arrivesFromBelow_of_rough`: but at a given level, almost surely none does.

## References

* `maths/f-random-arrivals.md`
-/

@[expose] public section

open Set Filter Topology MeasureTheory

open scoped ENNReal NNReal

namespace TimeMonotoneODEs

section path

variable {g : ℝ → ℝ} {x₀ a b u r γ : ℝ}

/-- The depths `g x₀ - g ξ` of the new minima `ξ ∈ (a, b]` of the path from `x₀` that are bad at the
scale `u`: some value before `ξ - u` is already within `r` of the minimum. -/
def badDepths (g : ℝ → ℝ) (x₀ a b u r : ℝ) : Set ℝ :=
  {d | ∃ ξ ∈ Ioc a b, g x₀ - g ξ = d ∧ (∀ y ∈ Icc x₀ ξ, g ξ ≤ g y) ∧
    ∃ y ∈ Icc x₀ (ξ - u), g y < g ξ + r}

/-- The bad depths from one cell of length `u` lie within `r` of each other. -/
theorem volume_badDepths_cell_le :
    volume (badDepths g x₀ a (a + u) u r) ≤ ENNReal.ofReal r := by
  have key {ξ ξ' y : ℝ} (hξ : ξ ∈ Ioc a (a + u)) (hmin : ∀ y ∈ Icc x₀ ξ, g ξ ≤ g y)
      (hξ' : ξ' ∈ Ioc a (a + u)) (hy : y ∈ Icc x₀ (ξ' - u)) (hlt : g y < g ξ' + r) :
      g ξ - g ξ' ≤ r := by
    linarith [hmin y ⟨hy.1, by linarith [hy.2, hξ'.2, hξ.1]⟩]
  refine (Real.volume_le_diam _).trans (Metric.ediam_le_of_forall_dist_le ?_)
  rintro _ ⟨ξ, hξ, rfl, hmin, y, hy, hlt⟩ _ ⟨ξ', hξ', rfl, hmin', y', hy', hlt'⟩
  rw [Real.dist_eq, abs_le]
  constructor
  · linarith [key hξ hmin hξ' hy' hlt']
  · linarith [key hξ' hmin' hξ hy hlt]

/-- Cut `(a, a + m u]` into cells of length `u`. -/
theorem volume_badDepths_le_sum (m : ℕ) :
    volume (badDepths g x₀ a (a + m * u) u r) ≤
      ∑ j ∈ Finset.range m, volume (badDepths g x₀ (a + j * u) (a + j * u + u) u r) := by
  induction m with
  | zero => simp [badDepths]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add_left ih _))
    rintro d ⟨ξ, hξ, h⟩
    rcases le_or_gt ξ (a + m * u) with hm | hm
    · exact Or.inl ⟨ξ, ⟨hξ.1, hm⟩, h⟩
    · refine Or.inr ⟨ξ, ⟨hm, hξ.2.trans_eq ?_⟩, h⟩
      push_cast
      ring

/-- If almost every depth is bad at only finitely many of the scales `2⁻ⁿ`, and the path falls after
`a` below its minimum over `[x₀, a]`, then it has a new minimum `ξ` in `(a, b]` with
`g (ξ - u) - g ξ ≥ (u / 2) ^ γ` for small `u`. -/
theorem exists_newMinimum_rpow_le (hg : Continuous g) (hγ : 0 < γ) (hx₀a : x₀ ≤ a) {z : ℝ}
    (hz : z ∈ Ioc a b) (hzlt : ∀ y ∈ Icc x₀ a, g z < g y)
    (hbad : ∀ᵐ d, ∀ᶠ n : ℕ in atTop,
      d ∉ badDepths g x₀ a b ((1 / 2) ^ n) (((1 / 2 : ℝ) ^ n) ^ γ)) :
    ∃ ξ ∈ Ioc a b, ∃ δ > 0, ∀ u ∈ Ioo 0 δ, (u / 2) ^ γ ≤ g (ξ - u) - g ξ := by
  obtain ⟨c, hc, hcmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hx₀a) hg.continuousOn
  -- a depth that the path first attains after `a`, and that is bad at finitely many scales
  have hne : volume (Ioo (g x₀ - g c) (g x₀ - g z)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith [hzlt c hc])).ne'
  obtain ⟨d, hd, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne (ae_restrict_of_ae hbad)
  have hcx₀ : g c ≤ g x₀ := hcmin (left_mem_Icc.mpr hx₀a)
  obtain ⟨ξ, hξ, hξd, hbelow⟩ := exists_first_reach (g := fun y ↦ g x₀ - g y) (a := x₀) (b := z)
    (z := d) (by fun_prop) (by linarith [hd.1]) hd.2.le (hx₀a.trans hz.1.le)
  have hmin : ∀ y ∈ Icc x₀ ξ, g ξ ≤ g y := fun y hy ↦ by linarith [hbelow y hy]
  have haξ : a < ξ := by
    by_contra! h
    have : g c ≤ g ξ := hcmin ⟨hξ.1.le, h⟩
    linarith [hd.1]
  have hξb : ξ ∈ Ioc a b := ⟨haξ, hξ.2.trans hz.2⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hgood
  refine ⟨ξ, hξb, min ((1 / 2) ^ N) (ξ - x₀), lt_min (by positivity) (by linarith [hξ.1]),
    fun u hu ↦ ?_⟩
  have hu₁ := hu.2.trans_le (min_le_left _ _)
  have hu₂ := hu.2.trans_le (min_le_right _ _)
  -- the scale `2⁻ⁿ` with `2⁻ⁿ < u ≤ 2 · 2⁻ⁿ`
  obtain ⟨n, hn₁, hn₂⟩ := exists_nat_pow_near_of_lt_one hu.1
    (hu₁.le.trans (pow_le_one₀ (by norm_num) (by norm_num))) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hNn : N ≤ n + 1 := by
    by_contra! h
    exact ((pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h.le).trans_lt
      hn₁ |>.trans hu₁).ne rfl
  have hu2 : u / 2 ≤ (1 / 2) ^ (n + 1) := by rw [pow_succ]; linarith
  have hy : ¬ g (ξ - u) < g ξ + ((1 / 2 : ℝ) ^ (n + 1)) ^ γ := fun hlt ↦
    hN (n + 1) hNn ⟨ξ, hξb, hξd, hmin, ξ - u, ⟨by linarith, by linarith⟩, hlt⟩
  have := Real.rpow_le_rpow (by linarith [hu.1]) hu2 hγ.le
  linarith [not_lt.mp hy]

/-- A solution arrives on the zero path at a level `ξ` at which, for some `γ < 1 / 2` and small `u`,
`w (ξ - u) - w ξ ≥ (u / 2) ^ γ`. -/
theorem ArrivesFromBelow.of_rpow_le {w : ℝ → ℝ} {v κ θ σ τ ξ δ : ℝ} (hw : Continuous w)
    (hκ : 0 < κ) (hθ : 0 < θ) (hσ : 0 < σ) (hγ : γ < 1 / 2)
    (hτ : v + κ * (θ * τ - ξ) + σ * w ξ = 0) (hδ : 0 < δ)
    (h : ∀ u ∈ Ioo 0 δ, (u / 2) ^ γ ≤ w (ξ - u) - w ξ) :
    ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * w x) τ ξ := by
  have hκθ := mul_pos hκ hθ
  obtain ⟨C, hC₀, hC⟩ : ∃ C > 0, 8 * (κ * θ) ≤ σ ^ 2 * C ^ 2 := by
    refine ⟨√(8 * (κ * θ)) / σ, by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  -- for small `u`, `C √u ≤ (u / 2) ^ γ`
  have hlim : Tendsto (fun u : ℝ ↦ C * √2 * (u / 2) ^ (1 / 2 - γ)) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun u : ℝ ↦ C * √2 * (u / 2) ^ (1 / 2 - γ)) 0 :=
      continuousAt_const.mul ((continuousAt_id.div_const 2).rpow_const
        (Or.inr (by linarith)))
    have h₀ := this.tendsto
    rw [zero_div, Real.zero_rpow (by linarith : 1 / 2 - γ ≠ 0), mul_zero] at h₀
    exact h₀.mono_left nhdsWithin_le_nhds
  obtain ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hlim.eventually (gt_mem_nhds one_pos))
  refine .of_sqrt_le hw hκ hθ hσ hC₀ hC hτ (lt_min hδ hη) fun u hu ↦ ?_
  have hu2 : 0 < u / 2 := by linarith [hu.1]
  refine le_trans ?_ (h u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩)
  have hone : C * √2 * (u / 2) ^ (1 / 2 - γ) < 1 := hsub ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩
  calc C * √u = C * √2 * (u / 2) ^ (1 / 2 - γ) * (u / 2) ^ γ := by
        rw [mul_assoc (C * √2), ← Real.rpow_add hu2, sub_add_cancel, ← Real.sqrt_eq_rpow,
          mul_assoc C, ← Real.sqrt_mul (by norm_num), mul_div_cancel₀ _ (by norm_num)]
    _ ≤ 1 * (u / 2) ^ γ := mul_le_mul_of_nonneg_right hone.le (Real.rpow_nonneg hu2.le _)
    _ = _ := one_mul _

end path

section random

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {H γ : ℝ}

/-- Two estimates for a random path `W` with exponent `H`, for a path on the levels `x ≥ 0`. They
hold for a fractional Brownian path with Hurst parameter `H`.

`stays_before` and `stays_after` are Molchan's theorem, scaled to a length `L`: with probability at
most of order `(δ / L ^ H) ^ p`, for every positive `p < (1 - H) / H`, the path stays above
`W x - δ` over the length `L` before `x`, or after it. `modulus`: except with probability of order
`u`, the path varies by at most `u ^ q` over a length `u`, for every `q < H`. -/
structure RoughEstimates (W : ℝ≥0 → Ω → ℝ) (H : ℝ) (P : Measure Ω) : Prop where
  continuous : ∀ᵐ ω ∂P, Continuous (W · ω)
  stays_before : ∀ p ∈ Ioo 0 ((1 - H) / H), ∃ K : ℝ, ∀ L > 0, ∀ x ≥ L, ∀ δ > 0,
    P {ω | ∀ s ∈ Icc 0 L, W x.toNNReal ω - δ ≤ W (x - s).toNNReal ω} ≤
      ENNReal.ofReal (K * (δ / L ^ H) ^ p)
  stays_after : ∀ p ∈ Ioo 0 ((1 - H) / H), ∃ K : ℝ, ∀ L > (0 : ℝ), ∀ x ≥ (0 : ℝ), ∀ δ > 0,
    P {ω | ∀ s ∈ Icc 0 L, W x.toNNReal ω - δ ≤ W (x + s).toNNReal ω} ≤
      ENNReal.ofReal (K * (δ / L ^ H) ^ p)
  modulus : ∀ q < H, ∃ K : ℝ, ∀ x ≥ (0 : ℝ), ∀ u ∈ Ioc (0 : ℝ) 1,
    P {ω | ∃ y ∈ Icc x (x + u), u ^ q < |W y.toNNReal ω - W x.toNNReal ω|} ≤
      ENNReal.ofReal (K * u)

/-- A cell of length `u`, at a distance of at least `h` from the start `x₀`, holds a new minimum
with probability of order `u ^ β`, for some `β > 1 - γ`. -/
theorem RoughEstimates.exists_newMinimum_le (hW : RoughEstimates W H P) (hH : 0 < H) (hHγ : H < γ)
    (hγ : γ < 1) : ∃ β > 1 - γ, ∀ h > 0, ∃ K ≥ 0, ∀ x₀ ≥ 0, ∀ a ≥ x₀ + h, ∀ u ∈ Ioc (0 : ℝ) 1,
      P {ω | ∃ ξ ∈ Ioc a (a + u), ∀ y ∈ Icc x₀ ξ, W ξ.toNNReal ω ≤ W y.toNNReal ω} ≤
        ENNReal.ofReal (K * u ^ β) := by
  -- exponents `p < (1 - H) / H` and `q < H` with `q p > 1 - γ`
  obtain ⟨p, hp, hpH⟩ := exists_between (div_lt_div_of_pos_right (by linarith : 1 - γ < 1 - H) hH)
  have hp₀ : 0 < p := (div_pos (by linarith) hH).trans hp
  obtain ⟨q, hq, hqH⟩ := exists_between (show (1 - γ) / p < H by
    rw [div_lt_iff₀ hp₀]; rwa [div_lt_iff₀ hH, mul_comm] at hp)
  have hq₀ : 0 < q := (div_pos (by linarith) hp₀).trans hq
  refine ⟨min (q * p) 1, lt_min ((div_lt_iff₀ hp₀).mp hq) (by linarith), fun h hh ↦ ?_⟩
  obtain ⟨K₀, hK₀⟩ := hW.stays_before p ⟨hp₀, hpH⟩
  obtain ⟨K₂, hK₂⟩ := hW.modulus q hqH
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = K₀ / (h ^ H) ^ p := ⟨_, rfl⟩
  refine ⟨|K₁| + |K₂|, by positivity, fun x₀ hx₀ a ha u hu ↦ ?_⟩
  have huq : 0 < u ^ q := Real.rpow_pos_of_pos hu.1 _
  have hle : ∀ e ≥ min (q * p) 1, u ^ e ≤ u ^ min (q * p) 1 := fun e he ↦
    Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2 he
  calc _ ≤ P ({ω | ∀ s ∈ Icc 0 h, W a.toNNReal ω - u ^ q ≤ W (a - s).toNNReal ω} ∪
        {ω | ∃ y ∈ Icc a (a + u), u ^ q < |W y.toNNReal ω - W a.toNNReal ω|}) := by
        refine measure_mono fun ω ⟨ξ, hξ, hmin⟩ ↦ or_iff_not_imp_right.mpr fun hmod s hs ↦ ?_
        have h₁ : |W ξ.toNNReal ω - W a.toNNReal ω| ≤ u ^ q :=
          not_lt.mp fun hlt ↦ hmod ⟨ξ, ⟨hξ.1.le, hξ.2⟩, hlt⟩
        linarith [(abs_le.mp h₁).1, hmin (a - s) ⟨by linarith [hs.2], by linarith [hs.1, hξ.1]⟩]
    _ ≤ ENNReal.ofReal (K₁ * (u ^ q) ^ p) + ENNReal.ofReal (K₂ * u) :=
        (measure_union_le _ _).trans (add_le_add ((hK₀ h hh a (by linarith) _ huq).trans_eq (by
          rw [hK₁, Real.div_rpow huq.le (by positivity)]; ring_nf)) (hK₂ a (by linarith) u hu))
    _ ≤ ENNReal.ofReal (|K₁| * u ^ min (q * p) 1) + ENNReal.ofReal (|K₂| * u ^ min (q * p) 1) := by
        refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
        · rw [← Real.rpow_mul hu.1.le]
          exact mul_le_mul (le_abs_self _) (hle _ (min_le_left _ _))
            (Real.rpow_nonneg hu.1.le _) (abs_nonneg _)
        · refine mul_le_mul (le_abs_self _) ?_ hu.1.le (abs_nonneg _)
          simpa using hle 1 (min_le_right _ _)
    _ = _ := by
        rw [← ENNReal.ofReal_add (by have := hu.1; positivity) (by have := hu.1; positivity),
          add_mul]

/-- Almost surely, almost every depth is bad at only finitely many of the scales `2⁻ⁿ`. The mean
number of cells of length `u` with a new minimum is of order `u ^ (β - 1)`, and each has bad depths
of total length at most `u ^ γ`; as `β + γ > 1`, the sum over the scales is finite. -/
theorem ae_ae_eventually_notMem_badDepths (hW : RoughEstimates W H P) (hH : 0 < H) (hHγ : H < γ)
    (hγ : γ < 1) {x₀ h : ℝ} (hx₀ : 0 ≤ x₀) (hh : 0 < h) (L : ℕ) :
    ∀ᵐ ω ∂P, ∀ᵐ d, ∀ᶠ n : ℕ in atTop, d ∉ badDepths (fun x ↦ W x.toNNReal ω) x₀ (x₀ + h)
      (x₀ + h + L) ((1 / 2) ^ n) (((1 / 2 : ℝ) ^ n) ^ γ) := by
  obtain ⟨β, hβ, hcell⟩ := hW.exists_newMinimum_le hH hHγ hγ
  obtain ⟨K, hK, hcell⟩ := hcell h hh
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℕ → Set Ω, ∀ n j, s n j = toMeasurable P {ω |
      ∃ ξ ∈ Ioc (x₀ + h + j * (1 / 2 : ℝ) ^ n) (x₀ + h + j * (1 / 2 : ℝ) ^ n + (1 / 2) ^ n),
        ∀ y ∈ Icc x₀ ξ, W ξ.toNNReal ω ≤ W y.toNNReal ω} := ⟨_, fun _ _ ↦ rfl⟩
  have hsm n j : MeasurableSet (s n j) := hs n j ▸ measurableSet_toMeasurable _ _
  have hu n : (1 / 2 : ℝ) ^ n ∈ Ioc (0 : ℝ) 1 :=
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  obtain ⟨F, hF⟩ : ∃ F : Ω → ℝ≥0∞, F = fun ω ↦ ∑' n : ℕ, ∑ j ∈ Finset.range (L * 2 ^ n),
      (s n j).indicator (fun _ ↦ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ γ)) ω := ⟨_, rfl⟩
  have hmeas n : Measurable fun ω ↦ ∑ j ∈ Finset.range (L * 2 ^ n),
      (s n j).indicator (fun _ ↦ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ γ)) ω :=
    Finset.measurable_fun_sum _ fun j _ ↦ measurable_const.indicator (hsm n j)
  have hFm : Measurable F := hF ▸ Measurable.tsum hmeas
  -- the mean of `F` is at most a geometric sum
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (1 / 2) ^ (β + γ - 1) := ⟨_, rfl⟩
  have hρ₀ : 0 ≤ ρ := hρ ▸ by positivity
  have hρ₁ : ρ < 1 := hρ ▸ Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hint : ∫⁻ ω, F ω ∂P ≠ ∞ := by
    have hterm (n : ℕ) : ∫⁻ ω, ∑ j ∈ Finset.range (L * 2 ^ n),
        (s n j).indicator (fun _ ↦ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ γ)) ω ∂P ≤
          ENNReal.ofReal (L * K * ρ ^ n) := by
      rw [lintegral_finsetSum _ fun j _ ↦ measurable_const.indicator (hsm n j)]
      calc _ ≤ ∑ j ∈ Finset.range (L * 2 ^ n), ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ γ) *
            ENNReal.ofReal (K * ((1 / 2 : ℝ) ^ n) ^ β) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [lintegral_indicator_const (hsm n j), hs, measure_toMeasurable]
            gcongr
            exact hcell x₀ hx₀ _ (le_add_of_nonneg_right (by positivity)) _ (hu n)
        _ = _ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h₁ : ρ ^ n = ((1 / 2 : ℝ) ^ n) ^ β * ((1 / 2 : ℝ) ^ n) ^ γ * 2 ^ n := by
              rw [hρ, Real.rpow_pow_comm (by norm_num), Real.rpow_sub (hu n).1,
                Real.rpow_add (hu n).1, Real.rpow_one, one_div, inv_pow, div_inv_eq_mul]
            rw [h₁]
            push_cast
            ring
    rw [hF, lintegral_tsum fun n ↦ (hmeas n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hterm)
    exact ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_left _).tsum_ofReal_ne_top
  filter_upwards [ae_lt_top hFm hint] with ω hω
  refine ae_eventually_notMem (ne_top_of_le_ne_top hω.ne ?_)
  rw [hF]
  refine tsum_le_tsum fun n ↦ ?_
  have hL : (L : ℝ) = (L * 2 ^ n : ℕ) * (1 / 2 : ℝ) ^ n := by
    push_cast
    rw [mul_assoc, ← mul_pow]
    norm_num
  rw [hL]
  refine (volume_badDepths_le_sum _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hj : ω ∈ s n j
  · rw [indicator_of_mem hj]
    exact volume_badDepths_cell_le
  · -- a cell without a new minimum has no bad depths
    have hemp : badDepths (fun x ↦ W x.toNNReal ω) x₀ (x₀ + h + j * (1 / 2 : ℝ) ^ n)
        (x₀ + h + j * (1 / 2 : ℝ) ^ n + (1 / 2) ^ n) ((1 / 2) ^ n) (((1 / 2 : ℝ) ^ n) ^ γ) = ∅ :=
      eq_empty_of_forall_notMem fun d ⟨ξ, hξ, _, hmin, _⟩ ↦
        hj (hs n j ▸ subset_toMeasurable _ _ ⟨ξ, hξ, hmin⟩)
    rw [hemp, measure_empty]
    exact zero_le

/-- Almost surely, the path goes below its value at `x` just after `x`. -/
theorem RoughEstimates.ae_exists_lt (hW : RoughEstimates W H P) (hH : 0 < H) (hH₁ : H < 1)
    {x L : ℝ} (hx : 0 ≤ x) (hL : 0 < L) :
    ∀ᵐ ω ∂P, ∃ s ∈ Icc 0 L, W (x + s).toNNReal ω < W x.toNNReal ω := by
  obtain ⟨p, hp, hpH⟩ := exists_between (div_pos (by linarith : 0 < 1 - H) hH)
  obtain ⟨K, hK⟩ := hW.stays_after p ⟨hp, hpH⟩
  have hzero : P {ω | ∀ s ∈ Icc 0 L, W x.toNNReal ω ≤ W (x + s).toNNReal ω} = 0 := by
    have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (K * (δ / L ^ H) ^ p)) (𝓝[>] 0) (𝓝 0) := by
      have h₁ : ContinuousAt (fun δ : ℝ ↦ K * (δ / L ^ H) ^ p) 0 :=
        continuousAt_const.mul ((continuousAt_id.div_const _).rpow_const (Or.inr hp.le))
      have h₂ := h₁.tendsto
      rw [zero_div, Real.zero_rpow hp.ne', mul_zero] at h₂
      simpa using (ENNReal.tendsto_ofReal h₂).mono_left nhdsWithin_le_nhds
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
    refine eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦ ?_
    refine (measure_mono fun ω hω ↦ ?_).trans (hK L hL x hx δ hδ)
    exact fun s hs ↦ (sub_le_self _ hδ.le).trans (hω s hs)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with ω hω
  by_contra! hcon
  exact hω hcon

/-- **Arrivals on a rough path.** Let `W` have the estimates `RoughEstimates` with `H < 1 / 2`.
Almost surely, in every interval of levels there is one at which a solution arrives on the zero path
from below, for all parameters. -/
theorem ae_exists_arrivesFromBelow_of_rough (hW : RoughEstimates W H P) (hH : 0 < H)
    (hH₂ : H < 1 / 2) {v κ θ σ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hσ : 0 < σ) :
    ∀ᵐ ω ∂P, ∀ x x' : ℝ, 0 ≤ x → x < x' → ∃ ξ ∈ Ioo x x', ∃ τ,
      v + κ * (θ * τ - ξ) + σ * W ξ.toNNReal ω = 0 ∧
        ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * W x.toNNReal ω) τ ξ := by
  obtain ⟨γ, hHγ, hγ⟩ := exists_between hH₂
  -- the two almost sure facts, for all rational starts and lengths
  have h₁ : ∀ᵐ ω ∂P, ∀ (x₀ h : ℚ) (L : ℕ), 0 ≤ x₀ → 0 < h → ∀ᵐ d, ∀ᶠ n : ℕ in atTop,
      d ∉ badDepths (fun x ↦ W x.toNNReal ω) x₀ (x₀ + h) (x₀ + h + L) ((1 / 2) ^ n)
        (((1 / 2 : ℝ) ^ n) ^ γ) := by
    simp only [ae_all_iff]
    exact fun x₀ h L hx₀ hh ↦ ae_ae_eventually_notMem_badDepths hW hH hHγ (by linarith)
      (by exact_mod_cast hx₀) (by exact_mod_cast hh) L
  have h₂ : ∀ᵐ ω ∂P, ∀ x₀ L : ℚ, 0 ≤ x₀ → 0 < L →
      ∃ s ∈ Icc (0 : ℝ) L, W (x₀ + s : ℝ).toNNReal ω < W (x₀ : ℝ).toNNReal ω := by
    simp only [ae_all_iff]
    exact fun x₀ L hx₀ hL ↦ hW.ae_exists_lt hH (by linarith) (by exact_mod_cast hx₀)
      (by exact_mod_cast hL)
  filter_upwards [hW.continuous, h₁, h₂] with ω hω h₁ h₂ x x' hx hxx'
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x ↦ W x.toNNReal ω := ⟨_, rfl⟩
  have hgc : Continuous g := hg ▸ hω.comp continuous_real_toNNReal
  obtain ⟨x₀, hx₀, hx₀'⟩ := exists_rat_btwn hxx'
  obtain ⟨L, hL, hL'⟩ := exists_rat_btwn (sub_pos.mpr hx₀')
  have hx₀₀ : (0 : ℚ) ≤ x₀ := by exact_mod_cast hx.trans hx₀.le
  -- the path falls below its start at `z`, and is above `g z` on some `[x₀, x₀ + h]`
  obtain ⟨s, hs, hlt⟩ := h₂ x₀ L hx₀₀ (by exact_mod_cast hL)
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = x₀ + s := ⟨_, rfl⟩
  have hzlt : g z < g x₀ := by rw [hg, hz]; exact hlt
  have hs₀ : 0 < s := hs.1.lt_of_ne fun h ↦ by simp [hz, ← h] at hzlt
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp
    (hgc.continuousAt.eventually (lt_mem_nhds hzlt))
  obtain ⟨h, hh₀, hh⟩ := exists_rat_btwn (lt_min hη hs₀)
  have hhη := hh.trans_le (min_le_left _ _)
  have hhs := hh.trans_le (min_le_right _ _)
  obtain ⟨N, hN⟩ := exists_nat_ge (z - (x₀ + h))
  have hbad := h₁ x₀ h N hx₀₀ (by exact_mod_cast hh₀)
  rw [← hg] at hbad
  have hbad' : ∀ᵐ d, ∀ᶠ n : ℕ in atTop,
      d ∉ badDepths g x₀ (x₀ + h) z ((1 / 2) ^ n) (((1 / 2 : ℝ) ^ n) ^ γ) :=
    hbad.mono fun d hd ↦ hd.mono fun n hn ⟨ξ, hξ, hrest⟩ ↦
      hn ⟨ξ, ⟨hξ.1, hξ.2.trans (by linarith)⟩, hrest⟩
  obtain ⟨ξ, hξ, δ, hδ, hpow⟩ := exists_newMinimum_rpow_le hgc (hH.trans hHγ)
    (by linarith : (x₀ : ℝ) ≤ x₀ + h) (z := z) (b := z) ⟨by linarith, le_rfl⟩
    (fun y hy ↦ hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])) hbad'
  have hτ : v + κ * (θ * ((κ * ξ - v - σ * g ξ) / (κ * θ)) - ξ) + σ * g ξ = 0 := by
    field_simp
    ring
  refine ⟨ξ, ⟨by linarith [hξ.1], by linarith [hξ.2, hs.2]⟩,
    (κ * ξ - v - σ * g ξ) / (κ * θ), ?_, ?_⟩
  · simpa only [hg] using hτ
  · have := ArrivesFromBelow.of_rpow_le hgc hκ hθ hσ hγ hτ hδ hpow
    simpa only [hg] using this

/-- At a given level `ξ > 0`, almost surely no solution arrives on the zero path. Otherwise, by
`ArrivesFromBelow.eventually_nonneg`, `W` would stay above `W ξ - κ δ / σ` over every small length
`δ` before `ξ`, which has a probability of order `δ ^ (p (1 - H))`. -/
theorem ae_not_arrivesFromBelow_of_rough (hW : RoughEstimates W H P) (hH : 0 < H) (hH₁ : H < 1)
    {v κ θ σ ξ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hσ : 0 < σ) (hξ : 0 < ξ) :
    ∀ᵐ ω ∂P, ∀ τ, v + κ * (θ * τ - ξ) + σ * W ξ.toNNReal ω = 0 →
      ¬ ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * W x.toNNReal ω) τ ξ := by
  obtain ⟨p, hp, hpH⟩ := exists_between (div_pos (by linarith : 0 < 1 - H) hH)
  obtain ⟨K, hK⟩ := hW.stays_before p ⟨hp, hpH⟩
  have hc : 0 < κ / σ := by positivity
  have hzero (d : ℚ) (hd : 0 < d) : P {ω | ∀ δ ∈ Ioo (0 : ℝ) d, ∀ s ∈ Icc 0 δ,
      W ξ.toNNReal ω - κ / σ * δ ≤ W (ξ - s).toNNReal ω} = 0 := by
    have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (K * (κ / σ * δ ^ (1 - H)) ^ p)) (𝓝[>] 0)
        (𝓝 0) := by
      have h₁ : ContinuousAt (fun δ : ℝ ↦ K * (κ / σ * δ ^ (1 - H)) ^ p) 0 :=
        continuousAt_const.mul ((continuousAt_const.mul (continuousAt_id.rpow_const
          (Or.inr (by linarith)))).rpow_const (Or.inr hp.le))
      have h₂ := h₁.tendsto
      rw [Real.zero_rpow (by linarith), mul_zero, Real.zero_rpow hp.ne', mul_zero] at h₂
      simpa using (ENNReal.tendsto_ofReal h₂).mono_left nhdsWithin_le_nhds
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
    filter_upwards [Ioo_mem_nhdsGT (lt_min hξ (by exact_mod_cast hd : (0 : ℝ) < d))] with δ hδ
    refine (measure_mono fun ω hω ↦ ?_).trans ((hK δ hδ.1 ξ (hδ.2.le.trans (min_le_left _ _))
      (κ / σ * δ) (mul_pos hc hδ.1)).trans_eq ?_)
    · exact hω δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩
    · rw [mul_div_assoc, Real.rpow_sub hδ.1, Real.rpow_one]
  have hall : ∀ᵐ ω ∂P, ∀ d : ℚ, 0 < d → ¬ ∀ δ ∈ Ioo (0 : ℝ) d, ∀ s ∈ Icc 0 δ,
      W ξ.toNNReal ω - κ / σ * δ ≤ W (ξ - s).toNNReal ω := by
    simp only [ae_all_iff]
    exact fun d hd ↦ measure_eq_zero_iff_ae_notMem.mp (hzero d hd)
  filter_upwards [hW.continuous, hall] with ω hω hall τ hτ harr
  have hf := timeMonotone_pathField (v := v) (σ := σ) (κ := κ) (θ := θ)
    (hω.comp continuous_real_toNNReal) (mul_pos hκ hθ)
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (harr.eventually_nonneg hf)
  obtain ⟨d, hd₀, hd⟩ := exists_rat_btwn (sub_pos.mpr (mem_Iio.mp hl))
  refine hall d (by exact_mod_cast hd₀) fun δ hδ s hs ↦ ?_
  rcases hs.1.eq_or_lt with rfl | hs₀
  · rw [sub_zero]
    linarith [mul_pos hc hδ.1]
  have h₁ : 0 ≤ v + κ * (θ * τ - (ξ - s)) + σ * W (ξ - s).toNNReal ω :=
    hsub ⟨by linarith [hδ.2, hs.2], by linarith⟩
  have h₂ : κ / σ * s ≤ κ / σ * δ := mul_le_mul_of_nonneg_left hs.2 hc.le
  have h₃ : 0 ≤ σ * (κ / σ * s + W (ξ - s).toNNReal ω - W ξ.toNNReal ω) := by
    have : σ * (κ / σ * s) = κ * s := by field_simp
    linarith
  linarith [nonneg_of_mul_nonneg_right h₃ hσ]

end random

end TimeMonotoneODEs
