/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.ParabolaTest
public import TimeMonotoneODEs.Appendices.RandomArrivals.SelfSimilarGaussian
public import TimeMonotoneODEs.Appendices.Starts

/-!
# Arrivals on rougher and smoother zero paths

In the motivating example, `f t x = v + κ (θ t - x) + σ w x`, let `w` be a self-similar Gaussian
path with exponent `H`, such as a fractional Brownian path. If `H < 1 / 2`, then almost surely
solutions arrive on the zero path in every interval of levels, for all parameters; if `H > 1 / 2`,
at no level.

## Main statements

* `exists_newMinimum_rpow_le`: without probability: if almost every depth of a path is bad at only
  finitely many scales, then at some new minimum `ξ`, `w (ξ - u) - w ξ ≥ (u / 2) ^ γ` for small `u`.
* `ae_ae_eventually_notMem_badDepths`: for a self-similar Gaussian path, this holds almost surely.
* `SelfSimilarGaussian.ae_exists_arrivesFromBelow`: for `H < 1 / 2`, solutions arrive in every
  interval of levels.
* `SelfSimilarGaussian.ae_not_arrivesFromBelow`: but at a given level, almost surely none does.
* `not_arrivesFromBelow_of_forall_abs_sub_le`, `SelfSimilarGaussian.ae_forall_not_arrivesFromBelow`:
  on a smoother path, and so for `H > 1 / 2`, solutions arrive at no level.

## References

* `maths/appendices/f-random-arrivals.md`
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory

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

theorem sum_range_mul_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m n : ℕ) :
    ∑ j ∈ Finset.range (n * m), f j =
      ∑ r ∈ Finset.range m, ∑ k ∈ Finset.range n, f (r + k * m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_range_succ, add_comm (n * m)]

/-- Random sets `D n` whose measures are, for large `n`, at most `G n`, where the means of the `G n`
have a finite sum: almost surely, almost every point is in finitely many of them. -/
theorem ae_ae_eventually_notMem_of_tsum {D : ℕ → Ω → Set ℝ} {G : ℕ → Ω → ℝ≥0∞}
    (hG : ∀ n, Measurable (G n)) (hsum : ∑' n, ∫⁻ ω, G n ω ∂P ≠ ∞)
    (hD : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, volume (D n ω) ≤ G n ω) :
    ∀ᵐ ω ∂P, ∀ᵐ d, ∀ᶠ n in atTop, d ∉ D n ω := by
  rw [← lintegral_tsum fun n ↦ (hG n).aemeasurable] at hsum
  filter_upwards [ae_lt_top (Measurable.tsum hG) hsum, hD] with ω hω hDω
  obtain ⟨N, hN⟩ := eventually_atTop.mp hDω
  have h := ae_eventually_notMem (μ := volume) (s := fun n ↦ D (n + N) ω)
    (ne_top_of_le_ne_top hω.ne ((tsum_le_tsum fun n ↦ hN (n + N) (by lia)).trans
      (tsum_comp_le_tsum_of_injective (add_left_injective N) fun n ↦ G n ω)))
  filter_upwards [h] with d hd
  obtain ⟨K, hK⟩ := eventually_atTop.mp hd
  refine eventually_atTop.mpr ⟨K + N, fun n hn ↦ ?_⟩
  have := hK (n - N) (by lia)
  rwa [Nat.sub_add_cancel (by lia)] at this

/-- Cut the levels above `x₀` into cells of length `u`. The mean number of the cells `j < N M` at
which the path is at most `(M u) ^ H` above its minimum so far is of order
`M (R / (M u)) ^ (H + δ)`: the estimate `sum_measure_le_rpow` for each of the `M` grids of step
`M u`. -/
theorem SelfSimilarGaussian.sum_cells_le (hW : SelfSimilarGaussian W H P) (hH : 0 < H) {δ : ℝ}
    (hδ : 0 < δ) : ∃ K ≥ 0, ∀ x₀ ≥ 0, ∀ u > 0, ∀ M N : ℕ, 0 < M → ∀ R : ℝ, M * u ≤ R →
      x₀ + (N + 1) * (M * u) ≤ R → ∑ j ∈ Finset.range (N * M), P {ω | ∀ y ∈ Icc x₀ (x₀ + j * u),
        W (x₀ + j * u).toNNReal ω ≤ W y.toNNReal ω + (M * u) ^ H} ≤
          ENNReal.ofReal (M * (K * (R / (M * u)) ^ (H + δ))) := by
  obtain ⟨K, hK, h⟩ := hW.sum_measure_le_rpow hH hδ le_rfl
  have hP := hW.isGaussianProcess.isProbabilityMeasure
  refine ⟨K + 1, by positivity, fun x₀ hx₀ u hu M N hM R hR hNR ↦ ?_⟩
  have hM₀ : (0 : ℝ) < M := by exact_mod_cast hM
  have hη : 0 < M * u := by positivity
  have hT : 1 ≤ (R / (M * u)) ^ (H + δ) :=
    Real.one_le_rpow ((one_le_div hη).mpr hR) (by positivity)
  rw [sum_range_mul_eq, ENNReal.ofReal_mul hM₀.le, ENNReal.ofReal_natCast]
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal ((K + 1) * (R / (M * u)) ^ (H + δ)))
    fun r hr ↦ ?_).trans_eq (by rw [Finset.card_range, nsmul_eq_mul])
  have hr' : (r : ℝ) * u ≤ M * u := by
    gcongr
    exact (Finset.mem_range.mp hr).le
  have hsub : Finset.range N ⊆ insert 0 (Finset.Icc 1 N) := fun k hk ↦ by
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc] at hk ⊢
    lia
  refine (Finset.sum_le_sum_of_subset hsub).trans ?_
  rw [Finset.sum_insert (by simp), add_mul, one_mul, add_comm (K * _),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (prob_le_one.trans (by simpa using ENNReal.ofReal_le_ofReal hT))
    (le_trans ?_ (h 1 (by simp) 0 le_rfl (x₀ + r * u) (by positivity) (M * u) hη N R hR
      (by linarith) (by simp)))
  refine Finset.sum_le_sum fun n _ ↦ measure_mono fun ω hω j hj ↦ ?_
  have hj' : (j : ℝ) * (M * u) ≤ n * (M * u) := by gcongr
  have hj₀ : 0 ≤ (j : ℝ) * (M * u) := by positivity
  have hru : 0 ≤ (r : ℝ) * u := by positivity
  have heq : x₀ + ((r + n * M : ℕ) : ℝ) * u = x₀ + r * u + n * (M * u) := by push_cast; ring
  have h₁ := hω (x₀ + r * u + j * (M * u)) ⟨by linarith, by linarith⟩
  rw [heq] at h₁
  simpa using h₁

/-- Almost surely, almost every depth is bad at only finitely many of the scales `u = 2⁻ⁿ`. If a
cell of length `u` holds a new minimum, then the path at its start is close to the minimum so far:
within `C u ^ q`, for every `q < H`. This is less than `η ^ H`, for a coarser scale `η` close to
`u ^ s`, with `s < 1` near `1`. By `sum_cells_le` the mean number of such cells is of order
`u ^ (s (1 - e) - 1)` for every `e > H`, and each has bad depths of total length at most `u ^ γ`; as
`γ > H`, the sum over the scales is finite. -/
theorem ae_ae_eventually_notMem_badDepths (hW : SelfSimilarGaussian W H P) (hH : 0 < H)
    (hHγ : H < γ) (hγ : γ < 1) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (L : ℕ) :
    ∀ᵐ ω ∂P, ∀ᵐ d, ∀ᶠ n : ℕ in atTop, d ∉ badDepths (fun x ↦ W x.toNNReal ω) x₀ x₀ (x₀ + L)
      ((1 / 2) ^ n) (((1 / 2 : ℝ) ^ n) ^ γ) := by
  obtain ⟨e, hHe, heγ⟩ := exists_between hHγ
  have he₁ : 0 < 1 - e := by linarith
  obtain ⟨s, hs, hs₁⟩ := exists_between
    (show (1 - γ) / (1 - e) < 1 by rw [div_lt_one he₁]; linarith)
  have hs₀ : 0 < s := (div_pos (by linarith) he₁).trans hs
  rw [div_lt_iff₀ he₁] at hs
  obtain ⟨q, hq, hqH⟩ := exists_between (show s * H < H by nlinarith)
  have hq₀ : 0 < q := (mul_pos hs₀ hH).trans hq
  obtain ⟨K, hK, hcells⟩ := hW.sum_cells_le hH (sub_pos.mpr hHe)
  rw [add_sub_cancel] at hcells
  -- the scales `u n = 2⁻ⁿ` and `η n = M n * u n`, with `u n ^ s / 2 ≤ η n ≤ u n ^ s`
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun n ↦ (1 / 2) ^ n := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun n : ℕ ↦ ⌈s * n⌉₊ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℕ, M = fun n ↦ 2 ^ (n - p n) := ⟨_, rfl⟩
  have hun : ∀ n, u n = (1 / 2) ^ n := fun n ↦ by rw [hu]
  have hu₀ : ∀ n, 0 < u n := fun n ↦ by rw [hun]; positivity
  have hM₀ : ∀ n, 0 < M n := fun n ↦ by rw [hM]; positivity
  have hpn : ∀ n, p n ≤ n := fun n ↦ by
    rw [hp]
    exact Nat.ceil_le.mpr (mul_le_of_le_one_left n.cast_nonneg hs₁.le)
  have hη : ∀ n, (M n : ℝ) * u n = (1 / 2) ^ p n := fun n ↦ by
    have h₁ : (1 / 2 : ℝ) ^ n = (1 / 2) ^ (n - p n) * (1 / 2) ^ p n := by
      rw [← pow_add, Nat.sub_add_cancel (hpn n)]
    rw [hun, h₁]
    simp only [hM]
    push_cast
    rw [← mul_assoc, ← mul_pow]
    norm_num
  have hus : ∀ n, u n ^ s = (1 / 2) ^ (s * n) := fun n ↦ by
    rw [hun, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  have hη₁ : ∀ n, (M n : ℝ) * u n ≤ u n ^ s := fun n ↦ by
    rw [hη, hus, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (hp ▸ Nat.le_ceil _)
  have hη₂ : ∀ n, u n ^ s / 2 ≤ (M n : ℝ) * u n := fun n ↦ by
    have h₁ : (p n : ℝ) ≤ s * n + 1 := hp ▸ (Nat.ceil_lt_add_one (by positivity)).le
    calc u n ^ s / 2 = (1 / 2 : ℝ) ^ (s * n + 1) := by
          rw [hus, Real.rpow_add (by norm_num), Real.rpow_one]; ring
      _ ≤ _ := by
          rw [hη, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h₁
  have hη₃ : ∀ n, (M n : ℝ) * u n ≤ 1 := fun n ↦ by
    rw [hη]; exact pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, N = fun n ↦ L * 2 ^ p n := ⟨_, rfl⟩
  have hNL : ∀ n, (N n : ℝ) * (M n * u n) = L := fun n ↦ by
    rw [hη, hN]
    push_cast
    rw [mul_assoc, ← mul_pow]
    norm_num
  -- the cells at whose start the path is close to its minimum so far
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ → Set Ω, ∀ n j, S n j = toMeasurable P {ω |
      ∀ y ∈ Icc x₀ (x₀ + j * u n), W (x₀ + j * u n).toNNReal ω ≤
        W y.toNNReal ω + (M n * u n) ^ H} := ⟨_, fun _ _ ↦ rfl⟩
  have hSm n j : MeasurableSet (S n j) := hS n j ▸ measurableSet_toMeasurable _ _
  have hR : 0 < x₀ + L + 1 := by positivity
  suffices h : ∀ᵐ ω ∂P, ∀ᵐ d, ∀ᶠ n : ℕ in atTop,
      d ∉ badDepths (fun x ↦ W x.toNNReal ω) x₀ x₀ (x₀ + L) (u n) (u n ^ γ) by
    simpa only [hu] using h
  refine ae_ae_eventually_notMem_of_tsum (G := fun n ω ↦ ∑ j ∈ Finset.range (N n * M n),
    (S n j).indicator (fun _ ↦ ENNReal.ofReal (u n ^ γ)) ω)
    (fun n ↦ Finset.measurable_fun_sum _ fun j _ ↦ measurable_const.indicator (hSm n j)) ?_ ?_
  · -- the mean at the scale `n` is at most a term of a geometric sum
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (1 / 2) ^ (s * (1 - e) + γ - 1) := ⟨_, rfl⟩
    have hρ₀ : 0 ≤ ρ := hρ ▸ by positivity
    have hρ₁ : ρ < 1 := hρ ▸ Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
    have hterm (n : ℕ) : ∫⁻ ω, ∑ j ∈ Finset.range (N n * M n),
        (S n j).indicator (fun _ ↦ ENNReal.ofReal (u n ^ γ)) ω ∂P ≤
          ENNReal.ofReal (K * (x₀ + L + 1) ^ e * ρ ^ n) := by
      have h := hcells x₀ hx₀ (u n) (hu₀ n) (M n) (N n) (hM₀ n) (x₀ + L + 1)
        (by linarith [hη₃ n, (Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
        (by rw [add_mul, hNL]; linarith [hη₃ n])
      rw [lintegral_finsetSum _ fun j _ ↦ measurable_const.indicator (hSm n j)]
      simp_rw [lintegral_indicator_const (hSm n _), hS, measure_toMeasurable]
      rw [← Finset.mul_sum]
      refine (mul_le_mul_right h _).trans ?_
      have hu₁ := hu₀ n
      have hη₀ : 0 < (M n : ℝ) * u n := mul_pos (by exact_mod_cast hM₀ n) hu₁
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hρn : ρ ^ n = u n ^ (s * (1 - e)) * u n ^ γ / u n := by
        rw [← Real.rpow_add hu₁, ← Real.rpow_sub_one hu₁.ne', hρ, hun,
          Real.rpow_pow_comm (by norm_num)]
      have h₁ : ((M n : ℝ) * u n) ^ (1 - e) ≤ u n ^ (s * (1 - e)) := by
        rw [Real.rpow_mul hu₁.le]
        exact Real.rpow_le_rpow hη₀.le (hη₁ n) he₁.le
      calc u n ^ γ * (M n * (K * ((x₀ + L + 1) / (M n * u n)) ^ e))
          = K * (x₀ + L + 1) ^ e * (((M n : ℝ) * u n) ^ (1 - e) * u n ^ γ / u n) := by
            rw [Real.div_rpow hR.le hη₀.le, Real.rpow_sub hη₀, Real.rpow_one]
            field_simp
        _ ≤ _ := by rw [hρn]; gcongr
    exact ne_top_of_le_ne_top
      ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_left _).tsum_ofReal_ne_top
      (tsum_le_tsum hterm)
  · filter_upwards [hW.holder q ⟨hq₀, hqH⟩] with ω hω
    obtain ⟨C, hC⟩ := hω (x₀ + L).toNNReal
    -- for large `n`, the oscillation over a cell is less than `η ^ H`
    have hosc : ∀ᶠ n in atTop, |C| * u n ^ q ≤ (M n * u n) ^ H := by
      have hlim : Tendsto (fun n : ℕ ↦ |C| * 2 ^ H * ((1 / 2 : ℝ) ^ (q - s * H)) ^ n) atTop
          (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith))).const_mul (|C| * 2 ^ H)
      filter_upwards [hlim.eventually (gt_mem_nhds one_pos)] with n hn
      have hu₁ := hu₀ n
      have h₁ : ((1 / 2 : ℝ) ^ (q - s * H)) ^ n = u n ^ q / u n ^ (s * H) := by
        rw [← Real.rpow_sub hu₁, hun, Real.rpow_pow_comm (by norm_num)]
      have h₂ : u n ^ (s * H) / 2 ^ H ≤ (M n * u n) ^ H := by
        rw [Real.rpow_mul hu₁.le, ← Real.div_rpow (by positivity) (by norm_num)]
        exact Real.rpow_le_rpow (by positivity) (hη₂ n) hH.le
      refine le_trans ?_ h₂
      rw [h₁] at hn
      calc |C| * u n ^ q = |C| * 2 ^ H * (u n ^ q / u n ^ (s * H)) * (u n ^ (s * H) / 2 ^ H) := by
            field_simp
        _ ≤ 1 * (u n ^ (s * H) / 2 ^ H) := by gcongr
        _ = _ := one_mul _
    filter_upwards [hosc] with n hn
    have hu₁ := hu₀ n
    have hL : (L : ℝ) = (N n * M n : ℕ) * u n := by
      push_cast
      rw [mul_assoc, hNL]
    nth_rewrite 1 [hL]
    refine (volume_badDepths_le_sum _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    by_cases hjS : ω ∈ S n j
    · rw [indicator_of_mem hjS]
      exact volume_badDepths_cell_le
    · -- the other cells hold no new minimum
      have hemp : badDepths (fun x ↦ W x.toNNReal ω) x₀ (x₀ + j * u n) (x₀ + j * u n + u n) (u n)
          (u n ^ γ) = ∅ := by
        refine eq_empty_of_forall_notMem fun d ⟨ξ, hξ, _, hmin, _⟩ ↦
          hjS (hS n j ▸ subset_toMeasurable _ _ fun y hy ↦ ?_)
        have hj₀ : 0 ≤ (j : ℝ) * u n := by positivity
        have hjL : ((j : ℝ) + 1) * u n ≤ L := by
          rw [hL]
          gcongr
          exact_mod_cast Finset.mem_range.mp hj
        have h₁ := hC (x₀ + j * u n).toNNReal (Real.toNNReal_le_toNNReal (by linarith))
          ξ.toNNReal (Real.toNNReal_le_toNNReal (by linarith [hξ.2]))
        rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by linarith [hξ.1])] at h₁
        have h₂ : |x₀ + j * u n - ξ| ^ q ≤ u n ^ q := by
          refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq₀.le
          rw [abs_le]
          constructor <;> linarith [hξ.1, hξ.2]
        have h₃ : C * |x₀ + j * u n - ξ| ^ q ≤ |C| * u n ^ q :=
          mul_le_mul (le_abs_self C) h₂ (by positivity) (abs_nonneg C)
        linarith [le_of_abs_le h₁, hmin y ⟨hy.1, hy.2.trans hξ.1.le⟩]
      rw [hemp, measure_empty]
      exact zero_le

/-- **Arrivals on a rough path.** Let `W` be a self-similar Gaussian path with exponent `H < 1 / 2`.
Almost surely, in every interval of levels there is one at which a solution arrives on the zero path
from below, for all parameters. -/
theorem SelfSimilarGaussian.ae_exists_arrivesFromBelow (hW : SelfSimilarGaussian W H P)
    (hH : 0 < H) (hH₂ : H < 1 / 2) : ∀ᵐ ω ∂P, ∀ v κ θ σ : ℝ, 0 < κ → 0 < θ → 0 < σ →
      ∀ x x' : ℝ, 0 ≤ x → x < x' → ∃ ξ ∈ Ioo x x', ∃ τ,
        v + κ * (θ * τ - ξ) + σ * W ξ.toNNReal ω = 0 ∧
          ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * W x.toNNReal ω) τ ξ := by
  obtain ⟨γ, hHγ, hγ⟩ := exists_between hH₂
  -- the two almost sure facts, for all rational levels
  have h₁ : ∀ᵐ ω ∂P, ∀ (x₀ : ℚ) (L : ℕ), 0 ≤ x₀ → ∀ᵐ d, ∀ᶠ n : ℕ in atTop,
      d ∉ badDepths (fun x ↦ W x.toNNReal ω) x₀ x₀ (x₀ + L) ((1 / 2) ^ n)
        (((1 / 2 : ℝ) ^ n) ^ γ) := by
    simp only [ae_all_iff]
    exact fun x₀ L hx₀ ↦ ae_ae_eventually_notMem_badDepths hW hH hHγ (by linarith)
      (by exact_mod_cast hx₀) L
  have h₂ : ∀ᵐ ω ∂P, ∀ x₀ x₁ : ℚ, 0 ≤ x₀ → x₀ < x₁ → ∃ y ∈ Icc (x₀ : ℝ) x₁,
      ∃ z ∈ Icc (x₀ : ℝ) x₁, y < z ∧ W z.toNNReal ω < W y.toNNReal ω := by
    simp only [ae_all_iff]
    exact fun x₀ x₁ hx₀ hx ↦ hW.ae_exists_lt hH (by linarith) (by exact_mod_cast hx₀)
      (by exact_mod_cast hx)
  filter_upwards [hW.ae_continuous hH, h₁, h₂] with ω hω h₁ h₂ v κ θ σ hκ hθ hσ x x' hx hxx'
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x ↦ W x.toNNReal ω := ⟨_, rfl⟩
  have hgc : Continuous g := hg ▸ hω.comp continuous_real_toNNReal
  obtain ⟨r₀, hr₀, hr₀'⟩ := exists_rat_btwn hxx'
  obtain ⟨r₁, hr₁, hr₁'⟩ := exists_rat_btwn hr₀'
  obtain ⟨y, hy, z, hz, hyz, hlt⟩ := h₂ r₀ r₁ (by exact_mod_cast hx.trans hr₀.le)
    (by exact_mod_cast hr₁)
  -- the path falls from a rational level `x₀` to `z`
  have hlt' : g z < g y := by rw [hg]; exact hlt
  obtain ⟨l, hl, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (nhdsWithin_le_nhds
    (hgc.continuousAt.eventually (lt_mem_nhds hlt')))
  obtain ⟨x₀, hx₀, hx₀'⟩ := exists_rat_btwn (lt_min (mem_Ioi.mp hl) hyz)
  have hx₀z := hx₀'.trans_le (min_le_right _ _)
  have hx₀₀ : (0 : ℝ) ≤ x₀ := by linarith [hy.1]
  obtain ⟨N, hN⟩ := exists_nat_ge (z - x₀)
  have hbad := h₁ x₀ N (by exact_mod_cast hx₀₀)
  rw [← hg] at hbad
  have hbad' : ∀ᵐ d, ∀ᶠ n : ℕ in atTop,
      d ∉ badDepths g x₀ x₀ z ((1 / 2) ^ n) (((1 / 2 : ℝ) ^ n) ^ γ) :=
    hbad.mono fun d hd ↦ hd.mono fun n hn ⟨ξ, hξ, hrest⟩ ↦
      hn ⟨ξ, ⟨hξ.1, hξ.2.trans (by linarith)⟩, hrest⟩
  obtain ⟨ξ, hξ, δ, hδ, hpow⟩ := exists_newMinimum_rpow_le hgc (hH.trans hHγ) le_rfl
    ⟨hx₀z, le_rfl⟩ (fun a ha ↦ by
      rw [le_antisymm ha.2 ha.1]
      exact hsub ⟨hx₀, hx₀'.trans_le (min_le_left _ _)⟩) hbad'
  have hτ : v + κ * (θ * ((κ * ξ - v - σ * g ξ) / (κ * θ)) - ξ) + σ * g ξ = 0 := by
    field_simp
    ring
  refine ⟨ξ, ⟨by linarith [hξ.1, hy.1], by linarith [hξ.2, hz.2]⟩,
    (κ * ξ - v - σ * g ξ) / (κ * θ), ?_, ?_⟩
  · simpa only [hg] using hτ
  · have := ArrivesFromBelow.of_rpow_le hgc hκ hθ hσ hγ hτ hδ hpow
    simpa only [hg] using this

/-- At a given level `ξ > 0`, almost surely no solution arrives on the zero path. Otherwise, by
`ArrivesFromBelow.eventually_nonneg`, `W` would stay above a line before `ξ`. -/
theorem SelfSimilarGaussian.ae_not_arrivesFromBelow (hW : SelfSimilarGaussian W H P) (hH : 0 < H)
    (hH₁ : H < 1) {v κ θ σ ξ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hσ : 0 < σ) (hξ : 0 < ξ) :
    ∀ᵐ ω ∂P, ∀ τ, v + κ * (θ * τ - ξ) + σ * W ξ.toNNReal ω = 0 →
      ¬ ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * W x.toNNReal ω) τ ξ := by
  have hall : ∀ᵐ ω ∂P, ∀ d : ℚ, 0 < d → ¬ ∀ s ∈ Icc (0 : ℝ) d,
      W ξ.toNNReal ω ≤ W (ξ - s).toNNReal ω + κ / σ * s := by
    simp only [ae_all_iff]
    exact fun d hd ↦ hW.ae_not_forall_le hH hH₁ hξ (by positivity) (by exact_mod_cast hd)
  filter_upwards [hW.ae_continuous hH, hall] with ω hω hall τ hτ harr
  have hf := timeMonotone_pathField (v := v) (σ := σ) (κ := κ) (θ := θ)
    (hω.comp continuous_real_toNNReal) (mul_pos hκ hθ)
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (harr.eventually_nonneg hf)
  obtain ⟨d, hd₀, hd⟩ := exists_rat_btwn (sub_pos.mpr (mem_Iio.mp hl))
  refine hall d (by exact_mod_cast hd₀) fun s hs ↦ ?_
  rcases hs.1.eq_or_lt with rfl | hs₀
  · simp
  have h₁ : 0 ≤ v + κ * (θ * τ - (ξ - s)) + σ * W (ξ - s).toNNReal ω :=
    hsub ⟨by linarith [hs.2], by linarith⟩
  have h₂ : 0 ≤ σ * (κ / σ * s + W (ξ - s).toNNReal ω - W ξ.toNNReal ω) := by
    have : σ * (κ / σ * s) = κ * s := by field_simp
    linarith
  linarith [nonneg_of_mul_nonneg_right h₂ hσ]

/-- **No arrivals on a smoother path.** If `w` is Hölder continuous on bounded intervals with an
exponent above `1 / 2`, no solution arrives on the zero path at a level `ξ > 0`, for all
parameters. -/
theorem not_arrivesFromBelow_of_forall_abs_sub_le {w : ℝ≥0 → ℝ} {q : ℝ} (hq : 1 / 2 < q)
    (h : ∀ R : ℝ≥0, ∃ C : ℝ, ∀ x ≤ R, ∀ y ≤ R, |w x - w y| ≤ C * |(x : ℝ) - y| ^ q)
    {v κ θ σ τ ξ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hσ : 0 < σ) (hξ : 0 < ξ)
    (hτ : v + κ * (θ * τ - ξ) + σ * w ξ.toNNReal = 0) :
    ¬ ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * w x.toNNReal) τ ξ := by
  have hq₀ : 0 < q := by linarith
  obtain ⟨C, hC⟩ := h ξ.toNNReal
  refine not_arrivesFromBelow_of_holderOnWith (w := fun x ↦ w x.toNNReal)
    ((continuous_of_forall_abs_sub_le hq₀ h).comp continuous_real_toNNReal) hκ hθ hσ hτ hξ
    (K := C.toNNReal) (r := q.toNNReal) (by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq₀.le]; push_cast; exact hq) ?_
  intro x hx y hy
  rw [sub_self] at hx hy
  have h₁ := hC x.toNNReal (Real.toNNReal_le_toNNReal hx.2) y.toNNReal
    (Real.toNNReal_le_toNNReal hy.2)
  rw [Real.coe_toNNReal _ hx.1, Real.coe_toNNReal _ hy.1] at h₁
  rw [edist_dist, edist_dist, Real.coe_toNNReal _ hq₀.le,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq₀.le, Real.dist_eq, Real.dist_eq]
  change _ ≤ ENNReal.ofReal C * _
  rw [← ENNReal.ofReal_mul' (by positivity)]
  exact ENNReal.ofReal_le_ofReal h₁

/-- On a self-similar Gaussian path with exponent `H > 1 / 2`, almost surely no solution arrives at
any level `ξ > 0`, for all parameters. -/
theorem SelfSimilarGaussian.ae_forall_not_arrivesFromBelow (hW : SelfSimilarGaussian W H P)
    (hH : 1 / 2 < H) : ∀ᵐ ω ∂P, ∀ v κ θ σ : ℝ, 0 < κ → 0 < θ → 0 < σ → ∀ ξ > 0, ∀ τ,
      v + κ * (θ * τ - ξ) + σ * W ξ.toNNReal ω = 0 →
        ¬ ArrivesFromBelow (fun t x ↦ v + κ * (θ * t - x) + σ * W x.toNNReal ω) τ ξ := by
  obtain ⟨q, hq, hqH⟩ := exists_between hH
  filter_upwards [hW.holder q ⟨by linarith, hqH⟩] with ω hω v κ θ σ hκ hθ hσ ξ hξ τ hτ
  exact not_arrivesFromBelow_of_forall_abs_sub_le hq hω hκ hθ hσ hξ hτ

end random

end TimeMonotoneODEs
