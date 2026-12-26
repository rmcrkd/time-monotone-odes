/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.ForMathlib.GaussianProcess
public import TimeMonotoneODEs.ForMathlib.GaussianRecords
public import TimeMonotoneODEs.ForMathlib.HolderPath

/-!
# Self-similar Gaussian paths

A class of random paths on the levels `x ≥ 0` that holds fractional Brownian paths and the
fractional derivatives of Brownian paths. On such a path, few points of a grid are close to the
minimum so far. This gives what `RoughArrivals.lean` needs.

* `SelfSimilarGaussian`: the class, with an exponent `H`.
* `SelfSimilarGaussian.sum_measure_le_rpow`: on a grid of step `η`, up to a level `R`, the mean
  number of the points at which the path is at most `η ^ H` above its minimum so far is of order
  `(R / η) ^ (H + δ)`, for every `δ > 0`.
* `SelfSimilarGaussian.ae_exists_lt`: almost surely, the path does not rise throughout an interval.
* `SelfSimilarGaussian.ae_not_forall_le`: at a given level, almost surely the path does not stay
  above a line that rises to its value there.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace TimeMonotoneODEs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {H : ℝ}

/-- A self-similar Gaussian path `W` on the levels `x ≥ 0`, with exponent `H`: `W (l x)` has the law
of `l ^ H W x`. It is Hölder continuous with every exponent below `H`, and at each level and each
scale `η` it has some noise of its own: a standard Gaussian variable `U` whose covariance with
`W x - W y` is at least `c η ^ H` for all `y ≤ x - η`. -/
structure SelfSimilarGaussian (W : ℝ≥0 → Ω → ℝ) (H : ℝ) (P : Measure Ω) : Prop where
  isGaussianProcess : IsGaussianProcess W P
  integral_eq_zero : ∀ x, P[W x] = 0
  covariance_mul : ∀ l x y : ℝ≥0, cov[W (l * x), W (l * y); P] = l ^ (2 * H) * cov[W x, W y; P]
  holder : ∀ q ∈ Ioo 0 H, ∀ᵐ ω ∂P, ∀ R : ℝ≥0, ∃ C : ℝ, ∀ x ≤ R, ∀ y ≤ R,
    |W x ω - W y ω| ≤ C * |(x : ℝ) - y| ^ q
  noise : ∃ c > 0, ∀ (η : ℝ) (x : ℝ≥0), 0 < η → η ≤ x → ∃ U : Ω → ℝ,
    HasLaw U (gaussianReal 0 1) P ∧ IsGaussianProcess (Sum.elim (fun _ : Unit ↦ U) W) P ∧
      ∀ y : ℝ≥0, y + η ≤ x → c * η ^ H ≤ cov[W x - W y, U; P]

namespace SelfSimilarGaussian

theorem ae_continuous (hW : SelfSimilarGaussian W H P) (hH : 0 < H) :
    ∀ᵐ ω ∂P, Continuous (W · ω) := by
  filter_upwards [hW.holder (H / 2) ⟨by linarith, by linarith⟩] with ω hω
  exact continuous_of_forall_abs_sub_le (by linarith) hω

theorem hasLaw (hW : SelfSimilarGaussian W H P) (x : ℝ≥0) :
    HasLaw (W x) (gaussianReal 0 (x ^ (2 * H) * Var[W 1; P].toNNReal)) P := by
  have hG := hW.isGaussianProcess.hasGaussianLaw_eval x
  have hm := hW.isGaussianProcess.aemeasurable
  refine ⟨hm x, ?_⟩
  have h := hW.covariance_mul x 1 1
  rw [mul_one, covariance_self (hm x), covariance_self (hm 1)] at h
  rw [hG.map_eq_gaussianReal, hW.integral_eq_zero, h, Real.toNNReal_mul (by positivity)]
  congr 2
  rw [← NNReal.coe_rpow]
  exact Real.toNNReal_coe

/-- **Near-records on a grid.** For the path with either sign, `s = 1` or `s = -1`, and a drift `C`,
the mean number of the points `x₀ + n η ≤ R` at which `s W - C x` is at most `η ^ H` below its
values at the earlier points is of order `(R / η) ^ H log N`, up to a small factor. -/
theorem sum_measure_le (hW : SelfSimilarGaussian W H P) (hH : 0 < H) : ∃ a ≥ 0, ∃ A > 0,
    ∀ s : ℝ, |s| = 1 → ∀ C ≥ 0, ∀ x₀ ≥ 0, ∀ η > 0, ∀ (N : ℕ) (R : ℝ), 0 < R → x₀ + N * η ≤ R →
      ∀ m t : ℝ, 0 ≤ t → ∑ n ∈ Finset.Icc 1 N, P {ω | ∀ j < n, s * W (x₀ + n * η).toNNReal ω ≤
        s * W (x₀ + j * η).toNNReal ω + C * ((n - j) * η) + η ^ H} ≤
          ENNReal.ofReal (Real.exp (a * m + a ^ 2 / 2) * (A * (R / η) ^ H * (Real.log (N + 1) + 2) +
            C * (N * η) / η ^ H) + N * Real.exp (t ^ 2 / 2 - t * m)) := by
  obtain ⟨c, hc, hnoise⟩ := hW.noise
  have hP := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨v, hv⟩ : ∃ v, v = Var[W 1; P] := ⟨_, rfl⟩
  have hv₀ : 0 ≤ v := hv ▸ variance_nonneg _ _
  refine ⟨2 / c, by positivity, √(v + 1), by positivity,
    fun s hs C hC x₀ hx₀ η hη N R hR hNR m t ht ↦ ?_⟩
  have hηH : 0 < η ^ H := Real.rpow_pos_of_pos hη H
  have hs₂ : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ≥0, x = fun k : ℕ ↦ (x₀ + k * η).toNNReal := ⟨_, rfl⟩
  have hxc : ∀ k, (x k : ℝ) = x₀ + k * η := fun k ↦ by
    rw [hx]; exact Real.coe_toNNReal _ (by positivity)
  obtain ⟨X, hX⟩ : ∃ X : ℕ → Ω → ℝ, X = fun k ω ↦ -(s / η ^ H) * W (x k) ω := ⟨_, rfl⟩
  -- the noise at each point after the first
  have hU : ∀ n : ℕ, ∃ U : Ω → ℝ, HasLaw U (gaussianReal 0 1) P ∧
      IsGaussianProcess (Sum.elim (fun _ : Unit ↦ U) W) P ∧ (1 ≤ n → ∀ j < n,
        c * η ^ H ≤ cov[W (x n) - W (x j), U; P]) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨U, h₁, h₂, -⟩ := hnoise 1 1 one_pos (by simp)
      exact ⟨U, h₁, h₂, by simp⟩
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      obtain ⟨U, h₁, h₂, h₃⟩ := hnoise η (x n) hη (by rw [hxc]; nlinarith)
      refine ⟨U, h₁, h₂, fun _ j hj ↦ h₃ _ ?_⟩
      have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      rw [hxc, hxc]
      nlinarith
  choose U hU₁ hU₂ hU₃ using hU
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun n ↦ -s := ⟨_, rfl⟩
  have hX₁ : ∀ k, HasLaw (X k) (gaussianReal 0
      (.mk ((-(s / η ^ H)) ^ 2) (sq_nonneg _) * (x k ^ (2 * H) * v.toNNReal))) P := fun k ↦ by
    have h := gaussianReal_const_mul (hW.hasLaw (x k)) (-(s / η ^ H))
    rw [mul_zero, ← hv] at h
    rw [hX]
    exact h
  have hneg : ∀ n, HasLaw (fun ω ↦ -s * U n ω) (gaussianReal 0 1) P := fun n ↦ by
    have h := gaussianReal_const_mul (hU₁ n) (-s)
    have h₁ : (NNReal.mk ((-s) ^ 2) (sq_nonneg _) * 1 : ℝ≥0) = 1 := NNReal.eq (by simp [hs₂])
    rwa [mul_zero, h₁] at h
  have h := sum_measure_nearRecord_le (P := P) (X := X) (b := fun k ↦ C * (k * η) / η ^ H)
    (U := fun n ω ↦ -s * U n ω) (V := √(v + 1) * (R / η) ^ H) (β := C * (N * η) / η ^ H)
    (a := 2 / c) (t := t) (N := N) (by positivity) hX₁ (fun k hk ↦ ?_) (fun k hk ↦ ?_) hneg
    (fun n ↦ ?_) (by positivity) ht (fun n hn j hj ↦ ?_) m
  · refine (le_of_eq ?_).trans (h.trans (le_of_eq (by ring_nf)))
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    ext ω
    refine forall₂_congr fun j hj ↦ ?_
    simp only [hX, hx]
    rw [← sub_nonneg, ← sub_nonneg (b := _ - 1), ← mul_nonneg_iff_of_pos_left (inv_pos.mpr hηH)]
    refine iff_of_eq (congrArg (0 ≤ ·) ?_)
    field_simp
    ring
  · have hk' : (x k : ℝ) ≤ R := by
      rw [hxc]
      refine le_trans ?_ hNR
      gcongr
    push_cast
    rw [Real.coe_toNNReal _ hv₀, neg_sq, div_pow, hs₂, mul_pow, Real.sq_sqrt (by positivity),
      Real.div_rpow hR.le hη.le, div_pow, ← Real.rpow_natCast (R ^ H), ← Real.rpow_mul hR.le,
      mul_comm H]
    have h₁ : (x k : ℝ) ^ (2 * H) ≤ R ^ (2 * H) := by gcongr
    push_cast
    calc 1 / (η ^ H) ^ 2 * ((x k : ℝ) ^ (2 * H) * v)
        ≤ 1 / (η ^ H) ^ 2 * (R ^ (2 * H) * (v + 1)) := by gcongr; linarith
      _ = _ := by ring
  · simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, sub_zero]
    gcongr
  · refine (hU₂ n).of_isGaussianProcess fun i ↦ ?_
    rcases i with i | k
    · exact ⟨{Sum.inl ()}, -s • ContinuousLinearMap.proj ⟨Sum.inl (), by simp⟩, fun ω ↦ by simp⟩
    · exact ⟨{Sum.inr (x k)}, -(s / η ^ H) • ContinuousLinearMap.proj ⟨Sum.inr (x k), by simp⟩,
        fun ω ↦ by simp [hX]⟩
  · have h₁ := hU₃ n (Finset.mem_Icc.mp hn).1 j hj
    have h₂ : cov[X n - X j, fun ω ↦ -s * U n ω; P] =
        (η ^ H)⁻¹ * cov[W (x n) - W (x j), U n; P] := by
      rw [covariance_const_mul_right, show X n - X j = fun ω ↦
        -(s / η ^ H) * (W (x n) - W (x j)) ω by ext ω; simp [hX]; ring, covariance_const_mul_left]
      field_simp
      rw [hs₂]
      ring_nf
    rw [h₂]
    calc (2 : ℝ) = 2 / c * ((η ^ H)⁻¹ * (c * η ^ H)) := by field_simp
      _ ≤ _ := by gcongr

/-- With `m` and `t` of order `log T`, the bound of `sum_measure_le` is of order `T ^ (H + δ)`. -/
theorem exists_bound_le (hH : 0 < H) {a A D δ : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hδ : 0 < δ) : ∃ K ≥ 0, ∀ T ≥ (1 : ℝ), ∃ m t : ℝ, 0 ≤ t ∧
      Real.exp (a * m + a ^ 2 / 2) * (A * T ^ H * (Real.log (T + 1) + 2) + D * T ^ H) +
        T * Real.exp (t ^ 2 / 2 - t * m) ≤ K * T ^ (H + δ) := by
  obtain ⟨r, hr⟩ : ∃ r, r = δ / 2 := ⟨_, rfl⟩
  have hr₀ : 0 < r := by rw [hr]; positivity
  obtain ⟨d, hd⟩ : ∃ d, d = r / (a + 1) := ⟨_, rfl⟩
  have hd₀ : 0 < d := hd ▸ by positivity
  have had : a * d ≤ r := by
    rw [hd, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨Real.exp (a ^ 2 / 2) * (A * (2 ^ r / r + 2) + D) + Real.exp (d⁻¹ ^ 2 / 2),
    by positivity, fun T hT ↦ ⟨d * Real.log T, d⁻¹, by positivity, ?_⟩⟩
  have hT₀ : 0 < T := by linarith
  have hTr : 1 ≤ T ^ r := Real.one_le_rpow hT hr₀.le
  have hlog : Real.log (T + 1) + 2 ≤ (2 ^ r / r + 2) * T ^ r := by
    have h₁ := Real.log_le_rpow_div (by positivity : 0 ≤ T + 1) hr₀
    have h₂ : (T + 1) ^ r ≤ 2 ^ r * T ^ r := by
      rw [← Real.mul_rpow two_pos.le hT₀.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hr₀.le
    have h₄ := div_le_div_of_nonneg_right h₂ hr₀.le
    rw [add_mul, div_mul_eq_mul_div]
    linarith
  have h₂ : Real.exp (a * (d * Real.log T) + a ^ 2 / 2) ≤ T ^ r * Real.exp (a ^ 2 / 2) := by
    rw [Real.exp_add, Real.rpow_def_of_pos hT₀]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    calc a * (d * Real.log T) = a * d * Real.log T := by ring
      _ ≤ r * Real.log T := mul_le_mul_of_nonneg_right had (Real.log_nonneg hT)
      _ = _ := mul_comm _ _
  have h₃ : T * Real.exp (d⁻¹ ^ 2 / 2 - d⁻¹ * (d * Real.log T)) = Real.exp (d⁻¹ ^ 2 / 2) := by
    rw [inv_mul_cancel_left₀ hd₀.ne', Real.exp_sub, Real.exp_log hT₀]
    field_simp
  have h₄ : T ^ r * T ^ H * T ^ r = T ^ (H + δ) := by
    rw [← Real.rpow_add hT₀, ← Real.rpow_add hT₀, hr]
    congr 1
    ring
  have hlog₀ : 0 ≤ Real.log (T + 1) + 2 := by
    linarith [Real.log_nonneg (by linarith : 1 ≤ T + 1)]
  have h₅ : A * T ^ H * (Real.log (T + 1) + 2) + D * T ^ H ≤
      A * T ^ H * ((2 ^ r / r + 2) * T ^ r) + D * T ^ H * T ^ r :=
    add_le_add (mul_le_mul_of_nonneg_left hlog (by positivity))
      (le_mul_of_one_le_right (by positivity) hTr)
  rw [h₃]
  calc _ ≤ T ^ r * Real.exp (a ^ 2 / 2) *
        (A * T ^ H * ((2 ^ r / r + 2) * T ^ r) + D * T ^ H * T ^ r) +
          Real.exp (d⁻¹ ^ 2 / 2) * T ^ (H + δ) :=
        add_le_add (mul_le_mul h₂ h₅ (by positivity) (by positivity))
          (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hT (by positivity)))
    _ = Real.exp (a ^ 2 / 2) * (A * (2 ^ r / r + 2) + D) * (T ^ r * T ^ H * T ^ r) +
          Real.exp (d⁻¹ ^ 2 / 2) * T ^ (H + δ) := by ring
    _ = _ := by rw [h₄]; ring

/-- `sum_measure_le` with a bound of order `(R / η) ^ (H + δ)`, for a drift of at most the same
order. -/
theorem sum_measure_le_rpow (hW : SelfSimilarGaussian W H P) (hH : 0 < H) {δ D : ℝ} (hδ : 0 < δ)
    (hD : 0 ≤ D) : ∃ K ≥ 0, ∀ s : ℝ, |s| = 1 → ∀ C ≥ 0, ∀ x₀ ≥ 0, ∀ η > 0, ∀ (N : ℕ) (R : ℝ),
      η ≤ R → x₀ + N * η ≤ R → C * (N * η) / η ^ H ≤ D * (R / η) ^ H →
        ∑ n ∈ Finset.Icc 1 N, P {ω | ∀ j < n, s * W (x₀ + n * η).toNNReal ω ≤
          s * W (x₀ + j * η).toNNReal ω + C * ((n - j) * η) + η ^ H} ≤
            ENNReal.ofReal (K * (R / η) ^ (H + δ)) := by
  obtain ⟨a, ha, A, hA, h⟩ := hW.sum_measure_le hH
  obtain ⟨K, hK, hbound⟩ := exists_bound_le hH ha hA.le hD hδ
  refine ⟨K, hK, fun s hs C hC x₀ hx₀ η hη N R hηR hNR hCD ↦ ?_⟩
  have hT : 1 ≤ R / η := (one_le_div hη).mpr hηR
  have hNT : (N : ℝ) ≤ R / η := (le_div_iff₀ hη).mpr (by linarith)
  obtain ⟨m, t, ht, hle⟩ := hbound _ hT
  refine (h s hs C hC x₀ hx₀ η hη N R (hη.trans_le hηR) hNR m t ht).trans
    (ENNReal.ofReal_le_ofReal (le_trans ?_ hle))
  gcongr

/-- A probability `p` with `N p ≤ K (c N) ^ e` for all `N`, where `e < 1`, is zero. -/
theorem eq_zero_of_forall_mul_le {p : ℝ≥0∞} {K c e : ℝ} (he : e < 1) (hc : 0 ≤ c)
    (h : ∀ᶠ N : ℕ in atTop, N * p ≤ ENNReal.ofReal (K * (c * N) ^ e)) : p = 0 := by
  have hlim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (K * c ^ e * (N : ℝ) ^ (-(1 - e)))) atTop
      (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - e)).comp
      tendsto_natCast_atTop_atTop).const_mul (K * c ^ e))
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  filter_upwards [h, eventually_gt_atTop 0] with N hN hN₀
  have hN₁ : (0 : ℝ) < N := by exact_mod_cast hN₀
  rw [← ENNReal.mul_le_mul_iff_right (a := (N : ℝ≥0∞)) (by simp [hN₀.ne']) (by simp)]
  refine hN.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN₁.le, Real.mul_rpow hc hN₁.le, neg_sub,
    Real.rpow_sub_one hN₁.ne']
  congr 1
  field_simp

/-- Almost surely, the path does not rise throughout a given interval. -/
theorem ae_exists_lt (hW : SelfSimilarGaussian W H P) (hH : 0 < H) (hH₁ : H < 1) {x₀ x₁ : ℝ}
    (hx₀ : 0 ≤ x₀) (hx : x₀ < x₁) : ∀ᵐ ω ∂P, ∃ y ∈ Icc x₀ x₁, ∃ z ∈ Icc x₀ x₁, y < z ∧
      W z.toNNReal ω < W y.toNNReal ω := by
  obtain ⟨K, -, hsum⟩ := hW.sum_measure_le_rpow hH (δ := (1 - H) / 2) (by linarith) le_rfl
  have hL : 0 < x₁ - x₀ := sub_pos.mpr hx
  have hzero : P {ω | ∀ y ∈ Icc x₀ x₁, ∀ z ∈ Icc x₀ x₁, y < z →
      W y.toNNReal ω ≤ W z.toNNReal ω} = 0 := by
    refine eq_zero_of_forall_mul_le (K := K) (c := x₁ / (x₁ - x₀)) (e := H + (1 - H) / 2)
      (by linarith) (div_nonneg (hx₀.trans hx.le) hL.le) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN₀
    have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN₀
    have hN₀' : (0 : ℝ) < N := by linarith
    have hη : 0 < (x₁ - x₀) / N := by positivity
    have hNη : N * ((x₁ - x₀) / N) = x₁ - x₀ := mul_div_cancel₀ _ hN₀'.ne'
    have h := hsum (-1) (by simp) 0 le_rfl x₀ hx₀ _ hη N x₁ (by nlinarith) (by linarith)
      (by simp)
    rw [show x₁ / ((x₁ - x₀) / N) = x₁ / (x₁ - x₀) * N by field_simp] at h
    have hcard : ∀ p : ℝ≥0∞, N * p = ∑ _n ∈ Finset.Icc 1 N, p := fun p ↦ by simp
    rw [hcard]
    refine le_trans ?_ h
    refine Finset.sum_le_sum fun n hn ↦ measure_mono fun ω hω j hj ↦ ?_
    have hn' : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hj' : (j : ℝ) < n := by exact_mod_cast hj
    have h₁ := mul_le_mul_of_nonneg_right hn' hη.le
    have h₂ := mul_lt_mul_of_pos_right hj' hη
    have h₃ : 0 ≤ (j : ℝ) * ((x₁ - x₀) / N) := by positivity
    have h₄ := hω (x₀ + j * ((x₁ - x₀) / N)) ⟨by linarith, by linarith⟩
      (x₀ + n * ((x₁ - x₀) / N)) ⟨by linarith, by linarith⟩ (by linarith)
    have h₅ : 0 ≤ ((x₁ - x₀) / N) ^ H := by positivity
    linarith
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with ω hω
  by_contra! hcon
  exact hω hcon

/-- The law of the path at the levels `l * x i` is that of `l ^ H * W (x i)`. -/
theorem identDistrib_mul (hW : SelfSimilarGaussian W H P) (hH : 0 < H) {ι : Type*} [Finite ι]
    (l : ℝ≥0) (x : ι → ℝ≥0) :
    IdentDistrib (fun ω i ↦ W (l * x i) ω) (fun ω i ↦ (l : ℝ) ^ H * W (x i) ω) P P := by
  have := Fintype.ofFinite ι
  have hG : ∀ y : ι → ℝ≥0, HasGaussianLaw (fun ω i ↦ W (y i) ω) P := fun y ↦ by
    have h := ((hW.isGaussianProcess.comp_right y).hasGaussianLaw Finset.univ).map
      (ContinuousLinearMap.pi fun i : ι ↦ ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : (Finset.univ : Finset ι) ↦ ℝ) ⟨i, Finset.mem_univ i⟩)
    exact h
  refine identDistrib_of_covariance_eq (X := fun i ↦ W (l * x i))
    (Y := fun i ω ↦ (l : ℝ) ^ H * W (x i) ω) (hG _) ((hG x).fun_smul ((l : ℝ) ^ H))
    (fun i ↦ hW.integral_eq_zero _) (fun i ↦ ?_) fun i j ↦ ?_
  · rw [integral_const_mul, hW.integral_eq_zero, mul_zero]
  · rw [covariance_const_mul_left, covariance_const_mul_right, hW.covariance_mul, ← mul_assoc,
      two_mul, Real.rpow_add_of_nonneg l.coe_nonneg hH.le hH.le]

/-- At a given level `ξ > 0`, almost surely the path does not stay above a line that rises to its
value at `ξ`. The probability `p` of this is at most that of the following, for each `n ≥ N`: at the
unit point `n`, the path is at most `1` below its values at the points before `n` and from `N` on,
up to a drift of order `N ^ (H - 1)`. The sum of these over `n ≤ 2 N` is of a lower order than
`N`. -/
theorem ae_not_forall_le (hW : SelfSimilarGaussian W H P) (hH : 0 < H) (hH₁ : H < 1) {ξ c d : ℝ}
    (hξ : 0 < ξ) (hc : 0 ≤ c) (hd : 0 < d) :
    ∀ᵐ ω ∂P, ¬ ∀ s ∈ Icc 0 d, W ξ.toNNReal ω ≤ W (ξ - s).toNNReal ω + c * s := by
  obtain ⟨K, -, hsum⟩ := hW.sum_measure_le_rpow hH (δ := (1 - H) / 2) (D := c * ξ ^ (1 - H))
    (by linarith) (by positivity)
  suffices hzero : P {ω | ∀ s ∈ Icc 0 d, W ξ.toNNReal ω ≤ W (ξ - s).toNNReal ω + c * s} = 0 from
    measure_eq_zero_iff_ae_notMem.mp hzero
  -- the points `N + n`, `1 ≤ n ≤ M`, with `N = (q + 1) M`, scaled so that `N + n` is at `ξ`
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt (div_pos hd hξ)
  refine eq_zero_of_forall_mul_le (K := K) (c := q + 2) (e := H + (1 - H) / 2)
    (by linarith) (by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with M hM₀
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast hM₀
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (q + 1) * M := ⟨_, rfl⟩
  have hNr : (N : ℝ) = (q + 1) * M := by rw [hN]; push_cast; ring
  have hMN : (M : ℝ) ≤ N := by rw [hNr]; nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have hN₀ : (0 : ℝ) < N := by linarith
  have hR : (N : ℝ) + M = (q + 2) * M := by rw [hNr]; ring
  have hdrift : (ξ / N) ^ (1 - H) * M ≤ ξ ^ (1 - H) * ((q + 2) * M) ^ H := by
    rw [Real.div_rpow hξ.le hN₀.le, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (by positivity), ← hR]
    calc (M : ℝ) ≤ N ^ H * N ^ (1 - H) := by
          rw [← Real.rpow_add hN₀, add_sub_cancel, Real.rpow_one]; exact hMN
      _ ≤ (N + M) ^ H * N ^ (1 - H) := by gcongr; linarith
  have h := hsum 1 (by simp) (c * (ξ / N) ^ (1 - H)) (by positivity) N hN₀.le 1 one_pos M
    ((q + 2) * M) (by linarith) (by linarith) (by
      rw [Real.one_rpow, div_one, div_one, mul_one]
      calc c * (ξ / N) ^ (1 - H) * M = c * ((ξ / N) ^ (1 - H) * M) := by ring
        _ ≤ c * (ξ ^ (1 - H) * ((q + 2) * M) ^ H) := by gcongr
        _ = _ := by ring)
  rw [div_one] at h
  have hcard : ∀ p : ℝ≥0∞, M * p = ∑ _n ∈ Finset.Icc 1 M, p := fun p ↦ by simp
  rw [hcard]
  refine le_trans ?_ h
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hnM : (n : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hNn : (0 : ℝ) < N + n := by positivity
  obtain ⟨l, hl⟩ : ∃ l : ℝ≥0, (l : ℝ) = ξ / (N + n) := ⟨⟨_, by positivity⟩, rfl⟩
  have hl₀ : (0 : ℝ) < l := hl ▸ by positivity
  have hlξ : (l : ℝ) * (N + n) = ξ := by rw [hl]; field_simp
  have hlN : (l : ℝ) ≤ ξ / N := by rw [hl]; gcongr; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hlM : (l : ℝ) * M ≤ d := by
    have h₁ : ξ / N * M = ξ * (1 / (q + 1)) := by rw [hNr]; field_simp
    calc (l : ℝ) * M ≤ ξ / N * M := by gcongr
      _ ≤ ξ * (d / ξ) := by rw [h₁]; gcongr
      _ = d := by field_simp
  obtain ⟨A, hA⟩ : ∃ A : Set (Fin (n + 1) → ℝ), A = ⋂ j : Fin (n + 1),
      {v | v (Fin.last n) ≤ v j + c * ((n - (j : ℕ)) * l)} := ⟨_, rfl⟩
  have hAm : MeasurableSet A := hA ▸ .iInter fun j ↦
    measurableSet_le (by fun_prop) (by fun_prop)
  have hident := (hW.identDistrib_mul hH l fun j : Fin (n + 1) ↦ (N + (j : ℕ) : ℝ≥0))
    |>.measure_mem_eq hAm
  calc _ ≤ P ((fun ω (j : Fin (n + 1)) ↦ W (l * (N + (j : ℕ))) ω) ⁻¹' A) := by
        refine measure_mono fun ω hω ↦ ?_
        rw [hA, mem_preimage, mem_iInter]
        intro j
        have hjn : ((j : ℕ) : ℝ) ≤ n := by exact_mod_cast Fin.is_le j
        have hj₀ : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
        have h₁ : l * (N + ((Fin.last n : Fin (n + 1)) : ℕ)) = ξ.toNNReal := NNReal.eq (by
          push_cast
          rw [Real.coe_toNNReal _ hξ.le]
          exact hlξ)
        have h₂ : l * (N + (j : ℕ)) = (ξ - (n - (j : ℕ)) * l).toNNReal := NNReal.eq (by
          push_cast
          rw [Real.coe_toNNReal _ (by nlinarith)]
          linarith)
        have h₃ := hω ((n - (j : ℕ)) * l) ⟨mul_nonneg (by linarith) hl₀.le, by nlinarith⟩
        change W (l * (N + ((Fin.last n : Fin (n + 1)) : ℕ))) ω ≤ W (l * (N + (j : ℕ))) ω +
          c * ((n - (j : ℕ)) * l)
        rw [h₁, h₂]
        exact h₃
    _ = _ := hident
    _ ≤ _ := by
        refine measure_mono fun ω hω j hj ↦ ?_
        rw [hA, mem_preimage, mem_iInter] at hω
        have h₁ : (l : ℝ) ^ H * W (N + ((Fin.last n : Fin (n + 1)) : ℕ)) ω ≤
          (l : ℝ) ^ H * W (N + j) ω + c * ((n - j) * l) := hω ⟨j, by lia⟩
        have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
        have hc₁ : ∀ i : ℕ, ((N : ℝ) + i * 1).toNNReal = N + i := fun i ↦ NNReal.eq (by
          rw [Real.coe_toNNReal _ (by positivity)]
          push_cast
          ring)
        rw [hc₁, hc₁, Real.one_rpow, one_mul, one_mul, mul_one]
        have hlH : 0 < (l : ℝ) ^ H := by positivity
        have h₂ : c * ((n - j) * l) ≤ (l : ℝ) ^ H * (c * (ξ / N) ^ (1 - H) * (n - j)) := by
          have h₃ : (l : ℝ) = l ^ H * l ^ (1 - H) := by
            rw [← Real.rpow_add hl₀, add_sub_cancel, Real.rpow_one]
          have h₄ : (l : ℝ) ^ (1 - H) ≤ (ξ / N) ^ (1 - H) :=
            Real.rpow_le_rpow hl₀.le hlN (by linarith)
          have h₅ : (0 : ℝ) ≤ n - j := by linarith
          calc c * ((n - j) * l) = (l : ℝ) ^ H * (c * l ^ (1 - H) * (n - j)) := by
                nth_rewrite 1 [h₃]; ring
            _ ≤ _ := by gcongr
        rw [Fin.val_last] at h₁
        have h₆ : (l : ℝ) ^ H * W (N + n) ω ≤
            l ^ H * (W (N + j) ω + c * (ξ / N) ^ (1 - H) * (n - j)) := by linarith
        linarith [le_of_mul_le_mul_left h₆ hlH]
end SelfSimilarGaussian

end TimeMonotoneODEs
