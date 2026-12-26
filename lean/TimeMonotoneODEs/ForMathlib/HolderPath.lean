/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import Mathlib

/-!
# Hölder continuity of Gaussian paths

Mathlib has the hypotheses of the theorem of Kolmogorov and Chentsov, but not yet the theorem. For
Gaussian increments and a path that is already continuous, this is a short proof by dyadic steps.

* `exists_abs_sub_le_of_dyadic`: Hölder continuity from the increments over dyadic steps.
* `ae_holder_of_gaussian_increments`: a continuous path with Gaussian increments, with a variance of
  at most `V |x - y| ^ (2 H)`, is Hölder continuous on bounded intervals with every exponent below
  `H`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace TimeMonotoneODEs

/-- The dyadic floor of `x` at the scale `2⁻ⁿ`. -/
noncomputable def dyadicFloor (n : ℕ) (x : ℝ) : ℝ := ⌊x * 2 ^ n⌋₊ / 2 ^ n

theorem dyadicFloor_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : dyadicFloor n x ≤ x := by
  rw [dyadicFloor, div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

theorem lt_dyadicFloor_add (x : ℝ) (n : ℕ) : x < dyadicFloor n x + (1 / 2) ^ n := by
  rw [dyadicFloor, one_div, inv_pow, ← one_div, ← add_div, lt_div_iff₀ (by positivity)]
  exact Nat.lt_floor_add_one _

theorem tendsto_dyadicFloor {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n ↦ dyadicFloor n x) atTop (𝓝 x) := by
  have h : Tendsto (fun n : ℕ ↦ x - (1 / 2 : ℝ) ^ n) atTop (𝓝 x) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_sub x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n ↦ by linarith [lt_dyadicFloor_add x n]) fun n ↦ dyadicFloor_le hx n

/-- A continuous function whose increments over the dyadic steps of `[0, R]` of each length `2⁻ⁿ`
are at most `C (2⁻ⁿ) ^ q` is Hölder continuous on `[0, R]` with the exponent `q`, up to a length of
`1`. -/
theorem exists_abs_sub_le_of_dyadic {g : ℝ → ℝ} (hg : Continuous g) {q C : ℝ} (hq : 0 < q)
    (hC : 0 ≤ C) {R : ℝ} (h : ∀ n k : ℕ, ((k + 1 : ℕ) : ℝ) / 2 ^ n ≤ R →
      |g ((k + 1 : ℕ) / 2 ^ n) - g (k / 2 ^ n)| ≤ C * ((1 / 2) ^ n) ^ q) :
    ∃ C', ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |x - y| ≤ 1 → |g x - g y| ≤ C' * |x - y| ^ q := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (1 / 2) ^ q := ⟨_, rfl⟩
  have hρ₀ : 0 < ρ := hρ ▸ by positivity
  have hρ₁ : ρ < 1 := hρ ▸ Real.rpow_lt_one (by norm_num) (by norm_num) hq
  have hpow : ∀ n : ℕ, ((1 / 2 : ℝ) ^ n) ^ q = ρ ^ n := fun n ↦ by
    rw [hρ, Real.rpow_pow_comm (by norm_num)]
  simp only [hpow] at h
  -- one or no step of length `2⁻ⁿ` between two whole numbers
  have hstep : ∀ n k l : ℕ, k ≤ l → l ≤ k + 1 → (l : ℝ) / 2 ^ n ≤ R →
      |g (l / 2 ^ n) - g (k / 2 ^ n)| ≤ C * ρ ^ n := fun n k l h₁ h₂ hl ↦ by
    obtain rfl | rfl : l = k ∨ l = k + 1 := by lia
    · simp only [sub_self, abs_zero]; positivity
    · exact h n k hl
  -- from the floor at the scale `n` to the floor at the scale `n + 1`
  have hfloor : ∀ x ∈ Icc 0 R, ∀ n, |g (dyadicFloor (n + 1) x) - g (dyadicFloor n x)| ≤
      C * ρ ^ (n + 1) := fun x hx n ↦ by
    have h₀ : (0 : ℝ) ≤ x * 2 ^ n := mul_nonneg hx.1 (by positivity)
    have h₁ : dyadicFloor n x = (2 * ⌊x * 2 ^ n⌋₊ : ℕ) / 2 ^ (n + 1) := by
      rw [dyadicFloor, pow_succ]
      push_cast
      rw [mul_comm (2 : ℝ), mul_div_mul_right _ _ two_ne_zero]
    have h₂ := dyadicFloor_le hx.1 (n + 1)
    rw [h₁]
    refine hstep _ _ _ ?_ ?_ (h₂.trans hx.2)
    · refine Nat.le_floor ?_
      push_cast
      rw [pow_succ]
      linarith [Nat.floor_le h₀]
    · refine Nat.lt_succ_iff.mp ((Nat.floor_lt (by rw [pow_succ]; linarith)).mpr ?_)
      push_cast
      rw [pow_succ]
      linarith [Nat.lt_floor_add_one (x * 2 ^ n)]
  -- the sum over all finer scales
  have htail : ∀ x ∈ Icc 0 R, ∀ n, |g x - g (dyadicFloor n x)| ≤ C * ρ ^ n / (1 - ρ) :=
    fun x hx n ↦ by
    have hsum : ∀ m, |g (dyadicFloor (n + m) x) - g (dyadicFloor n x)| ≤
        C * ρ ^ n / (1 - ρ) * (1 - ρ ^ m) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have h₁ := hfloor x hx (n + m)
        have h₂ := abs_sub_le (g (dyadicFloor (n + m + 1) x)) (g (dyadicFloor (n + m) x))
          (g (dyadicFloor n x))
        have h₃ : C * ρ ^ n / (1 - ρ) * (1 - ρ ^ m) + C * ρ ^ (n + m) =
            C * ρ ^ n / (1 - ρ) * (1 - ρ ^ (m + 1)) := by
          have : 1 - ρ ≠ 0 := by linarith
          field_simp
          ring
        have h₄ : C * ρ ^ (n + m + 1) ≤ C * ρ ^ (n + m) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ₀.le hρ₁.le (by lia)) hC
        rw [← add_assoc]
        linarith
    have hlim : Tendsto (fun m ↦ |g (dyadicFloor (n + m) x) - g (dyadicFloor n x)|) atTop
        (𝓝 |g x - g (dyadicFloor n x)|) := by
      have h₁ := (tendsto_dyadicFloor hx.1).comp (tendsto_add_atTop_nat n)
      refine (((hg.tendsto x).comp (h₁.congr fun m ↦ ?_)).sub_const _).abs
      simp [add_comm]
    refine le_of_tendsto hlim (.of_forall fun m ↦ (hsum m).trans ?_)
    refine mul_le_of_le_one_right (div_nonneg (by positivity) (by linarith)) ?_
    linarith [pow_pos hρ₀ m]
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (C / (1 - ρ)) + C := ⟨_, rfl⟩
  have hK₀ : 0 ≤ K := by
    have := div_nonneg hC (by linarith : 0 ≤ 1 - ρ)
    rw [hK]; positivity
  refine ⟨K / ρ, ?_⟩
  -- it is enough to consider `x < y`
  suffices hlt : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, x < y → y - x ≤ 1 →
      |g y - g x| ≤ K / ρ * (y - x) ^ q by
    intro x hx y hy hxy
    rcases lt_trichotomy x y with h₁ | rfl | h₁
    · rw [abs_sub_comm x, abs_of_pos (sub_pos.mpr h₁)] at *
      rw [abs_sub_comm]
      exact hlt x hx y hy h₁ hxy
    · simp [Real.zero_rpow hq.ne']
    · rw [abs_of_pos (sub_pos.mpr h₁)] at *
      exact hlt y hy x hx h₁ hxy
  intro x hx y hy hxy hle
  obtain ⟨n, hn₁, hn₂⟩ := exists_nat_pow_near_of_lt_one (sub_pos.mpr hxy) hle
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : |g (dyadicFloor n y) - g (dyadicFloor n x)| ≤ C * ρ ^ n := by
    refine hstep n _ _ (Nat.floor_le_floor (by gcongr)) ?_ ((dyadicFloor_le hy.1 n).trans hy.2)
    refine Nat.lt_succ_iff.mp ((Nat.floor_lt (mul_nonneg hy.1 (by positivity))).mpr ?_)
    have h₁ : (y - x) * 2 ^ n ≤ 1 := by
      calc (y - x) * 2 ^ n ≤ (1 / 2) ^ n * 2 ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
    push_cast
    linarith [Nat.lt_floor_add_one (x * 2 ^ n)]
  have h₁ := htail x hx n
  have h₂ := htail y hy n
  have h₃ : ρ ^ (n + 1) ≤ (y - x) ^ q := by
    rw [← hpow]
    exact Real.rpow_le_rpow (by positivity) hn₁.le hq.le
  calc |g y - g x| ≤ |g y - g (dyadicFloor n y)| + |g (dyadicFloor n y) - g (dyadicFloor n x)| +
        |g x - g (dyadicFloor n x)| := by
        rw [abs_sub_comm (g x)]
        refine le_trans (le_of_eq ?_) (abs_add_three _ _ _)
        congr 1
        ring
    _ ≤ K * ρ ^ n := by rw [hK]; linarith [show C * ρ ^ n / (1 - ρ) = C / (1 - ρ) * ρ ^ n by ring]
    _ = K / ρ * ρ ^ (n + 1) := by rw [pow_succ]; field_simp
    _ ≤ _ := by gcongr

/-- The tail of a centred Gaussian variable with a standard deviation of at most `b`: a power bound,
uniform in the variance. -/
theorem exists_gaussianReal_tail_le (p : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : ℝ≥0) (b l : ℝ), 0 ≤ b →
    (v : ℝ) ≤ b ^ 2 → 0 < l →
      gaussianReal 0 v {x | l < |x|} ≤ ENNReal.ofReal (K * (b / l) ^ p) := by
  refine ⟨∫ x, |x| ^ p ∂gaussianReal 0 1, integral_nonneg fun _ ↦ by positivity,
    fun v b l hb hv hl ↦ ?_⟩
  have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (√v * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    exact NNReal.eq (by simp)
  have hsv : √(v : ℝ) ≤ b := Real.sqrt_le_iff.mpr ⟨hb, hv⟩
  rw [hmap, Measure.map_apply (by fun_prop) (measurableSet_lt measurable_const (by fun_prop))]
  rcases hb.eq_or_lt with rfl | hb
  · have h₀ : √(v : ℝ) = 0 := le_antisymm hsv (Real.sqrt_nonneg _)
    have : (√(v : ℝ) * ·) ⁻¹' {x | l < |x|} = ∅ := by
      ext x
      simp [h₀, hl.le]
    rw [this, measure_empty]
    exact zero_le
  have hlb : 0 < (l / b) ^ p := by positivity
  have hint : Integrable (fun x : ℝ ↦ |x| ^ p) (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) p).integrable_norm_pow'
  have h := mul_meas_ge_le_integral_of_nonneg (.of_forall fun x ↦ by positivity) hint ((l / b) ^ p)
  calc _ ≤ gaussianReal 0 1 {x | (l / b) ^ p ≤ |x| ^ p} := by
        refine measure_mono fun x hx ↦ ?_
        have h₁ : l < √v * |x| := by simpa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using hx
        have h₂ : l / b ≤ |x| := by
          rw [div_le_iff₀ hb]
          nlinarith [abs_nonneg x]
        exact pow_le_pow_left₀ (by positivity) h₂ p
    _ = ENNReal.ofReal ((gaussianReal 0 1).real {x | (l / b) ^ p ≤ |x| ^ p}) := by
        rw [ofReal_measureReal]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← inv_div l b, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hlb, mul_comm]
        exact h

/-- **Hölder continuity of a Gaussian path.** If the increments of a continuous path are Gaussian,
with a variance of at most `V |x - y| ^ (2 H)`, then the path is Hölder continuous on bounded
intervals with every exponent below `H`. -/
theorem ae_holder_of_gaussian_increments {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} {H V : ℝ} (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (hV : 0 ≤ V)
    (hW : ∀ x y : ℝ≥0, ∃ v : ℝ≥0, (v : ℝ) ≤ V * |(x : ℝ) - y| ^ (2 * H) ∧
      HasLaw (fun ω ↦ W x ω - W y ω) (gaussianReal 0 v) P) {q : ℝ} (hq : q ∈ Ioo 0 H) :
    ∀ᵐ ω ∂P, ∀ R : ℝ≥0, ∃ C : ℝ, ∀ x ≤ R, ∀ y ≤ R,
      |W x ω - W y ω| ≤ C * |(x : ℝ) - y| ^ q := by
  -- the event `A K n`: some step of length `2⁻ⁿ` in `[0, K]` has a large increment
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℕ → Set Ω, A = fun K n ↦ ⋃ k ∈ Finset.range (K * 2 ^ n),
      {ω | ((1 / 2 : ℝ) ^ n) ^ q < |W ((k + 1 : ℕ) / 2 ^ n) ω - W (k / 2 ^ n) ω|} := ⟨_, rfl⟩
  have hAK : ∀ᵐ ω ∂P, ∀ K : ℕ, ∀ᶠ n in atTop, ω ∉ A K n := by
    rw [ae_all_iff]
    intro K
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (1 / 2) ^ (H - q) := ⟨_, rfl⟩
    have hρ₀ : 0 < ρ := hρ ▸ by positivity
    have hρ₁ : ρ < 1 := hρ ▸ Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith [hq.2])
    obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hρ₁
    obtain ⟨M, hM, htail⟩ := exists_gaussianReal_tail_le p
    have hAn : ∀ n, P (A K n) ≤ ENNReal.ofReal (K * (M * √V ^ p) * (2 * ρ ^ p) ^ n) := fun n ↦ by
      have hu : (0 : ℝ) < (1 / 2) ^ n := by positivity
      have hone : ∀ k : ℕ, P {ω | ((1 / 2 : ℝ) ^ n) ^ q <
          |W ((k + 1 : ℕ) / 2 ^ n) ω - W (k / 2 ^ n) ω|} ≤
            ENNReal.ofReal (M * √V ^ p * (ρ ^ p) ^ n) := fun k ↦ by
        obtain ⟨v, hv, hlaw⟩ := hW ((k + 1 : ℕ) / 2 ^ n) (k / 2 ^ n)
        have h₁ : |((((k + 1 : ℕ) / 2 ^ n : ℝ≥0) : ℝ)) - ((k / 2 ^ n : ℝ≥0) : ℝ)| =
            (1 / 2) ^ n := by
          push_cast
          rw [← sub_div, add_sub_cancel_left, one_div_pow, abs_of_pos (by positivity)]
        rw [h₁] at hv
        have hv₁ : (v : ℝ) ≤ (√V * ((1 / 2) ^ n) ^ H) ^ 2 := by
          rwa [mul_pow, Real.sq_sqrt hV, ← Real.rpow_natCast (_ ^ H), ← Real.rpow_mul hu.le,
            mul_comm H]
        have h₂ := htail v _ (((1 / 2) ^ n) ^ q) (by positivity) hv₁ (by positivity)
        rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable
          (measurableSet_lt measurable_const (by fun_prop))] at h₂
        refine h₂.trans_eq ?_
        rw [mul_div_assoc, ← Real.rpow_sub hu, ← Real.rpow_pow_comm (by norm_num), ← hρ, mul_pow,
          pow_right_comm, mul_assoc]
      rw [hA]
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _
        fun k _ ↦ hone k).trans_eq ?_)
      rw [Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_pow]
      congr 1
      push_cast
      ring
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (tsum_le_tsum hAn))
    exact ((summable_geometric_of_lt_one (by positivity)
      (by linarith)).mul_left _).tsum_ofReal_ne_top
  filter_upwards [hc, hAK] with ω hω hAω R
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x ↦ W x.toNNReal ω := ⟨_, rfl⟩
  have hgc : Continuous g := hg ▸ hω.comp continuous_real_toNNReal
  obtain ⟨K, hK⟩ := exists_nat_ge R
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hgc.continuousOn (s := Icc (0 : ℝ) K))
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, Nat.cast_nonneg K⟩)
  have hB₂ : ∀ x ∈ Icc (0 : ℝ) K, ∀ y ∈ Icc (0 : ℝ) K, |g x - g y| ≤ 2 * B := fun x hx y hy ↦ by
    linarith [abs_sub (g x) (g y), hB x hx, hB y hy, Real.norm_eq_abs (g x), Real.norm_eq_abs (g y)]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hAω K)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ((1 / 2) ^ N) ^ q := ⟨_, rfl⟩
  have hu₀ : 0 < u := hu ▸ by positivity
  obtain ⟨C, hC⟩ := exists_abs_sub_le_of_dyadic (g := g) hgc hq.1 (C := 1 + 2 * B / u)
    (by positivity) (R := K) fun n k hk ↦ by
      have hun : 0 < ((1 / 2 : ℝ) ^ n) ^ q := by positivity
      rcases le_total N n with hn | hn
      · -- a fine scale
        have hkK : k ∈ Finset.range (K * 2 ^ n) := by
          rw [div_le_iff₀ (by positivity)] at hk
          have : k + 1 ≤ K * 2 ^ n := by exact_mod_cast hk
          exact Finset.mem_range.mpr this
        have h₁ := hN n hn
        rw [hA] at h₁
        simp only [mem_iUnion, not_exists] at h₁
        have h₂ : |W ((k + 1 : ℕ) / 2 ^ n) ω - W (k / 2 ^ n) ω| ≤ ((1 / 2 : ℝ) ^ n) ^ q :=
          not_lt.mp (h₁ k hkK)
        have h₃ : ∀ j : ℕ, ((j : ℝ) / 2 ^ n).toNNReal = j / 2 ^ n := fun j ↦ NNReal.eq (by
          rw [Real.coe_toNNReal _ (by positivity)]
          push_cast
          rfl)
        simp only [hg, h₃]
        refine h₂.trans (le_mul_of_one_le_left hun.le ?_)
        linarith [div_nonneg (by positivity : 0 ≤ 2 * B) hu₀.le]
      · -- one of the finitely many coarse scales
        have h₁ : u ≤ ((1 / 2 : ℝ) ^ n) ^ q := by
          rw [hu]
          exact Real.rpow_le_rpow (by positivity)
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) hq.1.le
        have h₂ : ((k : ℕ) : ℝ) / 2 ^ n ≤ ((k + 1 : ℕ) : ℝ) / 2 ^ n := by
          gcongr
          exact k.le_succ
        refine (hB₂ _ ⟨by positivity, hk⟩ _ ⟨by positivity, h₂.trans hk⟩).trans ?_
        calc 2 * B = 2 * B / u * u := by field_simp
          _ ≤ (1 + 2 * B / u) * ((1 / 2) ^ n) ^ q := by
              gcongr
              linarith
  refine ⟨|C| + 2 * B, fun x hx y hy ↦ ?_⟩
  have hx' : (x : ℝ) ∈ Icc (0 : ℝ) K := ⟨x.coe_nonneg, by exact_mod_cast hx.trans hK⟩
  have hy' : (y : ℝ) ∈ Icc (0 : ℝ) K := ⟨y.coe_nonneg, by exact_mod_cast hy.trans hK⟩
  have hgx : ∀ x : ℝ≥0, g x = W x ω := fun x ↦ by rw [hg]; simp
  rw [← hgx, ← hgx, add_mul]
  have h₀ : 0 ≤ |(x : ℝ) - y| ^ q := by positivity
  rcases le_total |(x : ℝ) - y| 1 with h₁ | h₁
  · have h₂ := hC x hx' y hy' h₁
    have h₃ := mul_le_mul_of_nonneg_right (le_abs_self C) h₀
    have h₄ : 0 ≤ 2 * B * |(x : ℝ) - y| ^ q := by positivity
    linarith
  · have h₂ := hB₂ x hx' y hy'
    have h₃ : 2 * B ≤ 2 * B * |(x : ℝ) - y| ^ q :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h₁ hq.1.le)
    have h₄ : 0 ≤ |C| * |(x : ℝ) - y| ^ q := by positivity
    linarith

/-- A path that is Hölder continuous on bounded intervals is continuous. -/
theorem continuous_of_forall_abs_sub_le {w : ℝ≥0 → ℝ} {q : ℝ} (hq : 0 < q)
    (h : ∀ R : ℝ≥0, ∃ C : ℝ, ∀ x ≤ R, ∀ y ≤ R, |w x - w y| ≤ C * |(x : ℝ) - y| ^ q) :
    Continuous w := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨C, hC⟩ := h (x + 1)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun y : ℝ≥0 ↦ C * |(y : ℝ) - x| ^ q) (𝓝 x) (𝓝 0) := by
    have h : Continuous fun y : ℝ≥0 ↦ C * |(y : ℝ) - x| ^ q :=
      continuous_const.mul ((by fun_prop : Continuous fun y : ℝ≥0 ↦ |(y : ℝ) - x|).rpow_const
        fun _ ↦ Or.inr hq.le)
    simpa [Real.zero_rpow hq.ne'] using h.tendsto x
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Iio_mem_nhds (lt_add_one x)] with y hy
  exact hC y (mem_Iio.mp hy).le x (le_add_of_nonneg_right zero_le)

end TimeMonotoneODEs
