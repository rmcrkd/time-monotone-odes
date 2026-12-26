/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import Mathlib

/-!
# Fractional integrals and derivatives of Hölder functions

For functions on `[0, ∞)`. Mathlib does not have these operators. The fractional derivative is in
the form of Marchaud, which needs no derivative; `FractionalDerivative.lean` proves that it is the
derivative of a fractional integral.

* `fracIntegral`, `fracDeriv`: the definitions. A fractional integral is a fractional derivative of
  negative order (`fracIntegral_eq_fracDeriv`).
* `abs_fracDeriv_sub_le`: a fractional derivative of order `α` lowers the Hölder exponent by `α`,
  and a fractional integral raises it, as long as the new exponent is in `(0, 1)` (Hardy and
  Littlewood).
* `abs_fracIntegral_sub_le`: a fractional integral of order `β ≥ 1` is Lipschitz continuous.
* `fracDeriv_mul`: the scaling.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeMonotoneODEs

/-- The fractional derivative of order `α` of a function on `[0, ∞)`, in the form of Marchaud. -/
noncomputable def fracDeriv (α : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.Gamma (1 - α))⁻¹ *
    (x ^ (-α) * g x + α * ∫ u in 0..x, (g x - g u) * (x - u) ^ (-α - 1))

/-- The fractional integral of order `β` of a function on `[0, ∞)` (Riemann and Liouville). -/
noncomputable def fracIntegral (β : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.Gamma β)⁻¹ * ∫ u in 0..x, (x - u) ^ (β - 1) * g u

section kernel

variable {α θ δ s h x y : ℝ}

theorem rpow_mul_sub_le (hθ : 0 ≤ θ) (hδ : δ = θ - α) (hδ₁ : δ < 1) (hs : 0 < s)
    (hh : 0 ≤ h) : s ^ θ * (s ^ (-α - 1) - (s + h) ^ (-α - 1)) ≤
      (α + 1) / (1 - δ) * (s ^ (δ - 1) - (s + h) ^ (δ - 1)) := by
  have hp : 0 < 1 - δ := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = (s + h) / s := ⟨_, rfl⟩
  have ht₀ : 0 < t := by rw [ht]; positivity
  have hst : s + h = s * t := by rw [ht]; field_simp
  -- Bernoulli's inequality
  have h₁ := one_add_mul_self_le_rpow_one_add (s := t ^ (δ - 1) - 1)
    (by linarith [Real.rpow_nonneg ht₀.le (δ - 1)])
    (show 1 ≤ (α + 1) / (1 - δ) by rw [one_le_div hp]; linarith)
  rw [add_sub_cancel, ← Real.rpow_mul ht₀.le,
    show (δ - 1) * ((α + 1) / (1 - δ)) = -α - 1 by field_simp; ring] at h₁
  have h₂ : s ^ θ * s ^ (-α - 1) = s ^ (δ - 1) := by rw [← Real.rpow_add hs, hδ]; congr 1; ring
  rw [hst, Real.mul_rpow hs.le ht₀.le, Real.mul_rpow hs.le ht₀.le]
  calc _ = s ^ θ * s ^ (-α - 1) * (1 - t ^ (-α - 1)) := by ring
    _ ≤ s ^ θ * s ^ (-α - 1) * ((α + 1) / (1 - δ) * (1 - t ^ (δ - 1))) := by
        gcongr
        linarith
    _ = _ := by rw [h₂]; ring

theorem integral_sub_rpow {r : ℝ} (hr : -1 < r) (x y : ℝ) :
    ∫ u in x..y, (y - u) ^ r = (y - x) ^ (r + 1) / (r + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ r) y, sub_self,
    integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]

theorem intervalIntegrable_sub_rpow {r : ℝ} (hr : -1 < r) (x y z : ℝ) :
    IntervalIntegrable (fun u ↦ (z - u) ^ r) volume x y := by
  simpa using
    (intervalIntegral.intervalIntegrable_rpow' hr (a := z - x) (b := z - y)).comp_sub_left z

/-- `α` times the integral of the kernel up to a distance `y - x` from its singularity. -/
theorem mul_integral_sub_rpow (hx : 0 ≤ x) (hxy : x < y) :
    α * ∫ u in 0..x, (y - u) ^ (-α - 1) = (y - x) ^ (-α) - y ^ (-α) := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  rw [intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ (-α - 1)) y, sub_zero,
    integral_rpow (Or.inr ⟨fun h ↦ hα (by linarith), ?_⟩), sub_add_cancel]
  · field_simp
    ring
  · rw [uIcc_of_le (by linarith)]
    exact fun h ↦ by linarith [h.1]

theorem rpow_sub_rpow_le (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hx : 0 ≤ x) (hxy : x ≤ y) :
    y ^ δ - x ^ δ ≤ (y - x) ^ δ := by
  have := Real.rpow_add_le_add_rpow hx (sub_nonneg.mpr hxy) hδ₀.le hδ₁
  rw [add_sub_cancel] at this
  linarith

theorem rpow_mul_abs_sub_le (hδ : δ = θ - α) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hθ : 0 ≤ θ)
    (hx : 0 < x) (hxy : x < y) :
    x ^ θ * |y ^ (-α) - x ^ (-α)| ≤ |α| / δ * (y - x) ^ δ := by
  have hy := hx.trans hxy
  have h₀ : (0 : ℝ) ∉ uIcc x y := by
    rw [uIcc_of_le hxy.le]
    exact fun h ↦ by linarith [h.1]
  have h₁ : y ^ (-α) - x ^ (-α) = -α * ∫ r in x..y, r ^ (-α - 1) := by
    rcases eq_or_ne α 0 with rfl | hα
    · simp
    rw [integral_rpow (Or.inr ⟨fun h ↦ hα (by linarith), h₀⟩), sub_add_cancel]
    field_simp
  have h₂ : 0 ≤ ∫ r in x..y, r ^ (-α - 1) :=
    intervalIntegral.integral_nonneg hxy.le fun r hr ↦ Real.rpow_nonneg (by linarith [hr.1]) _
  have h₃ : x ^ θ * ∫ r in x..y, r ^ (-α - 1) ≤ (y ^ δ - x ^ δ) / δ := by
    calc _ = ∫ r in x..y, x ^ θ * r ^ (-α - 1) := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ r in x..y, r ^ (δ - 1) := by
          refine intervalIntegral.integral_mono_on hxy.le
            ((intervalIntegral.intervalIntegrable_rpow (Or.inr h₀)).const_mul _)
            (intervalIntegral.intervalIntegrable_rpow (Or.inr h₀)) fun r hr ↦ ?_
          have hr₀ : 0 < r := by linarith [hr.1]
          calc x ^ θ * r ^ (-α - 1) ≤ r ^ θ * r ^ (-α - 1) := by
                gcongr
                exact hr.1
            _ = _ := by rw [← Real.rpow_add hr₀, hδ]; congr 1; ring
      _ = _ := by rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel]
  rw [h₁, abs_mul, abs_neg, abs_of_nonneg h₂]
  calc _ = |α| * (x ^ θ * ∫ r in x..y, r ^ (-α - 1)) := by ring
    _ ≤ |α| * ((y ^ δ - x ^ δ) / δ) := by gcongr
    _ ≤ |α| * ((y - x) ^ δ / δ) := by gcongr; exact rpow_sub_rpow_le hδ₀ hδ₁ hx.le hxy.le
    _ = _ := by ring

end kernel

section holder

variable {g : ℝ → ℝ} {α θ δ C R x y : ℝ}

/-- The integrand of the fractional derivative is integrable. -/
theorem intervalIntegrable_fracDeriv (hg : ContinuousOn g (Icc 0 R)) (hδ : δ = θ - α)
    (hδ₀ : 0 < δ) (hC : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |g x - g y| ≤ C * |x - y| ^ θ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbR : b ≤ R) :
    IntervalIntegrable (fun u ↦ (g b - g u) * (b - u) ^ (-α - 1)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  have hsub : Ioo a b ⊆ Icc 0 R := fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h₁ : IntegrableOn (fun u ↦ C * (b - u) ^ (δ - 1)) (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
      ((intervalIntegrable_sub_rpow (by linarith) a b b).const_mul C)
  refine h₁.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    exact (continuousOn_const.sub (hg.mono hsub)).mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun u hu ↦
        Or.inl (sub_pos.mpr hu.2).ne')
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun u hu ↦ ?_)
    have hbu : 0 < b - u := sub_pos.mpr hu.2
    have h₂ := hC b ⟨ha.trans hab, hbR⟩ u (hsub hu)
    rw [abs_of_pos hbu] at h₂
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hbu.le _)]
    calc _ ≤ C * (b - u) ^ θ * (b - u) ^ (-α - 1) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hbu, hδ]; congr 2; ring

/-- **The fractional derivative of a Hölder function** (Hardy and Littlewood). If `g` is Hölder
continuous on `[0, R]` with the exponent `θ` and `g 0 = 0`, then its fractional derivative of order
`α` is Hölder continuous with the exponent `θ - α`, if this is in `(0, 1)`. The order `α` may be
negative: then this is a statement on fractional integrals. -/
theorem abs_fracDeriv_sub_le (hg : ContinuousOn g (Icc 0 R)) (hg₀ : g 0 = 0) (hθ₀ : 0 ≤ θ)
    (hδ : δ = θ - α) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hC₀ : 0 ≤ C)
    (hC : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |g x - g y| ≤ C * |x - y| ^ θ) :
    ∃ K, ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
      |fracDeriv α g x - fracDeriv α g y| ≤ K * |x - y| ^ δ := by
  have hα : -1 < α := by linarith
  have hp : 0 < 1 - δ := by linarith
  obtain ⟨K, hK⟩ : ∃ K, K = |(Real.Gamma (1 - α))⁻¹| *
    (C * (1 + |α| / δ + |α| / δ + |α| * ((α + 1) / (1 - δ)) / δ)) := ⟨_, rfl⟩
  have hK₀ : 0 ≤ K := by
    have : 0 < α + 1 := by linarith
    rw [hK]
    positivity
  suffices hlt : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, x < y →
      |fracDeriv α g y - fracDeriv α g x| ≤ K * (y - x) ^ δ by
    refine ⟨K, fun x hx y hy ↦ ?_⟩
    rcases lt_trichotomy x y with h | rfl | h
    · rw [abs_sub_comm, abs_sub_comm x, abs_of_pos (sub_pos.mpr h)]
      exact hlt x hx y hy h
    · simp [Real.zero_rpow hδ₀.ne']
    · rw [abs_of_pos (sub_pos.mpr h)]
      exact hlt y hy x hx h
  intro x hx y hy hxy
  have hh : 0 < y - x := sub_pos.mpr hxy
  have hy₀ : 0 < y := hx.1.trans_lt hxy
  have hxx := intervalIntegrable_fracDeriv hg hδ hδ₀ hC le_rfl hx.1 hx.2
  have hyy := intervalIntegrable_fracDeriv hg hδ hδ₀ hC le_rfl hy₀.le hy.2
  have hsubxy : uIcc 0 x ⊆ uIcc 0 y := by
    rw [uIcc_of_le hx.1, uIcc_of_le hy₀.le]
    exact Icc_subset_Icc_right hxy.le
  have hyx := hyy.mono_set hsubxy
  have hyx' := hyy.mono_set (show uIcc x y ⊆ uIcc 0 y by
    rw [uIcc_of_le hxy.le, uIcc_of_le hy₀.le]
    exact Icc_subset_Icc_left hx.1)
  have hker : IntervalIntegrable (fun u ↦ (y - u) ^ (-α - 1)) volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_const.sub continuousOn_id).rpow_const fun u hu ↦ Or.inl ?_
    rw [uIcc_of_le hx.1] at hu
    exact (show 0 < y - u by linarith [hu.2]).ne'
  have hxy' : IntervalIntegrable (fun u ↦ (g x - g u) * (y - u) ^ (-α - 1)) volume 0 x := by
    refine (hyx.sub (hker.const_mul (g y - g x))).congr fun u _ ↦ ?_
    change (g y - g u) * (y - u) ^ (-α - 1) - (g y - g x) * (y - u) ^ (-α - 1) = _
    ring
  -- the four parts of the difference
  have hsplit : (y ^ (-α) * g y + α * ∫ u in 0..y, (g y - g u) * (y - u) ^ (-α - 1)) -
      (x ^ (-α) * g x + α * ∫ u in 0..x, (g x - g u) * (x - u) ^ (-α - 1)) =
        g x * (y ^ (-α) - x ^ (-α)) + (g y - g x) * (y - x) ^ (-α) +
          α * (∫ u in 0..x, (g x - g u) * ((y - u) ^ (-α - 1) - (x - u) ^ (-α - 1))) +
            α * ∫ u in x..y, (g y - g u) * (y - u) ^ (-α - 1) := by
    have h₁ := intervalIntegral.integral_add_adjacent_intervals hyx hyx'
    have h₂ : ∫ u in 0..x, (g y - g u) * (y - u) ^ (-α - 1) =
        (g y - g x) * (∫ u in 0..x, (y - u) ^ (-α - 1)) +
          ∫ u in 0..x, (g x - g u) * (y - u) ^ (-α - 1) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        (hker.const_mul _) hxy']
      congr 1
      ext u
      ring
    have h₃ : ∫ u in 0..x, (g x - g u) * ((y - u) ^ (-α - 1) - (x - u) ^ (-α - 1)) =
        (∫ u in 0..x, (g x - g u) * (y - u) ^ (-α - 1)) -
          ∫ u in 0..x, (g x - g u) * (x - u) ^ (-α - 1) := by
      rw [← intervalIntegral.integral_sub hxy' hxx]
      congr 1
      ext u
      ring
    have h₄ := mul_integral_sub_rpow (α := α) hx.1 hxy
    rw [← h₁, h₂, h₃]
    linear_combination (g y - g x) * h₄
  have hhδ : 0 ≤ (y - x) ^ δ := by positivity
  have h₁ : |g x * (y ^ (-α) - x ^ (-α))| ≤ C * (|α| / δ * (y - x) ^ δ) := by
    rcases hx.1.eq_or_lt with rfl | hx₀
    · rw [hg₀, zero_mul, abs_zero]
      positivity
    have h := hC x hx 0 ⟨le_rfl, hx.1.trans hx.2⟩
    rw [hg₀, sub_zero, sub_zero, abs_of_pos hx₀] at h
    rw [abs_mul]
    calc _ ≤ C * x ^ θ * |y ^ (-α) - x ^ (-α)| := by gcongr
      _ = C * (x ^ θ * |y ^ (-α) - x ^ (-α)|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_mul_abs_sub_le hδ hδ₀ hδ₁.le hθ₀ hx₀ hxy) hC₀
  have h₂ : |(g y - g x) * (y - x) ^ (-α)| ≤ C * (y - x) ^ δ := by
    have h := hC y hy x hx
    rw [abs_of_pos hh] at h
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hh.le _)]
    calc _ ≤ C * (y - x) ^ θ * (y - x) ^ (-α) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hh, hδ]; rfl
  have h₃ : |∫ u in 0..x, (g x - g u) * ((y - u) ^ (-α - 1) - (x - u) ^ (-α - 1))| ≤
      C * ((α + 1) / (1 - δ)) * ((y - x) ^ δ / δ) := by
    have hint : IntervalIntegrable (fun u ↦ C * ((α + 1) / (1 - δ)) *
        ((x - u) ^ (δ - 1) - (y - u) ^ (δ - 1))) volume 0 x :=
      ((intervalIntegrable_sub_rpow (by linarith) 0 x x).sub
        (intervalIntegrable_sub_rpow (by linarith) 0 x y)).const_mul _
    have hle := intervalIntegral.norm_integral_le_of_norm_le hx.1
      (f := fun u ↦ (g x - g u) * ((y - u) ^ (-α - 1) - (x - u) ^ (-α - 1)))
      ((Measure.ae_ne volume x).mono fun u hux hu ↦ ?_) hint
    · refine hle.trans ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (intervalIntegrable_sub_rpow (by linarith) 0 x x)
        (intervalIntegrable_sub_rpow (by linarith) 0 x y), integral_sub_rpow (by linarith),
        intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ (δ - 1)) y,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, sub_zero, sub_zero, ← sub_div]
      have : 0 < α + 1 := by linarith
      gcongr
      linarith [Real.rpow_le_rpow hx.1 hxy.le hδ₀.le]
    · have hs : 0 < x - u := sub_pos.mpr (hu.2.lt_of_ne hux)
      have hle : (y - u) ^ (-α - 1) ≤ (x - u) ^ (-α - 1) :=
        Real.rpow_le_rpow_of_nonpos hs (by linarith) (by linarith)
      have h := hC x hx u ⟨hu.1.le, hu.2.trans hx.2⟩
      rw [abs_of_pos hs] at h
      have hk := rpow_mul_sub_le hθ₀ hδ hδ₁ hs hh.le
      rw [show x - u + (y - x) = y - u by ring] at hk
      rw [Real.norm_eq_abs, abs_mul, abs_sub_comm ((y - u) ^ (-α - 1)),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      calc _ ≤ C * (x - u) ^ θ * ((x - u) ^ (-α - 1) - (y - u) ^ (-α - 1)) := by
            gcongr
        _ = C * ((x - u) ^ θ * ((x - u) ^ (-α - 1) - (y - u) ^ (-α - 1))) := by ring
        _ ≤ C * ((α + 1) / (1 - δ) * ((x - u) ^ (δ - 1) - (y - u) ^ (δ - 1))) := by gcongr
        _ = _ := by ring
  have h₄ : |∫ u in x..y, (g y - g u) * (y - u) ^ (-α - 1)| ≤ C * ((y - x) ^ δ / δ) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le hxy.le
      (f := fun u ↦ (g y - g u) * (y - u) ^ (-α - 1)) (.of_forall fun u hu ↦ ?_)
      ((intervalIntegrable_sub_rpow (r := δ - 1) (by linarith) x y y).const_mul C)
    · refine hle.trans (le_of_eq ?_)
      rw [intervalIntegral.integral_const_mul, integral_sub_rpow (by linarith), sub_add_cancel]
    · rcases hu.2.eq_or_lt with rfl | huy
      · rw [sub_self, zero_mul, norm_zero]
        exact mul_nonneg hC₀ (Real.rpow_nonneg (sub_self _).ge _)
      have hs : 0 < y - u := sub_pos.mpr huy
      have h := hC y hy u ⟨by linarith [hx.1, hu.1], hu.2.trans hy.2⟩
      rw [abs_of_pos hs] at h
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs.le _)]
      calc _ ≤ C * (y - u) ^ θ * (y - u) ^ (-α - 1) := by gcongr
        _ = _ := by rw [mul_assoc, ← Real.rpow_add hs, hδ]; congr 2; ring
  rw [fracDeriv, fracDeriv, ← mul_sub, hsplit, abs_mul, hK, mul_assoc |(Real.Gamma (1 - α))⁻¹|]
  gcongr
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_three _ _ _) _).trans ?_)
  rw [abs_mul α, abs_mul α]
  calc _ ≤ C * (|α| / δ * (y - x) ^ δ) + C * (y - x) ^ δ +
        |α| * (C * ((α + 1) / (1 - δ)) * ((y - x) ^ δ / δ)) + |α| * (C * ((y - x) ^ δ / δ)) := by
        gcongr
    _ = _ := by ring

/-- A fractional integral is a fractional derivative of negative order. -/
theorem fracIntegral_eq_fracDeriv {β : ℝ} (hβ : 0 < β) {g : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hg : ContinuousOn g (Icc 0 x)) : fracIntegral β g x = fracDeriv (-β) g x := by
  have hker := intervalIntegrable_sub_rpow (r := β - 1) (by linarith) 0 x x
  have h₁ : IntervalIntegrable (fun u ↦ (x - u) ^ (β - 1) * g u) volume 0 x :=
    hker.mul_continuousOn (by rwa [uIcc_of_le hx])
  have h₂ : ∫ u in 0..x, (g x - g u) * (x - u) ^ (β - 1) =
      g x * (x ^ β / β) - ∫ u in 0..x, (x - u) ^ (β - 1) * g u := by
    have h₃ := integral_sub_rpow (r := β - 1) (by linarith) 0 x
    rw [sub_zero, sub_add_cancel] at h₃
    rw [← h₃, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hker.const_mul _) h₁]
    congr 1
    ext u
    ring
  rw [fracIntegral, fracDeriv, neg_neg, h₂, sub_neg_eq_add, add_comm 1 β,
    Real.Gamma_add_one hβ.ne', mul_inv]
  field_simp
  ring

end holder

section scaling

variable {g g' : ℝ → ℝ} {α x : ℝ}

theorem fracDeriv_congr (hx : 0 ≤ x) (h : ∀ u ∈ Icc 0 x, g u = g' u) :
    fracDeriv α g x = fracDeriv α g' x := by
  have h₁ : ∫ u in 0..x, (g x - g u) * (x - u) ^ (-α - 1) =
      ∫ u in 0..x, (g' x - g' u) * (x - u) ^ (-α - 1) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hx] at hu
      simp only [h u hu, h x ⟨hx, le_rfl⟩]
  rw [fracDeriv, fracDeriv, h₁, h x ⟨hx, le_rfl⟩]

@[simp]
theorem fracDeriv_zero : fracDeriv α (fun _ ↦ 0) x = 0 := by simp [fracDeriv]

theorem fracDeriv_const_mul (c : ℝ) : fracDeriv α (fun u ↦ c * g u) x = c * fracDeriv α g x := by
  have h₁ : ∀ u, (c * g x - c * g u) * (x - u) ^ (-α - 1) =
      c * ((g x - g u) * (x - u) ^ (-α - 1)) := fun u ↦ by ring
  simp only [fracDeriv, h₁, intervalIntegral.integral_const_mul]
  ring

/-- The scaling of the fractional derivative. -/
theorem fracDeriv_mul {l : ℝ} (hl : 0 < l) (hx : 0 ≤ x) :
    fracDeriv α g (l * x) = l ^ (-α) * fracDeriv α (fun u ↦ g (l * u)) x := by
  have h₁ := intervalIntegral.integral_comp_mul_left (a := 0) (b := x)
    (fun v ↦ (g (l * x) - g v) * (l * x - v) ^ (-α - 1)) hl.ne'
  have h₂ : ∫ u in 0..x, (g (l * x) - g (l * u)) * (l * x - l * u) ^ (-α - 1) =
      l ^ (-α - 1) * ∫ u in 0..x, (g (l * x) - g (l * u)) * (x - u) ^ (-α - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hx] at hu
    rw [← mul_sub, Real.mul_rpow hl.le (sub_nonneg.mpr hu.2)]
    ring
  rw [h₂, mul_zero, smul_eq_mul, Real.rpow_sub_one hl.ne'] at h₁
  have h₃ : ∫ v in 0..l * x, (g (l * x) - g v) * (l * x - v) ^ (-α - 1) =
      l ^ (-α) * ∫ u in 0..x, (g (l * x) - g (l * u)) * (x - u) ^ (-α - 1) := by
    field_simp at h₁
    exact h₁.symm
  rw [fracDeriv, fracDeriv, h₃, Real.mul_rpow hl.le hx]
  ring

end scaling

/-- A fractional integral of order `β ≥ 1` of a bounded function is Lipschitz continuous. -/
theorem abs_fracIntegral_sub_le {g : ℝ → ℝ} {β C R : ℝ} (hβ : 1 ≤ β)
    (hg : ContinuousOn g (Icc 0 R)) (hC : ∀ x ∈ Icc 0 R, |g x| ≤ C) :
    ∃ K, ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
      |fracIntegral β g x - fracIntegral β g y| ≤ K * |x - y| := by
  obtain ⟨K, hK⟩ : ∃ K, K = |(Real.Gamma β)⁻¹| * (C * R ^ (β - 1)) := ⟨_, rfl⟩
  suffices hlt : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, x ≤ y →
      |fracIntegral β g y - fracIntegral β g x| ≤ K * (y - x) by
    refine ⟨K, fun x hx y hy ↦ ?_⟩
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hlt x hx y hy h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hlt y hy x hx h
  intro x hx y hy hxy
  have hβ' : 0 ≤ β - 1 := by linarith
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC x hx)
  have hker : ∀ z a b : ℝ, IntervalIntegrable (fun u ↦ (z - u) ^ (β - 1)) volume a b :=
    fun z a b ↦ ((continuous_const.sub continuous_id).rpow_const
      fun _ ↦ Or.inr hβ').intervalIntegrable a b
  have hgi : ∀ a ∈ Icc 0 R, ∀ b ∈ Icc 0 R, ∀ z,
      IntervalIntegrable (fun u ↦ (z - u) ^ (β - 1) * g u) volume a b := fun a ha b hb z ↦
    (hker z a b).mul_continuousOn (hg.mono (uIcc_subset_Icc ha hb))
  have h₀ : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hx.1.trans hx.2⟩
  have hsplit : (∫ u in 0..y, (y - u) ^ (β - 1) * g u) - ∫ u in 0..x, (x - u) ^ (β - 1) * g u =
      (∫ u in 0..x, ((y - u) ^ (β - 1) - (x - u) ^ (β - 1)) * g u) +
        ∫ u in x..y, (y - u) ^ (β - 1) * g u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hgi 0 h₀ x hx y) (hgi x hx y hy y),
      add_sub_right_comm, ← intervalIntegral.integral_sub (hgi 0 h₀ x hx y) (hgi 0 h₀ x hx x)]
    congr 2
    ext u
    ring
  have h₁ : |∫ u in 0..x, ((y - u) ^ (β - 1) - (x - u) ^ (β - 1)) * g u| ≤
      ∫ u in 0..x, C * ((y - u) ^ (β - 1) - (x - u) ^ (β - 1)) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hx.1 (.of_forall fun u hu ↦ ?_)
      (((hker y 0 x).sub (hker x 0 x)).const_mul C)
    have h₂ : (x - u) ^ (β - 1) ≤ (y - u) ^ (β - 1) :=
      Real.rpow_le_rpow (sub_nonneg.mpr hu.2) (by linarith) hβ'
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr h₂), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC u ⟨hu.1.le, hu.2.trans hx.2⟩) (sub_nonneg.mpr h₂)
  have h₂ : |∫ u in x..y, (y - u) ^ (β - 1) * g u| ≤ ∫ u in x..y, C * (y - u) ^ (β - 1) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hxy (.of_forall fun u hu ↦ ?_)
      ((hker y x y).const_mul C)
    have h₃ : 0 ≤ (y - u) ^ (β - 1) := Real.rpow_nonneg (sub_nonneg.mpr hu.2) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h₃, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC u ⟨hx.1.trans hu.1.le, hu.2.trans hy.2⟩) h₃
  -- together the two bounds are `C` times the integral of the kernel over `[x, y]`
  have h₃ : (∫ u in 0..x, C * ((y - u) ^ (β - 1) - (x - u) ^ (β - 1))) +
      ∫ u in x..y, C * (y - u) ^ (β - 1) = C * ∫ s in x..y, s ^ (β - 1) := by
    have hs : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ ↦ s ^ (β - 1)) volume a b := fun a b ↦
      (continuous_id.rpow_const fun _ ↦ Or.inr hβ').intervalIntegrable a b
    have h₄ := intervalIntegral.integral_add_adjacent_intervals (hker y 0 x) (hker y x y)
    have h₅ : ∀ z : ℝ, ∫ u in 0..z, (z - u) ^ (β - 1) = ∫ s in 0..z, s ^ (β - 1) := fun z ↦ by
      rw [intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ (β - 1)) z, sub_self, sub_zero]
    have h₆ := intervalIntegral.integral_add_adjacent_intervals (hs 0 x) (hs x y)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hker y 0 x) (hker x 0 x), h₅ x]
    rw [h₅ y] at h₄
    linear_combination C * h₄ - C * h₆
  have h₄ : ∫ s in x..y, s ^ (β - 1) ≤ R ^ (β - 1) * (y - x) := by
    have h₅ := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y)
      (f := fun s : ℝ ↦ s ^ (β - 1)) (C := R ^ (β - 1)) fun s hs ↦ by
        rw [uIoc_of_le hxy] at hs
        have hs₀ : 0 ≤ s := hx.1.trans hs.1.le
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hs₀ _)]
        exact Real.rpow_le_rpow hs₀ (hs.2.trans hy.2) hβ'
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h₅
    exact (le_abs_self _).trans h₅
  rw [fracIntegral, fracIntegral, ← mul_sub, hsplit, abs_mul, hK, mul_assoc]
  gcongr
  calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add h₁ h₂)
    _ = _ := h₃
    _ ≤ C * (R ^ (β - 1) * (y - x)) := by gcongr
    _ = _ := by ring

end TimeMonotoneODEs
