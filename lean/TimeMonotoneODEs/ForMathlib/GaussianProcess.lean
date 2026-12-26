/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import Mathlib

/-!
# Gaussian vectors and processes

Two facts that Mathlib does not have, not specific to this work.

* `identDistrib_of_covariance_eq`: two centred Gaussian vectors with the same covariances have the
  same law.
* `isGaussianProcess_of_orthogonal`: if each variable of a process is in the closed linear span in
  `L²` of a centred Gaussian process, then it is a Gaussian process. The hypothesis is stated by
  orthogonality, so for an integral of the process it follows from Fubini's theorem.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal InnerProductSpace

namespace TimeMonotoneODEs

section law

variable {ι Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'}

/-- The mean and the variance of a linear form of a centred Gaussian vector, in coordinates. -/
theorem integral_and_variance_dual [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (hX₀ : ∀ i, P[X i] = 0)
    (L : StrongDual ℝ (ι → ℝ)) : ∫ x, L x ∂P.map (fun ω i ↦ X i ω) = 0 ∧
      Var[L; P.map fun ω i ↦ X i ω] =
        ∑ i, ∑ j, L (Pi.single i 1) * L (Pi.single j 1) * cov[X i, X j; P] := by
  have hP := hX.isProbabilityMeasure
  have hL : (L ∘ fun ω i ↦ X i ω) = fun ω ↦ ∑ i, L (Pi.single i 1) * X i ω := by
    ext ω
    simp only [Function.comp]
    conv_lhs => rw [← Finset.univ_sum_single (fun i ↦ X i ω), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show Pi.single i (X i ω) = X i ω • Pi.single i (1 : ℝ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  have hint : ∀ i, MemLp (fun ω ↦ L (Pi.single i 1) * X i ω) 2 P := fun i ↦
    (hX.eval i).memLp_two.const_mul _
  constructor
  · rw [integral_map hX.aemeasurable (by fun_prop)]
    change ∫ ω, (L ∘ fun ω i ↦ X i ω) ω ∂P = 0
    rw [hL, integral_finsetSum _ fun i _ ↦ (hint i).integrable one_le_two]
    simp [integral_const_mul, hX₀]
  · rw [variance_map (by fun_prop) hX.aemeasurable, hL,
      ← covariance_self (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hint i).aemeasurable),
      covariance_fun_sum_fun_sum hint hint]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring

/-- Two centred Gaussian vectors with the same covariances have the same law. -/
theorem identDistrib_of_covariance_eq [Finite ι] {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (hY : HasGaussianLaw (fun ω i ↦ Y i ω) P')
    (hX₀ : ∀ i, P[X i] = 0) (hY₀ : ∀ i, P'[Y i] = 0)
    (h : ∀ i j, cov[X i, X j; P] = cov[Y i, Y j; P']) :
    IdentDistrib (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P P' := by
  classical
  have := Fintype.ofFinite ι
  have hP := hX.isProbabilityMeasure
  have hP' := hY.isProbabilityMeasure
  refine ⟨hX.aemeasurable, hY.aemeasurable, ?_⟩
  have := hX.isGaussian_map
  have := hY.isGaussian_map
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  obtain ⟨h₁, h₂⟩ := integral_and_variance_dual hX hX₀ L
  obtain ⟨h₃, h₄⟩ := integral_and_variance_dual hY hY₀ L
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq, integral_complex_ofReal,
    integral_complex_ofReal, h₁, h₂, h₃, h₄]
  simp only [h]

end law

section process

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A limit in `L²` of centred Gaussian variables is a centred Gaussian variable. -/
theorem hasLaw_gaussianReal_of_mem_closure [IsProbabilityMeasure P] {A : Set (Lp ℝ 2 P)}
    (hA : ∀ f ∈ A, HasLaw f (gaussianReal 0 (‖f‖ ^ 2).toNNReal) P) {f : Lp ℝ 2 P}
    (hf : f ∈ closure A) : HasLaw f (gaussianReal 0 (‖f‖ ^ 2).toNNReal) P := by
  have hm : ∀ f : Lp ℝ 2 P, AEMeasurable f P := fun f ↦ (Lp.aestronglyMeasurable f).aemeasurable
  -- the characteristic function is continuous in `L²`
  have hchar : ∀ (t : ℝ) (f : Lp ℝ 2 P), charFun (P.map f) t =
      ∫ ω, Complex.exp (t * f ω * Complex.I) ∂P := fun t f ↦ by
    rw [charFun_apply_real, integral_map (hm f) (by fun_prop)]
  have hle : ∀ (t : ℝ) (f h : Lp ℝ 2 P),
      ‖charFun (P.map f) t - charFun (P.map h) t‖ ≤ |t| * ‖f - h‖ := fun t f h ↦ by
    have hint : ∀ f : Lp ℝ 2 P, Integrable (fun ω ↦ Complex.exp (t * f ω * Complex.I)) P :=
      fun f ↦ by
        refine Integrable.of_bound (C := 1) ?_ (.of_forall fun ω ↦ ?_)
        · exact (by fun_prop : Measurable fun x : ℝ ↦
            Complex.exp (t * x * Complex.I)).comp_aemeasurable (hm f) |>.aestronglyMeasurable
        · rw [show (t : ℂ) * f ω * Complex.I = ((t * f ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
    have hLp : MemLp (fun ω ↦ f ω - h ω) 2 P := (Lp.memLp f).sub (Lp.memLp h)
    have hnorm : ∫ ω, |f ω - h ω| ∂P ≤ ‖f - h‖ := by
      have h₁ : ‖f - h‖ ^ 2 = ∫ ω, |f ω - h ω| ^ 2 ∂P := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ((Lp.coeFn_sub f h).mono fun ω hω ↦ ?_)
        simp only [hω, Pi.sub_apply, sq_abs, real_inner_self_eq_norm_sq, Real.norm_eq_abs]
      have h₂ := variance_nonneg (fun ω ↦ |f ω - h ω|) P
      have h₃ : MemLp (fun ω ↦ |f ω - h ω|) 2 P := hLp.abs
      rw [variance_eq_sub h₃] at h₂
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
      rw [h₁]
      simpa using h₂
    rw [hchar, hchar, ← integral_sub (hint f) (hint h)]
    calc _ ≤ ∫ ω, |t| * |f ω - h ω| ∂P := by
          refine norm_integral_le_of_norm_le ((hLp.integrable one_le_two).abs.const_mul _)
            (.of_forall fun ω ↦ ?_)
          have h₁ := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * (f ω - h ω))
          have h₂ : Complex.exp (t * f ω * Complex.I) - Complex.exp (t * h ω * Complex.I) =
              Complex.exp ((t * h ω : ℝ) * Complex.I) *
                (Complex.exp (Complex.I * (t * (f ω - h ω) : ℝ)) - 1) := by
            rw [mul_sub, mul_one, ← Complex.exp_add]
            push_cast
            ring_nf
          rw [h₂, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          rwa [Real.norm_eq_abs, abs_mul] at h₁
      _ ≤ _ := by rw [integral_const_mul]; gcongr
  have hchar₂ : ∀ f ∈ A, ∀ t : ℝ, charFun (P.map f) t =
      Complex.exp (-((‖f‖ ^ 2 * t ^ 2 / 2 : ℝ) : ℂ)) := fun f hf t ↦ by
    rw [(hA f hf).map_eq, charFun_gaussianReal, Real.coe_toNNReal _ (by positivity)]
    congr 1
    push_cast
    ring
  have hclosed : ∀ t : ℝ, IsClosed {f : Lp ℝ 2 P | charFun (P.map f) t =
      Complex.exp (-((‖f‖ ^ 2 * t ^ 2 / 2 : ℝ) : ℂ))} := fun t ↦ by
    refine isClosed_eq ?_ (by fun_prop)
    refine (LipschitzWith.of_dist_le_mul (K := ‖t‖₊) fun f h ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    exact hle t f h
  refine ⟨hm f, ?_⟩
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have h := closure_minimal (fun f hf ↦ hchar₂ f hf t) (hclosed t) hf
  rw [charFun_gaussianReal, Real.coe_toNNReal _ (by positivity)]
  refine Eq.trans h ?_
  congr 1
  push_cast
  ring

/-- **A Gaussian process from another.** Let `B` be a centred Gaussian process, and let each `X s`
be in `L²` and orthogonal to all variables that are orthogonal to `B`. Then `X` is a centred
Gaussian process. This holds for the limits and the integrals of linear functions of `B`. -/
theorem isGaussianProcess_of_orthogonal {S T : Type*} {B : T → Ω → ℝ} {X : S → Ω → ℝ}
    (hB : IsGaussianProcess B P) (hB₀ : ∀ t, P[B t] = 0) (hX : ∀ s, MemLp (X s) 2 P)
    (h : ∀ s, ∀ Z : Ω → ℝ, MemLp Z 2 P → (∀ t, ∫ ω, Z ω * B t ω ∂P = 0) →
      ∫ ω, Z ω * X s ω ∂P = 0) : IsGaussianProcess X P := by
  classical
  have := hB.isProbabilityMeasure
  have hBL : ∀ t, MemLp (B t) 2 P := fun t ↦ (hB.hasGaussianLaw_eval t).memLp_two
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℝ (Lp ℝ 2 P), V = Submodule.span ℝ (range fun t ↦
    (hBL t).toLp (B t)) := ⟨_, rfl⟩
  -- every element of the span of `B` is Gaussian
  have hVG : ∀ f ∈ (V : Set (Lp ℝ 2 P)), HasLaw f (gaussianReal 0 (‖f‖ ^ 2).toNNReal) P := by
    intro f hf
    rw [hV, SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hf
    obtain ⟨c, hc⟩ := hf
    have hfc : (f : Ω → ℝ) =ᵐ[P] fun ω ↦ ∑ t ∈ c.support, c t * B t ω := by
      rw [← hc, Finsupp.sum]
      refine (Lp.coeFn_finsetSum _ _).trans ?_
      have h₁ : ∀ᵐ ω ∂P, ∀ t ∈ c.support, (c t • (hBL t).toLp (B t) : Lp ℝ 2 P) ω = c t * B t ω :=
        (ae_ball_iff c.support.countable_toSet).mpr fun t _ ↦ by
          filter_upwards [Lp.coeFn_smul (c t) ((hBL t).toLp (B t)), (hBL t).coeFn_toLp] with ω h₁ h₂
          rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
      filter_upwards [h₁] with ω hω
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl hω
    have hG : HasGaussianLaw (fun ω ↦ ∑ t ∈ c.support, c t * B t ω) P := by
      have h₁ := (hB.smul c).hasGaussianLaw_fun_sum (I := c.support)
      simpa only [smul_eq_mul] using h₁
    have hG' : HasGaussianLaw f P := hG.congr hfc.symm
    refine ⟨hG'.aemeasurable, ?_⟩
    have hmean : P[(f : Ω → ℝ)] = 0 := by
      rw [integral_congr_ae hfc, integral_finsetSum _ fun t _ ↦
        ((hBL t).integrable one_le_two).const_mul _]
      simp [integral_const_mul, hB₀]
    rw [hG'.map_eq_gaussianReal, hmean]
    congr 2
    rw [variance_of_integral_eq_zero hG'.aemeasurable hmean, ← real_inner_self_eq_norm_sq,
      L2.inner_def]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  -- each `X s` is in the closure of the span
  have hXV : ∀ s, (hX s).toLp (X s) ∈ V.topologicalClosure := fun s ↦ by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro Z hZ
    have hint : ∀ {Y : Ω → ℝ} (hY : MemLp Y 2 P), ⟪Z, hY.toLp Y⟫_ℝ = ∫ ω, Z ω * Y ω ∂P :=
      fun {Y} hY ↦ by
        rw [L2.inner_def]
        refine integral_congr_ae (hY.coeFn_toLp.mono fun ω hω ↦ ?_)
        simp only [hω]
        simp [mul_comm]
    rw [hint (hX s)]
    refine h s Z (Lp.memLp Z) fun t ↦ ?_
    rw [← hint (hBL t)]
    exact Submodule.mem_orthogonal' _ _ |>.mp hZ _ (hV ▸ Submodule.subset_span ⟨t, rfl⟩)
  refine ⟨fun I ↦ ?_⟩
  have hm : AEMeasurable (fun ω ↦ I.restrict (X · ω)) P :=
    .of_eval fun s ↦ (hX s).aemeasurable
  refine ⟨hm, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : Lp ℝ 2 P, f = ∑ s : I, L (Pi.single s 1) • (hX s).toLp (X s) := ⟨_, rfl⟩
  have hfV : f ∈ closure (V : Set (Lp ℝ 2 P)) := by
    rw [hf]
    exact Submodule.sum_mem V.topologicalClosure fun s _ ↦
      Submodule.smul_mem _ _ (hXV s)
  have hfL : (f : Ω → ℝ) =ᵐ[P] fun ω ↦ L (I.restrict (X · ω)) := by
    rw [hf]
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have h₁ : ∀ᵐ ω ∂P, ∀ s : I, (L (Pi.single s 1) • (hX s).toLp (X s) : Lp ℝ 2 P) ω =
        L (Pi.single s 1) * X s ω := ae_all_iff.mpr fun s ↦ by
      filter_upwards [Lp.coeFn_smul (L (Pi.single s 1)) ((hX s).toLp (X s)), (hX s).coeFn_toLp]
        with ω h₁ h₂
      rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
    filter_upwards [h₁] with ω hω
    rw [Finset.sum_apply]
    conv_rhs => rw [← Finset.univ_sum_single (I.restrict (X · ω)), map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hω, show Pi.single s (I.restrict (X · ω) s) = X s ω • Pi.single s (1 : ℝ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]; rfl, map_smul, smul_eq_mul, mul_comm]
  have hlaw := hasLaw_gaussianReal_of_mem_closure hVG hfV
  refine ⟨0, (‖f‖ ^ 2).toNNReal, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm, ← hlaw.map_eq]
  exact Measure.map_congr hfL.symm

end process

end TimeMonotoneODEs
