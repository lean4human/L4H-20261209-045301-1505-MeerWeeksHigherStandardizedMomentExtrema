import Mathlib
import Target

open MeasureTheory
open scoped ENNReal NNReal

private noncomputable def symmetricThreePoint : Measure ℝ :=
  ((1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (-2) +
    ((3 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 + ((1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 2

private instance : IsProbabilityMeasure symmetricThreePoint where
  measure_univ := by
    simp only [symmetricThreePoint, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, ← ENNReal.coe_mul,
      ← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj]
    apply Subtype.ext
    norm_num

private theorem symmetricThreePoint_support :
    ∀ᵐ x ∂symmetricThreePoint, -(2 : ℝ) ≤ x ∧ x ≤ 2 := by
  simp [symmetricThreePoint, ae_dirac_eq]

private theorem symmetricThreePoint_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂symmetricThreePoint) = (1 / 8 : ℝ) * f (-2) + (3 / 4 : ℝ) * f 0 + (1 / 8 : ℝ) * f 2 := by
  have h₁ : Integrable f (((1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (-2)) :=
    (integrable_dirac (f := f) (a := (-2 : ℝ)) (by simp)).smul_measure ENNReal.coe_ne_top
  have h₂ : Integrable f (((3 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0) :=
    (integrable_dirac (f := f) (a := (0 : ℝ)) (by simp)).smul_measure ENNReal.coe_ne_top
  have h₃ : Integrable f (((1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 2) :=
    (integrable_dirac (f := f) (a := (2 : ℝ)) (by simp)).smul_measure ENNReal.coe_ne_top
  rw [symmetricThreePoint, integral_add_measure (h₁.add_measure h₂) h₃, integral_add_measure h₁ h₂]
  norm_num [integral_smul_measure, integral_dirac]

private theorem twoPoint_lt_threePoint (n : ℕ) (hn : 4 ≤ n) (heven : Even n)
    (d : ℝ) (hd : d ∈ Set.Icc ((2 : ℝ)⁻¹) 2) :
    MeerWeeks.twoPointMoment n d < ∫ x, x ^ n ∂symmetricThreePoint := by
  have hd0 : 0 < d := lt_of_lt_of_le (by norm_num) hd.1
  have hi0 : 0 < d⁻¹ := inv_pos.mpr hd0
  have hi2 : d⁻¹ ≤ 2 := by
    have hh := inv_le_inv₀ hd0 (by norm_num : 0 < (2 : ℝ)⁻¹)
    simpa using hh.mpr hd.1
  let k := n - 2
  have hk : 0 < k := by dsimp [k]; omega
  have hnk : n = k + 2 := by dsimp [k]; omega
  have hbound₁ := pow_le_pow_left₀ hd0.le hd.2 k
  have hbound₂ := pow_le_pow_left₀ hi0.le hi2 k
  have hone : d ^ k < (2 : ℝ) ^ k ∨ (d⁻¹) ^ k < (2 : ℝ) ^ k := by
    rcases lt_or_eq_of_le hd.2 with hlt | rfl
    · exact Or.inl (pow_lt_pow_left₀ hlt hd0.le (ne_of_gt hk))
    · right
      exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (ne_of_gt hk)
  have hsum : d ^ 2 * d ^ k + (d⁻¹) ^ k < (1 + d ^ 2) * (2 : ℝ) ^ k := by
    rcases hone with h₁ | h₂
    · have h := mul_lt_mul_of_pos_left h₁ (sq_pos_of_pos hd0)
      nlinarith only [h, hbound₂]
    · have h := mul_le_mul_of_nonneg_left hbound₁ (sq_nonneg d)
      nlinarith only [h, h₂]
  unfold MeerWeeks.twoPointMoment
  rw [heven.neg_pow, symmetricThreePoint_integral (fun x => x ^ n), heven.neg_pow,
    zero_pow (by omega : n ≠ 0), hnk, pow_add, pow_add, pow_add]
  have hone' : d ^ 2 * (d⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hd0), one_pow]
  rw [show d ^ 2 * ((d⁻¹) ^ k * (d⁻¹) ^ 2) = (d⁻¹) ^ k by
    rw [mul_left_comm, hone', mul_one]]
  apply (div_lt_iff₀ (by positivity : 0 < 1 + d ^ 2)).2
  convert hsum using 1 <;> ring

-- A fixed three-point law beats every feasible two-point law on [-2, 2].
private theorem no_even_upper (n : ℕ) (hn : 4 ≤ n) (heven : Even n) :
    ¬ MeerWeeks.HasTwoPointBound n (· ≥ ·) := by
  intro claim
  obtain ⟨d, hd, hb⟩ := claim 2 2 (by norm_num) (by norm_num) (by norm_num)
  have hmean : (∫ x : ℝ, x ∂symmetricThreePoint) = 0 := by
    rw [symmetricThreePoint_integral (fun x => x)]
    norm_num
  have hvar : (∫ x : ℝ, x ^ 2 ∂symmetricThreePoint) = 1 := by
    rw [symmetricThreePoint_integral (fun x => x ^ 2)]
    norm_num
  exact (not_le_of_gt (twoPoint_lt_threePoint n hn heven d hd))
    (hb symmetricThreePoint symmetricThreePoint_support hmean hvar)

private def remainderKernel (k : ℕ) (c z t : ℝ) : ℝ :=
  (1 - t) * (c + t * (z - c)) ^ k

private noncomputable def remainderCoeff (k : ℕ) (c z : ℝ) : ℝ :=
  ((k : ℝ) + 2) * (k + 1) * (∫ t in (0 : ℝ)..1, remainderKernel k c z t)

-- Taylor's formula with the nonconstant quadratic remainder coefficient.
private theorem powerWithRemainder (k : ℕ) (c z : ℝ) :
    z ^ (k + 2) = c ^ (k + 2) +
      ((k : ℝ) + 2) * c ^ (k + 1) * (z - c) + remainderCoeff k c z * (z - c) ^ 2 := by
  let line (t : ℝ) := c + t * (z - c)
  let g (t : ℝ) := line t ^ (k + 2)
  let first (t : ℝ) := ((k : ℝ) + 2) * line t ^ (k + 1) * (z - c)
  let second (t : ℝ) := ((k : ℝ) + 2) * (k + 1) * line t ^ k * (z - c) ^ 2
  have dLine (t : ℝ) : HasDerivAt line (z - c) t := by
    convert (hasDerivAt_const t c).add ((hasDerivAt_id t).mul_const (z - c)) using 1
    · rfl
    · ring
  have dFirst (t : ℝ) : HasDerivAt g (first t) t := by
    convert (dLine t).pow (k + 2) using 1
    simp [first, Nat.cast_add]
  have dSecond (t : ℝ) : HasDerivAt first (second t) t := by
    convert (((dLine t).pow (k + 1)).const_mul ((k : ℝ) + 2)).mul_const (z - c) using 1
    simp [second, Nat.cast_add]
    ring
  have firstCont : Continuous first := by dsimp [first, line]; fun_prop
  have secondCont : Continuous second := by dsimp [second, line]; fun_prop
  have byParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (u := fun t : ℝ => 1 - t) (u' := fun _ : ℝ => -1)
    (v := first) (v' := second)
    (by fun_prop) firstCont.continuousOn
    (fun t _ => by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
      all_goals first | rfl | ring)
    (fun t _ => dSecond t) (continuous_const.intervalIntegrable 0 1)
    (secondCont.intervalIntegrable 0 1)
  have ftc : (∫ t in (0 : ℝ)..1, first t) = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dFirst t)
      (firstCont.intervalIntegrable 0 1)
  have integrand (t : ℝ) : (1 - t) * second t =
      (((k : ℝ) + 2) * (k + 1) * (z - c) ^ 2) * remainderKernel k c z t := by
    simp only [second, line, remainderKernel]
    ring
  simp only [integrand, intervalIntegral.integral_const_mul, sub_self, zero_mul, sub_zero,
    zero_sub, neg_one_mul, intervalIntegral.integral_neg, ftc] at byParts
  simp only [remainderCoeff]
  dsimp only [first, g, line] at byParts
  ring_nf at byParts ⊢
  linarith only [byParts]

private theorem kernelContinuous (k : ℕ) (c z : ℝ) :
    Continuous (remainderKernel k c z) := by unfold remainderKernel; fun_prop

private theorem remainder_mono_odd {k : ℕ} (hk : Odd k) (c : ℝ) :
    Monotone (remainderCoeff k c) := by
  intro x y hxy
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine intervalIntegral.integral_mono_on (by norm_num) ((kernelContinuous k c x).intervalIntegrable 0 1)
    ((kernelContinuous k c y).intervalIntegrable 0 1) (fun t ht => ?_)
  unfold remainderKernel
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
  exact hk.strictMono_pow.monotone
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy c) ht.1))

-- Pairing t with 1 - t makes the derivative a sum of two odd powers.
private theorem kernelPair_mono (k : ℕ) (hk : Odd k) (c t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    MonotoneOn (fun z => remainderKernel (k + 1) c z t + remainderKernel (k + 1) c z (1 - t))
      (Set.Ici (-c)) := by
  let f (z : ℝ) := remainderKernel (k + 1) c z t + remainderKernel (k + 1) c z (1 - t)
  have hder (z : ℝ) : HasDerivAt f
      (((k : ℝ) + 1) * t * (1 - t) *
        ((c + t * (z - c)) ^ k + (c + (1 - t) * (z - c)) ^ k)) z := by
    have lineDer (s : ℝ) : HasDerivAt (fun z : ℝ => c + s * (z - c)) s z := by
      convert (hasDerivAt_const z c).add (((hasDerivAt_id z).sub_const c).const_mul s) using 1
      · rfl
      · ring
    have h₁ := ((lineDer t).pow (k + 1)).const_mul (1 - t)
    have h₂ := ((lineDer (1 - t)).pow (k + 1)).const_mul (1 - (1 - t))
    convert h₁.add h₂ using 1
    · rfl
    · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      ring
  have hdiff : Differentiable ℝ f := fun z => (hder z).differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) hdiff.continuous.continuousOn
    hdiff.differentiableOn
  intro z hz
  have hzc : -c ≤ z := interior_subset hz
  have hsum : 0 ≤ (c + t * (z - c)) ^ k + (c + (1 - t) * (z - c)) ^ k := by
    have h : -(c + t * (z - c)) ≤ c + (1 - t) * (z - c) := by nlinarith [hzc]
    have hh := hk.strictMono_pow.monotone h
    rw [hk.neg_pow] at hh
    linarith only [hh]
  rw [(hder z).deriv]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    ht.1) (sub_nonneg.mpr ht.2)) hsum

private theorem remainder_mono_even (k : ℕ) (hk : Odd k) (c : ℝ) :
    MonotoneOn (remainderCoeff (k + 1) c) (Set.Ici (-c)) := by
  intro x hx y hy hxy
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have reflect (z : ℝ) : (∫ t in (0 : ℝ)..1, remainderKernel (k+1) c z (1 - t)) =
      ∫ t in (0 : ℝ)..1, remainderKernel (k+1) c z t := by
    have h := intervalIntegral.integral_comp_sub_left
      (f := remainderKernel (k+1) c z) (a := (0 : ℝ)) (b := 1) 1
    simpa only [sub_self, sub_zero] using h
  have hc : Continuous (fun t : ℝ => 1 - t) := by fun_prop
  have inPair (z : ℝ) : IntervalIntegrable (fun t =>
      remainderKernel (k+1) c z t + remainderKernel (k+1) c z (1 - t)) volume 0 1 := by
    exact ((kernelContinuous (k+1) c z).add ((kernelContinuous (k+1) c z).comp
      hc)).intervalIntegrable 0 1
  have hm : (∫ t in (0 : ℝ)..1, remainderKernel (k+1) c x t + remainderKernel (k+1) c x (1 - t))
      ≤ ∫ t in (0 : ℝ)..1, remainderKernel (k+1) c y t + remainderKernel (k+1) c y (1 - t) :=
    intervalIntegral.integral_mono_on (by norm_num) (inPair x) (inPair y)
      (fun t ht => kernelPair_mono k hk c t ht hx hy hxy)
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, reflect x, reflect y] at hm
  · linarith
  all_goals first
    | exact (kernelContinuous (k+1) c x).intervalIntegrable 0 1
    | exact (kernelContinuous (k+1) c y).intervalIntegrable 0 1
    | exact ((kernelContinuous (k+1) c x).comp hc).intervalIntegrable 0 1
    | exact ((kernelContinuous (k+1) c y).comp hc).intervalIntegrable 0 1

private theorem integrablePower {P : Measure ℝ} [IsProbabilityMeasure P]
    {X : ℝ → ℝ} (hX : Continuous X) {a b : ℝ}
    (hrange : ∀ᵐ x ∂P, -a ≤ X x ∧ X x ≤ b) (n : ℕ) :
    Integrable (fun x => X x ^ n) P := by
  refine Integrable.of_bound (hX.pow n).aestronglyMeasurable ((max a b) ^ n) ?_
  filter_upwards [hrange] with x hx
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [le_max_left a b], hx.2.trans (le_max_right a b)⟩) n

-- The support quadratic touches both atoms. Its expectation uses only the two fixed moments.
private theorem lowerFromRemainder
    {P : Measure ℝ} [IsProbabilityMeasure P] {X : ℝ → ℝ} (hX : Continuous X)
    {a b : ℝ} (aPos : 0 < a)
    (hrange : ∀ᵐ x ∂P, -a ≤ X x ∧ X x ≤ b)
    (hmean : (∫ x, X x ∂P) = 0) (hvar : (∫ x, X x ^ 2 ∂P) = 1)
    (k : ℕ) (hrem : ∀ z ≥ -a, remainderCoeff k a⁻¹ (-a) ≤ remainderCoeff k a⁻¹ z) :
    MeerWeeks.twoPointMoment (k + 2) a ≤ ∫ x, X x ^ (k + 2) ∂P := by
  let c := a⁻¹
  let A := remainderCoeff k c (-a)
  let B := ((k : ℝ) + 2) * c ^ (k+1) - 2 * c * A
  let C := c ^ (k+2) - ((k : ℝ) + 2) * c ^ (k+1) * c + A * c ^ 2
  have quad (z : ℝ) : A * z ^ 2 + B * z + C =
      c ^ (k+2) + ((k : ℝ) + 2) * c ^ (k+1) * (z-c) + A * (z-c)^2 := by
    dsimp only [B, C]
    ring
  have hleft : A * (-a) ^ 2 + B * (-a) + C = (-a) ^ (k+2) := by
    rw [quad]
    exact (powerWithRemainder k c (-a)).symm
  have hright : A * c ^ 2 + B * c + C = c ^ (k+2) := by rw [quad]; ring
  have moment : MeerWeeks.twoPointMoment (k + 2) a = A + C := by
    have hac : a * c = 1 := mul_inv_cancel₀ (ne_of_gt aPos)
    have ha2c : a ^ 2 * c = a := by
      rw [pow_two, mul_assoc, hac, mul_one]
    have ha2c2 : a ^ 2 * c ^ 2 = 1 := by rw [← mul_pow, hac, one_pow]
    unfold MeerWeeks.twoPointMoment
    change ((-a) ^ (k+2) + a^2 * c ^ (k+2)) / (1+a^2) = A+C
    rw [div_eq_iff (by positivity : (1 + a ^ 2) ≠ 0), ← hleft, ← hright]
    calc
      _ = A * ((-a) ^ 2 + a ^ 2 * c ^ 2) + B * (-a + a ^ 2 * c) + C * (1 + a ^ 2) := by ring
      _ = _ := by rw [ha2c2, ha2c]; ring
  have pointwise : ∀ᵐ x ∂P, A * (X x) ^ 2 + B * X x + C ≤ X x ^ (k+2) := by
    filter_upwards [hrange] with x hx
    rw [quad, powerWithRemainder k c (X x)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hrem _ hx.1) (sq_nonneg _))
  have h1 : Integrable X P := by
    simpa only [pow_one] using integrablePower hX hrange 1
  have h2 := integrablePower hX hrange 2
  have hN := integrablePower hX hrange (k+2)
  have hI := integral_mono_ae (((h2.const_mul A).add (h1.const_mul B)).add (integrable_const C))
    hN pointwise
  simp only [Pi.add_apply] at hI
  rw [integral_add (f := fun x => A * X x ^ 2 + B * X x)
      (g := fun _ => C) ((h2.const_mul A).add (h1.const_mul B)) (integrable_const C),
    integral_add (h2.const_mul A) (h1.const_mul B), integral_const_mul, integral_const_mul,
    hmean, hvar, integral_const, probReal_univ, one_smul, mul_one, mul_zero, add_zero] at hI
  exact moment.symm ▸ hI

private theorem reflectedMoment (n : ℕ) (d : ℝ) (hd : 0 < d) :
    MeerWeeks.twoPointMoment n d⁻¹ = (-1 : ℝ) ^ n * MeerWeeks.twoPointMoment n d := by
  have hsq : d⁻¹ ^ 2 * d ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hd), one_pow]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hden : (1 + d⁻¹ ^ 2) * d ^ 2 = 1 + d ^ 2 := by
    calc
      _ = d ^ 2 + d⁻¹ ^ 2 * d ^ 2 := by ring
      _ = _ := by rw [hsq, add_comm]
  have hnum : (((-1 : ℝ) ^ n) * d⁻¹ ^ n + d⁻¹ ^ 2 * d ^ n) * d ^ 2 =
      (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * d ^ n + d ^ 2 * d⁻¹ ^ n) := by
    calc
      _ = (-1 : ℝ) ^ n * d⁻¹ ^ n * d ^ 2 + (d⁻¹ ^ 2 * d ^ 2) * d ^ n := by ring
      _ = _ := by rw [hsq, one_mul, mul_add, ← mul_assoc, hsign, one_mul]; ring
  unfold MeerWeeks.twoPointMoment
  rw [inv_inv, neg_eq_neg_one_mul d⁻¹, neg_eq_neg_one_mul d, mul_pow, mul_pow]
  conv_lhs => rw [← mul_div_mul_right _ _ (pow_ne_zero 2 (ne_of_gt hd))]
  rw [hden, hnum, mul_div_assoc]

private theorem evenLowerBetweenUnits (m : ℕ) {P : Measure ℝ} [IsProbabilityMeasure P]
    {a b : ℝ} (hrange : ∀ᵐ x ∂P, -a ≤ x ∧ x ≤ b)
    (hvar : (∫ x : ℝ, x ^ 2 ∂P) = 1) :
    1 ≤ ∫ x : ℝ, x ^ (2 * m) ∂P := by
  have h2 := integrablePower continuous_id hrange 2
  have hM := integrablePower continuous_id hrange (2 * m)
  have hp (x : ℝ) : (m : ℝ) * x ^ 2 + (1 - m) ≤ x ^ (2 * m) := by
    have hb := one_add_mul_le_pow (a := x ^ 2 - 1) (by nlinarith : -2 ≤ x^2 - 1) m
    rw [show 1 + (x^2 - 1) = x^2 by ring, ← pow_mul] at hb
    linarith only [hb]
  have h := integral_mono_ae ((h2.const_mul (m : ℝ)).add (integrable_const (1 - (m:ℝ))))
    hM (ae_of_all _ hp)
  simp only [Pi.add_apply, id_eq] at h
  rw [integral_add (f := fun x : ℝ => (m : ℝ) * x ^ 2) (g := fun _ => 1 - (m : ℝ))
      (h2.const_mul (m : ℝ)) (integrable_const (1 - (m:ℝ))),
    integral_const_mul, hvar, integral_const, probReal_univ, one_smul, mul_one] at h
  linarith only [h]

private theorem reflectedRange {P : Measure ℝ} {a b : ℝ}
    (hrange : ∀ᵐ x ∂P, -a ≤ x ∧ x ≤ b) : ∀ᵐ x ∂P, -b ≤ -x ∧ -x ≤ a := by
  filter_upwards [hrange] with x hx
  exact ⟨neg_le_neg hx.2, by linarith [hx.1]⟩

private theorem endpointFeasible (a b : ℝ) (bPos : 0 < b)
    (h : 1 ≤ a * b) : b⁻¹ ≤ a :=
  (inv_le_iff_one_le_mul₀ bPos).2 (by simpa [mul_comm] using h)

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  by_cases hnOdd : Odd (k+2)
  · have hk : Odd k := by
      rw [Nat.odd_iff] at hnOdd ⊢
      omega
    refine ⟨?_, iff_of_true ?_ hnOdd⟩
    · intro a b aPos bPos hab
      refine ⟨a, ⟨endpointFeasible a b bPos hab, le_rfl⟩, ?_⟩
      intro P _ hrange hmean hvar
      exact lowerFromRemainder continuous_id aPos hrange hmean hvar k
        (fun z hz => remainder_mono_odd hk a⁻¹ hz)
    · intro a b aPos bPos hab
      refine ⟨b⁻¹, ⟨le_rfl, endpointFeasible a b bPos hab⟩, ?_⟩
      intro P _ hrange hmean hvar
      have hnmean : (∫ x : ℝ, -x ∂P) = 0 := by rw [integral_neg, hmean, neg_zero]
      have hnvar : (∫ x : ℝ, (-x) ^ 2 ∂P) = 1 := by simpa using hvar
      have hm := lowerFromRemainder (continuous_id.neg : Continuous (fun x : ℝ => -x))
        bPos (reflectedRange hrange) hnmean hnvar k (fun z hz => remainder_mono_odd hk b⁻¹ hz)
      change MeerWeeks.twoPointMoment (k+2) b ≤ ∫ x : ℝ, (-x) ^ (k+2) ∂P at hm
      simp_rw [hnOdd.neg_pow, integral_neg] at hm
      rw [reflectedMoment (k+2) b bPos, show (-1 : ℝ) ^ (k+2) = -1 by simp [hnOdd.neg_pow]]
      linarith only [hm]
  · have hnEven : Even (k+2) := Nat.not_odd_iff_even.mp hnOdd
    refine ⟨?_, iff_of_false (no_even_upper _ hn hnEven) hnOdd⟩
    intro a b aPos bPos hab
    have remFor (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
        ∀ z ≥ -s, remainderCoeff k s⁻¹ (-s) ≤ remainderCoeff k s⁻¹ z := by
      have hsmall : s ≤ s⁻¹ := hs1.trans ((one_le_inv₀ hs).2 hs1)
      have hodd : Odd (k - 1) := by
        rw [Nat.odd_iff]
        have hEven := Nat.even_iff.mp hnEven
        omega
      have hk : k - 1 + 1 = k := by omega
      intro z hz
      have hmono := remainder_mono_even (k - 1) hodd s⁻¹
      rw [hk] at hmono
      exact hmono (show -s⁻¹ ≤ -s by linarith) (show -s⁻¹ ≤ z by linarith) hz
    by_cases ha1 : a ≤ 1
    · refine ⟨a, ⟨endpointFeasible a b bPos hab, le_rfl⟩, ?_⟩
      intro P _ hrange hmean hvar
      exact lowerFromRemainder continuous_id aPos hrange hmean hvar k (remFor a aPos ha1)
    by_cases hb1 : b ≤ 1
    · refine ⟨b⁻¹, ⟨le_rfl, endpointFeasible a b bPos hab⟩, ?_⟩
      intro P _ hrange hmean hvar
      have hnmean : (∫ x : ℝ, -x ∂P) = 0 := by rw [integral_neg, hmean, neg_zero]
      have hnvar : (∫ x : ℝ, (-x) ^ 2 ∂P) = 1 := by simpa using hvar
      have hm := lowerFromRemainder (continuous_id.neg : Continuous (fun x : ℝ => -x))
        bPos (reflectedRange hrange) hnmean hnvar k (remFor b bPos hb1)
      change MeerWeeks.twoPointMoment (k+2) b ≤ ∫ x : ℝ, (-x) ^ (k+2) ∂P at hm
      simp_rw [hnEven.neg_pow] at hm
      rw [reflectedMoment (k+2) b bPos, show (-1 : ℝ) ^ (k+2) = 1 by simp [hnEven.neg_pow],
        one_mul]
      exact hm
    refine ⟨1, ⟨inv_le_one_of_one_le₀ (by linarith), by linarith⟩, ?_⟩
    intro P _ hrange _ hvar
    have hOne : MeerWeeks.twoPointMoment (k+2) 1 = 1 := by
      simp [MeerWeeks.twoPointMoment, hnEven.neg_pow]
    obtain ⟨m, hEven⟩ := hnEven
    have hm : k + 2 = 2 * m := by omega
    rw [hOne, hm]
    exact evenLowerBetweenUnits m hrange hvar
