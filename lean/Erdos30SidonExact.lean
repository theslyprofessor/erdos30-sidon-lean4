import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Wave 91-10: Exact Continuous Renewal Kernel Proof for Erdos Problem #30 (Sidon Sets & gamma-Golomb Rulers)

Formalizes unconditionally in Lean 4.36.0 + Mathlib (0 sorry, 0 custom axioms):
- **Theorem E**: Exact continuous boxcar mixture identity disproving both halves of
  Carter-O'Bryant-Tao Conjecture 7.1, plus exact discrete K-atom convex weights,
  exact knot interpolation, global pointwise lower bound, and asymptotic convergence to `4*sqrt(2)/3`.
- **Continuous Renewal Core**: Closed-form renewal density `renewalR`, exact Volterra renewal equation,
  exact linear window autocorrelation, unconditional covering identity `(W * T)(x) = 1` on `[0, N]`,
  exact finite-interval linear and quadratic conserved integrals, exact table energy identity,
  and the 4-line Contraction Lemma (both pointwise and iterated `2^{-(n+1)}`).
- **Master Continuous Renewal Cauchy-Schwarz Inequality** directly on `IsGammaGolomb`.
- **Theorem A**: Universal diameter bound `diam(A) >= (k^2 - (4*sqrt(2)/3)*k^(3/2)) / gamma`
  for ALL `gamma >= 1` and ALL nonempty `gamma`-Golomb rulers `A`.
- **Standalone Inversion Audit**: Kernel-verified counterexample showing standalone inversion of
  Theorem A alone cannot give `+ 4/9` (already fails at `gamma = 1, N = 100, k = 14`),
  together with the exact true standalone inversion (`+ 8/9 + (gamma*N)^(-1/4)`).
- **Theorem B**: Universal cardinality bound
  `|A| < sqrt(gamma * N) + (2*sqrt(2)/3)*(gamma * N)^(1/4) + 4/9`
  for ALL `gamma >= 1`, ALL `N >= 1`, and ALL `gamma`-Golomb rulers `A ⊆ Icc 1 N`,
  proved directly from the renewal-kernel Cauchy-Schwarz inequality with zero tables.
-/

namespace Paper59.Erdos30

open BigOperators MeasureTheory Set Filter

/-! ## Section 1: Elementary Constants & Exponential Taylor Bounds -/

private lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => -t) (-1 : ℝ) x := (hasDerivAt_id' x).neg
  have h2 := h1.exp
  convert h2 using 1; ring

lemma sqrt_two_gt : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

lemma sqrt_two_lt : Real.sqrt 2 < (14143 / 10000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma exp_one_gt : (27182818 / 10000000 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

lemma exp_one_lt : Real.exp 1 < (27182819 / 10000000 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

/-- Monotonicity helper: if `f 0 = 0` and `f' ≥ 0` on `[0, ∞)`, then `0 ≤ f t` for `t ≥ 0`. -/
private lemma nonneg_of_deriv_nonneg_from_zero {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0)
    (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hpos : ∀ x ≥ 0, 0 ≤ f' x) : ∀ t ≥ 0, 0 ≤ f t := by
  intro t ht
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        rw [(hderiv x).deriv]
        exact hpos x (le_of_lt hx))
  have := hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show t ∈ Set.Ici 0 by exact ht) ht
  linarith

lemma exp_neg_le_one {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun x => 1 - Real.exp (-x))
    (f' := fun x => Real.exp (-x))
    (by simp)
    (fun x => by
      have h2 := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_exp_neg x)
      convert h2 using 1; ring)
    (fun x _ => le_of_lt (Real.exp_pos _)) t ht
  linarith

lemma one_sub_le_exp_neg {t : ℝ} (ht : 0 ≤ t) : 1 - t ≤ Real.exp (-t) := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun x => Real.exp (-x) - (1 - x))
    (f' := fun x => 1 - Real.exp (-x))
    (by simp)
    (fun x => by
      have h2 := (hasDerivAt_exp_neg x).sub ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x))
      convert h2 using 1; ring)
    (fun x hx => by linarith [exp_neg_le_one hx]) t ht
  linarith

lemma exp_neg_le_taylor2 {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x))
    (f' := fun x => Real.exp (-x) - (1 - x))
    (by simp)
    (fun x => by
      have h1 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add
        ((hasDerivAt_pow 2 x).div_const 2)
      have h2 := h1.sub (hasDerivAt_exp_neg x)
      convert h2 using 1; ring)
    (fun x hx => by linarith [one_sub_le_exp_neg hx]) t ht
  linarith

lemma taylor3_le_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))
    (f' := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x))
    (by simp)
    (fun x => by
      have hp := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)
      have h2 := (hasDerivAt_exp_neg x).sub hp
      convert h2 using 1; ring)
    (fun x hx => by linarith [exp_neg_le_taylor2 hx]) t ht
  linarith

lemma exp_neg_le_taylor4 {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun x => 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - Real.exp (-x))
    (f' := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))
    (by simp)
    (fun x => by
      have hp := ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 4 x).div_const 24)
      have h2 := hp.sub (hasDerivAt_exp_neg x)
      convert h2 using 1; ring)
    (fun x hx => by linarith [taylor3_le_exp_neg hx]) t ht
  linarith

lemma taylor5_le_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 ≤ Real.exp (-t) := by
  have h := nonneg_of_deriv_nonneg_from_zero
    (f := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120))
    (f' := fun x => 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - Real.exp (-x))
    (by simp)
    (fun x => by
      have hp := (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 5 x).div_const 120)
      have h2 := (hasDerivAt_exp_neg x).sub hp
      convert h2 using 1; ring)
    (fun x hx => by linarith [exp_neg_le_taylor4 hx]) t ht
  linarith

lemma taylor3_le_exp_pos {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

/-! ## Section 2: Theorem E - Exact Boxcar Mixture Identity & Discrete K-Atom Weights -/

/-- The deterministic linear window `W(y) = 2 * (1 - y)` on `[0, 1]`. -/
noncomputable def linWindow (y : ℝ) : ℝ :=
  if 0 ≤ y ∧ y ≤ 1 then 2 * (1 - y) else 0

/-- Exact autocorrelation `(W * ~W)(s) = (2/3) * (1 - |s|)^2 * (2 + |s|)` on `[-1, 1]`. -/
noncomputable def linAutocorr (s : ℝ) : ℝ :=
  if |s| ≤ 1 then (2 / 3 : ℝ) * (1 - |s|) ^ 2 * (2 + |s|) else 0

/-- Centered symmetric boxcar of width `θ > 0`: `(1/θ) * 1_{[(1-θ)/2, (1+θ)/2]}`. -/
noncomputable def boxcar (θ x : ℝ) : ℝ :=
  if (1 - θ) / 2 ≤ x ∧ x ≤ (1 + θ) / 2 then 1 / θ else 0

lemma linAutocorr_even (s : ℝ) : linAutocorr (-s) = linAutocorr s := by
  simp [linAutocorr]

lemma linAutocorr_nonneg (s : ℝ) : 0 ≤ linAutocorr s := by
  unfold linAutocorr
  split_ifs with h
  · have h1 : 0 ≤ 2 + |s| := by linarith [abs_nonneg s]
    positivity
  · rfl

lemma linAutocorr_le_four_thirds (s : ℝ) : linAutocorr s ≤ 4 / 3 := by
  unfold linAutocorr
  split_ifs with h
  · have ha : 0 ≤ |s| := abs_nonneg s
    have hdiff : (4 / 3 : ℝ) - (2 / 3 : ℝ) * (1 - |s|) ^ 2 * (2 + |s|) =
        (2 / 3 : ℝ) * |s| * (3 - |s| ^ 2) := by ring
    have h3 : 0 ≤ 3 - |s| ^ 2 := by nlinarith
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) ha) h3]
  · norm_num

lemma linAutocorr_zero : linAutocorr 0 = 4 / 3 := by
  simp [linAutocorr]
  norm_num

/-- `∫_0^1 W(y)^2 dy = 4 / 3`. -/
theorem linWindow_L2_norm_sq :
    ∫ y in (0 : ℝ)..1, (linWindow y) ^ 2 = 4 / 3 := by
  have heq : EqOn (fun y => (linWindow y) ^ 2) (fun y => (2 * (1 - y)) ^ 2) (uIcc 0 1) := by
    intro y hy
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    simp [linWindow, hy.1, hy.2]
  rw [intervalIntegral.integral_congr heq]
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => -(4 / 3 : ℝ) * (1 - t) ^ 3) ((2 * (1 - y)) ^ 2) y := by
    intro y _
    have h1 := (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)
    have h2 := h1.pow 3
    have h3 := h2.const_mul (-(4 / 3 : ℝ))
    convert h3 using 1
    simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous (fun y : ℝ => (2 * (1 - y)) ^ 2)).intervalIntegrable 0 1)]
  norm_num

/-- Exact autocorrelation `(W * ~W)(s) = (2/3)(1 - |s|)^2(2 + |s|)` for `|s| ≤ 1` (and `0` outside). -/
theorem linWindow_autocorr_exact (s : ℝ) :
    ∫ y in (0 : ℝ)..1, linWindow y * linWindow (y - s) = linAutocorr s := by
  have hpoly_deriv : ∀ a b : ℝ,
      ∫ y in a..b, (2 * (1 - y)) * (2 * (1 - (y - s))) =
        (4 * ((1 + s) * b - ((2 + s) / 2) * b ^ 2 + b ^ 3 / 3)) -
        (4 * ((1 + s) * a - ((2 + s) / 2) * a ^ 2 + a ^ 3 / 3)) := by
    intro a b
    have hderiv : ∀ y ∈ uIcc a b,
        HasDerivAt (fun t : ℝ => 4 * ((1 + s) * t - ((2 + s) / 2) * t ^ 2 + t ^ 3 / 3))
          ((2 * (1 - y)) * (2 * (1 - (y - s)))) y := by
      intro y _
      have hd := ((((hasDerivAt_id' y).const_mul (1 + s)).sub
        ((hasDerivAt_pow 2 y).const_mul ((2 + s) / 2))).add
        ((hasDerivAt_pow 3 y).div_const 3)).const_mul 4
      convert hd using 1; ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun y : ℝ => (2 * (1 - y)) * (2 * (1 - (y - s))))).intervalIntegrable a b)
  by_cases hs : |s| ≤ 1
  · rw [linAutocorr, ite_eq_left_iff.mpr (fun h => (h hs).elim)]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    by_cases hs0 : 0 ≤ s
    · have hs1 : s ≤ 1 := by rwa [abs_of_nonneg hs0] at hs
      have heq : EqOn (fun y => linWindow y * linWindow (y - s))
          (Set.indicator (Set.Icc s 1) (fun y => (2 * (1 - y)) * (2 * (1 - (y - s))))) (Set.Ioc 0 1) := by
        intro y hy
        by_cases hys : s ≤ y
        · have hy1 : 0 ≤ y ∧ y ≤ 1 := ⟨le_of_lt hy.1, hy.2⟩
          have hy2 : 0 ≤ y - s ∧ y - s ≤ 1 := ⟨by linarith, by linarith⟩
          simp [linWindow, hy1, hy2, Set.indicator_of_mem (show y ∈ Set.Icc s 1 from ⟨hys, hy.2⟩)]
        · have hnot : ¬ (0 ≤ y - s ∧ y - s ≤ 1) := fun h => hys (by linarith)
          have hnotm : y ∉ Set.Icc s 1 := fun h => hys h.1
          change linWindow y * linWindow (y - s) = _
          rw [Set.indicator_of_notMem hnotm]
          unfold linWindow
          rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim), mul_zero]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq,
        MeasureTheory.setIntegral_indicator measurableSet_Icc]
      have hae : (Set.Ioc (0 : ℝ) 1 ∩ Set.Icc s 1 : Set ℝ) =ᵐ[volume] Set.Ioc s 1 := by
        have hsub : Set.Ioc s 1 ⊆ Set.Ioc (0 : ℝ) 1 ∩ Set.Icc s 1 := fun x hx =>
          ⟨⟨lt_of_le_of_lt hs0 hx.1, hx.2⟩, ⟨le_of_lt hx.1, hx.2⟩⟩
        have hsup : Set.Ioc (0 : ℝ) 1 ∩ Set.Icc s 1 ⊆ Set.Ioc s 1 ∪ {s} := fun x hx => by
          by_cases hxs : x = s
          · exact Or.inr hxs
          · exact Or.inl ⟨lt_of_le_of_ne hx.2.1 (Ne.symm hxs), hx.2.2⟩
        apply MeasureTheory.ae_eq_set.mpr
        constructor
        · exact MeasureTheory.measure_mono_null (fun x hx => by
            rcases hsup hx.1 with h | h
            · exact (hx.2 h).elim
            · exact h) (MeasureTheory.measure_singleton s)
        · exact MeasureTheory.measure_mono_null (fun x hx => (hx.2 (hsub hx.1)).elim)
            MeasureTheory.measure_empty
      rw [MeasureTheory.setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hs1,
        hpoly_deriv, abs_of_nonneg hs0]
      ring
    · push Not at hs0
      have hs1 : -1 ≤ s := (abs_le.mp hs).1
      have h1s0 : 0 ≤ 1 + s := by linarith
      have heq : EqOn (fun y => linWindow y * linWindow (y - s))
          (Set.indicator (Set.Icc 0 (1 + s)) (fun y => (2 * (1 - y)) * (2 * (1 - (y - s))))) (Set.Ioc 0 1) := by
        intro y hy
        by_cases hys : y ≤ 1 + s
        · have hy1 : 0 ≤ y ∧ y ≤ 1 := ⟨le_of_lt hy.1, hy.2⟩
          have hy2 : 0 ≤ y - s ∧ y - s ≤ 1 := ⟨by linarith, by linarith⟩
          simp [linWindow, hy1, hy2, Set.indicator_of_mem (show y ∈ Set.Icc 0 (1 + s) from ⟨le_of_lt hy.1, hys⟩)]
        · have hnot : ¬ (0 ≤ y - s ∧ y - s ≤ 1) := fun h => hys (by linarith)
          have hnotm : y ∉ Set.Icc 0 (1 + s) := fun h => hys h.2
          change linWindow y * linWindow (y - s) = _
          rw [Set.indicator_of_notMem hnotm]
          unfold linWindow
          rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim), mul_zero]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq,
        MeasureTheory.setIntegral_indicator measurableSet_Icc]
      have hset : Set.Ioc (0 : ℝ) 1 ∩ Set.Icc 0 (1 + s) = Set.Ioc 0 (1 + s) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
        constructor
        · rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; exact ⟨h1, h4⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, ⟨le_of_lt h1, h2⟩⟩
      rw [hset, ← intervalIntegral.integral_of_le h1s0, hpoly_deriv, abs_of_neg hs0]
      ring
  · rw [linAutocorr, ite_eq_right_iff.mpr (fun h => (hs h).elim)]
    have hzero : EqOn (fun y => linWindow y * linWindow (y - s)) (fun _ => (0 : ℝ)) (uIcc 0 1) := by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
      push Not at hs
      have hnot : ¬ (0 ≤ y - s ∧ y - s ≤ 1) := by
        intro ⟨h1, h2⟩
        rcases lt_abs.mp hs with h | h
        · linarith [hy.2]
        · linarith [hy.1]
      change linWindow y * linWindow (y - s) = 0
      unfold linWindow
      rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim), mul_zero]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

/-- Exact integral of `linAutocorr` over `[-1, 1]` equals `1`. -/
theorem linAutocorr_integral_eq_one :
    ∫ s in (-1 : ℝ)..1, linAutocorr s = 1 := by
  have h1 : ∫ s in (-1 : ℝ)..1, linAutocorr s =
      (∫ s in (-1 : ℝ)..0, linAutocorr s) + (∫ s in (0 : ℝ)..1, linAutocorr s) := by
    have hcont : ContinuousOn linAutocorr (Set.Icc (-1) 1) := by
      have heq : EqOn linAutocorr (fun s => (2 / 3 : ℝ) * (1 - |s|) ^ 2 * (2 + |s|)) (Set.Icc (-1) 1) := by
        intro s hs
        have habs : |s| ≤ 1 := abs_le.mpr ⟨hs.1, hs.2⟩
        simp [linAutocorr, habs]
      exact ((by fun_prop : Continuous (fun s : ℝ => (2 / 3 : ℝ) * (1 - |s|) ^ 2 * (2 + |s|))).continuousOn).congr heq
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont.mono (by rw [uIcc_of_le (by norm_num)]; intro x hx; exact ⟨hx.1, le_trans hx.2 (by norm_num)⟩)).intervalIntegrable
      (hcont.mono (by rw [uIcc_of_le (by norm_num)]; intro x hx; exact ⟨le_trans (by norm_num) hx.1, hx.2⟩)).intervalIntegrable]
  rw [h1]
  have heven : ∫ s in (-1 : ℝ)..0, linAutocorr s = ∫ s in (0 : ℝ)..1, linAutocorr s := by
    have := intervalIntegral.integral_comp_neg (f := linAutocorr) (a := (0 : ℝ)) (b := 1)
    simp only [linAutocorr_even, neg_zero] at this
    linarith
  rw [heven]
  have hpos : ∫ s in (0 : ℝ)..1, linAutocorr s = 1 / 2 := by
    have heq : EqOn linAutocorr (fun s => (2 / 3 : ℝ) * (1 - s) ^ 2 * (2 + s)) (uIcc 0 1) := by
      intro s hs
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have habs : |s| = s := abs_of_nonneg hs.1
      simp [linAutocorr, habs, hs.2]
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (4 / 3 : ℝ) * t - t ^ 2 + (1 / 6 : ℝ) * t ^ 4)
          ((2 / 3 : ℝ) * (1 - s) ^ 2 * (2 + s)) s := by
      intro s _
      have hd := (((hasDerivAt_id' s).const_mul (4 / 3 : ℝ)).sub (hasDerivAt_pow 2 s)).add
        ((hasDerivAt_pow 4 s).const_mul (1 / 6 : ℝ))
      convert hd using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun s : ℝ => (2 / 3 : ℝ) * (1 - s) ^ 2 * (2 + s))).intervalIntegrable 0 1)]
    norm_num
  linarith

/-- **Theorem E (Continuous Boxcar Mixture Identity on `[|s|, 1]`)**:
For every `s : ℝ` with `|s| ≤ 1`:
`∫ θ in Set.Icc (|s|) 1, (4 * θ ^ 3) * ((1 / θ) * (1 - |s| / θ)) = (2 / 3) * (1 - |s|)^2 * (2 + |s|)`. -/
theorem theorem_E_boxcar_mixture_Icc (s : ℝ) (hs : |s| ≤ 1) :
    ∫ θ in Set.Icc (|s|) 1, (4 * θ ^ 3) * ((1 / θ) * (1 - |s| / θ)) =
      (2 / 3 : ℝ) * (1 - |s|) ^ 2 * (2 + |s|) := by
  have heq : (fun θ : ℝ => (4 * θ ^ 3) * ((1 / θ) * (1 - |s| / θ))) =
      (fun θ : ℝ => 4 * θ ^ 2 - 4 * |s| * θ) := by
    ext θ
    by_cases hθ : θ = 0
    · simp [hθ]
    · field_simp [hθ]
  rw [heq, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
  have hderiv : ∀ θ ∈ uIcc (|s|) 1,
      HasDerivAt (fun t : ℝ => (4 / 3 : ℝ) * t ^ 3 - 2 * |s| * t ^ 2)
        (4 * θ ^ 2 - 4 * |s| * θ) θ := by
    intro θ _
    have hd := ((hasDerivAt_pow 3 θ).const_mul (4 / 3 : ℝ)).sub
      ((hasDerivAt_pow 2 θ).const_mul (2 * |s|))
    convert hd using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous (fun θ : ℝ => 4 * θ ^ 2 - 4 * |s| * θ)).intervalIntegrable (|s|) 1)]
  ring

/-- **Theorem E (Full `[0, 1]` Boxcar Mixture Identity)**:
`R_lin(s) = ∫_0^1 4 θ^3 * ((1/θ) * max 0 (1 - |s|/θ)) dθ` for all `|s| ≤ 1`. -/
theorem theorem_E_boxcar_mixture_full (s : ℝ) (hs : |s| ≤ 1) :
    ∫ θ in Set.Icc (0 : ℝ) 1, (4 * θ ^ 3) * ((1 / θ) * max 0 (1 - |s| / θ)) =
      (2 / 3 : ℝ) * (1 - |s|) ^ 2 * (2 + |s|) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hcont : ContinuousOn (fun θ : ℝ => (4 * θ ^ 3) * ((1 / θ) * max 0 (1 - |s| / θ))) (Set.Icc 0 1) := by
    have heq : EqOn (fun θ : ℝ => (4 * θ ^ 3) * ((1 / θ) * max 0 (1 - |s| / θ)))
        (fun θ : ℝ => 4 * θ * max 0 (θ - |s|)) (Set.Icc 0 1) := by
      intro θ hθ
      by_cases hθ0 : θ = 0
      · simp [hθ0]
      · have hpos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
        have hmax : θ * max 0 (1 - |s| / θ) = max 0 (θ - |s|) := by
          rw [mul_max_of_nonneg _ _ (le_of_lt hpos), mul_zero]
          congr 1; field_simp [hθ0]
        calc (4 * θ ^ 3) * ((1 / θ) * max 0 (1 - |s| / θ))
            = 4 * θ * (θ * max 0 (1 - |s| / θ)) := by field_simp [hθ0]
          _ = 4 * θ * max 0 (θ - |s|) := by rw [hmax]
    exact ((by fun_prop : Continuous (fun θ : ℝ => 4 * θ * max 0 (θ - |s|))).continuousOn).congr heq
  have hsplit : ∫ θ in (0 : ℝ)..1, (4 * θ ^ 3) * ((1 / θ) * max 0 (1 - |s| / θ)) =
      (∫ θ in (0 : ℝ)..(|s|), (4 * θ ^ 3) * ((1 / θ) * max 0 (1 - |s| / θ))) +
      (∫ θ in (|s|)..1, (4 * θ ^ 3) * ((1 / θ) * max 0 (1 - |s| / θ))) := by
    rw [intervalIntegral.integral_add_adjacent_intervals]
    · exact (hcont.mono (by rw [uIcc_of_le (abs_nonneg s)]; intro x hx; exact ⟨hx.1, le_trans hx.2 hs⟩)).intervalIntegrable
    · exact (hcont.mono (by rw [uIcc_of_le hs]; intro x hx; exact ⟨le_trans (abs_nonneg s) hx.1, hx.2⟩)).intervalIntegrable
  rw [hsplit]
  have hleft : ∫ θ in (0 : ℝ)..(|s|), (4 * θ ^ 3) * ((1 / θ) * max 0 (1 - |s| / θ)) = 0 := by
    have hzero : EqOn (fun θ : ℝ => (4 * θ ^ 3) * ((1 / θ) * max 0 (1 - |s| / θ))) (fun _ => (0 : ℝ))
        (uIcc 0 (|s|)) := by
      intro θ hθ
      rw [uIcc_of_le (abs_nonneg s)] at hθ
      by_cases hθ0 : θ = 0
      · simp [hθ0]
      · have hpos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
        have hle : 1 - |s| / θ ≤ 0 := by
          rw [sub_nonpos, one_le_div hpos]
          exact hθ.2
        simp [max_eq_left hle]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have hright : ∫ θ in (|s|)..1, (4 * θ ^ 3) * ((1 / θ) * max 0 (1 - |s| / θ)) =
      ∫ θ in Set.Icc (|s|) 1, (4 * θ ^ 3) * ((1 / θ) * (1 - |s| / θ)) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le hs] at hθ
    by_cases hθ0 : θ = 0
    · simp [hθ0]
    · have hpos : 0 < θ := lt_of_le_of_ne (le_trans (abs_nonneg s) hθ.1) (Ne.symm hθ0)
      have hge : 0 ≤ 1 - |s| / θ := by
        rw [sub_nonneg, div_le_one hpos]
        exact hθ.1
      simp [max_eq_right hge]
  rw [hleft, zero_add, hright]
  exact theorem_E_boxcar_mixture_Icc s hs

/-! ### Discrete K-atom convex boxcar mixture -/

/-- Exact discrete `K`-atom convex weights:
`p_j = 12 j^3 / (K^2 (3 K^2 + 1))` for `1 ≤ j < K`, and `p_K = (6 K - 2) / (3 K^2 + 1)`. -/
noncomputable def discreteBoxcarWeight (K j : ℕ) : ℝ :=
  if j < K then
    12 * (j : ℝ) ^ 3 / ((K : ℝ) ^ 2 * (3 * (K : ℝ) ^ 2 + 1))
  else if j = K then
    (6 * (K : ℝ) - 2) / (3 * (K : ℝ) ^ 2 + 1)
  else 0

/-- Discrete `K`-atom autocorrelation `R^{(K)}(s) = ∑_{j=1}^K p_j * (K/j) * max(0, 1 - |s| K / j)`. -/
noncomputable def discreteBoxcarR (K : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 K,
    discreteBoxcarWeight K j * (((K : ℝ) / j) * max 0 (1 - |s| * (K : ℝ) / j))

private lemma sum_Ico_one_pow_one (n : ℕ) :
    ∑ j ∈ Finset.Ico 1 n, (j : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have hsplit : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih]
      push_cast; ring

private lemma sum_Ico_one_pow_two (n : ℕ) :
    ∑ j ∈ Finset.Ico 1 n, (j : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have hsplit : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih]
      push_cast; ring

private lemma sum_Ico_one_pow_three (n : ℕ) :
    ∑ j ∈ Finset.Ico 1 n, (j : ℝ) ^ 3 = ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have hsplit : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih]
      push_cast; ring

lemma discreteBoxcarWeight_pos {K j : ℕ} (hK : 1 ≤ K) (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    0 < discreteBoxcarWeight K j := by
  unfold discreteBoxcarWeight
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  split_ifs with hlt heq
  · positivity
  · have hnum : (0 : ℝ) < 6 * (K : ℝ) - 2 := by linarith
    have hden : (0 : ℝ) < 3 * (K : ℝ) ^ 2 + 1 := by positivity
    exact div_pos hnum hden
  · omega

/-- **Theorem E (Discrete Weights Sum to 1)**: For every `K ≥ 1`, the `K` weights form a valid
convex probability distribution summing to `1`. -/
theorem theorem_E_discrete_weights_sum {K : ℕ} (hK : 1 ≤ K) :
    ∑ j ∈ Finset.Ico 1 K, (12 * (j : ℝ) ^ 3 / ((K : ℝ) ^ 2 * (3 * (K : ℝ) ^ 2 + 1))) +
      (6 * (K : ℝ) - 2) / (3 * (K : ℝ) ^ 2 + 1) = 1 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hden1 : ((K : ℝ) ^ 2 * (3 * (K : ℝ) ^ 2 + 1)) ≠ 0 := by positivity
  have hden2 : (3 * (K : ℝ) ^ 2 + 1) ≠ 0 := by positivity
  rw [← Finset.sum_div, ← Finset.mul_sum, sum_Ico_one_pow_three]
  field_simp [hden1, hden2]
  ring

theorem theorem_E_discrete_weights_sum_Icc {K : ℕ} (hK : 1 ≤ K) :
    ∑ j ∈ Finset.Icc 1 K, discreteBoxcarWeight K j = 1 := by
  have hsplit : Finset.Icc 1 K = insert K (Finset.Ico 1 K) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hKval : discreteBoxcarWeight K K = (6 * (K : ℝ) - 2) / (3 * (K : ℝ) ^ 2 + 1) := by
    simp [discreteBoxcarWeight]
  rw [hKval, add_comm]
  have hsum : ∑ j ∈ Finset.Ico 1 K, discreteBoxcarWeight K j =
      ∑ j ∈ Finset.Ico 1 K, (12 * (j : ℝ) ^ 3 / ((K : ℝ) ^ 2 * (3 * (K : ℝ) ^ 2 + 1))) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    simp [discreteBoxcarWeight, hj.2]
  rw [hsum]
  exact theorem_E_discrete_weights_sum hK

/-- **Theorem E (Exact Knot Interpolation)**: At every grid point `s = m / K` (`0 ≤ m ≤ K`),
`R^{(K)}(m / K) = (3 K^2 / (3 K^2 + 1)) * R_lin(m / K)`. -/
theorem theorem_E_discrete_knot_exact {K m : ℕ} (hK : 1 ≤ K) (hm : m ≤ K) :
    discreteBoxcarR K ((m : ℝ) / K) =
      (3 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1)) * linAutocorr ((m : ℝ) / K) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKr
  have hmle : (m : ℝ) / K ≤ 1 := (div_le_one hKr).mpr (by exact_mod_cast hm)
  have hm0 : 0 ≤ (m : ℝ) / K := by positivity
  have habs : |(m : ℝ) / K| = (m : ℝ) / K := abs_of_nonneg hm0
  rw [linAutocorr, ite_eq_left_iff.mpr (fun h => (h (by rwa [habs])).elim), habs]
  unfold discreteBoxcarR
  have hsplit : Finset.Icc 1 K = insert K (Finset.Ico 1 K) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have htermK : discreteBoxcarWeight K K *
      (((K : ℝ) / K) * max 0 (1 - |(m : ℝ) / K| * (K : ℝ) / K)) =
      (6 * (K : ℝ) - 2) * ((K : ℝ) - m) / ((K : ℝ) * (3 * (K : ℝ) ^ 2 + 1)) := by
    rw [habs]
    simp only [discreteBoxcarWeight, lt_self_iff_false, ↓reduceIte, div_self hKne, one_mul]
    rw [div_mul_cancel₀ _ hKne, max_eq_right (by linarith)]
    field_simp [hKne]
  rw [htermK]
  -- Split `Ico 1 K` into `j < m` (where term = 0) and `m ≤ j < K` (or `max 1 m ≤ j < K`)
  have hsum : ∑ j ∈ Finset.Ico 1 K,
      discreteBoxcarWeight K j * (((K : ℝ) / j) * max 0 (1 - |(m : ℝ) / K| * (K : ℝ) / j)) =
      ∑ j ∈ Finset.Ico (max 1 m) K,
        (12 / ((K : ℝ) * (3 * (K : ℝ) ^ 2 + 1))) * ((j : ℝ) ^ 2 - (m : ℝ) * j) := by
    rw [habs]
    have hsub : Finset.Ico (max 1 m) K ⊆ Finset.Ico 1 K := by
      intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_Ico] at hj
      have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have hjne : (j : ℝ) ≠ 0 := ne_of_gt hjpos
      have hmj : (m : ℝ) ≤ j := by exact_mod_cast (show m ≤ j by omega)
      simp only [discreteBoxcarWeight, hj.2, ↓reduceIte]
      rw [div_mul_cancel₀ _ hKne]
      have hge : 0 ≤ 1 - (m : ℝ) / j := by rw [sub_nonneg, div_le_one hjpos]; exact hmj
      rw [max_eq_right hge]
      field_simp [hKne, hjne]
    · intro j hj1 hj2
      simp only [Finset.mem_Ico] at hj1 hj2
      have hjm : j < m := by omega
      have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      rw [div_mul_cancel₀ _ hKne]
      have hle : 1 - (m : ℝ) / j ≤ 0 := by
        rw [sub_nonpos, one_le_div hjpos]; exact_mod_cast (le_of_lt hjm)
      simp [max_eq_left hle]
  rw [hsum, ← Finset.mul_sum]
  -- Evaluate `∑ j ∈ Ico (max 1 m) K, (j^2 - m*j)` using `Ico 1 K \ Ico 1 (max 1 m)`
  have hpart : ∀ f : ℕ → ℝ,
      ∑ j ∈ Finset.Ico (max 1 m) K, f j =
      (∑ j ∈ Finset.Ico 1 K, f j) - ∑ j ∈ Finset.Ico 1 (max 1 m), f j := by
    intro f
    have hdisj : Disjoint (Finset.Ico 1 (max 1 m)) (Finset.Ico (max 1 m) K) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ico] at hx1 hx2; omega
    have hunion : Finset.Ico 1 (max 1 m) ∪ Finset.Ico (max 1 m) K = Finset.Ico 1 K := by
      ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
    have := Finset.sum_union hdisj (f := f)
    rw [hunion] at this
    linarith
  rw [hpart, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum,
    sum_Ico_one_pow_two, sum_Ico_one_pow_two,
    sum_Ico_one_pow_one, sum_Ico_one_pow_one]
  -- Note `(max 1 m) * (max 1 m - 1) = m * (m - 1)` for all `m : ℕ`!
  have hmax_eq : ((max 1 m : ℕ) : ℝ) * (((max 1 m : ℕ) : ℝ) - 1) = (m : ℝ) * ((m : ℝ) - 1) := by
    rcases m with _ | m
    · simp
    · simp
  have hmax_eq2 : ((max 1 m : ℕ) : ℝ) * (((max 1 m : ℕ) : ℝ) - 1) * (2 * ((max 1 m : ℕ) : ℝ) - 1) =
      (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) := by
    rcases m with _ | m
    · simp
    · simp
  rw [hmax_eq2, hmax_eq]
  have hden : (3 * (K : ℝ) ^ 2 + 1) ≠ 0 := by positivity
  field_simp [hKne, hden]
  ring

/-- **Theorem E (Exact Discrete Energy)**: `R^{(K)}(0) = 4 K^2 / (3 K^2 + 1)`. -/
theorem theorem_E_discrete_energy {K : ℕ} (hK : 1 ≤ K) :
    discreteBoxcarR K 0 = 4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1) := by
  have h := theorem_E_discrete_knot_exact hK (Nat.zero_le K)
  simp only [Nat.cast_zero, zero_div, linAutocorr_zero] at h
  rw [h]; ring

/-- **Theorem E (Global Pointwise Lower Bound)**: For every `K ≥ 1` and every `s ∈ [0, 1]`,
`(3 K^2 / (3 K^2 + 1)) * R_lin(s) ≤ R^{(K)}(s)` (by convexity of `R_lin` and piecewise affinity of `R^{(K)}`). -/
theorem theorem_E_discrete_pointwise_lb {K : ℕ} (hK : 1 ≤ K) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (3 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1)) * linAutocorr s ≤ discreteBoxcarR K s := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKr
  by_cases hs_eq1 : s = 1
  · subst hs_eq1
    have h := theorem_E_discrete_knot_exact hK (le_refl K)
    rw [div_self hKne] at h
    exact le_of_eq h.symm
  · have hs_lt1 : s < 1 := lt_of_le_of_ne hs1 hs_eq1
    set m : ℕ := Nat.floor (s * K)
    have hm_lt : m < K := by
      have : s * (K : ℝ) < (K : ℝ) := by nlinarith
      exact (Nat.floor_lt (by positivity)).mpr this
    have hm_le : (m : ℝ) ≤ s * K := Nat.floor_le (by positivity)
    have hlt_m1 : s * K < (m : ℝ) + 1 := Nat.lt_floor_add_one (s * K)
    set a : ℝ := (m : ℝ) / K
    set b : ℝ := ((m + 1 : ℕ) : ℝ) / K
    set t : ℝ := s * K - m
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 := by linarith
    have hs_conv : s = (1 - t) * a + t * b := by
      simp only [a, b, t, Nat.cast_add, Nat.cast_one]
      field_simp [hKne]; ring
    -- Step 1: `R^{(K)}` is affine on `[a, b]`: `R^{(K)}(s) = (1 - t) R^{(K)}(a) + t R^{(K)}(b)`
    have haff : discreteBoxcarR K s =
        (1 - t) * discreteBoxcarR K a + t * discreteBoxcarR K b := by
      unfold discreteBoxcarR
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have ha0 : 0 ≤ a := by positivity
      have hb0 : 0 ≤ b := by positivity
      rw [abs_of_nonneg hs0, abs_of_nonneg ha0, abs_of_nonneg hb0]
      simp only [a, b]
      rw [div_mul_cancel₀ _ hKne, div_mul_cancel₀ _ hKne]
      by_cases hjm : j ≤ m
      · have h1 : 1 - s * (K : ℝ) / j ≤ 0 := by
          rw [sub_nonpos, one_le_div hjpos]
          exact le_trans (by exact_mod_cast hjm) hm_le
        have h2 : 1 - (m : ℝ) / j ≤ 0 := by
          rw [sub_nonpos, one_le_div hjpos]; exact_mod_cast hjm
        have h3 : 1 - ((m + 1 : ℕ) : ℝ) / j ≤ 0 := by
          rw [sub_nonpos, one_le_div hjpos]; exact_mod_cast (show j ≤ m + 1 by omega)
        rw [max_eq_left h1, max_eq_left h2, max_eq_left h3]
        ring
      · have hmj : m + 1 ≤ j := by omega
        have h1 : 0 ≤ 1 - s * (K : ℝ) / j := by
          rw [sub_nonneg, div_le_one hjpos]
          exact le_trans (le_of_lt hlt_m1) (by exact_mod_cast hmj)
        have h2 : 0 ≤ 1 - (m : ℝ) / j := by
          rw [sub_nonneg, div_le_one hjpos]; exact_mod_cast (show m ≤ j by omega)
        have h3 : 0 ≤ 1 - ((m + 1 : ℕ) : ℝ) / j := by
          rw [sub_nonneg, div_le_one hjpos]; exact_mod_cast hmj
        rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]
        have hsK : s * (K : ℝ) = (1 - t) * (m : ℝ) + t * ((m + 1 : ℕ) : ℝ) := by
          simp only [t, Nat.cast_add, Nat.cast_one]; ring
        rw [hsK]; ring
    rw [haff, theorem_E_discrete_knot_exact hK (le_of_lt hm_lt),
      theorem_E_discrete_knot_exact hK (Nat.succ_le_of_lt hm_lt)]
    -- Step 2: Convexity of `R_lin(x) = (2/3)*(1 - x)^2*(2 + x)` on `[0, 1]`
    have ha0 : 0 ≤ a := by positivity
    have hb0 : 0 ≤ b := by positivity
    have ha1 : a ≤ 1 := (div_le_one hKr).mpr (by exact_mod_cast le_of_lt hm_lt)
    have hb1 : b ≤ 1 := (div_le_one hKr).mpr (by exact_mod_cast Nat.succ_le_of_lt hm_lt)
    have hconv : linAutocorr s ≤ (1 - t) * linAutocorr a + t * linAutocorr b := by
      simp only [linAutocorr, abs_of_nonneg hs0, abs_of_nonneg ha0, abs_of_nonneg hb0,
        hs1, ha1, hb1, ↓reduceIte]
      rw [hs_conv]
      -- Direct polynomial identity: `(1-t)*R(a) + t*R(b) - R((1-t)*a + t*b)`
      -- `= (2/3) * t * (1 - t) * (b - a)^2 * ((2 - t) * a + (1 + t) * b)` >= 0!
      have hid :
          (1 - t) * ((2 / 3 : ℝ) * (1 - a) ^ 2 * (2 + a)) +
          t * ((2 / 3 : ℝ) * (1 - b) ^ 2 * (2 + b)) -
          (2 / 3 : ℝ) * (1 - ((1 - t) * a + t * b)) ^ 2 * (2 + ((1 - t) * a + t * b)) =
          (2 / 3 : ℝ) * t * (1 - t) * (b - a) ^ 2 * ((2 - t) * a + (1 + t) * b) := by ring
      have hnn : 0 ≤ (2 / 3 : ℝ) * t * (1 - t) * (b - a) ^ 2 * ((2 - t) * a + (1 + t) * b) := by
        have h1 : 0 ≤ 1 - t := by linarith
        have h2 : 0 ≤ (2 - t) * a + (1 + t) * b := by nlinarith
        positivity
      linarith
    have hscale : 0 ≤ 3 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1) := by positivity
    nlinarith

/-- **Theorem E (Asymptotic Convergence to `4*sqrt(2)/3`)**:
The discrete `K`-atom symmetric constant `2 * sqrt(a_K * b_K)` converges to `4 * sqrt(2) / 3`. -/
theorem theorem_E_discrete_constant_tendsto :
    Tendsto (fun K : ℕ =>
      2 * Real.sqrt ((4 * (K : ℝ) ^ 2 / (3 * (K : ℝ) ^ 2 + 1)) *
        ((2 / 3 : ℝ) * ((3 * (K : ℝ) ^ 2 + 1) / (3 * (K : ℝ) ^ 2)) ^ 2)))
      atTop (nhds (4 * Real.sqrt 2 / 3)) := by
  have hlim : Tendsto (fun K : ℕ => (8 / 9 : ℝ) * (1 + 1 / (3 * (K : ℝ) ^ 2)))
      atTop (nhds (8 / 9 : ℝ)) := by
    have h1 : Tendsto (fun K : ℕ => (1 : ℝ) / (3 * (K : ℝ) ^ 2)) atTop (nhds 0) := by
      have hinv : Tendsto (fun K : ℕ => (K : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hsq : Tendsto (fun K : ℕ => (3 : ℝ)⁻¹ * ((K : ℝ)⁻¹ * (K : ℝ)⁻¹)) atTop (nhds 0) := by
        simpa using ((hinv.mul hinv).const_mul (3 : ℝ)⁻¹)
      refine hsq.congr (fun K => ?_)
      field_simp
    simpa using (h1.const_add 1).const_mul (8 / 9 : ℝ)
  have hsqrt : Tendsto (fun K : ℕ => 2 * Real.sqrt ((8 / 9 : ℝ) * (1 + 1 / (3 * (K : ℝ) ^ 2))))
      atTop (nhds (2 * Real.sqrt (8 / 9 : ℝ))) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp hlim).const_mul 2
  have hval : 2 * Real.sqrt (8 / 9 : ℝ) = 4 * Real.sqrt 2 / 3 := by
    have h89 : (8 / 9 : ℝ) = (2 / 3 : ℝ) ^ 2 * 2 := by norm_num
    rw [h89, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  rw [hval] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKr
  have hden : (3 * (K : ℝ) ^ 2 + 1) ≠ 0 := by positivity
  congr 1
  field_simp [hKne, hden]
  ring

/-! ## Section 3: Continuous Renewal Profile, Volterra Covering & 4-Line Contraction Lemma -/

/-- Elementary closed-form building block for the `U(0, 1)` renewal density. -/
noncomputable def renewalTerm (j : ℕ) (u : ℝ) : ℝ :=
  match j with
  | 0 => Real.exp u
  | k + 1 => (u ^ (k + 1) / ((k + 1).factorial : ℝ) + u ^ k / (k.factorial : ℝ)) * Real.exp u

/-- Polynomial-exponential piece of `r(z)` on `[n, n + 1]`. -/
noncomputable def renewalPiece (n : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * renewalTerm j (z - j)

/-- Exact renewal density `r(z)` of `U(0, 1)`:
`r(z) = e^z` on `[0, 1)`, and `r(z) = ∫_{z-1}^z r(s) ds` for `z ≥ 1`. -/
noncomputable def renewalR (z : ℝ) : ℝ :=
  if z < 0 then 0 else renewalPiece (Nat.floor z) z

/-- Exact untruncated renewal profile `ω(z) = r(z) - 1`. -/
noncomputable def renewalOmega (z : ℝ) : ℝ := renewalR z - 1

/-- Centered renewal oscillation `g(z) = r(z) - 2`. -/
noncomputable def renewalG (z : ℝ) : ℝ := renewalR z - 2

private lemma renewalTerm_zero_of_ge_two {j : ℕ} (hj : 2 ≤ j) : renewalTerm j 0 = 0 := by
  rcases j with _ | _ | m
  · omega
  · omega
  · simp [renewalTerm]

private lemma renewalTerm_hasDerivAt (j : ℕ) (u : ℝ) :
    HasDerivAt (renewalTerm j)
      (match j with
       | 0 => renewalTerm 0 u
       | k + 1 => renewalTerm (k + 1) u + renewalTerm k u) u := by
  cases j with
  | zero =>
    have heq : renewalTerm 0 = Real.exp := by ext t; rfl
    rw [heq]; exact Real.hasDerivAt_exp u
  | succ k =>
    cases k with
    | zero =>
      have hp : HasDerivAt (fun t : ℝ => t ^ 1 / (1 : ℝ) + t ^ 0 / (1 : ℝ)) (1 : ℝ) u := by
        have ha := (hasDerivAt_pow 1 u).div_const (1 : ℝ)
        have hb := hasDerivAt_const u ((1 : ℝ) / 1)
        have hsum := ha.add hb
        convert hsum using 1
        · ext t; simp
        · simp
      have hmul := hp.mul (Real.hasDerivAt_exp u)
      convert hmul using 1
      · ext t; simp [renewalTerm]
      · simp [renewalTerm]; ring
    | succ m =>
      have hfm : ((m.factorial : ℝ)) ≠ 0 := by positivity
      have hp : HasDerivAt
          (fun t : ℝ => t ^ (m + 2) / ((m + 2).factorial : ℝ) + t ^ (m + 1) / ((m + 1).factorial : ℝ))
          (u ^ (m + 1) / ((m + 1).factorial : ℝ) + u ^ m / (m.factorial : ℝ)) u := by
        have h1 := (hasDerivAt_pow (m + 2) u).div_const (((m + 2).factorial : ℝ))
        have h2 := (hasDerivAt_pow (m + 1) u).div_const (((m + 1).factorial : ℝ))
        have hsum := h1.add h2
        convert hsum using 1
        have hf2 : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ (m + 1)
        have hf1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ m
        have hsub2 : m + 2 - 1 = m + 1 := by omega
        have hsub1 : m + 1 - 1 = m := by omega
        rw [hsub2, hsub1, hf2, hf1]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hfm, hm1, hm2]
      have hmul := hp.mul (Real.hasDerivAt_exp u)
      convert hmul using 1
      · ext t; rfl
      · dsimp only
        simp only [renewalTerm]
        ring

private lemma renewalPiece_hasDerivAt {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    HasDerivAt (renewalPiece n) (renewalPiece n z - renewalPiece (n - 1) (z - 1)) z := by
  have hterm : ∀ j ∈ Finset.range (n + 1),
      HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ j * renewalTerm j (t - j))
        ((-1 : ℝ) ^ j * (match j with
          | 0 => renewalTerm 0 (z - 0)
          | k + 1 => renewalTerm (k + 1) (z - (k + 1 : ℕ)) + renewalTerm k (z - (k + 1 : ℕ)))) z := by
    intro j _
    have hshift : HasDerivAt (fun t : ℝ => t - (j : ℝ)) 1 z := by
      have h := (hasDerivAt_id' z).sub (hasDerivAt_const z (j : ℝ))
      convert h using 1; ring
    have hcomp := (renewalTerm_hasDerivAt j (z - j)).comp z hshift
    have hmul := hcomp.const_mul ((-1 : ℝ) ^ j)
    cases j with
    | zero => simpa using hmul
    | succ k => simpa using hmul
  have hsum := HasDerivAt.sum hterm
  convert hsum using 1
  · ext t; simp [renewalPiece]
  · rcases n with _ | m
    · omega
    · simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ']
      have hsplit : ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (k + 1) * (renewalTerm (k + 1) (z - ((k + 1 : ℕ) : ℝ)) +
            renewalTerm k (z - ((k + 1 : ℕ) : ℝ))) =
          (∑ k ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ (k + 1) * renewalTerm (k + 1) (z - ((k + 1 : ℕ) : ℝ))) +
          (∑ k ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ (k + 1) * renewalTerm k (z - ((k + 1 : ℕ) : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hsplit]
      have h1 : renewalPiece (m + 1) z =
          (∑ k ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ (k + 1) * renewalTerm (k + 1) (z - ((k + 1 : ℕ) : ℝ))) +
          (-1 : ℝ) ^ 0 * renewalTerm 0 (z - (0 : ℕ)) := by
        unfold renewalPiece
        rw [Finset.sum_range_succ']
      have h2 : ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (k + 1) * renewalTerm k (z - ((k + 1 : ℕ) : ℝ)) =
          - renewalPiece m (z - 1) := by
        unfold renewalPiece
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k _
        have hsub : z - ((k + 1 : ℕ) : ℝ) = z - 1 - (k : ℝ) := by push_cast; ring
        rw [hsub, pow_succ]; ring
      rw [h1, h2]; ring

private lemma renewalPiece_continuous (n : ℕ) : Continuous (renewalPiece n) := by
  unfold renewalPiece
  have hterm : ∀ j : ℕ, Continuous (fun z : ℝ => (-1 : ℝ) ^ j * renewalTerm j (z - (j : ℝ))) := by
    intro j
    cases j with
    | zero =>
      have : (fun z : ℝ => (-1 : ℝ) ^ 0 * renewalTerm 0 (z - (0 : ℕ))) = fun z => Real.exp z := by
        ext z; simp [renewalTerm]
      rw [this]; exact Real.continuous_exp
    | succ k =>
      unfold renewalTerm
      fun_prop
  suffices h : ∀ s : Finset ℕ, Continuous (fun z : ℝ => ∑ j ∈ s, (-1 : ℝ) ^ j * renewalTerm j (z - (j : ℝ))) from
    h (Finset.range (n + 1))
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
    have heq : (fun z : ℝ => ∑ j ∈ insert a t, (-1 : ℝ) ^ j * renewalTerm j (z - (j : ℝ))) =
        fun z => (-1 : ℝ) ^ a * renewalTerm a (z - (a : ℝ)) +
          ∑ j ∈ t, (-1 : ℝ) ^ j * renewalTerm j (z - (j : ℝ)) := by
      ext z; exact Finset.sum_insert hat
    rw [heq]
    exact (hterm a).add ih

private lemma renewalPiece_succ_at_nat {n : ℕ} (hn : 1 ≤ n) :
    renewalPiece (n + 1) (n + 1 : ℕ) = renewalPiece n (n + 1 : ℕ) := by
  unfold renewalPiece
  rw [Finset.sum_range_succ, sub_self, renewalTerm_zero_of_ge_two (by omega)]
  ring

lemma renewalR_on_Ico_zero_one {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    renewalR z = Real.exp z := by
  have hfl : Nat.floor z = 0 := Nat.floor_eq_zero.mpr hz1
  simp [renewalR, not_lt.mpr hz0, hfl, renewalPiece, renewalTerm]

lemma renewalR_eq_renewalPiece_of_Ico {n : ℕ} {z : ℝ} (h1 : (n : ℝ) ≤ z) (h2 : z < (n : ℝ) + 1) :
    renewalR z = renewalPiece n z := by
  have hz0 : 0 ≤ z := le_trans (Nat.cast_nonneg n) h1
  have hfl : Nat.floor z = n := (Nat.floor_eq_iff hz0).mpr ⟨h1, h2⟩
  simp [renewalR, not_lt.mpr hz0, hfl]

lemma renewalR_eq_renewalPiece_of_Icc {n : ℕ} (hn : 1 ≤ n) {z : ℝ}
    (h1 : (n : ℝ) ≤ z) (h2 : z ≤ (n : ℝ) + 1) :
    renewalR z = renewalPiece n z := by
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast, renewalR_eq_renewalPiece_of_Ico (le_refl _) (by linarith)]
    exact renewalPiece_succ_at_nat hn
  · exact renewalR_eq_renewalPiece_of_Ico h1 hlt

lemma renewalR_on_Icc_one_two {z : ℝ} (h1 : 1 ≤ z) (h2 : z ≤ 2) :
    renewalR z = Real.exp z - z * Real.exp (z - 1) := by
  have h := renewalR_eq_renewalPiece_of_Icc (n := 1) (by omega) (by norm_num; exact h1) (by norm_num; exact h2)
  rw [h]
  simp [renewalPiece, Finset.sum_range_succ, renewalTerm]
  ring

lemma renewalR_on_Icc_two_three {z : ℝ} (h1 : 2 ≤ z) (h2 : z ≤ 3) :
    renewalR z = Real.exp z - z * Real.exp (z - 1) +
      ((z - 2) ^ 2 / 2 + (z - 2)) * Real.exp (z - 2) := by
  have h := renewalR_eq_renewalPiece_of_Icc (n := 2) (by omega) (by norm_num; exact h1) (by norm_num; exact h2)
  rw [h]
  simp [renewalPiece, Finset.sum_range_succ, renewalTerm, Nat.factorial]
  ring

lemma renewalR_continuousOn_Ici_one : ContinuousOn renewalR (Set.Ici 1) := by
  intro x hx
  have hx1 : (1 : ℝ) ≤ x := hx
  rcases eq_or_lt_of_le hx1 with rfl | hgt
  · -- right-continuous at 1 via `Icc 1 2`
    have hcont : ContinuousOn renewalR (Set.Icc 1 2) :=
      (renewalPiece_continuous 1).continuousOn.congr (fun z hz =>
        renewalR_eq_renewalPiece_of_Icc (n := 1) (by omega) (by norm_num; exact hz.1) (by norm_num; exact hz.2))
    have hnhds : Set.Icc (1 : ℝ) 2 ∈ nhdsWithin (1 : ℝ) (Set.Ici 1) := by
      rw [mem_nhdsWithin]
      refine ⟨Set.Iio 2, isOpen_Iio, by norm_num, fun z hz => ⟨hz.2, le_of_lt hz.1⟩⟩
    exact (hcont 1 ⟨le_refl _, by norm_num⟩).mono_of_mem_nhdsWithin hnhds
  · set n : ℕ := Nat.floor x
    have hn1 : 1 ≤ n := Nat.le_floor (le_of_lt hgt)
    have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hxn1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    by_cases heq : x = n
    · -- `x = n ≥ 2`: continuous on `Icc (n-1) n` and `Icc n (n+1)`!
      have hn2 : 2 ≤ n := by
        by_contra hlt; have hn_eq : n = 1 := by omega
        rw [hn_eq] at heq; simp at heq; linarith
      have hleft : ContinuousOn renewalR (Set.Icc ((n - 1 : ℕ) : ℝ) n) :=
        (renewalPiece_continuous (n - 1)).continuousOn.congr (fun z hz => by
          apply renewalR_eq_renewalPiece_of_Icc (n := n - 1) (by omega) hz.1
          have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
            have : n - 1 + 1 = n := by omega
            exact_mod_cast this
          linarith [hz.2])
      have hright : ContinuousOn renewalR (Set.Icc (n : ℝ) (n + 1)) :=
        (renewalPiece_continuous n).continuousOn.congr (fun z hz =>
          renewalR_eq_renewalPiece_of_Icc (n := n) (by omega) hz.1 hz.2)
      have hunion : ContinuousOn renewalR (Set.Icc ((n - 1 : ℕ) : ℝ) (n + 1)) := by
        have hsub : Set.Icc ((n - 1 : ℕ) : ℝ) (n + 1) =
            Set.Icc ((n - 1 : ℕ) : ℝ) n ∪ Set.Icc (n : ℝ) (n + 1) := by
          ext z; simp only [Set.mem_Icc, Set.mem_union]
          constructor
          · intro ⟨ha, hb⟩; rcases le_or_gt z n with h | h
            · exact Or.inl ⟨ha, h⟩
            · exact Or.inr ⟨le_of_lt h, hb⟩
          · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
            · exact ⟨ha, by linarith⟩
            · have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
              exact ⟨le_trans this ha, hb⟩
        rw [hsub]
        exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
      have hmem : Set.Icc ((n - 1 : ℕ) : ℝ) (n + 1) ∈ nhds x := by
        rw [heq]
        apply Icc_mem_nhds
        · have : n - 1 < n := by omega
          exact_mod_cast this
        · linarith
      exact (hunion.continuousAt hmem).continuousWithinAt
    · have hgt_n : (n : ℝ) < x := lt_of_le_of_ne hnx (Ne.symm heq)
      have hcont : ContinuousOn renewalR (Set.Icc (n : ℝ) (n + 1)) :=
        (renewalPiece_continuous n).continuousOn.congr (fun z hz =>
          renewalR_eq_renewalPiece_of_Icc (n := n) hn1 hz.1 hz.2)
      have hmem : Set.Icc (n : ℝ) (n + 1) ∈ nhds x := Icc_mem_nhds hgt_n hxn1
      exact (hcont.continuousAt hmem).continuousWithinAt

lemma renewalR_continuousAt_of_not_int {x : ℝ} (hx0 : 0 < x)
    (h1 : x ≠ 1) : ContinuousAt renewalR x := by
  by_cases hx1 : x < 1
  · have hcont : ContinuousOn renewalR (Set.Ioo (0 : ℝ) 1) :=
      Real.continuous_exp.continuousOn.congr (fun z hz => renewalR_on_Ico_zero_one (le_of_lt hz.1) hz.2)
    exact hcont.continuousAt (Ioo_mem_nhds hx0 hx1)
  · have hgt : 1 < x := lt_of_le_of_ne (not_lt.mp hx1) (Ne.symm h1)
    exact renewalR_continuousOn_Ici_one.continuousAt (Ici_mem_nhds hgt)

private lemma ae_ne_singleton (c : ℝ) : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ c := by
  rw [ae_iff]
  have : {a : ℝ | ¬ a ≠ c} = {c} := by ext a; simp
  rw [this]
  exact MeasureTheory.measure_singleton c

private lemma continuousOn_smaf {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hs : IsOpen s) (hf : ContinuousOn f s) (hx : x ∈ s) :
    StronglyMeasurableAtFilter f (nhds x) volume :=
  ⟨s, hs.mem_nhds hx, hf.aestronglyMeasurable hs.measurableSet⟩

private lemma smaf_sub {f g : ℝ → ℝ} {x : ℝ}
    (hf : StronglyMeasurableAtFilter f (nhds x) volume)
    (hg : StronglyMeasurableAtFilter g (nhds x) volume) :
    StronglyMeasurableAtFilter (fun z => f z - g z) (nhds x) volume := by
  rcases hf with ⟨s, hs, hfs⟩
  rcases hg with ⟨t, ht, hgt⟩
  exact ⟨s ∩ t, Filter.inter_mem hs ht,
    (hfs.mono_set Set.inter_subset_left).sub (hgt.mono_set Set.inter_subset_right)⟩

lemma renewalR_stronglyMeasurableAtFilter {x : ℝ} (hx0 : 0 < x) (h1 : x ≠ 1) :
    StronglyMeasurableAtFilter renewalR (nhds x) volume := by
  by_cases hx1 : x < 1
  · have hcont : ContinuousOn renewalR (Set.Ioo (0 : ℝ) 1) :=
      Real.continuous_exp.continuousOn.congr (fun z hz => renewalR_on_Ico_zero_one (le_of_lt hz.1) hz.2)
    exact continuousOn_smaf isOpen_Ioo hcont (Set.mem_Ioo.mpr ⟨hx0, hx1⟩)
  · have hgt : 1 < x := lt_of_le_of_ne (not_lt.mp hx1) (Ne.symm h1)
    exact continuousOn_smaf isOpen_Ioi
      (renewalR_continuousOn_Ici_one.mono Set.Ioi_subset_Ici_self) hgt

lemma mul_renewalR_stronglyMeasurableAtFilter {p : ℝ → ℝ} (hp : Continuous p)
    {x : ℝ} (hx0 : 0 < x) (h1 : x ≠ 1) :
    StronglyMeasurableAtFilter (fun z => p z * renewalR z) (nhds x) volume := by
  by_cases hx1 : x < 1
  · have hcont : ContinuousOn (fun z => p z * renewalR z) (Set.Ioo (0 : ℝ) 1) :=
      (hp.mul Real.continuous_exp).continuousOn.congr
        (fun z hz => by dsimp only [Pi.mul_apply]; rw [renewalR_on_Ico_zero_one (le_of_lt hz.1) hz.2])
    exact continuousOn_smaf isOpen_Ioo hcont (Set.mem_Ioo.mpr ⟨hx0, hx1⟩)
  · have hgt : 1 < x := lt_of_le_of_ne (not_lt.mp hx1) (Ne.symm h1)
    exact continuousOn_smaf isOpen_Ioi
      (hp.continuousOn.mul (renewalR_continuousOn_Ici_one.mono Set.Ioi_subset_Ici_self)) hgt

lemma renewalR_intervalIntegrable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable renewalR volume a b := by
  suffices h : ∀ c d : ℝ, 0 ≤ c → c ≤ d → IntervalIntegrable renewalR volume c d by
    rcases le_total a b with hab | hba
    · exact h a b ha hab
    · exact (h b a hb hba).symm
  intro c d hc hcd
  by_cases hd1 : d ≤ 1
  · have hint : IntervalIntegrable Real.exp volume c d := Real.continuous_exp.intervalIntegrable c d
    refine hint.congr_ae ?_
    change ∀ᵐ x ∂(volume.restrict (Set.uIoc c d)), Real.exp x = renewalR x
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_ne_singleton d] with x hx hxmem
    rw [Set.uIoc_of_le hcd] at hxmem
    exact (renewalR_on_Ico_zero_one (le_trans hc (le_of_lt hxmem.1))
      (lt_of_lt_of_le (lt_of_le_of_ne hxmem.2 hx) hd1)).symm
  · push Not at hd1
    by_cases hc1 : 1 ≤ c
    · exact (renewalR_continuousOn_Ici_one.mono (by
        rw [Set.uIcc_of_le hcd]; intro x hx; exact le_trans hc1 hx.1)).intervalIntegrable
    · push Not at hc1
      have hleft : IntervalIntegrable renewalR volume c 1 := by
        have hint : IntervalIntegrable Real.exp volume c 1 := Real.continuous_exp.intervalIntegrable c 1
        refine hint.congr_ae ?_
        change ∀ᵐ x ∂(volume.restrict (Set.uIoc c 1)), Real.exp x = renewalR x
        rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
        filter_upwards [ae_ne_singleton 1] with x hx hxmem
        rw [Set.uIoc_of_le (le_of_lt hc1)] at hxmem
        exact (renewalR_on_Ico_zero_one (le_trans hc (le_of_lt hxmem.1))
          (lt_of_le_of_ne hxmem.2 hx)).symm
      have hright : IntervalIntegrable renewalR volume 1 d :=
        (renewalR_continuousOn_Ici_one.mono (by
          rw [Set.uIcc_of_le (le_of_lt hd1)]; intro x hx; exact hx.1)).intervalIntegrable
      exact hleft.trans hright

private lemma continuousOn_primitive_zero_Ici {f : ℝ → ℝ}
    (hf : ∀ b ≥ (0 : ℝ), IntervalIntegrable f volume 0 b) :
    ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..t, f s) (Set.Ici 0) := by
  intro x hx
  have hx0 : (0 : ℝ) ≤ x := hx
  have hint_Icc : IntegrableOn f (Set.uIcc 0 (x + 1)) volume := by
    rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ x + 1)]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : (0 : ℝ) ≤ x + 1)).mp
      (hf (x + 1) (by linarith))
  have hloc : ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..t, f s) (Set.uIcc 0 (x + 1)) :=
    intervalIntegral.continuousOn_primitive_interval hint_Icc
  rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ x + 1)] at hloc
  have hmem : Set.Icc (0 : ℝ) (x + 1) ∈ nhdsWithin x (Set.Ici 0) := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio (x + 1), isOpen_Iio, show x < x + 1 by linarith, fun y hy => ⟨hy.2, le_of_lt hy.1⟩⟩
  exact (hloc x ⟨hx0, by linarith⟩).mono_of_mem_nhdsWithin hmem

lemma renewalG_intervalIntegrable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable renewalG volume a b :=
  (renewalR_intervalIntegrable ha hb).sub intervalIntegrable_const

/-- Helper: if `f` is continuous on `[k, ∞)` and has derivative `0` on every open unit interval
`(n, n + 1)` (`n ≥ k`), then `f` is constant on `[k, ∞)`. -/
private lemma const_on_Ici_of_piecewise_deriv_zero {f : ℝ → ℝ} {k : ℕ}
    (hcont : ContinuousOn f (Set.Ici (k : ℝ)))
    (hderiv : ∀ n : ℕ, k ≤ n → ∀ x ∈ Set.Ioo (n : ℝ) (n + 1), HasDerivAt f 0 x) :
    ∀ x ≥ (k : ℝ), f x = f k := by
  have hstep : ∀ n : ℕ, k ≤ n → ∀ x ∈ Set.Icc (n : ℝ) (n + 1), f x = f n := by
    intro n hn x hx
    have hc : ContinuousOn f (Set.Icc (n : ℝ) (n + 1)) :=
      hcont.mono (fun y hy => le_trans (by exact_mod_cast hn) hy.1)
    have hdiff : DifferentiableOn ℝ f (interior (Set.Icc (n : ℝ) (n + 1))) := by
      intro y hy
      rw [interior_Icc] at hy
      exact (hderiv n hn y hy).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn f (Set.Icc (n : ℝ) (n + 1)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (n : ℝ) (n + 1)) hc hdiff
        (fun y hy => by rw [interior_Icc] at hy; rw [(hderiv n hn y hy).deriv])
    have hanti : AntitoneOn f (Set.Icc (n : ℝ) (n + 1)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc (n : ℝ) (n + 1)) hc hdiff
        (fun y hy => by rw [interior_Icc] at hy; rw [(hderiv n hn y hy).deriv])
    have hle1 := hmono ⟨le_refl _, by linarith⟩ hx hx.1
    have hle2 := hanti ⟨le_refl _, by linarith⟩ hx hx.1
    linarith
  have hnat : ∀ m : ℕ, f ((k + m : ℕ) : ℝ) = f k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := hstep (k + m) (Nat.le_add_right k m) (((k + m : ℕ) : ℝ) + 1)
        ⟨by linarith, le_refl _⟩
      have hcast : ((k + (m + 1) : ℕ) : ℝ) = ((k + m : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast, h1, ih]
  intro x hx
  set n : ℕ := Nat.floor x
  have hkn : k ≤ n := Nat.le_floor hx
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (le_trans (Nat.cast_nonneg k) hx)
  have hxn1 : x ≤ (n : ℝ) + 1 := le_of_lt (Nat.lt_floor_add_one x)
  have h1 := hstep n hkn x ⟨hnx, hxn1⟩
  have hn_eq : n = k + (n - k) := by omega
  rw [h1, hn_eq]
  exact hnat (n - k)

/-- **Exact Volterra Renewal Equation**: `r(z) = ∫_{z-1}^z r(s) ds` for every `z ≥ 1`. -/
theorem renewalR_volterra_eq {z : ℝ} (hz : 1 ≤ z) :
    renewalR z = ∫ s in (z - 1)..z, renewalR s := by
  let F : ℝ → ℝ := fun t => renewalR t - ∫ s in (t - 1)..t, renewalR s
  have hF_eq : ∀ t ≥ 1, F t = renewalR t - ((∫ s in (0 : ℝ)..t, renewalR s) -
      ∫ s in (0 : ℝ)..(t - 1), renewalR s) := by
    intro t ht
    simp only [F]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (renewalR_intervalIntegrable (le_refl 0) (by linarith : (0 : ℝ) ≤ t - 1))
      (renewalR_intervalIntegrable (by linarith : (0 : ℝ) ≤ t - 1) (by linarith : (0 : ℝ) ≤ t))
    linarith
  have hF_cont : ContinuousOn F (Set.Ici 1) := by
    have hI : ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..t, renewalR s) (Set.Ici 0) :=
      continuousOn_primitive_zero_Ici (fun b hb => renewalR_intervalIntegrable (le_refl 0) hb)
    have hI_shift : ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..(t - 1), renewalR s) (Set.Ici 1) :=
      hI.comp (continuous_id.sub continuous_const).continuousOn (fun t ht => by show (0 : ℝ) ≤ t - 1; linarith [ht.out])
    have hcomb := renewalR_continuousOn_Ici_one.sub
      ((hI.mono (fun t ht => le_trans (by norm_num : (0 : ℝ) ≤ 1) ht)).sub hI_shift)
    exact hcomb.congr (fun t ht => hF_eq t ht)
  have hF_deriv : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Ioo (n : ℝ) (n + 1), HasDerivAt F 0 x := by
    intro n hn x hx
    have hx1 : 1 < x := lt_of_le_of_lt (by exact_mod_cast hn) hx.1
    have hxm1_pos : 0 < x - 1 := by linarith
    have hR_deriv : HasDerivAt renewalR (renewalR x - renewalR (x - 1)) x := by
      have hp := renewalPiece_hasDerivAt hn x
      have heq_nhds : renewalR =ᶠ[nhds x] renewalPiece n := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact renewalR_eq_renewalPiece_of_Ico (le_of_lt hy.1) hy.2
      have h1 := hp.congr_of_eventuallyEq heq_nhds
      have hRx : renewalPiece n x = renewalR x :=
        (renewalR_eq_renewalPiece_of_Ico (le_of_lt hx.1) hx.2).symm
      have hRxm1 : renewalPiece (n - 1) (x - 1) = renewalR (x - 1) := by
        rw [renewalR_eq_renewalPiece_of_Ico (n := n - 1)]
        · rw [Nat.cast_sub hn]; push_cast; linarith [hx.1]
        · rw [Nat.cast_sub hn]; push_cast; linarith [hx.2]
      rwa [hRx, hRxm1] at h1
    have hI1 : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, renewalR s) (renewalR x) x :=
      intervalIntegral.integral_hasDerivAt_right
        (renewalR_intervalIntegrable (le_refl 0) (by linarith))
        (renewalR_stronglyMeasurableAtFilter (by linarith) (ne_of_gt hx1))
        (renewalR_continuousAt_of_not_int (by linarith) (ne_of_gt hx1))
    have hI2 : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..(t - 1), renewalR s) (renewalR (x - 1)) x := by
      have hne1 : x - 1 ≠ 1 := by
        intro heq
        have h2lt : (n : ℝ) < 2 := by linarith [hx.1]
        have h2gt : 2 < (n : ℝ) + 1 := by linarith [hx.2]
        have : n < 2 := by exact_mod_cast h2lt
        have : 1 < n := by exact_mod_cast (show (1 : ℝ) < n by linarith)
        omega
      have hbase : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, renewalR s) (renewalR (x - 1)) (x - 1) :=
        intervalIntegral.integral_hasDerivAt_right
          (renewalR_intervalIntegrable (le_refl 0) (le_of_lt hxm1_pos))
          (renewalR_stronglyMeasurableAtFilter hxm1_pos hne1)
          (renewalR_continuousAt_of_not_int hxm1_pos hne1)
      have hshift : HasDerivAt (fun t : ℝ => t - 1) 1 x := by
        have h := (hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℝ))
        convert h using 1; ring
      have hcomp := hbase.comp x hshift
      simpa [Function.comp_def] using hcomp
    have hsub := hR_deriv.sub (hI1.sub hI2)
    have hFeq_nhds : F =ᶠ[nhds x] (fun t => renewalR t - ((∫ s in (0 : ℝ)..t, renewalR s) -
        ∫ s in (0 : ℝ)..(t - 1), renewalR s)) := by
      filter_upwards [Ioi_mem_nhds hx1] with t ht
      exact hF_eq t (le_of_lt ht)
    have hfinal := hsub.congr_of_eventuallyEq hFeq_nhds
    convert hfinal using 1; ring
  have hF1 : F 1 = 0 := by
    simp only [F, sub_self]
    have hr1 : renewalR 1 = Real.exp 1 - 1 := by
      have := renewalR_on_Icc_one_two (le_refl 1) (by norm_num)
      simp at this; exact this
    have hint1 : ∫ s in (0 : ℝ)..1, renewalR s = Real.exp 1 - 1 := by
      have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 → renewalR s = Real.exp s := by
        filter_upwards [ae_ne_singleton 1] with s hs hmem
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
        exact renewalR_on_Ico_zero_one (le_of_lt hmem.1) (lt_of_le_of_ne hmem.2 hs)
      rw [intervalIntegral.integral_congr_ae hae,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => Real.hasDerivAt_exp s)
          (Real.continuous_exp.intervalIntegrable 0 1), Real.exp_zero]
    rw [hr1, hint1, sub_self]
  have hconst := const_on_Ici_of_piecewise_deriv_zero (k := 1) (by simpa using hF_cont)
    (fun n hn x hx => hF_deriv n hn x hx) z (by simpa using hz)
  simp only [Nat.cast_one] at hconst
  have : F z = 0 := by linarith
  simp only [F] at this
  linarith

/-- Exact covering auxiliary integral `F_cov(t) = ∫_t^{t+1} (z - t) r(z) dz = 1` for all `t ≥ 0`. -/
theorem renewalR_covering_aux {t : ℝ} (ht : 0 ≤ t) :
    ∫ z in t..(t + 1), (z - t) * renewalR z = 1 := by
  let F : ℝ → ℝ := fun u => ∫ z in u..(u + 1), (z - u) * renewalR z
  have hF_split : ∀ u ≥ 0, F u =
      ((∫ z in (0 : ℝ)..(u + 1), z * renewalR z) - ∫ z in (0 : ℝ)..u, z * renewalR z) -
      u * ((∫ z in (0 : ℝ)..(u + 1), renewalR z) - ∫ z in (0 : ℝ)..u, renewalR z) := by
    intro u hu
    simp only [F]
    have hzr : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable (fun z => z * renewalR z) volume a b :=
      fun a b ha hb => (renewalR_intervalIntegrable ha hb).continuousOn_mul continuous_id.continuousOn
    have h1 : ∫ z in u..(u + 1), (z - u) * renewalR z =
        (∫ z in u..(u + 1), z * renewalR z) - u * (∫ z in u..(u + 1), renewalR z) := by
      have heq : (fun z : ℝ => (z - u) * renewalR z) = (fun z => z * renewalR z - u * renewalR z) := by
        ext z; ring
      rw [heq, intervalIntegral.integral_sub (hzr u (u + 1) hu (by linarith))
        ((renewalR_intervalIntegrable hu (by linarith)).const_mul u),
        intervalIntegral.integral_const_mul]
    rw [h1]
    have ha := intervalIntegral.integral_add_adjacent_intervals (hzr 0 u (le_refl 0) hu)
      (hzr u (u + 1) hu (by linarith))
    have hb := intervalIntegral.integral_add_adjacent_intervals
      (renewalR_intervalIntegrable (le_refl 0) hu)
      (renewalR_intervalIntegrable hu (by linarith : (0 : ℝ) ≤ u + 1))
    linear_combination ha - u * hb
  have hzr_int : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun z => z * renewalR z) volume a b :=
    fun a b ha hb => (renewalR_intervalIntegrable ha hb).continuousOn_mul continuous_id.continuousOn
  have hF_cont : ContinuousOn F (Set.Ici 0) := by
    have hI0 : ContinuousOn (fun u : ℝ => ∫ z in (0 : ℝ)..u, renewalR z) (Set.Ici 0) :=
      continuousOn_primitive_zero_Ici (fun b hb => renewalR_intervalIntegrable (le_refl 0) hb)
    have hI1 : ContinuousOn (fun u : ℝ => ∫ z in (0 : ℝ)..u, z * renewalR z) (Set.Ici 0) :=
      continuousOn_primitive_zero_Ici (fun b hb => hzr_int 0 b (le_refl 0) hb)
    have hI0p : ContinuousOn (fun u : ℝ => ∫ z in (0 : ℝ)..(u + 1), renewalR z) (Set.Ici 0) :=
      hI0.comp (continuous_id.add continuous_const).continuousOn (fun u hu => by show (0 : ℝ) ≤ u + 1; linarith [hu.out])
    have hI1p : ContinuousOn (fun u : ℝ => ∫ z in (0 : ℝ)..(u + 1), z * renewalR z) (Set.Ici 0) :=
      hI1.comp (continuous_id.add continuous_const).continuousOn (fun u hu => by show (0 : ℝ) ≤ u + 1; linarith [hu.out])
    exact ((hI1p.sub hI1).sub (continuousOn_id.mul (hI0p.sub hI0))).congr (fun u hu => hF_split u hu)
  have hF_deriv : ∀ n : ℕ, 0 ≤ n → ∀ x ∈ Set.Ioo (n : ℝ) (n + 1), HasDerivAt F 0 x := by
    intro n _ x hx
    have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg n) hx.1
    have hx_ne1 : x ≠ 1 := by
      intro heq
      have : (n : ℝ) < 1 := by linarith [hx.1]
      have : (1 : ℝ) < (n : ℝ) + 1 := by linarith [hx.2]
      have h1 : n < 1 := by exact_mod_cast ‹(n : ℝ) < 1›
      have h2 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
      omega
    have hxp1_ne1 : x + 1 ≠ 1 := by linarith
    have hcx := renewalR_continuousAt_of_not_int hx0 hx_ne1
    have hcxp1 := renewalR_continuousAt_of_not_int (by linarith) hxp1_ne1
    have hmx := renewalR_stronglyMeasurableAtFilter hx0 hx_ne1
    have hmxp1 := renewalR_stronglyMeasurableAtFilter (by linarith) hxp1_ne1
    have hsh : HasDerivAt (fun u : ℝ => u + 1) 1 x := by
      have h := (hasDerivAt_id' x).add (hasDerivAt_const x (1 : ℝ))
      convert h using 1; ring
    have hdI0 : HasDerivAt (fun u : ℝ => ∫ z in (0 : ℝ)..u, renewalR z) (renewalR x) x :=
      intervalIntegral.integral_hasDerivAt_right (renewalR_intervalIntegrable (le_refl 0) (le_of_lt hx0))
        hmx hcx
    have hdI0p : HasDerivAt (fun u : ℝ => ∫ z in (0 : ℝ)..(u + 1), renewalR z) (renewalR (x + 1)) x := by
      have hbase := intervalIntegral.integral_hasDerivAt_right (renewalR_intervalIntegrable (le_refl 0) (by linarith))
        hmxp1 hcxp1
      have hcomp := hbase.comp x hsh
      simpa [Function.comp_def] using hcomp
    have hdI1 : HasDerivAt (fun u : ℝ => ∫ z in (0 : ℝ)..u, z * renewalR z) (x * renewalR x) x :=
      intervalIntegral.integral_hasDerivAt_right (hzr_int 0 x (le_refl 0) (le_of_lt hx0))
        (mul_renewalR_stronglyMeasurableAtFilter continuous_id hx0 hx_ne1) (continuousAt_id.mul hcx)
    have hdI1p : HasDerivAt (fun u : ℝ => ∫ z in (0 : ℝ)..(u + 1), z * renewalR z) ((x + 1) * renewalR (x + 1)) x := by
      have hbase := intervalIntegral.integral_hasDerivAt_right (hzr_int 0 (x + 1) (le_refl 0) (by linarith))
        (mul_renewalR_stronglyMeasurableAtFilter continuous_id (by linarith) hxp1_ne1) (continuousAt_id.mul hcxp1)
      have hcomp := hbase.comp x hsh
      simpa [Function.comp_def] using hcomp
    have hcomb := (hdI1p.sub hdI1).sub ((hasDerivAt_id' x).mul (hdI0p.sub hdI0))
    have hFeq_nhds : F =ᶠ[nhds x] (fun u =>
        ((∫ z in (0 : ℝ)..(u + 1), z * renewalR z) - ∫ z in (0 : ℝ)..u, z * renewalR z) -
        u * ((∫ z in (0 : ℝ)..(u + 1), renewalR z) - ∫ z in (0 : ℝ)..u, renewalR z)) := by
      filter_upwards [Ioi_mem_nhds hx0] with u hu
      exact hF_split u (le_of_lt hu)
    have hfinal := hcomb.congr_of_eventuallyEq hFeq_nhds
    have hvolt : renewalR (x + 1) = (∫ z in (0 : ℝ)..(x + 1), renewalR z) - ∫ z in (0 : ℝ)..x, renewalR z := by
      have hv := renewalR_volterra_eq (z := x + 1) (by linarith)
      simp only [add_sub_cancel_right] at hv
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (renewalR_intervalIntegrable (le_refl 0) (le_of_lt hx0))
        (renewalR_intervalIntegrable (le_of_lt hx0) (by linarith : (0 : ℝ) ≤ x + 1))
      linarith
    convert hfinal using 1
    simp only [Pi.sub_apply]
    linarith
  have hF0 : F 0 = 1 := by
    simp only [F, zero_add, sub_zero]
    have hae : ∀ᵐ z ∂volume, z ∈ Set.uIoc (0 : ℝ) 1 → z * renewalR z = z * Real.exp z := by
      filter_upwards [ae_ne_singleton 1] with z hz hmem
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
      rw [renewalR_on_Ico_zero_one (le_of_lt hmem.1) (lt_of_le_of_ne hmem.2 hz)]
    rw [intervalIntegral.integral_congr_ae hae]
    have hd : ∀ z ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (s - 1) * Real.exp s) (z * Real.exp z) z := by
      intro z _
      have h1 := ((hasDerivAt_id' z).sub (hasDerivAt_const z (1 : ℝ))).mul (Real.hasDerivAt_exp z)
      convert h1 using 1; simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun z : ℝ => z * Real.exp z)).intervalIntegrable 0 1)]
    simp
  have hconst := const_on_Ici_of_piecewise_deriv_zero (k := 0) (by simpa using hF_cont)
    hF_deriv t (by simpa using ht)
  simpa [hF0] using hconst

/-- **Unconditional Exact Covering Identity `(W_H * T)(x) = 1`**:
For ALL `H > 0`, `N > 0`, and ALL `x ∈ [0, N]`:
`∫_0^H (2/H)(1 - y/H) ω((x - y + H)/H) dy = 1`. -/
theorem volterra_covering_identity {H N x : ℝ} (hH : 0 < H) (hx0 : 0 ≤ x) (_hxN : x ≤ N) :
    ∫ y in (0 : ℝ)..H, ((2 / H) * (1 - y / H)) * renewalOmega ((x - y + H) / H) = 1 := by
  have hHne : H ≠ 0 := ne_of_gt hH
  -- Substitute `z = (x + H - y) / H`, i.e., `y = H * (x / H + 1 - z)`
  have hcomp : ∫ z in (x / H)..(x / H + 1), 2 * (z - x / H) * renewalOmega z =
      ∫ y in (0 : ℝ)..H, ((2 / H) * (1 - y / H)) * renewalOmega ((x - y + H) / H) := by
    have h2 := intervalIntegral.integral_comp_mul_add
      (f := fun z => 2 * (z - x / H) * renewalOmega z) (a := (0 : ℝ)) (b := H)
      (c := -(1 / H)) (d := (x + H) / H) (neg_ne_zero.mpr (div_ne_zero one_ne_zero hHne))
    have hlo : -(1 / H) * H + (x + H) / H = x / H := by field_simp [hHne]; ring
    have hhi : -(1 / H) * 0 + (x + H) / H = x / H + 1 := by field_simp [hHne]; ring
    rw [hlo, hhi] at h2
    rw [intervalIntegral.integral_symm (x / H) (x / H + 1)] at h2
    have hsmul : (-(1 / H))⁻¹ • -(∫ z in (x / H)..(x / H + 1), 2 * (z - x / H) * renewalOmega z) =
        H * ∫ z in (x / H)..(x / H + 1), 2 * (z - x / H) * renewalOmega z := by
      simp only [smul_eq_mul]; field_simp [hHne]
    rw [hsmul] at h2
    have h_integrand_eq : ∀ y : ℝ,
        2 * (-(1 / H) * y + (x + H) / H - x / H) * renewalOmega (-(1 / H) * y + (x + H) / H) =
        H * (((2 / H) * (1 - y / H)) * renewalOmega ((x - y + H) / H)) := by
      intro y
      have harg : -(1 / H) * y + (x + H) / H = (x - y + H) / H := by field_simp [hHne]; ring
      rw [harg]
      field_simp [hHne]; ring
    have h3 : ∫ y in (0 : ℝ)..H,
        2 * (-(1 / H) * y + (x + H) / H - x / H) * renewalOmega (-(1 / H) * y + (x + H) / H) =
        H * ∫ y in (0 : ℝ)..H, ((2 / H) * (1 - y / H)) * renewalOmega ((x - y + H) / H) := by
      simp_rw [h_integrand_eq]
      exact intervalIntegral.integral_const_mul H _
    rw [h3] at h2
    exact mul_left_cancel₀ hHne h2.symm
  rw [← hcomp]
  have hsplit : ∫ z in (x / H)..(x / H + 1), 2 * (z - x / H) * renewalOmega z =
      2 * (∫ z in (x / H)..(x / H + 1), (z - x / H) * renewalR z) -
      2 * (∫ z in (x / H)..(x / H + 1), (z - x / H)) := by
    have heq : (fun z : ℝ => 2 * (z - x / H) * renewalOmega z) =
        fun z => 2 * ((z - x / H) * renewalR z) - 2 * (z - x / H) := by
      ext z; simp [renewalOmega]; ring
    rw [heq]
    have h1 : IntervalIntegrable (fun z => (z - x / H) * renewalR z) volume (x / H) (x / H + 1) :=
      (renewalR_intervalIntegrable (by positivity) (by positivity)).continuousOn_mul
        (continuous_id.sub continuous_const).continuousOn
    have h2 : IntervalIntegrable (fun z => z - x / H) volume (x / H) (x / H + 1) :=
      (continuous_id.sub continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (h1.const_mul 2) (h2.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsplit, renewalR_covering_aux (by positivity)]
  have hlin : ∫ z in (x / H)..(x / H + 1), (z - x / H) = 1 / 2 := by
    have hd : ∀ z ∈ uIcc (x / H) (x / H + 1),
        HasDerivAt (fun s : ℝ => (s - x / H) ^ 2 / 2) (z - x / H) z := by
      intro z _
      have h1 := ((hasDerivAt_id' z).sub (hasDerivAt_const z (x / H))).pow 2 |>.div_const 2
      convert h1 using 1; simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.sub continuous_const).intervalIntegrable _ _)]
    ring
  rw [hlin]; ring

/-- Exact first moment identity `∫_0^1 u * g(t + u) du = 0` for all `t ≥ 0`. -/
theorem renewalG_moment_one_zero {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in (0 : ℝ)..1, u * renewalG (t + u) = 0 := by
  have hsh : ∫ u in (0 : ℝ)..1, u * renewalG (t + u) =
      ∫ z in t..(t + 1), (z - t) * renewalG z := by
    have h := intervalIntegral.integral_comp_add_left (f := fun z => (z - t) * renewalG z) t (a := (0 : ℝ)) (b := 1)
    simpa [add_sub_cancel_left] using h
  rw [hsh]
  have heq : (fun z : ℝ => (z - t) * renewalG z) = fun z => (z - t) * renewalR z - 2 * (z - t) := by
    ext z; simp [renewalG]; ring
  rw [heq]
  have h1 : IntervalIntegrable (fun z => (z - t) * renewalR z) volume t (t + 1) :=
    (renewalR_intervalIntegrable ht (by linarith)).continuousOn_mul
      (continuous_id.sub continuous_const).continuousOn
  have h2 : IntervalIntegrable (fun z => 2 * (z - t)) volume t (t + 1) :=
    (by fun_prop : Continuous (fun z : ℝ => 2 * (z - t))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2, renewalR_covering_aux ht]
  have hlin : ∫ z in t..(t + 1), 2 * (z - t) = 1 := by
    have hd : ∀ z ∈ uIcc t (t + 1), HasDerivAt (fun s : ℝ => (s - t) ^ 2) (2 * (z - t)) z := by
      intro z _
      have h := ((hasDerivAt_id' z).sub (hasDerivAt_const z t)).pow 2
      convert h using 1; simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd h2]
    ring
  linarith

/-- **4-Line Contraction Identity**: `g(x) = ∫_0^1 (1 - 2u) g(x - 1 + u) du` for every `x ≥ 1`. -/
theorem renewalG_contraction_identity {x : ℝ} (hx : 1 ≤ x) :
    renewalG x = ∫ u in (0 : ℝ)..1, (1 - 2 * u) * renewalG (x - 1 + u) := by
  have h0 : renewalG x = ∫ u in (0 : ℝ)..1, renewalG (x - 1 + u) := by
    have hsh : ∫ u in (0 : ℝ)..1, renewalG (x - 1 + u) = ∫ s in (x - 1)..x, renewalG s := by
      have h := intervalIntegral.integral_comp_add_left (f := renewalG) (x - 1) (a := (0 : ℝ)) (b := 1)
      simpa only [add_zero, sub_add_cancel] using h
    rw [hsh]
    have hsub : ∫ s in (x - 1)..x, renewalG s = (∫ s in (x - 1)..x, renewalR s) - ∫ _s in (x - 1)..x, (2 : ℝ) :=
      intervalIntegral.integral_sub (renewalR_intervalIntegrable (by linarith) (by linarith)) intervalIntegrable_const
    rw [hsub, ← renewalR_volterra_eq hx]
    simp [renewalG]
  have h1 : ∫ u in (0 : ℝ)..1, u * renewalG (x - 1 + u) = 0 :=
    renewalG_moment_one_zero (by linarith)
  have hint0 : IntervalIntegrable (fun u : ℝ => renewalG (x - 1 + u)) volume 0 1 := by
    have := (renewalG_intervalIntegrable (by linarith : (0 : ℝ) ≤ x - 1) (by linarith : (0 : ℝ) ≤ x)).comp_add_left (x - 1)
    simpa using this
  have hint1 : IntervalIntegrable (fun u : ℝ => 2 * (u * renewalG (x - 1 + u))) volume 0 1 :=
    (hint0.continuousOn_mul continuous_id.continuousOn).const_mul 2
  have heq : (fun u : ℝ => (1 - 2 * u) * renewalG (x - 1 + u)) =
      fun u => renewalG (x - 1 + u) - 2 * (u * renewalG (x - 1 + u)) := by
    ext u; ring
  rw [heq, intervalIntegral.integral_sub hint0 hint1, intervalIntegral.integral_const_mul, h1, ← h0]
  ring

private lemma integral_abs_one_sub_two_mul :
    ∫ u in (0 : ℝ)..1, |1 - 2 * u| = 1 / 2 := by
  have hcont : Continuous (fun u : ℝ => |1 - 2 * u|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
  have hleft : ∫ u in (0 : ℝ)..(1 / 2), |1 - 2 * u| = 1 / 4 := by
    have heq : EqOn (fun u : ℝ => |1 - 2 * u|) (fun u => 1 - 2 * u) (uIcc 0 (1 / 2)) := by
      intro u hu; rw [Set.uIcc_of_le (by norm_num)] at hu; exact abs_of_nonneg (by linarith [hu.2])
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ u ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun t : ℝ => t - t ^ 2) (1 - 2 * u) u := by
      intro u _; have h := (hasDerivAt_id' u).sub (hasDerivAt_pow 2 u); convert h using 1; simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous (fun u : ℝ => 1 - 2 * u)).intervalIntegrable _ _)]
    norm_num
  have hright : ∫ u in (1 / 2 : ℝ)..1, |1 - 2 * u| = 1 / 4 := by
    have heq : EqOn (fun u : ℝ => |1 - 2 * u|) (fun u => 2 * u - 1) (uIcc (1 / 2) 1) := by
      intro u hu; rw [Set.uIcc_of_le (by norm_num)] at hu
      change |1 - 2 * u| = 2 * u - 1
      rw [abs_of_nonpos (by linarith [hu.1])]; ring
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ u ∈ uIcc (1 / 2 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ 2 - t) (2 * u - 1) u := by
      intro u _; have h := (hasDerivAt_pow 2 u).sub (hasDerivAt_id' u); convert h using 1; simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous (fun u : ℝ => 2 * u - 1)).intervalIntegrable _ _)]
    norm_num
  linarith

/-- **4-Line Contraction Lemma (Pointwise)**:
If `|g(s)| ≤ B` on `[x - 1, x)` (with `x ≥ 1`), then `|g(x)| ≤ (1/2) * B`. -/
theorem contraction_lemma_pointwise {x B : ℝ} (hx : 1 ≤ x) (_hB : 0 ≤ B)
    (hbound : ∀ s ∈ Set.Ico (x - 1) x, |renewalG s| ≤ B) :
    |renewalG x| ≤ (1 / 2 : ℝ) * B := by
  rw [renewalG_contraction_identity hx]
  have hint : IntervalIntegrable (fun u : ℝ => |1 - 2 * u| * B) volume 0 1 :=
    (by fun_prop : Continuous (fun u : ℝ => |1 - 2 * u| * B)).intervalIntegrable 0 1
  have h1 : |∫ u in (0 : ℝ)..1, (1 - 2 * u) * renewalG (x - 1 + u)| ≤
      ∫ u in (0 : ℝ)..1, |(1 - 2 * u) * renewalG (x - 1 + u)| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm
        (f := fun u : ℝ => (1 - 2 * u) * renewalG (x - 1 + u)) (by norm_num : (0 : ℝ) ≤ 1)
  have h2 : ∫ u in (0 : ℝ)..1, |(1 - 2 * u) * renewalG (x - 1 + u)| ≤
      ∫ u in (0 : ℝ)..1, |1 - 2 * u| * B := by
    apply intervalIntegral.integral_mono_ae_restrict (by norm_num : (0 : ℝ) ≤ 1)
    · have hg0 : IntervalIntegrable (fun u : ℝ => renewalG (x - 1 + u)) volume 0 1 := by
        have := (renewalG_intervalIntegrable (by linarith : (0 : ℝ) ≤ x - 1) (by linarith : (0 : ℝ) ≤ x)).comp_add_left (x - 1)
        simpa using this
      exact (hg0.continuousOn_mul (by fun_prop : Continuous (fun u : ℝ => 1 - 2 * u)).continuousOn).norm
    · exact hint
    · change ∀ᵐ u ∂(volume.restrict (Set.Icc 0 1)),
        |(1 - 2 * u) * renewalG (x - 1 + u)| ≤ |1 - 2 * u| * B
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_ne_singleton 1] with u hu hmem
      have hu1 : u < 1 := lt_of_le_of_ne hmem.2 hu
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (hbound (x - 1 + u) ⟨by linarith [hmem.1], by linarith⟩) (abs_nonneg _)
  have h3 : ∫ u in (0 : ℝ)..1, |1 - 2 * u| * B = (1 / 2 : ℝ) * B := by
    rw [intervalIntegral.integral_mul_const, integral_abs_one_sub_two_mul]
  linarith

/-- One-step interval contraction: if `|g| ≤ B` on `[M₀ - 1, M₀)` (`M₀ ≥ 1`), then
`|g| ≤ (1/2) * B` on `[M₀, M₀ + 1]`. -/
theorem contraction_lemma_step {M₀ B : ℝ} (hM₀ : 1 ≤ M₀) (hB : 0 ≤ B)
    (hbound : ∀ s ∈ Set.Ico (M₀ - 1) M₀, |renewalG s| ≤ B) :
    ∀ x ∈ Set.Icc M₀ (M₀ + 1), |renewalG x| ≤ (1 / 2 : ℝ) * B := by
  have hcont : ContinuousOn (fun x => |renewalG x|) (Set.Icc M₀ (M₀ + 1)) := by
    have hsub : Set.Icc M₀ (M₀ + 1) ⊆ Set.Ici 1 := fun x hx => le_trans hM₀ hx.1
    exact ((renewalR_continuousOn_Ici_one.sub continuousOn_const).mono hsub).abs
  obtain ⟨x_max, hx_mem, hx_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : M₀ ≤ M₀ + 1)) hcont
  set B₁ : ℝ := |renewalG x_max|
  have hB₁_ge : ∀ x ∈ Set.Icc M₀ (M₀ + 1), |renewalG x| ≤ B₁ := fun x hx => hx_max hx
  have hB₁_bound : B₁ ≤ (1 / 2 : ℝ) * max B B₁ := by
    apply contraction_lemma_pointwise (le_trans hM₀ hx_mem.1) (le_max_of_le_left hB)
    intro s hs
    by_cases hsM : s < M₀
    · exact le_trans (hbound s ⟨by linarith [hs.1, hx_mem.1], hsM⟩) (le_max_left B B₁)
    · exact le_trans (hB₁_ge s ⟨not_lt.mp hsM, by linarith [hs.2, hx_mem.2]⟩) (le_max_right B B₁)
  have hB₁_le : B₁ ≤ (1 / 2 : ℝ) * B := by
    rcases le_total B B₁ with hle | hle
    · rw [max_eq_right hle] at hB₁_bound
      have hB₁0 : 0 ≤ B₁ := abs_nonneg _
      linarith
    · rw [max_eq_left hle] at hB₁_bound
      exact hB₁_bound
  intro x hx
  exact le_trans (hB₁_ge x hx) hB₁_le

/-- **4-Line Contraction Lemma (Iterated `2^{-(n+1)}` Decay)**:
If `|g| ≤ B` on `[M₀ - 1, M₀)` (`M₀ ≥ 1`), then for every `n : ℕ` and every `x ∈ [M₀ + n, M₀ + n + 1]`,
`|g(x)| ≤ (1/2)^(n + 1) * B`. -/
theorem contraction_lemma_iterated {M₀ B : ℝ} (hM₀ : 1 ≤ M₀) (hB : 0 ≤ B)
    (hbound : ∀ s ∈ Set.Ico (M₀ - 1) M₀, |renewalG s| ≤ B) :
    ∀ n : ℕ, ∀ x ∈ Set.Icc (M₀ + n) (M₀ + n + 1), |renewalG x| ≤ (1 / 2 : ℝ) ^ (n + 1) * B := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [Nat.cast_zero, add_zero, zero_add, pow_one] at hx ⊢
    exact contraction_lemma_step hM₀ hB hbound x hx
  | succ m ih =>
    intro x hx
    have hstep := contraction_lemma_step (M₀ := M₀ + (m + 1 : ℕ))
      (B := (1 / 2 : ℝ) ^ (m + 1) * B) (by push_cast; linarith) (by positivity)
      (fun s hs => ih s ⟨by push_cast at hs; linarith [hs.1], by push_cast at hs; linarith [hs.2]⟩)
      x hx
    calc |renewalG x| ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (m + 1) * B) := hstep
      _ = (1 / 2 : ℝ) ^ (m + 1 + 1) * B := by rw [pow_succ']; ring

/-- **4-Line Contraction Lemma (`sSup` Form)**:
For `M₀ ≥ 2` and all `n : ℕ`,
`sup_{[M₀ + n, M₀ + n + 1]} |g| ≤ 2^{-(n+1)} * sup_{[M₀ - 1, M₀]} |g|`. -/
theorem contraction_lemma_sSup {M₀ : ℝ} (hM₀ : 2 ≤ M₀) (n : ℕ) :
    sSup ((fun x => |renewalG x|) '' Set.Icc (M₀ + n) (M₀ + n + 1)) ≤
      (1 / 2 : ℝ) ^ (n + 1) * sSup ((fun x => |renewalG x|) '' Set.Icc (M₀ - 1) M₀) := by
  have hcont0 : ContinuousOn (fun x => |renewalG x|) (Set.Icc (M₀ - 1) M₀) := by
    have hsub : Set.Icc (M₀ - 1) M₀ ⊆ Set.Ici 1 := fun x hx => by show (1 : ℝ) ≤ x; linarith [hx.1]
    exact ((renewalR_continuousOn_Ici_one.sub continuousOn_const).mono hsub).abs
  have hne0 : (Set.Icc (M₀ - 1) M₀).Nonempty := Set.nonempty_Icc.mpr (by linarith)
  have hbdd0 : BddAbove ((fun x => |renewalG x|) '' Set.Icc (M₀ - 1) M₀) :=
    (isCompact_Icc.image_of_continuousOn hcont0).bddAbove
  have hS0_nn : 0 ≤ sSup ((fun x => |renewalG x|) '' Set.Icc (M₀ - 1) M₀) :=
    le_trans (abs_nonneg (renewalG M₀)) (le_csSup hbdd0 ⟨M₀, ⟨by linarith, le_refl _⟩, rfl⟩)
  apply csSup_le ((Set.nonempty_Icc.mpr (by linarith : M₀ + n ≤ M₀ + n + 1)).image _)
  rintro y ⟨x, hx, rfl⟩
  exact contraction_lemma_iterated (by linarith) hS0_nn
    (fun s hs => le_csSup hbdd0 ⟨s, ⟨hs.1, le_of_lt hs.2⟩, rfl⟩) n x hx

/-! ## Section 4: Exact Table Energy, Conserved Integrals & Quantitative `g`, `E(M)` Bounds -/

/-- Exact renewal energy excess `E(M) = 1/3 + ∫_0^M (2 g(z) + g(z)^2) dz`. -/
noncomputable def renewalE (M : ℝ) : ℝ :=
  1 / 3 + ∫ z in (0 : ℝ)..M, (2 * renewalG z + (renewalG z) ^ 2)

lemma renewalR_sq_intervalIntegrable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun z => (renewalR z) ^ 2) volume a b := by
  suffices h : ∀ c d : ℝ, 0 ≤ c → c ≤ d → IntervalIntegrable (fun z => (renewalR z) ^ 2) volume c d by
    rcases le_total a b with hab | hba
    · exact h a b ha hab
    · exact (h b a hb hba).symm
  intro c d hc hcd
  by_cases hd1 : d ≤ 1
  · have hint : IntervalIntegrable (fun z => (Real.exp z) ^ 2) volume c d :=
      (Real.continuous_exp.pow 2).intervalIntegrable c d
    refine hint.congr_ae ?_
    change ∀ᵐ x ∂(volume.restrict (Set.uIoc c d)), (Real.exp x) ^ 2 = (renewalR x) ^ 2
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_ne_singleton d] with x hx hxmem
    rw [Set.uIoc_of_le hcd] at hxmem
    rw [renewalR_on_Ico_zero_one (le_trans hc (le_of_lt hxmem.1))
      (lt_of_lt_of_le (lt_of_le_of_ne hxmem.2 hx) hd1)]
  · push Not at hd1
    by_cases hc1 : 1 ≤ c
    · exact ((renewalR_continuousOn_Ici_one.pow 2).mono (by
        rw [Set.uIcc_of_le hcd]; intro x hx; exact le_trans hc1 hx.1)).intervalIntegrable
    · push Not at hc1
      have hleft : IntervalIntegrable (fun z => (renewalR z) ^ 2) volume c 1 := by
        have hint : IntervalIntegrable (fun z => (Real.exp z) ^ 2) volume c 1 :=
          (Real.continuous_exp.pow 2).intervalIntegrable c 1
        refine hint.congr_ae ?_
        change ∀ᵐ x ∂(volume.restrict (Set.uIoc c 1)), (Real.exp x) ^ 2 = (renewalR x) ^ 2
        rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
        filter_upwards [ae_ne_singleton 1] with x hx hxmem
        rw [Set.uIoc_of_le (le_of_lt hc1)] at hxmem
        rw [renewalR_on_Ico_zero_one (le_trans hc (le_of_lt hxmem.1)) (lt_of_le_of_ne hxmem.2 hx)]
      have hright : IntervalIntegrable (fun z => (renewalR z) ^ 2) volume 1 d :=
        ((renewalR_continuousOn_Ici_one.pow 2).mono (by
          rw [Set.uIcc_of_le (le_of_lt hd1)]; intro x hx; exact hx.1)).intervalIntegrable
      exact hleft.trans hright

lemma renewalG_sq_intervalIntegrable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun z => (renewalG z) ^ 2) volume a b := by
  have heq : (fun z => (renewalG z) ^ 2) = fun z => (renewalR z) ^ 2 - 4 * renewalR z + 4 := by
    ext z; simp [renewalG]; ring
  rw [heq]
  exact ((renewalR_sq_intervalIntegrable ha hb).sub
    ((renewalR_intervalIntegrable ha hb).const_mul 4)).add intervalIntegrable_const

/-- **Exact Table Energy Identity**:
For every `H > 0`, `N > 0`:
`∫_{-H}^N ω((x + H)/H)^2 dx = N + (2/3) H + H * E(1 + N/H)`. -/
theorem table_energy_exact {H N : ℝ} (hH : 0 < H) (hN : 0 < N) :
    ∫ x in (-H)..N, (renewalOmega ((x + H) / H)) ^ 2 =
      N + (2 / 3 : ℝ) * H + H * renewalE (1 + N / H) := by
  have hHne : H ≠ 0 := ne_of_gt hH
  have hcomp := intervalIntegral.integral_comp_mul_add
    (f := fun z : ℝ => (renewalOmega z) ^ 2) (a := -H) (b := N)
    (c := 1 / H) (d := 1) (div_ne_zero one_ne_zero hHne)
  have hlo : (1 / H) * (-H) + 1 = 0 := by field_simp [hHne]; ring
  have hhi : (1 / H) * N + 1 = 1 + N / H := by field_simp [hHne]; ring
  rw [hlo, hhi] at hcomp
  have harg : ∀ x : ℝ, (1 / H) * x + 1 = (x + H) / H := fun x => by field_simp [hHne]
  simp_rw [harg] at hcomp
  rw [hcomp]
  have hsmul : (1 / H)⁻¹ • (∫ z in (0 : ℝ)..(1 + N / H), (renewalOmega z) ^ 2) =
      H * ∫ z in (0 : ℝ)..(1 + N / H), (renewalOmega z) ^ 2 := by
    simp only [smul_eq_mul]; field_simp [hHne]
  rw [hsmul]
  have hM0 : 0 ≤ 1 + N / H := by positivity
  have hexp : (fun z : ℝ => (renewalOmega z) ^ 2) = fun z => 1 + (2 * renewalG z + (renewalG z) ^ 2) := by
    ext z; simp [renewalOmega, renewalG]; ring
  rw [hexp, intervalIntegral.integral_add intervalIntegrable_const
    (((renewalG_intervalIntegrable (le_refl 0) hM0).const_mul 2).add (renewalG_sq_intervalIntegrable (le_refl 0) hM0))]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  unfold renewalE
  field_simp [hHne]; ring

/-- **Exact Linear Conserved Integral**:
For every `M ≥ 1`:
`∫_0^M g(z) dz + ∫_0^1 u(1 - u) g(M - 1 + u) du = -1/3`. -/
theorem renewalG_conserved_linear {M : ℝ} (hM : 1 ≤ M) :
    (∫ z in (0 : ℝ)..M, renewalG z) +
      (∫ u in (0 : ℝ)..1, u * (1 - u) * renewalG (M - 1 + u)) = -(1 / 3 : ℝ) := by
  let F : ℝ → ℝ := fun t =>
    (∫ z in (0 : ℝ)..t, renewalG z) + ∫ s in (t - 1)..t, (s - (t - 1)) * (t - s) * renewalG s
  have hshift_eq : ∀ t : ℝ,
      ∫ u in (0 : ℝ)..1, u * (1 - u) * renewalG (t - 1 + u) =
      ∫ s in (t - 1)..t, (s - (t - 1)) * (t - s) * renewalG s := by
    intro t
    have h := intervalIntegral.integral_comp_add_left
      (f := fun s : ℝ => (s - (t - 1)) * (t - s) * renewalG s) (t - 1) (a := (0 : ℝ)) (b := 1)
    have hsimp : (fun u : ℝ => ((t - 1 + u) - (t - 1)) * (t - (t - 1 + u)) * renewalG (t - 1 + u)) =
        fun u => u * (1 - u) * renewalG (t - 1 + u) := by ext u; ring_nf
    simp only [add_zero, sub_add_cancel] at h
    rwa [hsimp] at h
  have hpg : ∀ (p : ℝ → ℝ), Continuous p → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun s => p s * renewalG s) volume a b :=
    fun p hp a b ha hb => (renewalG_intervalIntegrable ha hb).continuousOn_mul hp.continuousOn
  have hF_split : ∀ t ≥ 1, F t =
      (∫ z in (0 : ℝ)..t, renewalG z) -
      ((∫ s in (0 : ℝ)..t, s ^ 2 * renewalG s) - ∫ s in (0 : ℝ)..(t - 1), s ^ 2 * renewalG s) +
      (2 * t - 1) * ((∫ s in (0 : ℝ)..t, s * renewalG s) - ∫ s in (0 : ℝ)..(t - 1), s * renewalG s) -
      (t * (t - 1)) * ((∫ s in (0 : ℝ)..t, renewalG s) - ∫ s in (0 : ℝ)..(t - 1), renewalG s) := by
    intro t ht
    simp only [F]
    have hquad : (fun s : ℝ => (s - (t - 1)) * (t - s) * renewalG s) =
        fun s => -(s ^ 2 * renewalG s) + (2 * t - 1) * (s * renewalG s) - (t * (t - 1)) * renewalG s := by
      ext s; ring
    rw [hquad]
    have h0 := renewalG_intervalIntegrable (by linarith : (0 : ℝ) ≤ t - 1) (by linarith : (0 : ℝ) ≤ t)
    have h1 := hpg (fun s => s) continuous_id (t - 1) t (by linarith) (by linarith)
    have h2 := hpg (fun s => s ^ 2) (continuous_pow 2) (t - 1) t (by linarith) (by linarith)
    have h2neg : IntervalIntegrable (fun s => -(s ^ 2 * renewalG s)) volume (t - 1) t := h2.neg
    rw [intervalIntegral.integral_sub (h2neg.add (h1.const_mul (2 * t - 1))) (h0.const_mul (t * (t - 1))),
      intervalIntegral.integral_add h2neg (h1.const_mul (2 * t - 1)),
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have ha0 := intervalIntegral.integral_add_adjacent_intervals
      (renewalG_intervalIntegrable (le_refl 0) (by linarith : (0 : ℝ) ≤ t - 1)) h0
    have ha1 := intervalIntegral.integral_add_adjacent_intervals
      (hpg (fun s => s) continuous_id 0 (t - 1) (le_refl 0) (by linarith)) h1
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      (hpg (fun s => s ^ 2) (continuous_pow 2) 0 (t - 1) (le_refl 0) (by linarith)) h2
    linear_combination -ha2 + (2 * t - 1) * ha1 - t * (t - 1) * ha0
  have hF_cont : ContinuousOn F (Set.Ici 1) := by
    have hI0 := continuousOn_primitive_zero_Ici (fun b hb => renewalG_intervalIntegrable (le_refl 0) hb)
    have hI1 := continuousOn_primitive_zero_Ici (fun b hb => hpg (fun s => s) continuous_id 0 b (le_refl 0) hb)
    have hI2 := continuousOn_primitive_zero_Ici (fun b hb => hpg (fun s => s ^ 2) (continuous_pow 2) 0 b (le_refl 0) hb)
    have hsub1 : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Ici 0) → ContinuousOn (fun t => f (t - 1)) (Set.Ici 1) :=
      fun hf => hf.comp (continuous_id.sub continuous_const).continuousOn (fun t ht => by show (0 : ℝ) ≤ t - 1; linarith [ht.out])
    have hsub0 : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Ici 0) → ContinuousOn f (Set.Ici 1) :=
      fun hf => hf.mono (fun t ht => le_trans (by norm_num : (0 : ℝ) ≤ 1) ht)
    have hcomb := (((hsub0 hI0).sub ((hsub0 hI2).sub (hsub1 hI2))).add
      (((continuous_id.const_mul 2).sub (continuous_const (y := (1 : ℝ)))).continuousOn.mul ((hsub0 hI1).sub (hsub1 hI1)))).sub
      ((continuous_id.mul (continuous_id.sub (continuous_const (y := (1 : ℝ))))).continuousOn.mul ((hsub0 hI0).sub (hsub1 hI0)))
    exact hcomb.congr (fun t ht => hF_split t ht)
  have hF_deriv : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Ioo (n : ℝ) (n + 1), HasDerivAt F 0 x := by
    intro n hn x hx
    have hx1 : 1 < x := lt_of_le_of_lt (by exact_mod_cast hn) hx.1
    have hxm1_pos : 0 < x - 1 := by linarith
    have hne1 : x - 1 ≠ 1 := by
      intro heq
      have h2lt : (n : ℝ) < 2 := by linarith [hx.1]
      have h2gt : 2 < (n : ℝ) + 1 := by linarith [hx.2]
      have : n < 2 := by exact_mod_cast h2lt
      have : 1 < n := by exact_mod_cast (show (1 : ℝ) < n by linarith)
      omega
    have hsm_pg : ∀ (p : ℝ → ℝ), Continuous p → ∀ u > (0 : ℝ), u ≠ 1 →
        StronglyMeasurableAtFilter (fun s => p s * renewalG s) (nhds u) volume := by
      intro p hp u hu0 hu1
      have heq : (fun s => p s * renewalG s) = fun s => p s * renewalR s - 2 * p s := by
        ext s; simp [renewalG]; ring
      rw [heq]
      exact smaf_sub (mul_renewalR_stronglyMeasurableAtFilter hp hu0 hu1)
        ((hp.const_mul 2).stronglyMeasurableAtFilter volume (nhds u))
    have hsh : HasDerivAt (fun t : ℝ => t - 1) 1 x := by
      have h := (hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℝ))
      convert h using 1; ring
    have hd_pair : ∀ (p : ℝ → ℝ), Continuous p →
        HasDerivAt (fun t : ℝ => (∫ s in (0 : ℝ)..t, p s * renewalG s) -
            ∫ s in (0 : ℝ)..(t - 1), p s * renewalG s)
          (p x * renewalG x - p (x - 1) * renewalG (x - 1)) x := by
      intro p hp
      have hcx : ContinuousAt renewalG x :=
        (renewalR_continuousAt_of_not_int (by linarith) (ne_of_gt hx1)).sub continuousAt_const
      have hcxm1 : ContinuousAt renewalG (x - 1) :=
        (renewalR_continuousAt_of_not_int hxm1_pos hne1).sub continuousAt_const
      have hd1 := intervalIntegral.integral_hasDerivAt_right
        (hpg p hp 0 x (le_refl 0) (by linarith))
        (hsm_pg p hp x (by linarith) (ne_of_gt hx1)) (hp.continuousAt.mul hcx)
      have hd2b := intervalIntegral.integral_hasDerivAt_right
        (hpg p hp 0 (x - 1) (le_refl 0) (le_of_lt hxm1_pos))
        (hsm_pg p hp (x - 1) hxm1_pos hne1) (hp.continuousAt.mul hcxm1)
      have hd2 : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..(t - 1), p s * renewalG s)
          (p (x - 1) * renewalG (x - 1)) x := by
        simpa [Function.comp_def] using hd2b.comp x hsh
      exact hd1.sub hd2
    have hcx : ContinuousAt renewalG x :=
      (renewalR_continuousAt_of_not_int (by linarith) (ne_of_gt hx1)).sub continuousAt_const
    have hdI0 : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, renewalG s) (renewalG x) x := by
      have h := intervalIntegral.integral_hasDerivAt_right
        (renewalG_intervalIntegrable (le_refl 0) (by linarith))
        (by
          have heq : renewalG = fun s => (1 : ℝ) * renewalG s := by ext s; ring
          rw [heq]; exact hsm_pg (fun _ => 1) continuous_const x (by linarith) (ne_of_gt hx1))
        hcx
      exact h
    have hdP0 : HasDerivAt (fun t : ℝ => (∫ s in (0 : ℝ)..t, renewalG s) -
        ∫ s in (0 : ℝ)..(t - 1), renewalG s) (renewalG x - renewalG (x - 1)) x := by
      simpa using hd_pair (fun _ => 1) continuous_const
    have hdP1 := hd_pair (fun s => s) continuous_id
    have hdP2 := hd_pair (fun s => s ^ 2) (continuous_pow 2)
    have hd_c1 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 x := by
      have h := ((hasDerivAt_id' x).const_mul 2).sub (hasDerivAt_const x (1 : ℝ))
      convert h using 1; ring
    have hd_c0 : HasDerivAt (fun t : ℝ => t * (t - 1)) (2 * x - 1) x := by
      have h := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℝ)))
      convert h using 1; simp; ring
    have hcomb := ((hdI0.sub hdP2).add (hd_c1.mul hdP1)).sub (hd_c0.mul hdP0)
    have hFeq_nhds : F =ᶠ[nhds x] (fun t =>
        (∫ z in (0 : ℝ)..t, renewalG z) -
        ((∫ s in (0 : ℝ)..t, s ^ 2 * renewalG s) - ∫ s in (0 : ℝ)..(t - 1), s ^ 2 * renewalG s) +
        (2 * t - 1) * ((∫ s in (0 : ℝ)..t, s * renewalG s) - ∫ s in (0 : ℝ)..(t - 1), s * renewalG s) -
        (t * (t - 1)) * ((∫ s in (0 : ℝ)..t, renewalG s) - ∫ s in (0 : ℝ)..(t - 1), renewalG s)) := by
      filter_upwards [Ioi_mem_nhds hx1] with t ht
      exact hF_split t (le_of_lt ht)
    have hfinal := hcomb.congr_of_eventuallyEq hFeq_nhds
    -- Compute the two integrals `∫_{x-1}^x g = g(x)` and `∫_{x-1}^x s * g(s) = (x - 1) * g(x)`!
    have hI0_diff : (∫ s in (0 : ℝ)..x, renewalG s) - (∫ s in (0 : ℝ)..(x - 1), renewalG s) = renewalG x := by
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (renewalG_intervalIntegrable (le_refl 0) (le_of_lt hxm1_pos))
        (renewalG_intervalIntegrable (le_of_lt hxm1_pos) (by linarith))
      have hv : ∫ s in (x - 1)..x, renewalG s = renewalG x := by
        rw [show renewalG = fun s => renewalR s - 2 from rfl,
          intervalIntegral.integral_sub (renewalR_intervalIntegrable (le_of_lt hxm1_pos) (by linarith))
            intervalIntegrable_const, ← renewalR_volterra_eq (le_of_lt hx1)]
        simp
      linarith
    have hI1_diff : (∫ s in (0 : ℝ)..x, s * renewalG s) - (∫ s in (0 : ℝ)..(x - 1), s * renewalG s) =
        (x - 1) * renewalG x := by
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (hpg (fun s => s) continuous_id 0 (x - 1) (le_refl 0) (le_of_lt hxm1_pos))
        (hpg (fun s => s) continuous_id (x - 1) x (le_of_lt hxm1_pos) (by linarith))
      have hm1 := renewalG_moment_one_zero (t := x - 1) (le_of_lt hxm1_pos)
      have hsh1 : ∫ u in (0 : ℝ)..1, u * renewalG (x - 1 + u) = ∫ s in (x - 1)..x, (s - (x - 1)) * renewalG s := by
        have h := intervalIntegral.integral_comp_add_left
          (f := fun s : ℝ => (s - (x - 1)) * renewalG s) (x - 1) (a := (0 : ℝ)) (b := 1)
        simpa only [add_zero, sub_add_cancel, add_sub_cancel_left] using h
      rw [hsh1] at hm1
      have hsub1 : ∫ s in (x - 1)..x, (s - (x - 1)) * renewalG s =
          (∫ s in (x - 1)..x, s * renewalG s) - (x - 1) * (∫ s in (x - 1)..x, renewalG s) := by
        have heq : (fun s : ℝ => (s - (x - 1)) * renewalG s) = fun s => s * renewalG s - (x - 1) * renewalG s := by
          ext s; ring
        rw [heq, intervalIntegral.integral_sub
          (hpg (fun s => s) continuous_id (x - 1) x (le_of_lt hxm1_pos) (by linarith))
          ((renewalG_intervalIntegrable (le_of_lt hxm1_pos) (by linarith)).const_mul (x - 1)),
          intervalIntegral.integral_const_mul]
      have hv : ∫ s in (x - 1)..x, renewalG s = renewalG x := by
        have ha0 := intervalIntegral.integral_add_adjacent_intervals
          (renewalG_intervalIntegrable (le_refl 0) (le_of_lt hxm1_pos))
          (renewalG_intervalIntegrable (le_of_lt hxm1_pos) (by linarith : (0 : ℝ) ≤ x))
        linarith
      linear_combination -ha + hm1 - hsub1 + (x - 1) * hv
    convert hfinal using 1
    rw [hI0_diff, hI1_diff]
    ring
  have hF1 : F 1 = -(1 / 3 : ℝ) := by
    simp only [F, sub_self]
    have hae1 : ∀ᵐ z ∂volume, z ∈ Set.uIoc (0 : ℝ) 1 → renewalG z = Real.exp z - 2 := by
      filter_upwards [ae_ne_singleton 1] with z hz hmem
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
      simp [renewalG, renewalR_on_Ico_zero_one (le_of_lt hmem.1) (lt_of_le_of_ne hmem.2 hz)]
    have hI0 : ∫ z in (0 : ℝ)..1, renewalG z = Real.exp 1 - 3 := by
      rw [intervalIntegral.integral_congr_ae hae1]
      have hd : ∀ z ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => Real.exp s - 2 * s) (Real.exp z - 2) z := by
        intro z _; have h := (Real.hasDerivAt_exp z).sub ((hasDerivAt_id' z).const_mul 2); convert h using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.sub continuous_const).intervalIntegrable 0 1), Real.exp_zero]
      ring
    have hae2 : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 →
        (s - 0) * (1 - s) * renewalG s = (s - s ^ 2) * Real.exp s - 2 * (s - s ^ 2) := by
      filter_upwards [ae_ne_singleton 1] with s hs hmem
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
      simp only [renewalG, renewalR_on_Ico_zero_one (le_of_lt hmem.1) (lt_of_le_of_ne hmem.2 hs)]
      ring
    have hJ : ∫ s in (0 : ℝ)..1, (s - 0) * (1 - s) * renewalG s = 3 - Real.exp 1 - 1 / 3 := by
      rw [intervalIntegral.integral_congr_ae hae2]
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => (-t ^ 2 + 3 * t - 3) * Real.exp t - (t ^ 2 - (2 / 3 : ℝ) * t ^ 3))
            ((s - s ^ 2) * Real.exp s - 2 * (s - s ^ 2)) s := by
        intro s _
        have hp : HasDerivAt (fun t : ℝ => -t ^ 2 + 3 * t - 3) (-2 * s + 3) s := by
          have h := ((hasDerivAt_pow 2 s).neg.add ((hasDerivAt_id' s).const_mul 3)).sub (hasDerivAt_const s (3 : ℝ))
          convert h using 1; simp
        have hq : HasDerivAt (fun t : ℝ => t ^ 2 - (2 / 3 : ℝ) * t ^ 3) (2 * s - 2 * s ^ 2) s := by
          have h := (hasDerivAt_pow 2 s).sub ((hasDerivAt_pow 3 s).const_mul (2 / 3 : ℝ))
          convert h using 1; simp; ring
        have h := (hp.mul (Real.hasDerivAt_exp s)).sub hq
        convert h using 1; simp; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun s : ℝ => (s - s ^ 2) * Real.exp s - 2 * (s - s ^ 2))).intervalIntegrable 0 1),
        Real.exp_zero]
      ring
    rw [hI0, hJ]; ring
  have hconst := const_on_Ici_of_piecewise_deriv_zero (k := 1) (by simpa using hF_cont)
    hF_deriv M (by simpa using hM)
  simp only [Nat.cast_one] at hconst
  rw [hshift_eq M]
  change F M = -(1 / 3 : ℝ)
  linarith

/-- **Exact Quadratic Conserved Integral**:
For every `M ≥ 1`:
`∫_0^M g(z)^2 dz + ∫_{M-1}^M (G(s) - G(M))^2 ds = 1/3`, where `G(t) = ∫_0^t g(r) dr`. -/
theorem renewalG_conserved_quadratic {M : ℝ} (hM : 1 ≤ M) :
    (∫ z in (0 : ℝ)..M, (renewalG z) ^ 2) +
      (∫ s in (M - 1)..M, ((∫ r in (0 : ℝ)..s, renewalG r) - (∫ r in (0 : ℝ)..M, renewalG r)) ^ 2) =
      1 / 3 := by
  let G : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, renewalG r
  have hG_cont : ContinuousOn G (Set.Ici 0) :=
    continuousOn_primitive_zero_Ici (fun b hb => renewalG_intervalIntegrable (le_refl 0) hb)
  have hG_diff : ∀ t ≥ 1, G t - G (t - 1) = renewalG t := by
    intro t ht
    simp only [G]
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (renewalG_intervalIntegrable (le_refl 0) (by linarith : (0 : ℝ) ≤ t - 1))
      (renewalG_intervalIntegrable (by linarith : (0 : ℝ) ≤ t - 1) (by linarith : (0 : ℝ) ≤ t))
    have hv : ∫ s in (t - 1)..t, renewalG s = renewalG t := by
      rw [show renewalG = fun s => renewalR s - 2 from rfl,
        intervalIntegral.integral_sub (renewalR_intervalIntegrable (by linarith) (by linarith))
          intervalIntegrable_const, ← renewalR_volterra_eq ht]
      simp
    linarith
  have hG_on_01 : ∀ s ∈ Set.Icc (0 : ℝ) 1, G s = Real.exp s - 1 - 2 * s := by
    intro s hs
    simp only [G]
    have hae : ∀ᵐ r ∂volume, r ∈ Set.uIoc (0 : ℝ) s → renewalG r = Real.exp r - 2 := by
      filter_upwards [ae_ne_singleton 1] with r hr hmem
      rw [Set.uIoc_of_le hs.1] at hmem
      simp [renewalG, renewalR_on_Ico_zero_one (le_of_lt hmem.1) (lt_of_le_of_ne (le_trans hmem.2 hs.2) hr)]
    rw [intervalIntegral.integral_congr_ae hae]
    have hd : ∀ r ∈ uIcc (0 : ℝ) s, HasDerivAt (fun u : ℝ => Real.exp u - 2 * u) (Real.exp r - 2) r := by
      intro r _; have h := (Real.hasDerivAt_exp r).sub ((hasDerivAt_id' r).const_mul 2); convert h using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.sub continuous_const).intervalIntegrable 0 s), Real.exp_zero]
    ring
  have hG_int : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable G volume a b := by
    intro a b ha hb
    refine (hG_cont.mono ?_).intervalIntegrable
    intro x hx
    rcases le_total a b with hab | hba
    · rw [Set.uIcc_of_le hab] at hx; exact le_trans ha hx.1
    · rw [Set.uIcc_of_ge hba] at hx; exact le_trans hb hx.1
  have hG2_int : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable (fun s => (G s) ^ 2) volume a b := by
    intro a b ha hb
    refine ((hG_cont.pow 2).mono ?_).intervalIntegrable
    intro x hx
    rcases le_total a b with hab | hba
    · rw [Set.uIcc_of_le hab] at hx; exact le_trans ha hx.1
    · rw [Set.uIcc_of_ge hba] at hx; exact le_trans hb hx.1
  -- Step A: `H_1(t) = ∫_{t-1}^t G(s) ds = G(t)` for all `t ≥ 1`!
  have hH1_eq : ∀ t ≥ 1, ∫ s in (t - 1)..t, G s = G t := by
    let D : ℝ → ℝ := fun t => (∫ s in (t - 1)..t, G s) - G t
    have hD_split : ∀ t ≥ 1, D t = ((∫ s in (0 : ℝ)..t, G s) - ∫ s in (0 : ℝ)..(t - 1), G s) - G t := by
      intro t ht; simp only [D]
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (hG_int 0 (t - 1) (le_refl 0) (by linarith)) (hG_int (t - 1) t (by linarith) (by linarith))
      linarith
    have hD_cont : ContinuousOn D (Set.Ici 1) := by
      have hI := continuousOn_primitive_zero_Ici (fun b hb => hG_int 0 b (le_refl 0) hb)
      have hI_sh : ContinuousOn (fun t => ∫ s in (0 : ℝ)..(t - 1), G s) (Set.Ici 1) :=
        hI.comp (continuous_id.sub continuous_const).continuousOn (fun t ht => by show (0 : ℝ) ≤ t - 1; linarith [ht.out])
      have hcomb := ((hI.mono (fun t ht => le_trans (by norm_num : (0 : ℝ) ≤ 1) ht)).sub hI_sh).sub
        (hG_cont.mono (fun t ht => le_trans (by norm_num : (0 : ℝ) ≤ 1) ht))
      exact hcomb.congr (fun t ht => hD_split t ht)
    have hD_deriv : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Ioo (n : ℝ) (n + 1), HasDerivAt D 0 x := by
      intro n hn x hx
      have hx1 : 1 < x := lt_of_le_of_lt (by exact_mod_cast hn) hx.1
      have hxm1_pos : 0 < x - 1 := by linarith
      have hd1 := intervalIntegral.integral_hasDerivAt_right (hG_int 0 x (le_refl 0) (by linarith))
        (continuousOn_smaf isOpen_Ioi (hG_cont.mono Set.Ioi_subset_Ici_self) (by linarith : (0 : ℝ) < x))
        (hG_cont.continuousAt (Ici_mem_nhds (by linarith : (0 : ℝ) < x)))
      have hd2b := intervalIntegral.integral_hasDerivAt_right (hG_int 0 (x - 1) (le_refl 0) (le_of_lt hxm1_pos))
        (continuousOn_smaf isOpen_Ioi (hG_cont.mono Set.Ioi_subset_Ici_self) hxm1_pos)
        (hG_cont.continuousAt (Ici_mem_nhds hxm1_pos))
      have hsh : HasDerivAt (fun t : ℝ => t - 1) 1 x := by
        have h := (hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℝ))
        convert h using 1; ring
      have hd2 : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..(t - 1), G s) (G (x - 1)) x := by
        simpa [Function.comp_def] using hd2b.comp x hsh
      have hdG : HasDerivAt G (renewalG x) x :=
        intervalIntegral.integral_hasDerivAt_right (renewalG_intervalIntegrable (le_refl 0) (by linarith))
          (smaf_sub (renewalR_stronglyMeasurableAtFilter (by linarith) (ne_of_gt hx1))
            (continuous_const.stronglyMeasurableAtFilter volume (nhds x)))
          ((renewalR_continuousAt_of_not_int (by linarith) (ne_of_gt hx1)).sub continuousAt_const)
      have hcomb := (hd1.sub hd2).sub hdG
      have hDeq : D =ᶠ[nhds x] fun t => ((∫ s in (0 : ℝ)..t, G s) - ∫ s in (0 : ℝ)..(t - 1), G s) - G t := by
        filter_upwards [Ioi_mem_nhds hx1] with t ht; exact hD_split t (le_of_lt ht)
      have hfinal := hcomb.congr_of_eventuallyEq hDeq
      have hdiff := hG_diff x (le_of_lt hx1)
      convert hfinal using 1; linarith
    have hD1 : D 1 = 0 := by
      simp only [D, sub_self]
      have hcongr : EqOn G (fun s => Real.exp s - 1 - 2 * s) (uIcc 0 1) := by
        intro s hs; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs; exact hG_on_01 s hs
      rw [intervalIntegral.integral_congr hcongr]
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => Real.exp u - u - u ^ 2) (Real.exp s - 1 - 2 * s) s := by
        intro s _; have h := ((Real.hasDerivAt_exp s).sub (hasDerivAt_id' s)).sub (hasDerivAt_pow 2 s)
        convert h using 1; simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun s : ℝ => Real.exp s - 1 - 2 * s)).intervalIntegrable 0 1),
        Real.exp_zero, hG_on_01 1 ⟨by norm_num, le_refl 1⟩]
      ring
    intro t ht
    have hconst := const_on_Ici_of_piecewise_deriv_zero (k := 1) (by simpa using hD_cont) hD_deriv t (by simpa using ht)
    simp only [Nat.cast_one] at hconst
    have : D t = 0 := by linarith
    simp only [D] at this; linarith
  -- Step B: Expand `∫_{M-1}^M (G s - G M)^2 ds = (∫_{M-1}^M (G s)^2 ds) - (G M)^2`
  have hexp_M : ∫ s in (M - 1)..M, (G s - G M) ^ 2 = (∫ s in (M - 1)..M, (G s) ^ 2) - (G M) ^ 2 := by
    have heq : (fun s : ℝ => (G s - G M) ^ 2) = fun s => (G s) ^ 2 - (2 * G M) * G s + (G M) ^ 2 := by
      ext s; ring
    rw [heq, intervalIntegral.integral_add
      ((hG2_int (M - 1) M (by linarith) (by linarith)).sub
        ((hG_int (M - 1) M (by linarith) (by linarith)).const_mul (2 * G M)))
      intervalIntegrable_const,
      intervalIntegral.integral_sub (hG2_int (M - 1) M (by linarith) (by linarith))
        ((hG_int (M - 1) M (by linarith) (by linarith)).const_mul (2 * G M)),
      intervalIntegral.integral_const_mul, hH1_eq M hM]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [show (∫ s in (M - 1)..M, ((∫ r in (0 : ℝ)..s, renewalG r) - (∫ r in (0 : ℝ)..M, renewalG r)) ^ 2) =
      ∫ s in (M - 1)..M, (G s - G M) ^ 2 from rfl, hexp_M]
  -- Step C: Prove `Ψ(t) = (∫_0^t g^2) + (∫_{t-1}^t G^2) - (G t)^2 = 1/3` for all `t ≥ 1`!
  let Ψ : ℝ → ℝ := fun t => (∫ z in (0 : ℝ)..t, (renewalG z) ^ 2) + (∫ s in (t - 1)..t, (G s) ^ 2) - (G t) ^ 2
  have hΨ_split : ∀ t ≥ 1, Ψ t =
      (∫ z in (0 : ℝ)..t, (renewalG z) ^ 2) +
      ((∫ s in (0 : ℝ)..t, (G s) ^ 2) - ∫ s in (0 : ℝ)..(t - 1), (G s) ^ 2) - (G t) ^ 2 := by
    intro t ht; simp only [Ψ]
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hG2_int 0 (t - 1) (le_refl 0) (by linarith)) (hG2_int (t - 1) t (by linarith) (by linarith))
    linarith
  have hΨ_cont : ContinuousOn Ψ (Set.Ici 1) := by
    have hIg2 := continuousOn_primitive_zero_Ici (fun b hb => renewalG_sq_intervalIntegrable (le_refl 0) hb)
    have hIG2 := continuousOn_primitive_zero_Ici (fun b hb => hG2_int 0 b (le_refl 0) hb)
    have hIG2_sh : ContinuousOn (fun t => ∫ s in (0 : ℝ)..(t - 1), (G s) ^ 2) (Set.Ici 1) :=
      hIG2.comp (continuous_id.sub continuous_const).continuousOn (fun t ht => by show (0 : ℝ) ≤ t - 1; linarith [ht.out])
    have hsub : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Ici 0) → ContinuousOn f (Set.Ici 1) :=
      fun hf => hf.mono (fun t ht => le_trans (by norm_num : (0 : ℝ) ≤ 1) ht)
    exact (((hsub hIg2).add ((hsub hIG2).sub hIG2_sh)).sub ((hsub hG_cont).pow 2)).congr
      (fun t ht => hΨ_split t ht)
  have hΨ_deriv : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Ioo (n : ℝ) (n + 1), HasDerivAt Ψ 0 x := by
    intro n hn x hx
    have hx1 : 1 < x := lt_of_le_of_lt (by exact_mod_cast hn) hx.1
    have hxm1_pos : 0 < x - 1 := by linarith
    have hdg2 : HasDerivAt (fun t : ℝ => ∫ z in (0 : ℝ)..t, (renewalG z) ^ 2) ((renewalG x) ^ 2) x := by
      have hcont_g2 : ContinuousOn (fun z => (renewalG z) ^ 2) (Set.Ioi 1) :=
        ((renewalR_continuousOn_Ici_one.mono Set.Ioi_subset_Ici_self).sub continuousOn_const).pow 2
      exact intervalIntegral.integral_hasDerivAt_right (renewalG_sq_intervalIntegrable (le_refl 0) (by linarith))
        (continuousOn_smaf isOpen_Ioi hcont_g2 hx1) (hcont_g2.continuousAt (Ioi_mem_nhds hx1))
    have hdG2_1 := intervalIntegral.integral_hasDerivAt_right (hG2_int 0 x (le_refl 0) (by linarith))
      (continuousOn_smaf isOpen_Ioi ((hG_cont.pow 2).mono Set.Ioi_subset_Ici_self) (by linarith : (0 : ℝ) < x))
      ((hG_cont.pow 2).continuousAt (Ici_mem_nhds (by linarith : (0 : ℝ) < x)))
    have hdG2_2b := intervalIntegral.integral_hasDerivAt_right (hG2_int 0 (x - 1) (le_refl 0) (le_of_lt hxm1_pos))
      (continuousOn_smaf isOpen_Ioi ((hG_cont.pow 2).mono Set.Ioi_subset_Ici_self) hxm1_pos)
      ((hG_cont.pow 2).continuousAt (Ici_mem_nhds hxm1_pos))
    have hsh : HasDerivAt (fun t : ℝ => t - 1) 1 x := by
      have h := (hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℝ))
      convert h using 1; ring
    have hdG2_2 : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..(t - 1), (G s) ^ 2) ((G (x - 1)) ^ 2) x := by
      simpa [Function.comp_def] using hdG2_2b.comp x hsh
    have hdG : HasDerivAt G (renewalG x) x :=
      intervalIntegral.integral_hasDerivAt_right (renewalG_intervalIntegrable (le_refl 0) (by linarith))
        (smaf_sub (renewalR_stronglyMeasurableAtFilter (by linarith) (ne_of_gt hx1))
          (continuous_const.stronglyMeasurableAtFilter volume (nhds x)))
        ((renewalR_continuousAt_of_not_int (by linarith) (ne_of_gt hx1)).sub continuousAt_const)
    have hcomb := (hdg2.add (hdG2_1.sub hdG2_2)).sub (hdG.pow 2)
    have hΨeq : Ψ =ᶠ[nhds x] fun t =>
        (∫ z in (0 : ℝ)..t, (renewalG z) ^ 2) +
        ((∫ s in (0 : ℝ)..t, (G s) ^ 2) - ∫ s in (0 : ℝ)..(t - 1), (G s) ^ 2) - (G t) ^ 2 := by
      filter_upwards [Ioi_mem_nhds hx1] with t ht; exact hΨ_split t (le_of_lt ht)
    have hfinal := hcomb.congr_of_eventuallyEq hΨeq
    have hdiff := hG_diff x (le_of_lt hx1)
    convert hfinal using 1
    have hGm1 : G (x - 1) = G x - renewalG x := by linarith
    rw [hGm1]; ring
  have hΨ1 : Ψ 1 = 1 / 3 := by
    simp only [Ψ, sub_self]
    have hae1 : ∀ᵐ z ∂volume, z ∈ Set.uIoc (0 : ℝ) 1 → (renewalG z) ^ 2 = (Real.exp z - 2) ^ 2 := by
      filter_upwards [ae_ne_singleton 1] with z hz hmem
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
      simp [renewalG, renewalR_on_Ico_zero_one (le_of_lt hmem.1) (lt_of_le_of_ne hmem.2 hz)]
    have hIg2_1 : ∫ z in (0 : ℝ)..1, (renewalG z) ^ 2 =
        (Real.exp 1) ^ 2 / 2 - 4 * Real.exp 1 + 15 / 2 := by
      rw [intervalIntegral.integral_congr_ae hae1]
      have hd : ∀ z ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ => (Real.exp u) ^ 2 / 2 - 4 * Real.exp u + 4 * u) ((Real.exp z - 2) ^ 2) z := by
        intro z _
        have h := (((Real.hasDerivAt_exp z).pow 2).div_const 2).sub ((Real.hasDerivAt_exp z).const_mul 4)
          |>.add ((hasDerivAt_id' z).const_mul 4)
        convert h using 1; simp; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun z : ℝ => (Real.exp z - 2) ^ 2)).intervalIntegrable 0 1),
        Real.exp_zero]
      ring
    have hcongr : EqOn (fun s => (G s) ^ 2) (fun s => (Real.exp s - 1 - 2 * s) ^ 2) (uIcc 0 1) := by
      intro s hs; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs; dsimp only; rw [hG_on_01 s hs]
    have hIG2_1 : ∫ s in (0 : ℝ)..1, (G s) ^ 2 =
        (Real.exp 1) ^ 2 / 2 - 2 * Real.exp 1 + 11 / 6 := by
      rw [intervalIntegral.integral_congr hcongr]
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ => (Real.exp u) ^ 2 / 2 - 2 * (2 * u - 1) * Real.exp u + (2 * u + 1) ^ 3 / 6)
            ((Real.exp s - 1 - 2 * s) ^ 2) s := by
        intro s _
        have h1 := ((Real.hasDerivAt_exp s).pow 2).div_const 2
        have h2a : HasDerivAt (fun u : ℝ => 2 * (2 * u - 1)) 4 s := by
          have h := (((hasDerivAt_id' s).const_mul 2).sub (hasDerivAt_const s (1 : ℝ))).const_mul 2
          convert h using 1; ring
        have h2 := h2a.mul (Real.hasDerivAt_exp s)
        have h3a : HasDerivAt (fun u : ℝ => 2 * u + 1) 2 s := by
          have h := ((hasDerivAt_id' s).const_mul 2).add (hasDerivAt_const s (1 : ℝ))
          convert h using 1; ring
        have h3 := (h3a.pow 3).div_const 6
        have h := (h1.sub h2).add h3
        convert h using 1; simp; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun s : ℝ => (Real.exp s - 1 - 2 * s) ^ 2)).intervalIntegrable 0 1),
        Real.exp_zero]
      ring
    rw [hIg2_1, hIG2_1, hG_on_01 1 ⟨by norm_num, le_refl 1⟩]
    ring
  have hconst := const_on_Ici_of_piecewise_deriv_zero (k := 1) (by simpa using hΨ_cont) hΨ_deriv M (by simpa using hM)
  simp only [Nat.cast_one] at hconst
  have hΨM : Ψ M = 1 / 3 := by linarith
  simp only [Ψ] at hΨM
  linarith

/-- **Key Energy Tail Upper Bound**: For every `M ≥ 1`:
`E(M) ≤ -2 * ∫_0^1 u(1 - u) g(M - 1 + u) du`. -/
theorem renewalE_le_linear_tail {M : ℝ} (hM : 1 ≤ M) :
    renewalE M ≤ -2 * ∫ u in (0 : ℝ)..1, u * (1 - u) * renewalG (M - 1 + u) := by
  unfold renewalE
  have hsplit : ∫ z in (0 : ℝ)..M, (2 * renewalG z + (renewalG z) ^ 2) =
      2 * (∫ z in (0 : ℝ)..M, renewalG z) + ∫ z in (0 : ℝ)..M, (renewalG z) ^ 2 := by
    rw [intervalIntegral.integral_add
      ((renewalG_intervalIntegrable (le_refl 0) (by linarith)).const_mul 2)
      (renewalG_sq_intervalIntegrable (le_refl 0) (by linarith)),
      intervalIntegral.integral_const_mul]
  rw [hsplit]
  have hlin := renewalG_conserved_linear hM
  have hquad := renewalG_conserved_quadratic hM
  have hsq_nn : 0 ≤ ∫ s in (M - 1)..M,
      ((∫ r in (0 : ℝ)..s, renewalG r) - (∫ r in (0 : ℝ)..M, renewalG r)) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith : M - 1 ≤ M) (fun _ _ => sq_nonneg _)
  linarith

private lemma integral_u_one_sub_u (a b : ℝ) :
    ∫ u in a..b, u * (1 - u) = (b ^ 2 / 2 - b ^ 3 / 3) - (a ^ 2 / 2 - a ^ 3 / 3) := by
  have hd : ∀ u ∈ uIcc a b, HasDerivAt (fun t : ℝ => t ^ 2 / 2 - t ^ 3 / 3) (u * (1 - u)) u := by
    intro u _; have h := ((hasDerivAt_pow 2 u).div_const 2).sub ((hasDerivAt_pow 3 u).div_const 3)
    convert h using 1; simp; ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun u : ℝ => u * (1 - u))).intervalIntegrable a b)

/-- **Uniform `E(M) ≤ B / 3` Bound**: If `|g(s)| ≤ B` on `[M - 1, M)` (`M ≥ 1`), then `E(M) ≤ B / 3`. -/
theorem renewalE_le_third_bound {M B : ℝ} (hM : 1 ≤ M) (_hB : 0 ≤ B)
    (hbound : ∀ s ∈ Set.Ico (M - 1) M, |renewalG s| ≤ B) :
    renewalE M ≤ (1 / 3 : ℝ) * B := by
  have h1 := renewalE_le_linear_tail hM
  have hint_l : IntervalIntegrable (fun u : ℝ => -(u * (1 - u) * B)) volume 0 1 :=
    (by fun_prop : Continuous (fun u : ℝ => -(u * (1 - u) * B))).intervalIntegrable 0 1
  have hint_g : IntervalIntegrable (fun u : ℝ => u * (1 - u) * renewalG (M - 1 + u)) volume 0 1 := by
    have hg0 : IntervalIntegrable (fun u : ℝ => renewalG (M - 1 + u)) volume 0 1 := by
      have := (renewalG_intervalIntegrable (by linarith : (0 : ℝ) ≤ M - 1) (by linarith : (0 : ℝ) ≤ M)).comp_add_left (M - 1)
      simpa using this
    exact hg0.continuousOn_mul (by fun_prop : Continuous (fun u : ℝ => u * (1 - u))).continuousOn
  have hmono : ∫ u in (0 : ℝ)..1, -(u * (1 - u) * B) ≤
      ∫ u in (0 : ℝ)..1, u * (1 - u) * renewalG (M - 1 + u) := by
    apply intervalIntegral.integral_mono_ae_restrict (by norm_num : (0 : ℝ) ≤ 1) hint_l hint_g
    change ∀ᵐ u ∂(volume.restrict (Set.Icc 0 1)), -(u * (1 - u) * B) ≤ u * (1 - u) * renewalG (M - 1 + u)
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_ne_singleton 1] with u hu hmem
    have hu1 : u < 1 := lt_of_le_of_ne hmem.2 hu
    have hge : -B ≤ renewalG (M - 1 + u) :=
      (abs_le.mp (hbound (M - 1 + u) ⟨by linarith [hmem.1], by linarith⟩)).1
    have hu_nn : 0 ≤ u * (1 - u) := mul_nonneg hmem.1 (by linarith [hmem.2])
    nlinarith
  have hval : ∫ u in (0 : ℝ)..1, -(u * (1 - u) * B) = -(1 / 6 : ℝ) * B := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const, integral_u_one_sub_u]
    ring
  linarith

/-! ### Exact Quantitative Bounds on `renewalG` on `[1, 2]` and `[2, 3]` (Zero Tables!) -/

/-- Exact analytic bounds on `g` on `[1, 2]`:
(a) `|g(s)| ≤ 3 - e` for all `s ∈ [1, 2]`, and
(b) `-(1/20) ≤ g(s)` for all `s ∈ [7/5, 2]`. -/
theorem renewalG_bound_Icc_one_two :
    (∀ s ∈ Set.Icc (1 : ℝ) 2, |renewalG s| ≤ 3 - Real.exp 1) ∧
    (∀ s ∈ Set.Icc (7 / 5 : ℝ) 2, -(1 / 20 : ℝ) ≤ renewalG s) := by
  let f : ℝ → ℝ := fun s => Real.exp s - s * Real.exp (s - 1) - 2
  have hfeq : ∀ s ∈ Set.Icc (1 : ℝ) 2, renewalG s = f s := fun s hs => by
    simp only [renewalG, f, renewalR_on_Icc_one_two hs.1 hs.2]
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (Real.exp (s - 1) * (Real.exp 1 - 1 - s)) s := by
    intro s
    have hsh : HasDerivAt (fun t : ℝ => t - 1) 1 s := by
      have h := (hasDerivAt_id' s).sub (hasDerivAt_const s (1 : ℝ))
      convert h using 1; ring
    have hexp_sh : HasDerivAt (fun t : ℝ => Real.exp (t - 1)) (Real.exp (s - 1)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (s - 1)).comp s hsh
    have hmul := (hasDerivAt_id' s).mul hexp_sh
    have h := ((Real.hasDerivAt_exp s).sub hmul).sub (hasDerivAt_const s (2 : ℝ))
    have hexp_split : Real.exp s = Real.exp (s - 1) * Real.exp 1 := by
      rw [← Real.exp_add]; congr 1; ring
    convert h using 1
    rw [hexp_split]; ring
  have he1 : 1 < Real.exp 1 - 1 := by linarith [exp_one_gt]
  have he2 : Real.exp 1 - 1 < 2 := by linarith [exp_one_lt]
  have hmono : MonotoneOn f (Set.Icc 1 (Real.exp 1 - 1)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s _ => (hf_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hf_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs; rw [(hf_deriv s).deriv]
        exact mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith [hs.2]))
  have hanti : AntitoneOn f (Set.Icc (Real.exp 1 - 1) 2) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s _ => (hf_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hf_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs; rw [(hf_deriv s).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith [hs.1]))
  have hf1 : f 1 = Real.exp 1 - 3 := by simp [f]; ring
  have hf2 : -(1 / 20 : ℝ) ≤ f 2 := by
    simp only [f]
    have he2eq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [he2eq, h21]
    have hgt := exp_one_gt
    nlinarith
  have hf_peak : f (Real.exp 1 - 1) ≤ 3 - Real.exp 1 := by
    have hval : f (Real.exp 1 - 1) = Real.exp (Real.exp 1 - 2) - 2 := by
      simp only [f]
      have h1 : Real.exp (Real.exp 1 - 1) = Real.exp (Real.exp 1 - 2) * Real.exp 1 := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp 1 - 1 - 1 = Real.exp 1 - 2 := by ring
      rw [h1, h2]; ring
    rw [hval]
    -- Show `exp(e - 2) ≤ exp(3/4) ≤ 11/5 ≤ 5 - e` via `(exp(3/4))^4 = exp(3) = e^3 < (11/5)^4`!
    have hlt34 : Real.exp 1 - 2 ≤ 3 / 4 := by linarith [exp_one_lt]
    have hmono_e : Real.exp (Real.exp 1 - 2) ≤ Real.exp (3 / 4 : ℝ) := Real.exp_le_exp.mpr hlt34
    have hpow4 : (Real.exp (3 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    have he3_lt : (Real.exp 1) ^ 3 < (11 / 5 : ℝ) ^ 4 := by
      have := exp_one_lt
      have h0 : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith [sq_nonneg (Real.exp 1)]
    have h34_lt : Real.exp (3 / 4 : ℝ) ≤ 11 / 5 := by
      by_contra hgt; push Not at hgt
      have h4 : (11 / 5 : ℝ) ^ 4 < (Real.exp (3 / 4 : ℝ)) ^ 4 :=
        pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith
    linarith [exp_one_lt]
  have hf75 : -(1 / 20 : ℝ) ≤ f (7 / 5 : ℝ) := by
    have hval : f (7 / 5 : ℝ) = Real.exp (2 / 5 : ℝ) * (Real.exp 1 - 7 / 5) - 2 := by
      simp only [f]
      have h1 : Real.exp (7 / 5 : ℝ) = Real.exp (2 / 5 : ℝ) * Real.exp 1 := by
        rw [← Real.exp_add]; congr 1; norm_num
      have h2 : (7 / 5 : ℝ) - 1 = 2 / 5 := by norm_num
      rw [h1, h2]; ring
    rw [hval]
    have ht3 := taylor3_le_exp_pos (t := (2 / 5 : ℝ)) (by norm_num)
    have hgt := exp_one_gt
    nlinarith
  constructor
  · intro s hs
    rw [hfeq s hs, abs_le]
    rcases le_total s (Real.exp 1 - 1) with hle | hge
    · have hlo := hmono ⟨le_refl _, le_of_lt he1⟩ ⟨hs.1, hle⟩ hs.1
      have hhi := hmono ⟨hs.1, hle⟩ ⟨le_of_lt he1, le_refl _⟩ hle
      constructor <;> linarith
    · have hlo := hanti ⟨hge, hs.2⟩ ⟨le_of_lt he2, le_refl _⟩ hs.2
      have hhi := hanti ⟨le_refl _, le_of_lt he2⟩ ⟨hge, hs.2⟩ hge
      constructor <;> linarith [exp_one_lt]
  · intro s hs
    rw [hfeq s ⟨by linarith [hs.1], hs.2⟩]
    rcases le_total s (Real.exp 1 - 1) with hle | hge
    · have h75le : (7 / 5 : ℝ) ≤ Real.exp 1 - 1 := by linarith [exp_one_gt]
      have hlo := hmono ⟨by norm_num, h75le⟩ ⟨by linarith [hs.1], hle⟩ hs.1
      linarith
    · have hlo := hanti ⟨hge, hs.2⟩ ⟨le_of_lt he2, le_refl _⟩ hs.2
      linarith

/-- **Zero-Table 2-Bernstein-Polynomial Bound**: `|g(s)| ≤ 1 / 20` for ALL `s ∈ [2, 3]`! -/
theorem renewalG_bound_Icc_two_three :
    ∀ s ∈ Set.Icc (2 : ℝ) 3, |renewalG s| ≤ 1 / 20 := by
  intro s hs
  set t : ℝ := s - 2
  have ht0 : 0 ≤ t := by linarith [hs.1]
  have ht1 : t ≤ 1 := by linarith [hs.2]
  have h1t : 0 ≤ 1 - t := by linarith
  have hs_eq : s = t + 2 := by ring
  have hg_eq : renewalG s =
      Real.exp t * ((Real.exp 1) ^ 2 - 2 * Real.exp 1 + (1 - Real.exp 1) * t + t ^ 2 / 2) - 2 := by
    simp only [renewalG, renewalR_on_Icc_two_three hs.1 hs.2]
    have he1 : Real.exp s = Real.exp t * (Real.exp 1) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; linarith
    have he2 : Real.exp (s - 1) = Real.exp t * Real.exp 1 := by
      rw [← Real.exp_add]; congr 1; linarith
    rw [he1, he2, show s - 2 = t from rfl, hs_eq]; ring
  rw [hg_eq, abs_le]
  set P : ℝ := (Real.exp 1) ^ 2 - 2 * Real.exp 1 + (1 - Real.exp 1) * t + t ^ 2 / 2
  have he_lo : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_gt]
  have he_hi : Real.exp 1 ≤ (2719 / 1000 : ℝ) := by linarith [exp_one_lt]
  have he_quad_lo : (2718 / 1000 : ℝ) ^ 2 - 2 * (2718 / 1000 : ℝ) ≤ (Real.exp 1) ^ 2 - 2 * Real.exp 1 := by
    nlinarith
  have he_quad_hi : (Real.exp 1) ^ 2 - 2 * Real.exp 1 ≤ (2719 / 1000 : ℝ) ^ 2 - 2 * (2719 / 1000 : ℝ) := by
    nlinarith
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hexp_inv : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  constructor
  · -- Lower bound: `-(1/20) ≤ exp(t) * P - 2`, i.e., `(39/20) * exp(-t) ≤ P`!
    have hP_lo : (2718 / 1000 : ℝ) ^ 2 - 2 * (2718 / 1000 : ℝ) + (1 - (2719 / 1000 : ℝ)) * t + t ^ 2 / 2 ≤ P := by
      dsimp only [P]; nlinarith
    have hbern1 : (2718 / 1000 : ℝ) ^ 2 - 2 * (2718 / 1000 : ℝ) + (1 - (2719 / 1000 : ℝ)) * t + t ^ 2 / 2 -
        (39 / 20 : ℝ) * (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) =
        (381 / 250000 : ℝ) * (1 - t) ^ 4 +
        (29637 / 500000 : ℝ) * (4 * t * (1 - t) ^ 3) +
        (28393 / 750000 : ℝ) * (6 * t ^ 2 * (1 - t) ^ 2) +
        (4631 / 250000 : ℝ) * (4 * t ^ 3 * (1 - t)) +
        (637 / 500000 : ℝ) * t ^ 4 := by ring
    have hQ1_nn : 0 ≤ (2718 / 1000 : ℝ) ^ 2 - 2 * (2718 / 1000 : ℝ) + (1 - (2719 / 1000 : ℝ)) * t + t ^ 2 / 2 -
        (39 / 20 : ℝ) * (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) := by
      rw [hbern1]; positivity
    have h4 := exp_neg_le_taylor4 ht0
    have h39 : (39 / 20 : ℝ) * Real.exp (-t) ≤ P := by linarith
    have hmul := mul_le_mul_of_nonneg_left h39 (le_of_lt hexp_pos)
    have hsimp : Real.exp t * ((39 / 20 : ℝ) * Real.exp (-t)) = 39 / 20 := by
      calc Real.exp t * ((39 / 20 : ℝ) * Real.exp (-t)) = (39 / 20 : ℝ) * (Real.exp t * Real.exp (-t)) := by ring
        _ = 39 / 20 := by rw [hexp_inv]; ring
    linarith
  · -- Upper bound: `exp(t) * P - 2 ≤ 1/20`, i.e., `P ≤ (41/20) * exp(-t)`!
    have hP_hi : P ≤ (2719 / 1000 : ℝ) ^ 2 - 2 * (2719 / 1000 : ℝ) + (1 - (2718 / 1000 : ℝ)) * t + t ^ 2 / 2 := by
      dsimp only [P]; nlinarith
    have hbern2 : (41 / 20 : ℝ) * (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120) -
        ((2719 / 1000 : ℝ) ^ 2 - 2 * (2719 / 1000 : ℝ) + (1 - (2718 / 1000 : ℝ)) * t + t ^ 2 / 2) =
        (95039 / 1000000 : ℝ) * (1 - t) ^ 5 +
        (28639 / 1000000 : ℝ) * (5 * t * (1 - t) ^ 4) +
        (14739 / 1000000 : ℝ) * (10 * t ^ 2 * (1 - t) ^ 3) +
        (57517 / 3000000 : ℝ) * (10 * t ^ 3 * (1 - t) ^ 2) +
        (74567 / 3000000 : ℝ) * (5 * t ^ 4 * (1 - t)) +
        (44117 / 3000000 : ℝ) * t ^ 5 := by ring
    have hQ2_nn : 0 ≤ (41 / 20 : ℝ) * (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120) -
        ((2719 / 1000 : ℝ) ^ 2 - 2 * (2719 / 1000 : ℝ) + (1 - (2718 / 1000 : ℝ)) * t + t ^ 2 / 2) := by
      rw [hbern2]; positivity
    have h5 := taylor5_le_exp_neg ht0
    have h41 : P ≤ (41 / 20 : ℝ) * Real.exp (-t) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h41 (le_of_lt hexp_pos)
    have hsimp : Real.exp t * ((41 / 20 : ℝ) * Real.exp (-t)) = 41 / 20 := by
      calc Real.exp t * ((41 / 20 : ℝ) * Real.exp (-t)) = (41 / 20 : ℝ) * (Real.exp t * Real.exp (-t)) := by ring
        _ = 41 / 20 := by rw [hexp_inv]; ring
    linarith

/-- Decay bound on `E(M)` for `M ≥ 2` (used for Theorem A):
`E(M) ≤ ((3 - e) / 3) * 2^{-⌊M - 2⌋₊}`. -/
theorem renewalE_bound_from_two {M : ℝ} (hM : 2 ≤ M) :
    renewalE M ≤ ((3 - Real.exp 1) / 3) * (1 / 2 : ℝ) ^ (Nat.floor (M - 2)) := by
  set n : ℕ := Nat.floor (M - 2)
  have hn_le : (n : ℝ) ≤ M - 2 := Nat.floor_le (by linarith)
  have hM_lt : M - 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one (M - 2)
  have hB12_nn : 0 ≤ 3 - Real.exp 1 := by linarith [exp_one_lt]
  have hbound : ∀ s ∈ Set.Ico (M - 1) M, |renewalG s| ≤ (1 / 2 : ℝ) ^ n * (3 - Real.exp 1) := by
    intro s hs
    have h12 : ∀ u ∈ Set.Ico ((2 : ℝ) - 1) 2, |renewalG u| ≤ 3 - Real.exp 1 :=
      fun u hu => renewalG_bound_Icc_one_two.1 u ⟨by linarith [hu.1], le_of_lt hu.2⟩
    rcases n with _ | m
    · simp only [Nat.cast_zero, pow_zero, one_mul] at hn_le hM_lt ⊢
      by_cases hs2 : s ≤ 2
      · exact renewalG_bound_Icc_one_two.1 s ⟨by linarith [hs.1], hs2⟩
      · have h23 := contraction_lemma_step (M₀ := 2) (by norm_num) hB12_nn h12 s
          ⟨le_of_lt (not_le.mp hs2), by linarith [hs.2]⟩
        linarith
    · have hs_ge : 2 + (m : ℝ) ≤ s := by
        push_cast at hn_le; linarith [hs.1]
      by_cases hsm1 : s ≤ 2 + (m : ℝ) + 1
      · have hstep := contraction_lemma_iterated (M₀ := 2) (by norm_num) hB12_nn h12 m s
          ⟨hs_ge, hsm1⟩
        exact hstep
      · have hstep := contraction_lemma_iterated (M₀ := 2) (by norm_num) hB12_nn h12 (m + 1) s
          ⟨by push_cast; linarith [not_le.mp hsm1], by push_cast at hM_lt ⊢; linarith [hs.2]⟩
        have hpow : (1 / 2 : ℝ) ^ (m + 1 + 1) * (3 - Real.exp 1) ≤
            (1 / 2 : ℝ) ^ (m + 1) * (3 - Real.exp 1) := by
          rw [pow_succ']
          have hnn : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) * (3 - Real.exp 1) := by positivity
          linarith
        exact le_trans hstep hpow
  have h := renewalE_le_third_bound (by linarith) (by positivity) hbound
  linarith

/-- One-cut bound on `E(M)` for `M ∈ [2, 3]` (used for Theorem B, zero tables!):
`E(M) ≤ 1681 / 37500`. -/
theorem renewalE_bound_Icc_two_three {M : ℝ} (hM2 : 2 ≤ M) (hM3 : M ≤ 3) :
    renewalE M ≤ 1681 / 37500 := by
  have h1 := renewalE_le_linear_tail (by linarith : (1 : ℝ) ≤ M)
  -- Split `u ∈ [0, 1]` at `u₀ = max 0 (12/5 - M) ∈ [0, 2/5]`!
  set u₀ : ℝ := max 0 (12 / 5 - M)
  have hu₀0 : 0 ≤ u₀ := le_max_left _ _
  have hu₀_le : u₀ ≤ 2 / 5 := max_le (by norm_num) (by linarith)
  have hu₀1 : u₀ ≤ 1 := by linarith
  have hlow_g : ∀ s ∈ Set.Icc (1 : ℝ) 3, -(29 / 100 : ℝ) ≤ renewalG s := by
    intro s hs
    by_cases hs2 : s ≤ 2
    · have h := (abs_le.mp (renewalG_bound_Icc_one_two.1 s ⟨hs.1, hs2⟩)).1
      linarith [exp_one_gt]
    · have h := (abs_le.mp (renewalG_bound_Icc_two_three s ⟨le_of_lt (not_le.mp hs2), hs.2⟩)).1
      linarith
  have hhigh_g : ∀ s ∈ Set.Icc (7 / 5 : ℝ) 3, -(1 / 20 : ℝ) ≤ renewalG s := by
    intro s hs
    by_cases hs2 : s ≤ 2
    · exact renewalG_bound_Icc_one_two.2 s ⟨hs.1, hs2⟩
    · exact (abs_le.mp (renewalG_bound_Icc_two_three s ⟨le_of_lt (not_le.mp hs2), hs.2⟩)).1
  have hint_g : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → b ≤ 1 →
      IntervalIntegrable (fun u : ℝ => u * (1 - u) * renewalG (M - 1 + u)) volume a b := by
    intro a b ha hb0 hb
    have hg0 : IntervalIntegrable (fun u : ℝ => renewalG (M - 1 + u)) volume a b := by
      have := (renewalG_intervalIntegrable (by linarith : (0 : ℝ) ≤ M - 1 + a)
        (by linarith : (0 : ℝ) ≤ M - 1 + b)).comp_add_left (M - 1)
      simpa using this
    exact hg0.continuousOn_mul (by fun_prop : Continuous (fun u : ℝ => u * (1 - u))).continuousOn
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_g 0 u₀ (le_refl 0) hu₀0 hu₀1) (hint_g u₀ 1 hu₀0 (by norm_num) (le_refl 1))
  have hleft : ∫ u in (0 : ℝ)..u₀, -(29 / 100 : ℝ) * (u * (1 - u)) ≤
      ∫ u in (0 : ℝ)..u₀, u * (1 - u) * renewalG (M - 1 + u) := by
    apply intervalIntegral.integral_mono_on hu₀0
      ((by fun_prop : Continuous (fun u : ℝ => -(29 / 100 : ℝ) * (u * (1 - u)))).intervalIntegrable 0 u₀)
      (hint_g 0 u₀ (le_refl 0) hu₀0 hu₀1)
    intro u hu
    have hge := hlow_g (M - 1 + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hunn : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (by linarith [hu.2])
    nlinarith
  have hright : ∫ u in u₀..1, -(1 / 20 : ℝ) * (u * (1 - u)) ≤
      ∫ u in u₀..1, u * (1 - u) * renewalG (M - 1 + u) := by
    apply intervalIntegral.integral_mono_on hu₀1
      ((by fun_prop : Continuous (fun u : ℝ => -(1 / 20 : ℝ) * (u * (1 - u)))).intervalIntegrable u₀ 1)
      (hint_g u₀ 1 hu₀0 (by norm_num) (le_refl 1))
    intro u hu
    have hu_ge : 12 / 5 - M ≤ u := le_trans (le_max_right _ _) hu.1
    have hge := hhigh_g (M - 1 + u) ⟨by linarith, by linarith [hu.2]⟩
    have hunn : 0 ≤ u * (1 - u) := mul_nonneg (by linarith [hu.1]) (by linarith [hu.2])
    nlinarith
  have hval_l : ∫ u in (0 : ℝ)..u₀, -(29 / 100 : ℝ) * (u * (1 - u)) =
      -(29 / 100 : ℝ) * (u₀ ^ 2 / 2 - u₀ ^ 3 / 3) := by
    rw [intervalIntegral.integral_const_mul, integral_u_one_sub_u]; ring
  have hval_r : ∫ u in u₀..1, -(1 / 20 : ℝ) * (u * (1 - u)) =
      -(1 / 20 : ℝ) * (1 / 6 - (u₀ ^ 2 / 2 - u₀ ^ 3 / 3)) := by
    rw [intervalIntegral.integral_const_mul, integral_u_one_sub_u]; ring
  -- Since `u ↦ u^2/2 - u^3/3` is increasing on `[0, 1]`, at `u₀ ≤ 2/5` it is `≤ (2/5)^2/2 - (2/5)^3/3 = 22/375`!
  have hcub : u₀ ^ 2 / 2 - u₀ ^ 3 / 3 ≤ 22 / 375 := by
    have hmono_cub : u₀ ^ 2 / 2 - u₀ ^ 3 / 3 ≤ (2 / 5 : ℝ) ^ 2 / 2 - (2 / 5 : ℝ) ^ 3 / 3 := by
      have hsub : ((2 / 5 : ℝ) ^ 2 / 2 - (2 / 5 : ℝ) ^ 3 / 3) - (u₀ ^ 2 / 2 - u₀ ^ 3 / 3) =
          (2 / 5 - u₀) * ((1 / 2 : ℝ) * (2 / 5 + u₀) - (1 / 3 : ℝ) * ((2 / 5) ^ 2 + (2 / 5) * u₀ + u₀ ^ 2)) := by ring
      have hfac2 : (1 / 2 : ℝ) * (2 / 5 + u₀) - (1 / 3 : ℝ) * ((2 / 5) ^ 2 + (2 / 5) * u₀ + u₀ ^ 2) =
          (11 / 75 : ℝ) + (11 / 30 : ℝ) * u₀ - u₀ ^ 2 / 3 := by ring
      have hpos2 : 0 ≤ (11 / 75 : ℝ) + (11 / 30 : ℝ) * u₀ - u₀ ^ 2 / 3 := by nlinarith
      have hpos1 : 0 ≤ (2 / 5 : ℝ) - u₀ := by linarith
      nlinarith
    linarith
  linarith

/-- Bound on `E(M)` for `M ∈ [3, 4]` (used for Theorem B): `E(M) ≤ 1 / 60`. -/
theorem renewalE_bound_Icc_three_four {M : ℝ} (hM3 : 3 ≤ M) (hM4 : M ≤ 4) :
    renewalE M ≤ 1 / 60 := by
  have h23 : ∀ s ∈ Set.Ico ((3 : ℝ) - 1) 3, |renewalG s| ≤ 1 / 20 :=
    fun s hs => renewalG_bound_Icc_two_three s ⟨by linarith [hs.1], le_of_lt hs.2⟩
  have hbound : ∀ s ∈ Set.Ico (M - 1) M, |renewalG s| ≤ 1 / 20 := by
    intro s hs
    by_cases hs3 : s ≤ 3
    · exact renewalG_bound_Icc_two_three s ⟨by linarith [hs.1], hs3⟩
    · have h34 := contraction_lemma_step (M₀ := 3) (by norm_num) (by norm_num) h23 s
        ⟨le_of_lt (not_le.mp hs3), by linarith [hs.2]⟩
      linarith
  have h := renewalE_le_third_bound (by linarith) (by norm_num) hbound
  linarith

/-- Decay bound on `E(M)` for `M ≥ 4` (used for Theorem B):
`E(M) ≤ (1 / 120) * 2^{-⌊M - 4⌋₊}`. -/
theorem renewalE_bound_from_four {M : ℝ} (hM : 4 ≤ M) :
    renewalE M ≤ (1 / 120 : ℝ) * (1 / 2 : ℝ) ^ (Nat.floor (M - 4)) := by
  have hn_le0 : ((Nat.floor (M - 4) : ℕ) : ℝ) ≤ M - 4 := Nat.floor_le (by linarith)
  have hM_lt0 : M - 4 < ((Nat.floor (M - 4) : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one (M - 4)
  generalize Nat.floor (M - 4) = n at hn_le0 hM_lt0 ⊢
  have h23 : ∀ u ∈ Set.Ico ((3 : ℝ) - 1) 3, |renewalG u| ≤ 1 / 20 :=
    fun u hu => renewalG_bound_Icc_two_three u ⟨by linarith [hu.1], le_of_lt hu.2⟩
  have hbound : ∀ s ∈ Set.Ico (M - 1) M, |renewalG s| ≤ (1 / 40 : ℝ) * (1 / 2 : ℝ) ^ n := by
    intro s hs
    by_cases hsn : s ≤ 3 + (n : ℝ) + 1
    · have hstep := contraction_lemma_iterated (M₀ := 3) (by norm_num) (by norm_num) h23 n s
        ⟨by linarith [hs.1], hsn⟩
      calc |renewalG s| ≤ (1 / 2 : ℝ) ^ (n + 1) * (1 / 20 : ℝ) := hstep
        _ = (1 / 40 : ℝ) * (1 / 2 : ℝ) ^ n := by rw [pow_succ']; ring
    · have hstep := contraction_lemma_iterated (M₀ := 3) (by norm_num) (by norm_num) h23 (n + 1) s
        ⟨by push_cast; linarith [not_le.mp hsn], by push_cast; linarith [hs.2]⟩
      have hpow : (1 / 2 : ℝ) ^ (n + 1 + 1) * (1 / 20 : ℝ) ≤ (1 / 40 : ℝ) * (1 / 2 : ℝ) ^ n := by
        rw [pow_succ', pow_succ']
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
        linarith
      exact le_trans hstep hpow
  have h := renewalE_le_third_bound (by linarith) (by positivity) hbound
  linarith

end Paper59.Erdos30
