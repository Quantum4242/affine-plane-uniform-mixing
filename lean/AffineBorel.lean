import AffineApprox
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The ensemble statements cover every Borel probability measure, not only
finite laws. Integrability is proved from bounded actual matrix amplitudes. -/
noncomputable section
namespace AffineBorel
open Finset Complex AffinePhysical AffineConcrete AffineProjectors AffineApprox
open MeasureTheory
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "V" => F × F
local notation "q" => (Fintype.card F:ℝ)

theorem continuous_clock (lam : Option F→ℝ) (l : Option F) :
    Continuous (fun t=>clock lam t l) := by
  unfold clock
  fun_prop

theorem continuous_sum (lam : Option F→ℝ) : Continuous (phaseSum lam) := by
  unfold phaseSum
  exact continuous_finsetSum _ (fun l _=>continuous_clock lam l)

theorem continuous_prob (hq : 1<q) (lam : Option F→ℝ) (i j : V) :
    Continuous (fun t=>prob lam t i j) := by
  have hq' : 0<q := by linarith
  by_cases hij : i=j
  · subst j
    have h : (fun t=>prob lam t i i) = fun t=>‖(1+((q-1:ℝ):ℂ)*phaseSum lam t)/(q:ℂ)^2‖^2 := by
      funext t
      unfold prob
      rw [diagonal_readout resolution lam resolution_orthogonal resolution_complete q hq' h0 hd]
    rw [h]
    exact ((continuous_const.add (continuous_const.mul (continuous_sum lam))).div_const _).norm.pow _
  · have h : (fun t=>prob lam t i j) = fun t=>‖(1-phaseSum lam t+(q:ℂ)*clock lam t (direction i j))/(q:ℂ)^2‖^2 := by
      funext t
      unfold prob
      rw [offdiag_readout resolution lam resolution_orthogonal resolution_complete q hq' direction h0 ho _ _ _ hij]
    rw [h]
    exact (((continuous_const.sub (continuous_sum lam)).add
        (continuous_const.mul (continuous_clock lam _))).div_const _).norm.pow _

theorem residual_bound (lam : Option F→ℝ) (t : ℝ) : ‖1-phaseSum lam t‖≤q+2 := by
  have h := norm_sub_le (1:ℂ) (phaseSum lam t)
  rw [norm_one] at h
  have hs := norm_sum_le Finset.univ (fun l=>clock lam t l)
  simp only [norm_clock,sum_const,card_univ,Fintype.card_option,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one] at hs
  unfold phaseSum at h ⊢
  linarith

theorem prob_bound (hq : 1<q) (lam : Option F→ℝ) (i j : V) (t : ℝ) :
    ‖prob lam t i j‖≤16 := by
  let x := ‖CyclePilotMatrix.evolution (AffinePhysical.H resolution lam) t i j‖
  have ha := (abs_le.mp (norm_approx hq lam t i j)).2
  have hb := residual_bound lam t
  have hq' : 0<q := by linarith
  have hx : x≤4 := by
    have hh := (div_le_div_iff_of_pos_right hq').mpr hb
    have h1 : 1/q≤1 := (div_le_iff₀ hq').mpr (by linarith)
    have h2 : (q+2)/q≤3 := (div_le_iff₀ hq').mpr (by linarith)
    change x-1/q≤‖1-phaseSum lam t‖/q at ha
    linarith
  have hx0 : 0≤x := norm_nonneg _
  unfold prob
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change x^2≤16
  nlinarith

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem integrable_prob (hq : 1<q) (lam : Option F→ℝ) (i j : V) :
    Integrable (fun t=>prob lam t i j) μ :=
  (integrable_const (16:ℝ)).mono' (continuous_prob hq lam i j).aestronglyMeasurable
    (Filter.Eventually.of_forall (prob_bound hq lam i j))

theorem integrable_residual (lam : Option F→ℝ) :
    Integrable (fun t=>‖1-phaseSum lam t‖^2) μ := by
  apply (integrable_const ((q+2)^2:ℝ)).mono'
  · exact (continuous_const.sub (continuous_sum lam)).norm.pow 2 |>.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have hh := residual_bound lam t
    nlinarith [norm_nonneg (1-phaseSum lam t)]

theorem integrated_witness (hq : 1<q) (lam : Option F→ℝ) (i j : V)
    (hij : i≠j) (hz : lam (direction i j)=0) :
    (∫ t,prob lam t i i ∂μ)+(q-1)*(∫ t,prob lam t i j ∂μ) =
      1/q+(q-1)/q^3*(∫ t,‖1-phaseSum lam t‖^2 ∂μ) := by
  have h := integral_congr_ae (μ:=μ) (Filter.Eventually.of_forall
    (reference_witness hq lam i j hij hz))
  rw [integral_add (integrable_prob μ hq lam i i) ((integrable_prob μ hq lam i j).const_mul _),
    integral_const_mul,integral_add (integrable_const _) ((integrable_residual μ lam).const_mul _),
    integral_const_mul] at h
  simpa using h

theorem Borel_iff (hq : 1<q) (lam : Option F→ℝ) (i : V) (l : Option F) (hz : lam l=0) :
    (∀ j,(∫ t,prob lam t i j ∂μ)=1/q^2) ↔ ∀ᵐ t ∂μ,phaseSum lam t=1 := by
  obtain ⟨j,hij,hdir⟩ := reference_neighbor i l
  constructor
  · intro h
    have hw := integrated_witness μ hq lam i j hij (by rw [hdir,hz])
    rw [h i,h j] at hw
    have hq' : 0<q := by linarith
    have he : 1/q^2+(q-1)*(1/q^2)=1/q := by field_simp [hq'.ne']; ring
    rw [he] at hw
    have hzero : (∫ t,‖1-phaseSum lam t‖^2 ∂μ)=0 := by
      apply (mul_eq_zero.mp (show (q-1)/q^3*(∫ t,‖1-phaseSum lam t‖^2 ∂μ)=0 by linarith)).resolve_left
      exact div_ne_zero (by linarith) (pow_ne_zero _ hq'.ne')
    have hae := (integral_eq_zero_iff_of_nonneg (f:=fun t=>‖1-phaseSum lam t‖^2)
      (fun t=>sq_nonneg _) (integrable_residual μ lam)).mp hzero
    filter_upwards [hae] with t ht
    have hnorm : ‖1-phaseSum lam t‖=0 := by change ‖1-phaseSum lam t‖^2=0 at ht; nlinarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm
  · intro h k
    have he : (fun t=>prob lam t i k)=ᵐ[μ] fun _=>1/q^2 := by
      filter_upwards [h] with t ht
      exact (instant_iff hq lam i l hz t).mpr ht k
    rw [integral_congr_ae he]
    simp

#print axioms integrated_witness
#print axioms Borel_iff
end AffineBorel
