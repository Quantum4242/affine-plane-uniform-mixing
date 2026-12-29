import PairedSpectrum
import Mathlib.Analysis.Analytic.Order
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-! All exact affine reference-direction time laws are concentrated on a
closed discrete, countable set. In particular no nonatomic law can work.
This includes continuous densities and singular continuous distributions. -/
noncomputable section
namespace AffineAtomic
open Set Filter MeasureTheory Finset Complex AffinePhysical AffineApprox
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "V" => F × F
local notation "q" => (Fintype.card F:ℝ)

def scalarResidual (lam : Option F→ℝ) (t : ℝ) : ℝ :=
  (∑ l,Real.cos (lam l*t))-1

theorem scalar_analytic (lam : Option F→ℝ) : AnalyticOnNhd ℝ (scalarResidual lam) univ := by
  intro t _
  unfold scalarResidual
  apply AnalyticAt.sub _ analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro l _
  exact Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id)

theorem scalar_nonzero (lam : Option F→ℝ) : scalarResidual lam 0≠0 := by
  have hq : (Fintype.card F:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simpa [scalarResidual,Fintype.card_option] using hq

theorem scalar_roots_discrete (lam : Option F→ℝ) :
    IsClosed {t | scalarResidual lam t=0} ∧ IsDiscrete {t | scalarResidual lam t=0} := by
  have h := (scalar_analytic lam).preimage_zero_mem_codiscrete (scalar_nonzero lam)
  apply compl_mem_codiscrete_iff.mp
  change (scalarResidual lam ⁻¹' {0})ᶜ ∈ codiscrete ℝ
  simpa using h

theorem scalar_roots_countable (lam : Option F→ℝ) :
    {t | scalarResidual lam t=0}.Countable :=
  (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (scalar_roots_discrete lam).2

theorem phase_sum_root (lam : Option F→ℝ) (t : ℝ) (h : phaseSum lam t=1) :
    scalarResidual lam t=0 := by
  have he := congrArg Complex.re h
  simp only [phaseSum,Complex.re_sum,clock,Complex.exp_ofReal_mul_I,
    Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,Complex.one_re] at he
  unfold scalarResidual
  linarith

theorem exact_times_countable (lam : Option F→ℝ) :
    {t | phaseSum lam t=1}.Countable :=
  (scalar_roots_countable lam).mono (fun t ht=>phase_sum_root lam t ht)

theorem exact_law_countable_support (hq : 1<q) (lam : Option F→ℝ)
    (i : V) (l : Option F) (hz : lam l=0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hm : ∀ j,(∫ t,prob lam t i j ∂μ)=1/q^2) :
    ∃ s : Set ℝ,s.Countable ∧ μ sᶜ=0 := by
  refine ⟨{t | phaseSum lam t=1},exact_times_countable lam,?_⟩
  exact ae_iff.mp ((AffineBorel.Borel_iff μ hq lam i l hz).mp hm)

theorem no_atomless_law (hq : 1<q) (lam : Option F→ℝ)
    (i : V) (l : Option F) (hz : lam l=0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ¬ ∀ j,(∫ t,prob lam t i j ∂μ)=1/q^2 := by
  intro hm
  obtain ⟨s,hs,hzero⟩ := exact_law_countable_support hq lam i l hz μ hm
  have hz := hs.measure_zero μ
  have hh := measure_compl (μ:=μ) hs.measurableSet (by simp [hz])
  rw [hzero,hz,measure_univ,tsub_zero] at hh
  exact zero_ne_one hh

#print axioms scalar_roots_discrete
#print axioms exact_times_countable
#print axioms exact_law_countable_support
#print axioms no_atomless_law
end AffineAtomic
