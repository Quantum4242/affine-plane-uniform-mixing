import PairedHamiltonian
import PairedOrbit
import AffineBorel

/-! End-to-end classification of the constructed affine-plane Hamiltonians.
All four notions are related to the same explicit multiplicity threshold. -/
noncomputable section
namespace PairedClassification
open Finset Complex PairedLabels PairedOrbit AffineApprox AffinePhysical
open CyclePilotPhaseCriterion WeightedPhaseThreshold MeasureTheory
variable {I F : Type} [Fintype I] [Field F] [Fintype F] [DecidableEq F]
local notation "V" => F × F
local notation "q" => (Fintype.card F:ℝ)

variable (β : I→ℝ) (a : I→ℕ) (ha : 2*copies a≤Fintype.card F)
local notation "A" => (∑ i,(a i:ℝ))
local notation "b" => (q-2*A)
local notation "lam" => (energy (F:=F) β a ha)
local notation "freal" => (fun (t:ℝ)=>f (fun i=>(a i:ℝ)) b (timePhase β t))

theorem b_nonneg (hcap : 2*copies a≤Fintype.card F) : 0≤b := by
  have h : (2:ℝ)*A≤q := by
    have hh := hcap
    unfold copies at hh
    exact_mod_cast hh
  linarith

theorem residual (t : ℝ) : ‖1-phaseSum lam t‖=|freal t| := by
  rw [sum_phase]
  have h : (1:ℂ)-((1+freal t:ℝ):ℂ) = (-freal t:ℝ) := by push_cast; ring
  rw [h,Complex.norm_real,Real.norm_eq_abs,abs_neg]

theorem local_at_iff (hq : 1<q) (i : V) (t : ℝ) :
    (∀ j,prob lam t i j=1/q^2) ↔ freal t=0 := by
  obtain ⟨l,hl⟩ := zero_direction β a ha
  rw [instant_iff hq lam i l hl,sum_phase]
  constructor
  · intro h
    have he := congrArg Complex.re h
    simp only [Complex.ofReal_re,Complex.one_re] at he
    linarith
  · intro h
    simp [h]

theorem exact_global (hq : 1<q) (hb : LinearIndependent ℚ β)
    (hd : 1<Fintype.card I) (hap : ∀ i,0<a i) :
    (∃ t>0,∀ i j,prob lam t i j=1/q^2) ↔ q<4*A := by
  have hpa : ∀ i,0<(a i:ℝ) := fun i=>by exact_mod_cast hap i
  have h := PairedOrbit.exact_iff β hb hd (fun i=>(a i:ℝ)) hpa b (b_nonneg a ha)
  constructor
  · rintro ⟨t,ht,hm⟩
    have hz := (local_at_iff β a ha hq (0,0) t).mp (hm (0,0))
    have hh := h.mp ⟨t,ht,hz⟩
    linarith
  · intro hlt
    obtain ⟨t,ht,hz⟩ := h.mpr (by linarith)
    exact ⟨t,ht,fun i=>(local_at_iff β a ha hq i t).mpr hz⟩

theorem approx_sufficient (hq : 1<q) (hb : LinearIndependent ℚ β)
    (hd : 1<Fintype.card I) (hap : ∀ i,0<a i) (hle : q≤4*A) :
    ∀ ε>0,∃ t>0,∀ i j,|prob lam t i j-1/q^2|<ε := by
  have hpa : ∀ i,0<(a i:ℝ) := fun i=>by exact_mod_cast hap i
  have he := (PairedOrbit.arbitrarily_close_iff β hb hd (fun i=>(a i:ℝ)) hpa b
    (b_nonneg a ha)).mpr (by linarith)
  intro ε hε
  have hq' : 0<q := by linarith
  let δ := min 1 (ε*q^2/3)
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  obtain ⟨t,ht,hy⟩ := he δ hδ
  have hr := residual β a ha t
  have hsmall : ‖1-phaseSum lam t‖<1 := by rw [hr]; exact lt_of_lt_of_le hy (min_le_left _ _)
  have heps : ‖1-phaseSum lam t‖<ε*q^2/3 := by rw [hr]; exact lt_of_lt_of_le hy (min_le_right _ _)
  refine ⟨t,ht,fun i j=>?_⟩
  apply lt_of_le_of_lt (prob_approx hq lam t i j hsmall)
  apply (div_lt_iff₀ (sq_pos_of_pos hq')).mpr
  linarith

theorem residual_lower (hap : ∀ i,0<a i) (hgt : 4*A<q) (t : ℝ) :
    q-4*A≤‖1-phaseSum lam t‖ := by
  have h := min_bound (fun i=>(a i:ℝ)) (fun i=>by positivity) b (timePhase β t)
  rw [residual β a ha]
  linarith [le_abs_self (freal t)]

theorem exact_borel (hq : 1<q) (hb : LinearIndependent ℚ β)
    (hd : 1<Fintype.card I) (hap : ∀ i,0<a i) :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ i j,(∫ t,prob lam t i j ∂μ)=1/q^2) ↔ q<4*A := by
  constructor
  · rintro ⟨μ,hμ,hm⟩
    letI := hμ
    obtain ⟨l,hl⟩ := zero_direction β a ha
    have h := (AffineBorel.Borel_iff μ hq lam (0,0) l hl).mp (hm (0,0))
    have hμ0 : μ≠0 := by
      intro hzero
      have he : μ Set.univ=1 := measure_univ
      simp [hzero] at he
    letI : (ae μ).NeBot := ae_neBot.mpr hμ0
    obtain ⟨t,ht⟩ := h.exists
    have hz : freal t=0 := by
      rw [sum_phase] at ht
      have hh := congrArg Complex.re ht
      simp only [Complex.ofReal_re,Complex.one_re] at hh
      linarith
    have hpa : ∀ i,0<(a i:ℝ) := fun i=>by exact_mod_cast hap i
    have hmin := min_bound (fun i=>(a i:ℝ)) (fun i=>(hpa i).le) b (timePhase β t)
    change f (fun i=>(a i:ℝ)) b (timePhase β t)=0 at hz
    rw [hz] at hmin
    have hle : q≤4*A := by linarith
    refine lt_of_le_of_ne hle ?_
    intro he
    have he' : b=2*A := by linarith
    rw [he'] at hz
    exact not_all_minus_one β hb hd t ((boundary _ hpa _).mp hz)
  · intro h
    obtain ⟨t,ht,hm⟩ := (exact_global β a ha hq hb hd hap).mpr h
    refine ⟨Measure.dirac t,inferInstance,?_⟩
    intro i j
    rw [integral_dirac]
    exact hm i j

theorem no_approx_borel (hq : 1<q) (hap : ∀ i,0<a i) (hgt : 4*A<q) :
    ∃ ε>0,∀ μ : Measure ℝ, IsProbabilityMeasure μ →
       ¬ ∀ i j,|(∫ t,prob lam t i j ∂μ)-1/q^2|<ε := by
  have hq' : 0<q := by linarith
  let δ := q-4*A
  let K := (q-1)/q^3
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hK : 0<K := div_pos (by linarith) (by positivity)
  let ε := K*δ^2/(2*q)
  have hε : 0<ε := by positivity
  refine ⟨ε,hε,?_⟩
  intro μ hμ hm
  letI := hμ
  obtain ⟨l,hl⟩ := zero_direction β a ha
  obtain ⟨j,hij,hdir⟩ := reference_neighbor (0,0) l
  have hw := AffineBorel.integrated_witness μ hq lam (0,0) j hij (by rw [hdir,hl])
  have hlow : δ^2≤∫ t,‖1-phaseSum lam t‖^2 ∂μ := by
    have hh := integral_mono (μ:=μ) (integrable_const (δ^2)) (AffineBorel.integrable_residual μ lam)
      (fun t=>by
        have ht := residual_lower β a ha hap hgt t
        change δ≤‖1-phaseSum lam t‖ at ht
        nlinarith)
    simpa using hh
  have hhigh1 := (abs_lt.mp (hm (0,0) (0,0))).2
  have hhigh2 := (abs_lt.mp (hm (0,0) j)).2
  have hmain := mul_le_mul_of_nonneg_left hlow hK.le
  change (∫ t,prob lam t (0,0) (0,0) ∂μ)+(q-1)*(∫ t,prob lam t (0,0) j ∂μ)
    =1/q+K*(∫ t,‖1-phaseSum lam t‖^2 ∂μ) at hw
  have hsum : (∫ t,prob lam t (0,0) (0,0) ∂μ)+(q-1)*(∫ t,prob lam t (0,0) j ∂μ)
      < 1/q+q*ε := by
    have hbase : 1/q^2+(q-1)*(1/q^2)=1/q := by field_simp [hq'.ne']; ring
    nlinarith [mul_pos (show 0<q-1 by linarith)
      (show 0<ε-((∫ t,prob lam t (0,0) j ∂μ)-1/q^2) by linarith)]
  have he : q*ε=K*δ^2/2 := by dsimp [ε]; field_simp [hq'.ne']
  rw [he,hw] at hsum
  nlinarith [mul_pos hK (sq_pos_of_pos hδ)]

theorem approx_borel (hq : 1<q) (hb : LinearIndependent ℚ β)
    (hd : 1<Fintype.card I) (hap : ∀ i,0<a i) :
    (∀ ε>0, ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ i j,|(∫ t,prob lam t i j ∂μ)-1/q^2|<ε) ↔ q≤4*A := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨ε,hε,hno⟩ := no_approx_borel β a ha hq hap (by linarith)
    obtain ⟨μ,hμ,hm⟩ := h ε hε
    exact hno μ hμ hm
  · intro h ε hε
    obtain ⟨t,ht,hm⟩ := approx_sufficient β a ha hq hb hd hap h ε hε
    refine ⟨Measure.dirac t,inferInstance,?_⟩
    intro i j
    rw [integral_dirac]
    exact hm i j

theorem approx_global (hq : 1<q) (hb : LinearIndependent ℚ β)
    (hd : 1<Fintype.card I) (hap : ∀ i,0<a i) :
    (∀ ε>0,∃ t>0,∀ i j,|prob lam t i j-1/q^2|<ε) ↔ q≤4*A := by
  constructor
  · intro h
    apply (approx_borel β a ha hq hb hd hap).mp
    intro ε hε
    obtain ⟨t,ht,hm⟩ := h ε hε
    refine ⟨Measure.dirac t,inferInstance,?_⟩
    intro i j
    rw [integral_dirac]
    exact hm i j
  · exact approx_sufficient β a ha hq hb hd hap

#print axioms exact_global
#print axioms exact_borel
#print axioms approx_global
#print axioms approx_borel
#print axioms no_approx_borel
end PairedClassification
