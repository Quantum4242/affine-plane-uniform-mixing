import AffineAtomic

/-! The relationships between the four mixing notions, independently of the
paired-spectrum threshold. A two-observable averaged witness converts
randomized accuracy into actual-time accuracy. -/
noncomputable section
namespace AffineTransfer
open Finset Complex MeasureTheory AffinePhysical AffineApprox AffineBorel
open scoped ComplexConjugate
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "V" => F × F
local notation "q" => (Fintype.card F:ℝ)

def residual (lam : Option F→ℝ) (t : ℝ) : ℝ := ‖1-phaseSum lam t‖

theorem residual_neg (lam : Option F→ℝ) (t : ℝ) : residual lam (-t)=residual lam t := by
  have h (l : Option F) : clock lam (-t) l=conj (clock lam t l) := by
    unfold clock
    rw [← Complex.exp_conj]
    simp [map_mul,neg_mul,mul_neg]
  unfold residual phaseSum
  simp_rw [h]
  rw [← map_sum,show (1:ℂ)-(conj (∑ l,clock lam t l)) =
       conj (1-(∑ l,clock lam t l)) by simp [map_sub],Complex.norm_conj]

theorem residual_zero_time (lam : Option F→ℝ) : residual lam 0=q := by
  unfold residual phaseSum clock
  simp [Fintype.card_option,show (0:ℝ)≤q by positivity]

theorem positive_time (hq : 1<q) (lam : Option F→ℝ) (δ : ℝ) (hδ : δ≤1)
    (t : ℝ) (ht : residual lam t<δ) :
    ∃ s>0,residual lam s<δ := by
  by_cases hp : 0<t
  · exact ⟨t,hp,ht⟩
  · have hn : t<0 := by
      refine lt_of_le_of_ne (le_of_not_gt hp) ?_
      intro he
      subst t
      rw [residual_zero_time] at ht
      linarith
    exact ⟨-t,neg_pos.mpr hn,by rwa [residual_neg]⟩

theorem two_observable_transfer_on (hq : 1<q) (lam : Option F→ℝ)
    (i j : V) (hij : i≠j) (hz : lam (AffineConcrete.direction i j)=0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (T : Set ℝ) (hT : ∀ᵐ t ∂μ,t∈T)
    (δ : ℝ) (hδ : 0<δ)
    (hdiag : |(∫ t,prob lam t i i ∂μ)-1/q^2|<(q-1)*δ^2/q^4)
    (hoff : |(∫ t,prob lam t i j ∂μ)-1/q^2|<(q-1)*δ^2/q^4) :
    ∃ t∈T,residual lam t<δ := by
  have hq' : 0<q := by linarith
  let K := (q-1)/q^3
  let ε := (q-1)*δ^2/q^4
  have hK : 0<K := div_pos (by linarith) (by positivity)
  have h := integrated_witness μ hq lam i j hij hz
  change _=1/q+K*(∫ t,residual lam t^2 ∂μ) at h
  have h1 : (∫ t,prob lam t i i ∂μ)-1/q^2<ε := (abs_lt.mp hdiag).2
  have h2 : (∫ t,prob lam t i j ∂μ)-1/q^2<ε := (abs_lt.mp hoff).2
  have hbase : 1/q^2+(q-1)*(1/q^2)=1/q := by field_simp [hq'.ne']; ring
  have hupper : (∫ t,prob lam t i i ∂μ)+(q-1)*(∫ t,prob lam t i j ∂μ)<1/q+q*ε := by
    nlinarith [mul_pos (show 0<q-1 by linarith) (show 0<ε-((∫ t,prob lam t i j ∂μ)-1/q^2) by linarith)]
  have he : q*ε=K*δ^2 := by dsimp [ε,K]; field_simp [hq'.ne']
  rw [h,he] at hupper
  have hmean : (∫ t,residual lam t^2 ∂μ)<δ^2 := by
    by_contra hn
    have hnon := mul_nonneg hK.le (sub_nonneg.mpr (le_of_not_gt hn))
    nlinarith
  by_contra hn
  push_neg at hn
  have hlow := integral_mono_ae (μ:=μ) (integrable_const (δ^2)) (integrable_residual μ lam)
    (by
      filter_upwards [hT] with t ht
      have hh := hn t ht
      change δ≤‖1-phaseSum lam t‖ at hh
      nlinarith [norm_nonneg (1-phaseSum lam t)])
  have hlow' : δ^2≤∫ t,residual lam t^2 ∂μ := by simpa [residual] using hlow
  linarith

theorem two_observable_transfer (hq : 1<q) (lam : Option F→ℝ)
    (i j : V) (hij : i≠j) (hz : lam (AffineConcrete.direction i j)=0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1)
    (hdiag : |(∫ t,prob lam t i i ∂μ)-1/q^2|<(q-1)*δ^2/q^4)
    (hoff : |(∫ t,prob lam t i j ∂μ)-1/q^2|<(q-1)*δ^2/q^4) :
    ∃ t>0,residual lam t<δ := by
  obtain ⟨t,_,ht⟩ := two_observable_transfer_on hq lam i j hij hz μ Set.univ
    (Filter.Eventually.of_forall (fun _=>Set.mem_univ _)) δ hδ hdiag hoff
  exact positive_time hq lam δ hδ1 t ht

theorem exact_local_average_iff_global_instant (hq : 1<q)
    (lam : Option F→ℝ) (l : Option F) (hz : lam l=0) (i : V) :
    (∃ μ : Measure ℝ,IsProbabilityMeasure μ ∧ ∀ j,(∫ t,prob lam t i j ∂μ)=1/q^2)
    ↔ ∃ t>0,∀ x y,prob lam t x y=1/q^2 := by
  constructor
  · rintro ⟨μ,hμ,hm⟩
    letI := hμ
    have hae := (Borel_iff μ hq lam i l hz).mp hm
    have hμ0 : μ≠0 := by
      intro hzero
      have he : μ Set.univ=1 := measure_univ
      simp [hzero] at he
    letI : (ae μ).NeBot := ae_neBot.mpr hμ0
    obtain ⟨t,ht⟩ := hae.exists
    have hres : residual lam t=0 := by simp [residual,ht]
    have hn : t≠0 := by
      intro hzero
      subst t
      rw [residual_zero_time] at hres
      linarith
    have hp : 0 < |t| := abs_pos.mpr hn
    have ht' : residual lam |t|=0 := by
      by_cases hh : 0≤t
      · simpa [abs_of_nonneg hh] using hres
      · rw [abs_of_neg (lt_of_not_ge hh),residual_neg,hres]
    have hsum : phaseSum lam |t|=1 := by
      unfold residual at ht'
      exact (sub_eq_zero.mp (norm_eq_zero.mp ht')).symm
    exact ⟨|t|,hp,fun x=>(instant_iff hq lam x l hz _).mpr hsum⟩
  · rintro ⟨t,ht,hm⟩
    refine ⟨Measure.dirac t,inferInstance,?_⟩
    intro j
    rw [integral_dirac]
    exact hm i j

theorem approximate_local_average_iff_global_instant (hq : 1<q)
    (lam : Option F→ℝ) (l : Option F) (hz : lam l=0) (i : V) :
    (∀ ε>0, ∃ μ : Measure ℝ,IsProbabilityMeasure μ ∧
      ∀ j, |(∫ t,prob lam t i j ∂μ)-1/q^2|<ε)
    ↔ ∀ ε>0,∃ t>0,∀ x y,|prob lam t x y-1/q^2|<ε := by
  constructor
  · intro h ε hε
    have hq' : 0<q := by linarith
    let δ := min 1 (ε*q^2/3)
    have hδ : 0<δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ≤1 := min_le_left _ _
    obtain ⟨j,hij,hdir⟩ := reference_neighbor i l
    have hε' : 0<(q-1)*δ^2/q^4 := by positivity
    obtain ⟨μ,hμ,hm⟩ := h _ hε'
    letI := hμ
    obtain ⟨t,ht,hr⟩ := two_observable_transfer hq lam i j hij (by rw [hdir,hz])
      μ δ hδ hδ1 (hm i) (hm j)
    have hsmall : ‖1-phaseSum lam t‖<1 := lt_of_lt_of_le hr hδ1
    refine ⟨t,ht,fun x y=>?_⟩
    apply lt_of_le_of_lt (prob_approx hq lam t x y hsmall)
    apply (div_lt_iff₀ (sq_pos_of_pos hq')).mpr
    have he : ‖1-phaseSum lam t‖<ε*q^2/3 := lt_of_lt_of_le hr (min_le_right _ _)
    linarith
  · intro h ε hε
    obtain ⟨t,ht,hm⟩ := h ε hε
    refine ⟨Measure.dirac t,inferInstance,?_⟩
    intro j
    rw [integral_dirac]
    exact hm i j

/-- Arbitrary admissible time sets: no finite, arithmetic or topological
assumption on T is needed. This reduces all exact/approximate timing-set
constraints to the actual orbit on T. -/
theorem exact_on (hq : 1<q) (lam : Option F→ℝ) (l : Option F) (hz : lam l=0)
    (i : V) (T : Set ℝ) :
    (∃ μ : Measure ℝ,IsProbabilityMeasure μ ∧ (∀ᵐ t ∂μ,t∈T) ∧
      ∀ j,(∫ t,prob lam t i j ∂μ)=1/q^2)
    ↔ ∃ t∈T,∀ x y,prob lam t x y=1/q^2 := by
  constructor
  · rintro ⟨μ,hμ,hT,hm⟩
    letI := hμ
    have hae := (Borel_iff μ hq lam i l hz).mp hm
    have hμ0 : μ≠0 := by
      intro hz
      have hh : μ Set.univ=1 := measure_univ
      simp [hz] at hh
    letI : (ae μ).NeBot := ae_neBot.mpr hμ0
    obtain ⟨t,ht,hphase⟩ := (hT.and hae).exists
    exact ⟨t,ht,fun x=>(instant_iff hq lam x l hz t).mpr hphase⟩
  · rintro ⟨t,ht,hm⟩
    refine ⟨Measure.dirac t,inferInstance,?_,?_⟩
    · rw [ae_dirac_eq]
      simpa using ht
    · intro j
      rw [integral_dirac]
      exact hm i j

theorem approximate_on (hq : 1<q) (lam : Option F→ℝ) (l : Option F) (hz : lam l=0)
    (i : V) (T : Set ℝ) :
    (∀ ε>0,∃ μ : Measure ℝ,IsProbabilityMeasure μ ∧ (∀ᵐ t ∂μ,t∈T) ∧
      ∀ j,|(∫ t,prob lam t i j ∂μ)-1/q^2|<ε)
    ↔ ∀ ε>0,∃ t∈T,∀ x y,|prob lam t x y-1/q^2|<ε := by
  constructor
  · intro h ε hε
    have hq' : 0<q := by linarith
    let δ := min 1 (ε*q^2/3)
    have hδ : 0<δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ≤1 := min_le_left _ _
    obtain ⟨j,hij,hdir⟩ := reference_neighbor i l
    have hε' : 0<(q-1)*δ^2/q^4 := by positivity
    obtain ⟨μ,hμ,hT,hm⟩ := h _ hε'
    letI := hμ
    obtain ⟨t,ht,hr⟩ := two_observable_transfer_on hq lam i j hij (by rw [hdir,hz])
      μ T hT δ hδ (hm i) (hm j)
    have hsmall : ‖1-phaseSum lam t‖<1 := lt_of_lt_of_le hr hδ1
    refine ⟨t,ht,fun x y=>?_⟩
    apply lt_of_le_of_lt (prob_approx hq lam t x y hsmall)
    apply (div_lt_iff₀ (sq_pos_of_pos hq')).mpr
    have he : ‖1-phaseSum lam t‖<ε*q^2/3 := lt_of_lt_of_le hr (min_le_right _ _)
    linarith
  · intro h ε hε
    obtain ⟨t,ht,hm⟩ := h ε hε
    refine ⟨Measure.dirac t,inferInstance,?_,?_⟩
    · rw [ae_dirac_eq]
      simpa using ht
    · intro j
      rw [integral_dirac]
      exact hm i j

#print axioms exact_on
#print axioms approximate_on
#print axioms residual_neg
#print axioms two_observable_transfer_on
#print axioms two_observable_transfer
#print axioms exact_local_average_iff_global_instant
#print axioms approximate_local_average_iff_global_instant
end AffineTransfer
