import WeightedPhaseThreshold

/-! Actual time classification, including the sharp boundary that a dense
orbit cannot hit. -/
noncomputable section
namespace PairedOrbit
open Finset Set Complex CyclePilotPhaseCriterion AffineLateSign
open WeightedPhaseThreshold
variable {I : Type} [Fintype I]

theorem not_all_minus_one (β : I→ℝ) (hb : LinearIndependent ℚ β)
    (hd : 1<Fintype.card I) (t : ℝ) :
    ¬ ∀ j,(timePhase β t j:ℂ)= -1 := by
  classical
  intro h
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp hd
  have hpi : (Circle.exp Real.pi:ℂ) = -1 := by rw [Circle.coe_exp,Complex.exp_pi_mul_I]
  have hclock (k : I) : Circle.exp (β k*t)=Circle.exp Real.pi := by
    apply Subtype.ext
    exact (h k).trans hpi.symm
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (hclock i)
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp (hclock j)
  have ht : t≠0 := by
    intro hz
    rw [hz,mul_zero] at hm
    have hh : (1+2*(m:ℝ))*Real.pi=0 := by linear_combination -hm
    have hz' := (mul_eq_zero.mp hh).resolve_right Real.pi_ne_zero
    have hz'' : (1+2*m:ℤ)=0 := by exact_mod_cast hz'
    omega
  have he : (1+2*(n:ℝ))*β i-(1+2*(m:ℝ))*β j=0 := by
    apply (mul_left_cancel₀ ht)
    linear_combination (1+2*(n:ℝ))*hm-(1+2*(m:ℝ))*hn
  let g : I→ℚ := fun k=>if k=i then (1+2*(n:ℚ)) else -(1+2*(m:ℚ))
  have hg : (∑ k ∈ ({i,j}:Finset I),g k • β k)=0 := by
    simp [g,hij,Ne.symm hij,Rat.smul_def,add_comm] 
    push_cast
    linarith
  have hzero := (linearIndependent_iff'.mp hb) {i,j} g hg i (by simp)
  simp [g] at hzero
  have hh : (1+2*n:ℤ)=0 := by exact_mod_cast hzero
  omega

theorem exact_iff (β : I→ℝ) (hb : LinearIndependent ℚ β)
    (hd : 1<Fintype.card I) (a : I→ℝ) (ha : ∀ j,0<a j)
    (b : ℝ) (hb0 : 0≤b) :
    (∃ t>0, f a b (timePhase β t)=0) ↔ b<2*∑ j,a j := by
  constructor
  · rintro ⟨t,ht,hz⟩
    have hl := min_bound a (fun j=>(ha j).le) b (timePhase β t)
    rw [hz] at hl
    have hle : b≤2*∑ j,a j := by linarith
    refine lt_of_le_of_ne hle ?_
    intro he
    rw [he] at hz
    exact not_all_minus_one β hb hd t ((boundary a ha _).mp hz)
  · intro h
    have hsum : 0<∑ j,a j := by
      classical
      obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp hd
      exact sum_pos' (fun k _=>(ha k).le) ⟨i,mem_univ _,ha i⟩
    exact late_zero β hb a b 0 (by norm_num) (by linarith) h

theorem arbitrarily_close_iff (β : I→ℝ) (hb : LinearIndependent ℚ β)
    (hd : 1<Fintype.card I) (a : I→ℝ) (ha : ∀ j,0<a j)
    (b : ℝ) (hb0 : 0≤b) :
    (∀ ε>0,∃ t>0, |f a b (timePhase β t)|<ε) ↔ b≤2*∑ j,a j := by
  constructor
  · intro h
    by_contra hn
    have hp : 0<b-2*∑ j,a j := by linarith
    obtain ⟨t,ht,hh⟩ := h _ hp
    have hl := min_bound a (fun j=>(ha j).le) b (timePhase β t)
    linarith [(abs_lt.mp hh).2]
  · intro h ε hε
    by_cases he : b=2*∑ j,a j
    · let zneg : Phase (n:=I) := fun _=>Circle.exp Real.pi
      have hp : f a b zneg=0 := by
        rw [he]
        apply (boundary a ha _).mpr
        intro j
        rw [show (zneg j:ℂ)=(Circle.exp Real.pi:ℂ) from rfl,Circle.coe_exp,Complex.exp_pi_mul_I]
      have hc : Continuous (fun z=>|f a b z|-ε) := (continuous_f a b).abs.sub continuous_const
      obtain ⟨t,ht,hh⟩ := late_sign β hb _ hc zneg (by simp [hp,hε]) 0 (by norm_num)
      exact ⟨t,ht,by linarith⟩
    · obtain ⟨t,ht,hz⟩ := (exact_iff β hb hd a ha b hb0).mpr (lt_of_le_of_ne h he)
      exact ⟨t,ht,by simpa [hz] using hε⟩

#print axioms not_all_minus_one
#print axioms exact_iff
#print axioms arbitrarily_close_iff
end PairedOrbit
