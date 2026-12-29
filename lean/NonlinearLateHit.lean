import AffineLateSign

/-! The non-binomial affine-plane phase equation has late zeros for
every independent real frequency basis. This uses only torus density,
continuity and strict signs, not transcendence theory. -/
noncomputable section
namespace NonlinearLateHit
open Finset Set Complex CyclePilotPhaseCriterion AffineLateSign
variable {I : Type} [Fintype I]

def phaseEquation (c : ℝ) (z : Phase (n := I)) : ℝ :=
  c+2*∑ j,(z j:ℂ).re

theorem late_zero (β : I → ℝ) (hb : LinearIndependent ℚ β)
    (c B : ℝ) (hB : 0≤B)
    (hl : -(2*(Fintype.card I:ℝ))<c) (hu : c<2*(Fintype.card I:ℝ)) :
    ∃ t : ℝ,B<t ∧ phaseEquation c (timePhase β t)=0 := by
  let f := phaseEquation (I:=I) c
  have hf : Continuous f := by
    unfold f phaseEquation
    exact continuous_const.add (continuous_const.mul
      (continuous_finsetSum _ fun j _ => Complex.continuous_re.comp
        (continuous_subtype_val.comp (continuous_apply j))))
  let zneg : Phase (n := I) := fun _=>Circle.exp Real.pi
  have hpi : (Circle.exp Real.pi:ℂ).re = -1 := by
    rw [Circle.coe_exp,Complex.exp_pi_mul_I]
    simp
  have hn : f zneg<0 := by
    unfold f phaseEquation zneg
    simp only [hpi,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    linarith
  have hp : 0<f 1 := by
    unfold f phaseEquation
    simp only [Pi.one_apply,Circle.coe_one,Complex.one_re,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one]
    linarith
  obtain ⟨t₁,ht₁,hn₁⟩ := late_sign β hb f hf zneg hn B hB
  obtain ⟨t₂,ht₂,hp₂⟩ := late_sign β hb (fun z=> -f z) hf.neg 1
    (by linarith) t₁ (by linarith)
  have hcont : Continuous (fun t=>f (timePhase β t)) :=
    hf.comp (timePhase_continuous β)
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc ht₂.le hcont.continuousOn
    (show (0:ℝ) ∈ Icc (f (timePhase β t₁)) (f (timePhase β t₂)) from
      ⟨hn₁.le,by linarith⟩)
  exact ⟨t,lt_of_lt_of_le ht₁ ht.1,hz⟩

#print axioms late_zero
end NonlinearLateHit
