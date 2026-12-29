import NonlinearLateHit

/-! The threshold in the affine paired-spectrum family, allowing unequal
multiplicities and any field order. -/
noncomputable section
namespace WeightedPhaseThreshold
open Finset Set Complex CyclePilotPhaseCriterion AffineLateSign
variable {I : Type} [Fintype I]

def f (a : I → ℝ) (b : ℝ) (z : Phase (n:=I)) : ℝ :=
  b+2*∑ j,a j*(z j:ℂ).re

theorem continuous_f (a : I → ℝ) (b : ℝ) : Continuous (f a b) := by
  unfold f
  exact continuous_const.add (continuous_const.mul
    (continuous_finsetSum _ fun j _=>continuous_const.mul (Complex.continuous_re.comp
      (continuous_subtype_val.comp (continuous_apply j)))))

theorem min_bound (a : I → ℝ) (ha : ∀ j,0≤a j) (b : ℝ) (z : Phase (n:=I)) :
    b-2*(∑ j,a j)≤f a b z := by
  have he (j : I) : -(a j)≤a j*(z j:ℂ).re := by
    have hz : ‖(z j:ℂ)‖=1 := Circle.norm_coe _
    have hh := Complex.abs_re_le_norm (z j:ℂ)
    rw [hz] at hh
    have hh' := (abs_le.mp hh).1
    nlinarith [mul_nonneg (ha j) (show 0≤(z j:ℂ).re+1 by linarith)]
  have hsum := sum_le_sum (s:=Finset.univ) (fun j _=>he j)
  rw [sum_neg_distrib] at hsum
  unfold f
  linarith

theorem boundary (a : I → ℝ) (ha : ∀ j,0<a j) (z : Phase (n:=I)) :
    f a (2*(∑ j,a j)) z=0 ↔ ∀ j,(z j:ℂ)= -1 := by
  classical
  constructor
  · intro h j
    have hsum : ∑ j,a j*((z j:ℂ).re+1)=0 := by
      simp_rw [mul_add,mul_one]
      rw [sum_add_distrib]
      unfold f at h
      linarith
    have hn (k : I) : 0≤a k*((z k:ℂ).re+1) := by
      have hz : ‖(z k:ℂ)‖=1 := Circle.norm_coe _
      have hh := Complex.abs_re_le_norm (z k:ℂ)
      rw [hz] at hh
      exact mul_nonneg (ha k).le (by linarith [(abs_le.mp hh).1])
    have hj := single_le_sum (f:=fun k=>a k*((z k:ℂ).re+1)) (fun k _=>hn k) (mem_univ j)
    rw [hsum] at hj
    have hz := (mul_eq_zero.mp (le_antisymm hj (hn j))).resolve_left (ha j).ne'
    have hr : (z j:ℂ).re= -1 := by linarith
    have hnrm := Complex.normSq_eq_norm_sq (z j:ℂ)
    rw [Circle.norm_coe,Complex.normSq_apply,hr] at hnrm
    apply Complex.ext
    · simpa using hr
    · simp only [Complex.neg_im,Complex.one_im,neg_zero]
      nlinarith
  · intro h
    unfold f
    simp_rw [h,Complex.neg_re,Complex.one_re,mul_neg,mul_one,sum_neg_distrib]
    ring

theorem late_zero (β : I → ℝ) (hb : LinearIndependent ℚ β)
    (a : I → ℝ) (b B : ℝ) (hB : 0≤B)
    (hl : -(2*∑ j,a j)<b) (hu : b<2*∑ j,a j) :
    ∃ t : ℝ,B<t ∧ f a b (timePhase β t)=0 := by
  let g := f a b
  have hg : Continuous g := continuous_f a b
  let zneg : Phase (n:=I) := fun _=>Circle.exp Real.pi
  have hpi : (Circle.exp Real.pi:ℂ).re = -1 := by
    rw [Circle.coe_exp,Complex.exp_pi_mul_I]
    simp
  have hn : g zneg<0 := by
    unfold g f zneg
    simp only [hpi,mul_neg,mul_one,sum_neg_distrib]
    linarith
  have hp : 0<g 1 := by
    unfold g f
    simp only [Pi.one_apply,Circle.coe_one,Complex.one_re,mul_one]
    linarith
  obtain ⟨t₁,ht₁,hn₁⟩ := late_sign β hb g hg zneg hn B hB
  obtain ⟨t₂,ht₂,hp₂⟩ := late_sign β hb (fun z=> -g z) hg.neg 1
    (by linarith) t₁ (by linarith)
  have hcont : Continuous (fun t=>g (timePhase β t)) :=
    hg.comp (timePhase_continuous β)
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc ht₂.le hcont.continuousOn
    (show (0:ℝ) ∈ Icc (g (timePhase β t₁)) (g (timePhase β t₂)) from
      ⟨hn₁.le,by linarith⟩)
  exact ⟨t,lt_of_lt_of_le ht₁ ht.1,hz⟩

#print axioms min_bound
#print axioms boundary
#print axioms late_zero
end WeightedPhaseThreshold
