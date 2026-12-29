import AffineConcrete
import WeightedPhaseThreshold

/-! Construct every multiplicity assignment, without assuming arbitrary
direction labels can be supplied by the caller. -/
noncomputable section
namespace PairedLabels
open Finset Complex CyclePilotPhaseCriterion
open scoped ComplexConjugate
variable {I F : Type} [Fintype I] [Field F] [Fintype F] [DecidableEq F]

abbrev Labels (a : I → ℕ) (h : ℕ) := Fin h ⊕ (Σ i : I, Bool × Fin (a i))

def copies (a : I→ℕ) : ℕ := ∑ i,a i
def zeros (a : I→ℕ) (q : ℕ) := q+1-2*copies a

def labelEquiv (a : I→ℕ) (ha : 2*copies a≤Fintype.card F) :
    Option F ≃ Labels a (zeros a (Fintype.card F)) := by
  apply Fintype.equivOfCardEq
  simp only [Labels,Fintype.card_option,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_sigma,Fintype.card_prod,Fintype.card_bool]
  rw [← mul_sum]
  unfold zeros copies at *
  omega

def labelValue {h : ℕ} (β : I→ℝ) (a : I→ℕ) : Labels a h → ℝ
  | Sum.inl _ => 0
  | Sum.inr ⟨i,(s,_)⟩ => if s then β i else -β i

def energy (β : I→ℝ) (a : I→ℕ) (ha : 2*copies a≤Fintype.card F) :
    Option F→ℝ := fun l=>labelValue β a (labelEquiv a ha l)

theorem zero_direction (β : I→ℝ) (a : I→ℕ) (ha : 2*copies a≤Fintype.card F) :
    ∃ l,energy β a ha l=0 := by
  have hz : 0<zeros a (Fintype.card F) := by unfold zeros; omega
  exact ⟨(labelEquiv a ha).symm (Sum.inl ⟨0,hz⟩),by simp [energy,labelValue]⟩

theorem sum_energy (β : I→ℝ) (a : I→ℕ) (ha : 2*copies a≤Fintype.card F) :
    ∑ l,energy β a ha l=0 := by
  unfold energy
  rw [Equiv.sum_comp]
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  simp [labelValue,Fintype.sum_prod_type,Fintype.sum_bool,nsmul_eq_mul]

theorem exp_pair (x : ℝ) : Complex.exp ((x:ℂ)*Complex.I)+
    Complex.exp ((-x:ℝ)*Complex.I) = (2*(Complex.exp ((x:ℂ)*Complex.I)).re:ℝ) := by
  have hc : Complex.exp ((-x:ℝ)*Complex.I)=conj (Complex.exp ((x:ℂ)*Complex.I)) := by
    rw [← Complex.exp_conj]
    simp [map_mul]
  rw [hc]
  apply Complex.ext
  · change (Complex.exp ((x:ℂ)*Complex.I)).re+(Complex.exp ((x:ℂ)*Complex.I)).re = 2*(Complex.exp ((x:ℂ)*Complex.I)).re
    ring
  · change (Complex.exp ((x:ℂ)*Complex.I)).im+ -(Complex.exp ((x:ℂ)*Complex.I)).im=0
    ring

theorem sum_phase (β : I→ℝ) (a : I→ℕ) (ha : 2*copies a≤Fintype.card F) (t : ℝ) :
    AffinePhysical.phaseSum (energy β a ha) t =
    (1+WeightedPhaseThreshold.f (fun i=>(a i:ℝ))
      ((Fintype.card F:ℝ)-2*(∑ i,(a i:ℝ))) (timePhase β t):ℝ) := by
  unfold AffinePhysical.phaseSum energy AffinePhysical.clock
  change (∑ l, (fun k=>Complex.exp (((labelValue β a k*t:ℝ):ℂ)*Complex.I)) (labelEquiv a ha l)) = _
  rw [Equiv.sum_comp (labelEquiv a ha) (fun k=>Complex.exp (((labelValue β a k*t:ℝ):ℂ)*Complex.I))]
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [labelValue,Fintype.sum_prod_type,Fintype.sum_bool,ite_true,Bool.false_eq_true,if_false,
    zero_mul,ofReal_zero,Complex.exp_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,neg_mul]
  have hp (i : I) : ((a i:ℂ)*Complex.exp (((β i*t:ℝ):ℂ)*Complex.I)+
      (a i:ℂ)*Complex.exp (((-(β i*t):ℝ):ℂ)*Complex.I)) =
      (2*(a i:ℝ)*(timePhase β t i:ℂ).re:ℝ) := by
    rw [← mul_add,exp_pair]
    simp [timePhase,Circle.coe_exp]
    ring
  simp_rw [hp]
  have hz : (zeros a (Fintype.card F):ℝ) =
      (Fintype.card F:ℝ)+1-2*(∑ i,(a i:ℝ)) := by
    unfold zeros copies at * 
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [show ((zeros a (Fintype.card F):ℕ):ℂ)=(zeros a (Fintype.card F):ℝ) by norm_cast,hz]
  rw [← Complex.ofReal_sum,← Complex.ofReal_add]
  congr 1
  unfold WeightedPhaseThreshold.f
  have he : (∑ i,2*(a i:ℝ)*(timePhase β t i:ℂ).re) =
      2*∑ i,((a i:ℝ)*(timePhase β t i:ℂ).re) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  ring

#print axioms zero_direction
#print axioms sum_energy
#print axioms sum_phase
end PairedLabels
