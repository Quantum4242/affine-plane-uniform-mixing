import AffineConcrete

/-! Uniform approximation of the physical matrix via a small phase residual,
and its converse for arbitrary finite randomized observation laws. -/
noncomputable section
namespace AffineApprox
open Finset Complex AffinePhysical AffineConcrete AffineProjectors AffinePlaneGeometry
open scoped Matrix
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "V" => F × F
local notation "q" => (Fintype.card F:ℝ)

def prob (lam : Option F→ℝ) (t : ℝ) (i j : V) : ℝ :=
    ‖CyclePilotMatrix.evolution (AffinePhysical.H resolution lam) t i j‖^2

theorem reference_neighbor (i : V) (l : Option F) :
    ∃ j : V,i≠j ∧ direction i j=l := by
  have hex : ∃ j : V,i≠j ∧ line l i=line l j := by
    cases l with
    | none => refine ⟨(i.1,i.2+1),?_,rfl⟩
              intro hh
              have hi := congrArg Prod.snd hh
              dsimp at hi
              exact one_ne_zero (by linear_combination -hi)
    | some s =>
      refine ⟨(i.1+1,i.2+s),?_,?_⟩
      · intro hh
        have hi := congrArg Prod.fst hh
        dsimp at hi
        exact one_ne_zero (by linear_combination -hi)
      · simp [line,mul_add]
  obtain ⟨j,hij,he⟩ := hex
  exact ⟨j,hij,((direction_spec i j hij l).mp he).symm⟩

theorem reference_witness (hq : 1<q) (lam : Option F→ℝ) (i j : V)
    (hij : i≠j) (hz : lam (direction i j)=0) (t : ℝ) :
    prob lam t i i+(q-1)*prob lam t i j =
      1/q+(q-1)/q^3*‖1-phaseSum lam t‖^2 :=
  AffineWitness.physical_witness resolution lam resolution_orthogonal resolution_complete
    q hq direction h0 hd ho t i j hij hz

theorem instant_iff (hq : 1<q) (lam : Option F→ℝ) (i : V)
    (l : Option F) (hz : lam l=0) (t : ℝ) :
    (∀ j,prob lam t i j=1/q^2) ↔ phaseSum lam t=1 := by
  obtain ⟨j,hij,hj⟩ := reference_neighbor i l
  exact AffinePhysical.local_iff_sum resolution lam resolution_orthogonal resolution_complete
    q hq direction h0 hd ho t i j hij (by rw [hj,hz])

theorem norm_clock (lam : Option F→ℝ) (t : ℝ) (l : Option F) : ‖clock lam t l‖=1 := by
  simp [clock,Complex.norm_exp,Complex.mul_re]

theorem norm_approx (hq : 1<q) (lam : Option F→ℝ) (t : ℝ) (i j : V) :
    |‖CyclePilotMatrix.evolution (AffinePhysical.H resolution lam) t i j‖-1/q|
        ≤ ‖1-phaseSum lam t‖/q := by
  have hq' : 0<q := by linarith
  let C := 1-phaseSum lam t
  have hqnorm : ‖(q:ℂ)‖=q := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq']
  have hqnorm2 : ‖(q:ℂ)^2‖=q^2 := by rw [norm_pow,hqnorm]
  by_cases hij : i=j
  · subst j
    rw [diagonal_readout resolution lam resolution_orthogonal resolution_complete q hq' h0 hd]
    have hread : 1+((q-1:ℝ):ℂ)*phaseSum lam t=(q:ℂ)-((q-1:ℝ):ℂ)*C := by dsimp [C]; push_cast; ring
    rw [hread,norm_div,hqnorm2]
    have h := abs_norm_sub_norm_le ((q:ℂ)-((q-1:ℝ):ℂ)*C) (q:ℂ)
    rw [hqnorm,show (q:ℂ)-((q-1:ℝ):ℂ)*C-(q:ℂ)=-(((q-1:ℝ):ℂ)*C) by ring,
      norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<q-1)] at h
    rw [show ‖(q:ℂ)-((q-1:ℝ):ℂ)*C‖/q^2-1/q =
        (‖(q:ℂ)-((q-1:ℝ):ℂ)*C‖-q)/q^2 by field_simp [hq'.ne']]
    rw [abs_div,abs_of_pos (sq_pos_of_pos hq')]
    change _ ≤ ‖C‖/q
    apply (div_le_iff₀ (sq_pos_of_pos hq')).mpr
    have hh : ‖C‖/q*q^2 = q*‖C‖ := by field_simp [hq'.ne']
    rw [hh]
    linarith [norm_nonneg C]
  · rw [offdiag_readout resolution lam resolution_orthogonal resolution_complete q hq' direction h0 ho _ _ _ hij]
    change |‖(C+(q:ℂ)*clock lam t (direction i j))/(q:ℂ)^2‖-1/q|≤‖C‖/q
    rw [norm_div,hqnorm2]
    have h := abs_norm_sub_norm_le (C+(q:ℂ)*clock lam t (direction i j)) ((q:ℂ)*clock lam t (direction i j))
    rw [norm_mul,hqnorm,norm_clock,mul_one,add_sub_cancel_right] at h
    rw [show ‖C+(q:ℂ)*clock lam t (direction i j)‖/q^2-1/q =
        (‖C+(q:ℂ)*clock lam t (direction i j)‖-q)/q^2 by field_simp [hq'.ne']]
    rw [abs_div,abs_of_pos (sq_pos_of_pos hq')]
    apply (div_le_iff₀ (sq_pos_of_pos hq')).mpr
    have hh : ‖C‖/q*q^2 = q*‖C‖ := by field_simp [hq'.ne']
    rw [hh]
    nlinarith [norm_nonneg C]

theorem prob_approx (hq : 1<q) (lam : Option F→ℝ) (t : ℝ) (i j : V)
    (hsmall : ‖1-phaseSum lam t‖<1) :
    |prob lam t i j-1/q^2|≤3*‖1-phaseSum lam t‖/q^2 := by
  let x := ‖CyclePilotMatrix.evolution (AffinePhysical.H resolution lam) t i j‖
  let d := ‖1-phaseSum lam t‖
  have hq' : 0<q := by linarith
  have ha : |x-1/q|≤d/q := norm_approx hq lam t i j
  have hx : 0≤x := norm_nonneg _
  have hd : 0≤d := norm_nonneg _
  have hy : 0<1/q := one_div_pos.mpr hq'
  have hxs : x+1/q≤3/q := by
    have he := (abs_le.mp ha).2
    change d<1 at hsmall
    have hh := (div_lt_div_iff_of_pos_right hq').mpr hsmall
    rw [show (3:ℝ)/q=1/q+1/q+1/q by ring]
    linarith
  change |x^2-1/q^2|≤3*d/q^2
  rw [show x^2-1/q^2=(x-1/q)*(x+1/q) by ring,abs_mul,abs_of_nonneg (show 0≤x+1/q by linarith)]
  calc
    _≤(d/q)*(3/q) := mul_le_mul ha hxs (by linarith) (div_nonneg hd hq'.le)
    _=3*d/q^2 := by ring

#print axioms instant_iff
#print axioms reference_witness
#print axioms prob_approx
end AffineApprox
