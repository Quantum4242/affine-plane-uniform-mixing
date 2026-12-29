import PairedLabels
import AffineApprox

/-! The constructed Hamiltonians are actual weighted adjacency matrices:
real symmetric, zero diagonal, with off-diagonal direction weights. -/
noncomputable section
namespace PairedHamiltonian
open Finset Complex PairedLabels AffineConcrete AffineProjectors AffinePhysical AffinePlaneGeometry
open scoped Matrix
variable {I F : Type} [Fintype I] [Field F] [Fintype F] [DecidableEq F]
local notation "V" => F × F
local notation "q" => (Fintype.card F:ℝ)

def H (β : I→ℝ) (a : I→ℕ) (ha : 2*copies a≤Fintype.card F) :=
  AffinePhysical.H resolution (energy β a ha)

theorem diagonal_zero (β : I→ℝ) (a : I→ℕ) (ha : 2*copies a≤Fintype.card F) (i : V) :
    H β a ha i i=0 := by
  unfold H AffinePhysical.H
  rw [Matrix.sum_apply]
  simp_rw [Matrix.smul_apply,smul_eq_mul,hd]
  rw [← sum_mul,← Complex.ofReal_sum,sum_energy,Complex.ofReal_zero,zero_mul]

theorem offdiag (β : I→ℝ) (a : I→ℕ) (ha : 2*copies a≤Fintype.card F) (i j : V) (hij : i≠j) :
    H β a ha i j = ((energy β a ha (direction i j))/q:ℝ) := by
  unfold H AffinePhysical.H
  rw [Matrix.sum_apply]
  simp_rw [Matrix.smul_apply,smul_eq_mul,ho _ _ _ hij,mul_sub,mul_ite,mul_zero]
  rw [sum_sub_distrib,Finset.sum_ite_eq' _ _ (fun l=>(energy β a ha l:ℂ)*(1/(q:ℂ))),
    ← sum_mul,← Complex.ofReal_sum,sum_energy,Complex.ofReal_zero,zero_mul,sub_zero]
  simp
  ring

theorem symmetry (β : I→ℝ) (a : I→ℕ) (ha : 2*copies a≤Fintype.card F) :
    (H β a ha).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases h : i=j
  · subst j
    rw [diagonal_zero,star_zero]
  · rw [offdiag _ _ _ _ _ h,offdiag _ _ _ _ _ (Ne.symm h)]
    have hd : direction i j=direction j i := by
      apply (direction_spec j i (Ne.symm h) _).mp
      exact ((direction_spec i j h _).mpr rfl).symm
    rw [hd]
    simp

theorem energy_present (β : I→ℝ) (a : I→ℕ) (ha : 2*copies a≤Fintype.card F)
    (hpos : ∀ i,0<a i) (i : I) :
    (∃ l,energy β a ha l=β i) ∧ (∃ l,energy β a ha l= -β i) := by
  constructor
  · refine ⟨(labelEquiv a ha).symm (Sum.inr ⟨i,(true,⟨0,hpos i⟩)⟩),?_⟩
    simp [energy,labelValue]
  · refine ⟨(labelEquiv a ha).symm (Sum.inr ⟨i,(false,⟨0,hpos i⟩)⟩),?_⟩
    simp [energy,labelValue]

theorem connected_two_hops (β : I→ℝ) (a : I→ℕ) (ha : 2*copies a≤Fintype.card F)
    (i : I) (hi : 0<a i) (hb : β i≠0) (x y : V) (hxy : x≠y) :
    H β a ha x y≠0 ∨ ∃ z : V,H β a ha x z≠0 ∧ H β a ha z y≠0 := by
  let lp := (labelEquiv a ha).symm (Sum.inr ⟨i,(true,⟨0,hi⟩)⟩)
  let lm := (labelEquiv a ha).symm (Sum.inr ⟨i,(false,⟨0,hi⟩)⟩)
  have hplus : energy β a ha lp=β i := by simp [lp,energy,labelValue]
  have hminus : energy β a ha lm= -β i := by simp [lm,energy,labelValue]
  have hne : lp≠lm := by
    intro he
    rw [he,hminus] at hplus
    exact hb (by linarith)
  obtain ⟨z,⟨hzx,hzy⟩,_⟩ := unique_intersection lp lm hne (line lp x) (line lm y)
  have hq : q≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hstep (u v : V) (l : Option F) (huv : u≠v)
      (hline : line l u=line l v) (hl : energy β a ha l≠0) : H β a ha u v≠0 := by
    rw [offdiag _ _ _ _ _ huv,← (direction_spec u v huv l).mp hline]
    exact_mod_cast div_ne_zero hl hq
  by_cases hx : x=z
  · subst z
    left
    apply hstep x y lm hxy hzy
    rw [hminus]
    exact neg_ne_zero.mpr hb
  by_cases hy : z=y
  · subst z
    left
    apply hstep x y lp hxy hzx.symm
    rw [hplus]
    exact hb
  · right
    refine ⟨z,hstep x z lp hx hzx.symm (by rw [hplus]; exact hb),?_⟩
    exact hstep z y lm hy hzy (by rw [hminus]; exact neg_ne_zero.mpr hb)

#print axioms connected_two_hops
#print axioms diagonal_zero
#print axioms offdiag
#print axioms symmetry
#print axioms energy_present
end PairedHamiltonian
