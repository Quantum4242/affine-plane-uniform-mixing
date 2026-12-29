import OrthogonalExp
import AffineClockAlgebra

/-! Physical matrix-exponential readout for an orthogonal affine-plane
resolution, stated on arbitrary finite coordinate and direction types.
The combinatorial construction supplies the orthogonality, completeness
and entry formulas; no assumption about a diagonalizing eigenbasis. -/
noncomputable section
namespace AffinePhysical
open Finset Complex
open scoped Matrix
variable {n L : Type} [Fintype n] [DecidableEq n] [Fintype L] [DecidableEq L]

def clock (lam : L → ℝ) (t : ℝ) (l : L) : ℂ := Complex.exp (((lam l*t:ℝ):ℂ)*Complex.I)
def phaseSum (lam : L → ℝ) (t : ℝ) : ℂ := ∑ l,clock lam t l

def H (P : Option L → Matrix n n ℂ) (lam : L → ℝ) : Matrix n n ℂ :=
  ∑ l, (lam l:ℂ) • P (some l)

theorem evolve (P : Option L → Matrix n n ℂ) (lam : L → ℝ)
    (hp : ∀ j k, P j*P k=if j=k then P j else 0)
    (hs : ∑ j,P j=1) (t : ℝ) :
    CyclePilotMatrix.evolution (H P lam) t =
      P none + ∑ l,clock lam t l • P (some l) := by
  let f : Option L → ℂ := fun l => Option.elim l 0 (fun l=>((lam l*t:ℝ):ℂ)*Complex.I)
  have hx := OrthogonalExp.exp_resolution P hp hs f
  unfold CyclePilotMatrix.evolution H
  rw [show ((Complex.I*(t:ℂ)) • (∑ l,(lam l:ℂ) • P (some l))) = ∑ j,f j • P j by
    rw [Fintype.sum_option]
    simp only [f,Option.elim,zero_smul,zero_add,smul_sum,smul_smul,Complex.ofReal_mul]
    apply sum_congr rfl
    intro l _
    congr 1; ring]
  rw [hx,Fintype.sum_option]
  simp [f,clock]

theorem scaled_norm (q : ℝ) (hq : 0<q) (z : ℂ) :
    ‖z/(q:ℂ)^2‖^2=1/q^2 ↔ ‖z‖^2=q^2 := by
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq,div_pow]
  have hq' : q≠0 := hq.ne'
  constructor
  · intro h
    field_simp [hq'] at h
    nlinarith
  · intro h
    rw [h]
    field_simp [hq']

theorem diagonal_readout (P : Option L → Matrix n n ℂ) (lam : L → ℝ)
    (hp : ∀ j k, P j*P k=if j=k then P j else 0) (hs : ∑ j,P j=1)
    (q : ℝ) (hq : 0<q)
    (h0 : ∀ i j, P none i j=1/(q:ℂ)^2)
    (hd : ∀ l i, P (some l) i i=((q-1:ℝ):ℂ)/(q:ℂ)^2)
    (t : ℝ) (i : n) :
    CyclePilotMatrix.evolution (H P lam) t i i =
        (1+((q-1:ℝ):ℂ)*phaseSum lam t)/(q:ℂ)^2 := by
  rw [evolve P lam hp hs t,Matrix.add_apply,Matrix.sum_apply,h0]
  simp_rw [Matrix.smul_apply,hd,smul_eq_mul]
  have he : ∑ l, clock lam t l * (((q-1:ℝ):ℂ)/(q:ℂ)^2) =
      phaseSum lam t * (((q-1:ℝ):ℂ)/(q:ℂ)^2) := by rw [phaseSum,sum_mul]
  rw [he]; ring

theorem offdiag_readout (P : Option L → Matrix n n ℂ) (lam : L → ℝ)
    (hp : ∀ j k, P j*P k=if j=k then P j else 0) (hs : ∑ j,P j=1)
    (q : ℝ) (hq : 0<q) (cls : n → n → L)
    (h0 : ∀ i j, P none i j=1/(q:ℂ)^2)
    (ho : ∀ l i j, i≠j → P (some l) i j=
      (if l=cls i j then 1/(q:ℂ) else 0)-1/(q:ℂ)^2)
    (t : ℝ) (i j : n) (hij : i≠j) :
    CyclePilotMatrix.evolution (H P lam) t i j =
      (1-phaseSum lam t+(q:ℂ)*clock lam t (cls i j))/(q:ℂ)^2 := by
  rw [evolve P lam hp hs t,Matrix.add_apply,Matrix.sum_apply,h0]
  simp_rw [Matrix.smul_apply,ho _ _ _ hij,smul_eq_mul,mul_sub]
  rw [sum_sub_distrib,show ∑ l,clock lam t l*(1/(q:ℂ)^2)=phaseSum lam t*(1/(q:ℂ)^2) by
    rw [phaseSum,sum_mul]]
  simp_rw [mul_ite,mul_zero]
  rw [Finset.sum_ite_eq' _ _ fun l=>clock lam t l*(1/(q:ℂ))]
  simp only [mem_univ,if_true]
  field_simp [show (q:ℂ)≠0 by exact_mod_cast hq.ne']
  <;> ring

theorem local_iff_sum (P : Option L → Matrix n n ℂ) (lam : L → ℝ)
    (hp : ∀ j k, P j*P k=if j=k then P j else 0) (hs : ∑ j,P j=1)
    (q : ℝ) (hq : 1<q) (cls : n → n → L)
    (h0 : ∀ i j, P none i j=1/(q:ℂ)^2)
    (hd : ∀ l i, P (some l) i i=((q-1:ℝ):ℂ)/(q:ℂ)^2)
    (ho : ∀ l i j, i≠j → P (some l) i j=
      (if l=cls i j then 1/(q:ℂ) else 0)-1/(q:ℂ)^2)
    (t : ℝ) (i j : n) (hij : i≠j) (hz : lam (cls i j)=0) :
    (∀ v, ‖CyclePilotMatrix.evolution (H P lam) t i v‖^2=1/q^2) ↔ phaseSum lam t=1 := by
  have hq' : 0<q := by linarith
  constructor
  · intro h
    have hret := h i
    have hend := h j
    rw [diagonal_readout P lam hp hs q hq' h0 hd] at hret
    rw [offdiag_readout P lam hp hs q hq' cls h0 ho _ _ _ hij] at hend
    have hr := (scaled_norm q hq' _).mp hret
    have he := (scaled_norm q hq' _).mp hend
    have hc : clock lam t (cls i j)=1 := by simp [clock,hz]
    rw [hc,mul_one] at he
    have Czero := AffineClockAlgebra.two_entries q hq (1-phaseSum lam t)
      (by convert he using 1 <;> ring)
      (by convert hr using 1 <;> push_cast <;> ring)
    linear_combination -Czero
  · intro h v
    by_cases hvi : i=v
    · subst v
      rw [diagonal_readout P lam hp hs q hq' h0 hd]
      apply (scaled_norm q hq' _).mpr
      rw [h]
      have he : (1:ℂ)+((q-1:ℝ):ℂ)*1=(q:ℂ) := by push_cast; ring
      rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq']
    · rw [offdiag_readout P lam hp hs q hq' cls h0 ho _ _ _ hvi]
      apply (scaled_norm q hq' _).mpr
      rw [h,sub_self,zero_add,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq']
      have hclock : ‖clock lam t (cls i v)‖=1 := by
        unfold clock
        rw [Complex.norm_exp]
        simp [Complex.mul_re]
      rw [hclock,mul_one]

#print axioms evolve
#print axioms diagonal_readout
#print axioms offdiag_readout
#print axioms local_iff_sum
end AffinePhysical
