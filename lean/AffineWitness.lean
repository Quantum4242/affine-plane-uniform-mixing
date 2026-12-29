import AffinePhysical

/-! Exact exposed-face witness for both instantaneous and random-time mixing
on a zero-gap direction. The positive-weight support theorem does not
require that the observation times be algebraic. -/
noncomputable section
namespace AffineWitness
open Finset Complex
open scoped Matrix
variable {n L : Type} [Fintype n] [DecidableEq n] [Fintype L] [DecidableEq L]

theorem two_entry_identity (q : ℝ) (C : ℂ) :
    ‖(q:ℂ)-((q-1:ℝ):ℂ)*C‖^2+(q-1)*‖(q:ℂ)+C‖^2 =
      q^3+q*(q-1)*‖C‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem physical_witness (P : Option L → Matrix n n ℂ) (lam : L → ℝ)
    (hp : ∀ j k, P j*P k=if j=k then P j else 0) (hs : ∑ j,P j=1)
    (q : ℝ) (hq : 1<q) (cls : n → n → L)
    (h0 : ∀ i j, P none i j=1/(q:ℂ)^2)
    (hd : ∀ l i, P (some l) i i=((q-1:ℝ):ℂ)/(q:ℂ)^2)
    (ho : ∀ l i j, i≠j → P (some l) i j=
      (if l=cls i j then 1/(q:ℂ) else 0)-1/(q:ℂ)^2)
    (t : ℝ) (i j : n) (hij : i≠j) (hz : lam (cls i j)=0) :
    ‖CyclePilotMatrix.evolution (AffinePhysical.H P lam) t i i‖^2+
      (q-1)*‖CyclePilotMatrix.evolution (AffinePhysical.H P lam) t i j‖^2 =
    1/q+(q-1)/q^3*‖1-AffinePhysical.phaseSum lam t‖^2 := by
  have hq' : 0<q := by linarith
  rw [AffinePhysical.diagonal_readout P lam hp hs q hq' h0 hd,
      AffinePhysical.offdiag_readout P lam hp hs q hq' cls h0 ho _ _ _ hij]
  have hc : AffinePhysical.clock lam t (cls i j)=1 := by simp [AffinePhysical.clock,hz]
  rw [hc,mul_one]
  let C := 1-AffinePhysical.phaseSum lam t
  have hdiag : 1+((q-1:ℝ):ℂ)*AffinePhysical.phaseSum lam t =
      (q:ℂ)-((q-1:ℝ):ℂ)*C := by dsimp [C]; push_cast; ring
  rw [hdiag,show 1-AffinePhysical.phaseSum lam t+(q:ℂ)= (q:ℂ)+C by dsimp [C]; ring]
  simp only [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq',div_pow]
  have hh := two_entry_identity q C
  change _ = 1/q+(q-1)/q^3*‖C‖^2
  rw [show (q^2)^2=q^4 by ring]
  rw [show ‖(q:ℂ)-((q-1:ℝ):ℂ)*C‖^2/q^4+
      (q-1)*(‖(q:ℂ)+C‖^2/q^4) =
      (‖(q:ℂ)-((q-1:ℝ):ℂ)*C‖^2+(q-1)*‖(q:ℂ)+C‖^2)/q^4 by ring,hh]
  field_simp [show q≠0 by linarith]

theorem finite_average_support {T : Type} [Fintype T] (p : T → ℝ)
    (hp : ∀ t,0≤p t) (C : T → ℂ) :
    (∑ t,p t*‖C t‖^2)=0 ↔ ∀ t,0<p t → C t=0 := by
  classical
  constructor
  · intro h t ht
    have hn (i : T) : 0≤p i*‖C i‖^2 := mul_nonneg (hp i) (sq_nonneg _)
    have ht' := Finset.single_le_sum (fun j _=>hn j) (Finset.mem_univ t)
    rw [h] at ht'
    have hz := le_antisymm ht' (hn t)
    exact norm_eq_zero.mp (by
      have hh := (mul_eq_zero.mp hz).resolve_left ht.ne'
      nlinarith [norm_nonneg (C t)])
  · intro h
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : p t=0
    · simp [ht]
    · have ht' : 0<p t := lt_of_le_of_ne (hp t) (Ne.symm ht)
      simp [h t ht']

theorem finite_random_mixing {T : Type} [Fintype T]
    (P : Option L → Matrix n n ℂ) (lam : L → ℝ)
    (hp : ∀ j k, P j*P k=if j=k then P j else 0) (hs : ∑ j,P j=1)
    (q : ℝ) (hq : 1<q) (cls : n → n → L)
    (h0 : ∀ i j, P none i j=1/(q:ℂ)^2)
    (hd : ∀ l i, P (some l) i i=((q-1:ℝ):ℂ)/(q:ℂ)^2)
    (ho : ∀ l i j, i≠j → P (some l) i j=
      (if l=cls i j then 1/(q:ℂ) else 0)-1/(q:ℂ)^2)
    (time : T → ℝ) (p : T → ℝ) (hpos : ∀ t,0≤p t) (hp1 : ∑ t,p t=1)
    (i j : n) (hij : i≠j) (hz : lam (cls i j)=0) :
    (∀ v, (∑ t,p t*‖CyclePilotMatrix.evolution (AffinePhysical.H P lam) (time t) i v‖^2)=1/q^2)
      ↔ ∀ t,0<p t → AffinePhysical.phaseSum lam (time t)=1 := by
  classical
  let M (t : T) (v : n) : ℝ :=
    ‖CyclePilotMatrix.evolution (AffinePhysical.H P lam) (time t) i v‖^2
  let C (t : T) : ℂ := 1-AffinePhysical.phaseSum lam (time t)
  have hw (t : T) : M t i+(q-1)*M t j=1/q+(q-1)/q^3*‖C t‖^2 :=
    physical_witness P lam hp hs q hq cls h0 hd ho (time t) i j hij hz
  change (∀ v,(∑ t,p t*M t v)=1/q^2) ↔ ∀ t,0<p t → _
  constructor
  · intro h
    have hsum : (∑ t,p t*(M t i+(q-1)*M t j)) =
          ∑ t,p t*(1/q+(q-1)/q^3*‖C t‖^2) := by
      apply sum_congr rfl
      intro t _
      rw [hw]
    have hl : (∑ t,p t*(M t i+(q-1)*M t j))=1/q := by
      simp_rw [mul_add,show ∀ t,p t*((q-1)*M t j)=(q-1)*(p t*M t j) by intro; ring]
      rw [sum_add_distrib,← mul_sum,h i,h j]
      field_simp [show q≠0 by linarith]
      ring
    have hr : (∑ t,p t*(1/q+(q-1)/q^3*‖C t‖^2)) =
        1/q+(q-1)/q^3*(∑ t,p t*‖C t‖^2) := by
      simp_rw [mul_add,show ∀ t,p t*((q-1)/q^3*‖C t‖^2)=(q-1)/q^3*(p t*‖C t‖^2) by intro; ring]
      rw [sum_add_distrib,← sum_mul,hp1,one_mul,← mul_sum]
    rw [hl,hr] at hsum
    have hmul : (q-1)/q^3*(∑ t,p t*‖C t‖^2)=0 := by linarith
    have hzero := (mul_eq_zero.mp hmul).resolve_left
      (div_ne_zero (by linarith) (pow_ne_zero _ (by linarith)))
    have hsup := (finite_average_support p hpos C).mp hzero
    intro t ht
    exact (sub_eq_zero.mp (hsup t ht)).symm
  · intro h v
    calc
      (∑ t,p t*M t v)=∑ t,p t*(1/q^2) := by
        apply sum_congr rfl
        intro t _
        by_cases ht : p t=0
        · simp [ht]
        · have hh := (AffinePhysical.local_iff_sum P lam hp hs q hq cls h0 hd ho (time t) i j hij hz).mpr
              (h t (lt_of_le_of_ne (hpos t) (Ne.symm ht))) v
          change M t v=1/q^2 at hh
          rw [hh]
      _=1/q^2 := by rw [← sum_mul,hp1,one_mul]

#print axioms finite_random_mixing
#print axioms two_entry_identity
#print axioms physical_witness
#print axioms finite_average_support
end AffineWitness
