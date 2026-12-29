import AffinePhysical

/-! A phase classification independent of any zero-energy direction.
If all affine off-diagonal entries have uniform modulus, either S=1
or two conjugate phase values occur with balanced multiplicity. -/
noncomputable section
namespace AffinePhaseClassification
open Finset Complex
variable {L : Type} [Fintype L]

theorem chord (q : ℝ) (hq : 0<q) (C w : ℂ)
    (hw : ‖w‖=1) (h : ‖C+(q:ℂ)*w‖^2=q^2) :
    2*q*(C.re*w.re+C.im*w.im) = -(C.re^2+C.im^2) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at h
  have hw' : w.re^2+w.im^2=1 := by
    have hh := Complex.normSq_eq_norm_sq w
    rw [hw,Complex.normSq_apply] at hh
    nlinarith
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add] at h
  linear_combination h-q^2*hw'

theorem balanced_weight (q x y : ℝ) (k : ℤ) (hq : 2<q)
    (hx : x<0) (hunit : x^2+y^2=1)
    (heq : (q-1)^2*x^2+(k:ℝ)^2*y^2=1) :
    k=0 ∧ x= -1/(q-1) := by
  have hk : k=0 := by
    by_contra hne
    have hki : 1≤k^2 := by
      have hh : k≤-1 ∨ 1≤k := by omega
      rcases hh with h|h <;> nlinarith
    have hkreal : 1≤(k:ℝ)^2 := by exact_mod_cast hki
    have hq' : 0<(q-1)^2-1 := by nlinarith
    have hx' : 0<x^2 := sq_pos_of_neg hx
    have hpos := mul_pos hq' hx'
    have hy := mul_nonneg (sub_nonneg.mpr hkreal) (sq_nonneg y)
    nlinarith
  refine ⟨hk,?_⟩
  subst k
  simp at heq
  have hprod : ((q-1)*x+1)*((q-1)*x-1)=0 := by nlinarith
  rcases mul_eq_zero.mp hprod with h|h
  · apply (eq_div_iff (by linarith : q-1≠0)).2
    linarith
  · have hh := mul_neg_of_pos_of_neg (by linarith : 0<q-1) hx
    linarith

theorem sum_rotated (q rho : ℝ) (hq : 2<q) (hrho : 0<rho)
    (v : L → ℂ) (hcard : (Fintype.card L:ℝ)=q+1)
    (hv : ∀ l, ‖v l‖=1) (hreal : ∀ l, (v l).re= -rho/(2*q))
    (hs : ‖(rho:ℂ)+∑ l,v l‖=1) :
    rho=2*q/(q-1) ∧ (∑ l,(v l).im)=0 := by
  classical
  let x := -rho/(2*q)
  have hx : x<0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hu (l : L) : x^2+(v l).im^2=1 := by
    have h := Complex.normSq_eq_norm_sq (v l)
    rw [hv l,Complex.normSq_apply,hreal l] at h
    simpa [x,pow_two] using h
  have hcardpos : 0<Fintype.card L := by
    by_contra h
    have hh : Fintype.card L=0 := by omega
    simp [hh] at hcard
    linarith
  let l := Classical.choice (Fintype.card_pos_iff.mp hcardpos)
  let y := (v l).im
  have hunit : x^2+y^2=1 := hu l
  let s : L → ℤ := fun j => if (v j).im=y then 1 else -1
  have him (j : L) : (v j).im=(s j:ℝ)*y := by
    have he : ((v j).im-y)*((v j).im+y)=0 := by nlinarith [hu j,hunit]
    by_cases hh : (v j).im=y
    · simp [s,hh]
    · have hh' : (v j).im=-y := by
        rcases mul_eq_zero.mp he with he|he
        · exact (hh (sub_eq_zero.mp he)).elim
        · linarith
      simp [s,hh,hh']
  let k : ℤ := ∑ j,s j
  have hisum : (∑ j,(v j).im)=(k:ℝ)*y := by
    simp_rw [him]
    rw [← sum_mul]
    simp [k]
  have hr : (∑ j,(v j).re)=(q+1)*x := by
    simp_rw [show ∀ j,(v j).re=x from hreal]
    simp [hcard]
  have hnorm := Complex.normSq_eq_norm_sq ((rho:ℂ)+∑ j,v j)
  rw [hs,Complex.normSq_apply] at hnorm
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_add] at hnorm
  have hr1 : (∑ j,v j).re=∑ j,(v j).re := map_sum Complex.reAddGroupHom _ _
  have hi1 : (∑ j,v j).im=∑ j,(v j).im := map_sum Complex.imAddGroupHom _ _
  rw [hr1,hi1] at hnorm
  rw [hr,hisum] at hnorm
  have hxr : rho= -2*q*x := by
    dsimp [x]
    field_simp [show q≠0 by linarith]
  have hrel : (q-1)^2*x^2+(k:ℝ)^2*y^2=1 := by
    rw [hxr] at hnorm
    linear_combination hnorm
  obtain ⟨hk,hxx⟩ := balanced_weight q x y k hq hx hunit hrel
  constructor
  · rw [hxr,hxx]; ring
  · rw [hisum,hk]; simp

theorem offdiag_dichotomy (q : ℝ) (hq : 2<q)
    (w : L → ℂ) (hcard : (Fintype.card L:ℝ)=q+1)
    (hw : ∀ l, ‖w l‖=1)
    (h : ∀ l, ‖1-(∑ j,w j)+(q:ℂ)*w l‖^2=q^2) :
    (∑ j,w j)=1 ∨ ((∀ l,(w l).re= -1/(q-1)) ∧ (∑ l,(w l).im)=0) := by
  classical
  let C : ℂ := 1-∑ j,w j
  by_cases hC : C=0
  · left; exact (sub_eq_zero.mp hC).symm
  right
  let rho := ‖C‖
  have hrho : 0<rho := norm_pos_iff.mpr hC
  have hq' : 0<q := by linarith
  let u : ℂ := ⟨C.re/rho,-C.im/rho⟩
  let v : L → ℂ := fun j=>u*w j
  have hCnorm : C.re*C.re+C.im*C.im=rho^2 := by
    exact Complex.normSq_eq_norm_sq C
  have huC : u*C=(rho:ℂ) := by
    apply Complex.ext
    · change C.re/rho*C.re-(-C.im/rho)*C.im=rho
      field_simp [hrho.ne']
      linarith [hCnorm]
    · change C.re/rho*C.im+(-C.im/rho)*C.re=0
      ring
  have hu : ‖u‖=1 := by
    have hh := congrArg norm huC
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hrho] at hh
    change ‖u‖*rho=rho at hh
    nlinarith
  have hv (l : L) : ‖v l‖=1 := by simp [v,norm_mul,hu,hw l]
  have hreal (l : L) : (v l).re= -rho/(2*q) := by
    have hh := chord q hq' C (w l) (hw l) (h l)
    change C.re/rho*(w l).re-(-C.im/rho)*(w l).im = _
    field_simp [hrho.ne',hq'.ne']
    nlinarith
  have huSum : u=(rho:ℂ)+∑ j,v j := by
    have hh : u*(1-∑ j,w j)=(rho:ℂ) := huC
    simp only [mul_sub,mul_one,mul_sum] at hh
    change u=(rho:ℂ)+∑ j,u*w j
    linear_combination hh
  have hs : ‖(rho:ℂ)+∑ j,v j‖=1 := by rw [← huSum,hu]
  obtain ⟨hr,hi⟩ := sum_rotated q rho hq hrho v hcard hv hreal hs
  have hre : (∑ j,v j).re=(q+1)*(-rho/(2*q)) := by
    rw [show (∑ j,v j).re=∑ j,(v j).re from map_sum Complex.reAddGroupHom _ _]
    simp_rw [hreal]
    simp [hcard]
  have him : (∑ j,v j).im=0 := by
    rw [show (∑ j,v j).im=∑ j,(v j).im from map_sum Complex.imAddGroupHom _ _,hi]
  have hu1 : u=1 := by
    apply Complex.ext
    · rw [huSum,Complex.add_re,Complex.ofReal_re,hre,Complex.one_re,hr]
      field_simp [show q≠0 by linarith,show q-1≠0 by linarith]
      <;> ring
    · rw [huSum,Complex.add_im,Complex.ofReal_im,him,zero_add,Complex.one_im]
  have hvw (j : L) : v j=w j := by simp [v,hu1]
  constructor
  · intro j
    rw [← hvw j,hreal j,hr]
    field_simp [show q≠0 by linarith,show q-1≠0 by linarith]
    <;> ring
  · simpa only [hvw] using hi

theorem phase_dichotomy_iff (q : ℝ) (hq : 2<q)
    (w : L → ℂ) (hcard : (Fintype.card L:ℝ)=q+1)
    (hw : ∀ l, ‖w l‖=1) :
    (∀ l, ‖1-(∑ j,w j)+(q:ℂ)*w l‖^2=q^2) ↔
    (∑ j,w j)=1 ∨ ((∀ l,(w l).re= -1/(q-1)) ∧ (∑ l,(w l).im)=0) := by
  constructor
  · exact offdiag_dichotomy q hq w hcard hw
  · intro h l
    have hq' : 0<q := by linarith
    rcases h with h|⟨hr,hi⟩
    · rw [h,sub_self,zero_add,norm_mul,hw l,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq']
    · have hsum : (∑ j,w j)=(-(q+1)/(q-1):ℝ) := by
        apply Complex.ext
        · rw [show (∑ j,w j).re=∑ j,(w j).re from map_sum Complex.reAddGroupHom _ _]
          simp_rw [hr]
          rw [Complex.ofReal_re]
          simp [hcard]
          ring
        · rw [show (∑ j,w j).im=∑ j,(w j).im from map_sum Complex.imAddGroupHom _ _,hi,Complex.ofReal_im]
      have hc : 1-(∑ j,w j)=(2*q/(q-1):ℝ) := by
        rw [hsum]
        have hh : (1:ℝ)- (-(q+1)/(q-1))=2*q/(q-1) := by
          field_simp [show q-1≠0 by linarith]
          ring
        exact_mod_cast hh
      rw [hc,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      have hh := Complex.normSq_eq_norm_sq (w l)
      rw [hw l,Complex.normSq_apply] at hh
      simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add] 
      have he : 2*q/(q-1)+q*(w l).re= -q*(w l).re := by
        rw [hr]; ring
      rw [he]
      nlinarith [congrArg (fun x : ℝ=>q^2*x) hh]

#print axioms phase_dichotomy_iff
#print axioms offdiag_dichotomy
#print axioms chord
#print axioms sum_rotated
#print axioms balanced_weight
end AffinePhaseClassification
