import CyclePilotQuadraticRank
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import CyclePilotMatrix

/-! Core affine-plane nonlinear IUM mechanism: two probability entries
force the phase sum; separable quadratics certify nonlinear factors. -/
noncomputable section
namespace AffineClockAlgebra
open Complex Polynomial CyclePilotQuadraticRank
theorem two_entries (q : ℝ) (hq : 1<q) (C : ℂ)
    (h₁ : ‖(q:ℂ)+C‖^2=q^2)
    (h₂ : ‖(q:ℂ)-((q-1:ℝ):ℂ)*C‖^2=q^2) : C=0 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at h₁ h₂
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,zero_add,add_zero,zero_sub] at h₁ h₂
  have h : q*(q-1)*(C.re^2+C.im^2)=0 := by
    linear_combination h₂+(q-1)*h₁
  have hq0 : q*(q-1)≠0 := mul_ne_zero (by linarith) (by linarith)
  have hs := (mul_eq_zero.mp h).resolve_left hq0
  apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im] <;>
    nlinarith [sq_nonneg C.re,sq_nonneg C.im]

variable {F : Type} [Field F] [CharZero F]
def middle (c : F) : RatFunc F := RatFunc.C c + RatFunc.X + 1/RatFunc.X

theorem nonlinear_quadratic (c : F)
    (hminus : 4-(c-2)^2 ≠ 0) (hplus : 4-(c+2)^2 ≠ 0) :
    Irreducible (quad (1:RatFunc F) (middle c) 1) := by
  apply quad_irreducible_of_nonsquare one_ne_zero
  intro hs
  have hdiff : c-2 ≠ c+2 := by
    intro hz
    have hh : (4:F)=0 := by linear_combination -hz
    exact (by norm_num : (4:F)≠0) hh
  have hn := quad_product_nonsquare (a:=(1:F)) (c:=1) (b₁:=c-2) (b₂:=c+2)
    one_ne_zero one_ne_zero hdiff
    (by simpa using hminus) (by simpa using hplus)
  apply hn
  obtain ⟨v,hv⟩ := hs
  refine ⟨RatFunc.X*v,?_⟩
  have hprod : algebraMap F[X] (RatFunc F) (quad 1 (c-2) 1 * quad 1 (c+2) 1) =
      RatFunc.X^2 * (middle c^2-4*(1:RatFunc F)*1) := by
    simp only [quad,map_mul,map_add,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,
      map_sub,map_one,map_ofNat,middle]
    field_simp [RatFunc.X_ne_zero]
    <;> ring
  rw [hprod,hv]
  ring

-- For the equal-count d=2 family, c is a real number in (0,4).
theorem real_nonlinear (c : ℝ) (hc : 0<c) (hc4 : c<4) :
    Irreducible (quad (1:RatFunc ℝ) (middle c) 1) := by
  apply nonlinear_quadratic
  · intro h
    have hh : c*(4-c)=0 := by linear_combination h
    exact (mul_ne_zero (ne_of_gt hc) (by linarith)) hh
  · intro h
    have hh : -c*(c+4)=0 := by linear_combination h
    exact (mul_ne_zero (by linarith) (by linarith)) hh

#print axioms two_entries
#print axioms nonlinear_quadratic
#print axioms real_nonlinear
end AffineClockAlgebra
