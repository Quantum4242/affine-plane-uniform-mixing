import CyclePilotMatrix
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Matrix.Normed

/-! A reusable direct projector exponential proof. No choice of
eigenvectors or diagonalization is needed for an orthogonal resolution. -/
noncomputable section
namespace OrthogonalExp
open Finset
open scoped Matrix Matrix.Norms.Operator
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [DecidableEq J]

def resolutionHom (P : J → Matrix n n ℂ)
    (hp : ∀ j k, P j*P k=if j=k then P j else 0)
    (hs : ∑ j,P j=1) : (J → ℂ) →+* Matrix n n ℂ where
  toFun f := ∑ j,f j • P j
  map_zero' := by simp
  map_one' := by simpa using hs
  map_add' f g := by simp [add_smul,sum_add_distrib]
  map_mul' f g := by
    simp only [Pi.mul_apply,sum_mul,mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    apply sum_congr rfl
    intro j _
    classical
    simp_rw [hp,smul_ite,smul_zero]
    simp [mul_comm]

theorem exp_resolution (P : J → Matrix n n ℂ)
    (hp : ∀ j k, P j*P k=if j=k then P j else 0)
    (hs : ∑ j,P j=1) (f : J → ℂ) :
    NormedSpace.exp (∑ j,f j • P j) = ∑ j,Complex.exp (f j) • P j := by
  let e := resolutionHom P hp hs
  have hc : Continuous e := by
    change Continuous (fun f : J → ℂ => ∑ j,f j • P j)
    exact continuous_finsetSum _ (fun j _ => (continuous_apply j).smul continuous_const)
  have he := NormedSpace.map_exp e hc f
  change (∑ j,(NormedSpace.exp f) j • P j)=NormedSpace.exp (∑ j,f j • P j) at he
  simpa only [Pi.exp_def,Complex.exp_eq_exp_ℂ] using he.symm

#print axioms resolutionHom
#print axioms exp_resolution
end OrthogonalExp
