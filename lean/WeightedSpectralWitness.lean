import SaturatedSupport

/-! A general weighted spectral witness. For an eigenvector v, rotate the
time-evolved entries by its coordinate phases and by the eigenphase. The
conserved weighted sum is the corresponding eigenvector coordinate.
Equality at the uniform target forces a pointwise phase constraint. -/
noncomputable section
namespace WeightedSpectralWitness
open Finset Complex
variable {ι : Type} [Fintype ι]

theorem weighted_variance (r : ι → ℝ) (w : ι → ℂ) (R c : ℝ)
    (hR : 0<R) (hr : ∑ j,r j=R)
    (hs : ∑ j,(r j:ℂ)*w j=(c:ℂ)) :
    (∑ j,r j*‖w j‖^2)-c^2/R =
      ∑ j,r j*‖w j-(c/R:ℝ)‖^2 := by
  have hre : ∑ j,r j*(w j).re=c := by
    have hh := congrArg Complex.re hs
    rw [show (∑ j,(r j:ℂ)*w j).re=∑ j,((r j:ℂ)*w j).re from
      map_sum Complex.reAddGroupHom _ _] at hh
    simpa [Complex.mul_re] using hh
  have he (j : ι) : r j*‖w j-(c/R:ℝ)‖^2 =
      r j*‖w j‖^2-(2*(c/R))*(r j*(w j).re)+r j*(c/R)^2 := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,hre,← sum_mul,hr]
  field_simp [hR.ne']
  <;> ring

theorem weighted_obstruction (r : ι → ℝ) (w : ι → ℂ) (R c : ℝ)
    (hR : 0<R) (hr : ∑ j,r j=R) (hn : ∀ j,0≤r j)
    (hs : ∑ j,(r j:ℂ)*w j=(c:ℂ)) :
    c^2/R≤∑ j,r j*‖w j‖^2 := by
  have h := weighted_variance r w R c hR hr hs
  have hnon : 0≤∑ j,r j*‖w j-(c/R:ℝ)‖^2 :=
    sum_nonneg (fun j _=>mul_nonneg (hn j) (sq_nonneg _))
  linarith

theorem weighted_saturation (r : ι → ℝ) (w : ι → ℂ) (R c : ℝ)
    (hR : 0<R) (hr : ∑ j,r j=R) (hn : ∀ j,0≤r j)
    (hs : ∑ j,(r j:ℂ)*w j=(c:ℂ)) :
    (∑ j,r j*‖w j‖^2)=c^2/R ↔ ∀ j,0<r j → w j=(c/R:ℝ) := by
  classical
  have h := weighted_variance r w R c hR hr hs
  constructor
  · intro he j hj
    rw [he,sub_self] at h
    have hle := Finset.single_le_sum (f:=fun i=>r i*‖w i-(c/R:ℝ)‖^2)
      (fun k _=>mul_nonneg (hn k) (sq_nonneg _)) (Finset.mem_univ j)
    rw [← h] at hle
    have hm := le_antisymm hle (mul_nonneg (hn j) (sq_nonneg _))
    have hz := (mul_eq_zero.mp hm).resolve_left hj.ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  · intro hh
    have hzero : (∑ j,r j*‖w j-(c/R:ℝ)‖^2)=0 := by
      apply sum_eq_zero
      intro j _
      by_cases hj : r j=0
      · simp [hj]
      · simp [hh j (lt_of_le_of_ne (hn j) (Ne.symm hj))]
    rw [hzero] at h
    exact sub_eq_zero.mp h

#print axioms weighted_variance
#print axioms weighted_obstruction
#print axioms weighted_saturation
end WeightedSpectralWitness
