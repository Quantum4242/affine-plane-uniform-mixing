import AffinePhysical

/-! General conserved-support certificate for probability mixing.
A normalized block eigenstate fixes the sum of the phase-corrected
amplitudes over its support. The squared residual is an exact witness. -/
noncomputable section
namespace SaturatedSupport
open Finset Complex
variable {ι : Type} [DecidableEq ι]

theorem variance_identity (B : Finset ι) (hB : B.Nonempty)
    (v : ι → ℂ) (hs : ∑ j ∈ B,v j=1) :
    (∑ j ∈ B,‖v j‖^2) - 1/(B.card:ℝ) =
      ∑ j ∈ B,‖v j-(1/(B.card:ℝ):ℝ)‖^2 := by
  let b : ℝ := B.card
  have hb : 0<b := by dsimp [b]; exact_mod_cast Finset.card_pos.mpr hB
  have hre : ∑ j ∈ B,(v j).re=1 := by
    have hh := congrArg Complex.re hs
    rw [show (∑ j ∈ B,v j).re = ∑ j ∈ B,(v j).re from
      map_sum Complex.reAddGroupHom _ _] at hh
    exact hh
  have he (j : ι) : ‖v j-(1/b:ℝ)‖^2 =
      ‖v j‖^2-2*(1/b)*(v j).re+(1/b)^2 := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
    ring
  change _-1/b=∑ j ∈ B,‖v j-(1/b:ℝ)‖^2
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,hre]
  simp only [sum_const,nsmul_eq_mul]
  change _ = _ - 2*(1/b)*1+b*(1/b)^2
  field_simp [hb.ne']
  ring

theorem lower_bound (B : Finset ι) (hB : B.Nonempty) (v : ι → ℂ)
    (hs : ∑ j ∈ B,v j=1) :
    1/(B.card:ℝ) ≤ ∑ j ∈ B,‖v j‖^2 := by
  have h := variance_identity B hB v hs
  have hn : 0≤∑ j ∈ B,‖v j-(1/(B.card:ℝ):ℝ)‖^2 :=
    sum_nonneg (fun _ _=>sq_nonneg _)
  linarith

theorem equal_iff (B : Finset ι) (hB : B.Nonempty) (v : ι → ℂ)
    (hs : ∑ j ∈ B,v j=1) :
    (∑ j ∈ B,‖v j‖^2)=1/(B.card:ℝ) ↔
      ∀ j ∈ B,v j=(1/(B.card:ℝ):ℝ) := by
  have h := variance_identity B hB v hs
  constructor
  · intro he j hj
    rw [he,sub_self] at h
    have hle := Finset.single_le_sum (f:=fun i=>‖v i-(1/(B.card:ℝ):ℝ)‖^2)
      (fun _ _=>sq_nonneg _) hj
    rw [← h] at hle
    have hn : ‖v j-(1/(B.card:ℝ):ℝ)‖=0 := by nlinarith [norm_nonneg (v j-(1/(B.card:ℝ):ℝ))]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  · intro he
    have hz : (∑ j ∈ B,‖v j-(1/(B.card:ℝ):ℝ)‖^2)=0 := by
      apply sum_eq_zero
      intro j hj
      simp [he j hj]
    rw [hz] at h
    linarith

theorem finite_ensemble {T : Type} [Fintype T]
    (B : Finset ι) (hB : B.Nonempty) (v : T → ι → ℂ)
    (hs : ∀ t,∑ j ∈ B,v t j=1) (p : T → ℝ)
    (hp : ∀ t,0≤p t) (hp1 : ∑ t,p t=1) :
    (∑ t,p t*(∑ j ∈ B,‖v t j‖^2))=1/(B.card:ℝ) ↔
    ∀ t,0<p t → ∀ j ∈ B,v t j=(1/(B.card:ℝ):ℝ) := by
  classical
  let D (t : T) : ℝ := (∑ j ∈ B,‖v t j‖^2)-1/(B.card:ℝ)
  have hD (t : T) : 0≤D t := sub_nonneg.mpr (lower_bound B hB (v t) (hs t))
  have hsum : (∑ t,p t*D t)=
      (∑ t,p t*(∑ j ∈ B,‖v t j‖^2))-1/(B.card:ℝ) := by
    simp_rw [D,mul_sub]
    rw [sum_sub_distrib,← sum_mul,hp1,one_mul]
  constructor
  · intro h t ht
    have hz : (∑ t,p t*D t)=0 := by rw [hsum,h,sub_self]
    have hdot := Finset.single_le_sum (f:=fun t=>p t*D t)
      (fun j _=>mul_nonneg (hp j) (hD j)) (Finset.mem_univ t)
    rw [hz] at hdot
    have hh := le_antisymm hdot (mul_nonneg (hp t) (hD t))
    have hdt := (mul_eq_zero.mp hh).resolve_left ht.ne'
    exact (equal_iff B hB (v t) (hs t)).mp (sub_eq_zero.mp hdt)
  · intro h
    have hz : (∑ t,p t*D t)=0 := by
      apply sum_eq_zero
      intro t _
      by_cases ht : p t=0
      · simp [ht]
      · have hdt := (equal_iff B hB (v t) (hs t)).mpr
          (h t (lt_of_le_of_ne (hp t) (Ne.symm ht)))
        have hh : D t=0 := sub_eq_zero.mpr hdt
        simp [hh]
    rw [hsum] at hz
    exact sub_eq_zero.mp hz

#print axioms finite_ensemble
#print axioms variance_identity
#print axioms lower_bound
#print axioms equal_iff
end SaturatedSupport
