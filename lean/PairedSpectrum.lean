import PairedMaster

/-! Verification that the indexed energies are genuine spectral modes,
and the rational gap span has exactly the intended rank. -/
noncomputable section
namespace PairedSpectrum
open Finset PairedHamiltonian PairedLabels AffineProjectors AffineConcrete
open scoped Matrix
variable {I F : Type} [Fintype I] [Field F] [Fintype F] [DecidableEq F]
local notation "V" => F × F
local notation "q" => (Fintype.card F:ℝ)

theorem energy_span (β : I→ℝ) (a : I→ℕ) (ha : 2*copies a≤Fintype.card F) (hap : ∀ i,0<a i) :
    Submodule.span ℚ (Set.range (energy β a ha))=Submodule.span ℚ (Set.range β) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    unfold energy
    generalize labelEquiv a ha l = k
    rcases k with k|⟨i,s,j⟩
    · simp [labelValue]
    · cases s
      · simpa [labelValue] using (Submodule.neg_mem _ (Submodule.subset_span (Set.mem_range_self i)) :
          -β i∈Submodule.span ℚ (Set.range β))
      · simpa [labelValue] using (Submodule.subset_span (Set.mem_range_self i) :
          β i∈Submodule.span ℚ (Set.range β))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨l,hl⟩ := (energy_present β a ha hap i).1
    rw [← hl]
    exact Submodule.subset_span (Set.mem_range_self l)

theorem mode_nonzero (l : Option F) : resolution (some l)≠0 := by
  intro h
  have hh := congrArg (fun M : Matrix V V ℂ=>M (0,0) (0,0)) h
  rw [hd] at hh
  change ((q-1:ℝ):ℂ)/(q:ℂ)^2=0 at hh
  have hq : 1<q := by exact_mod_cast (Fintype.one_lt_card_iff.mpr ⟨(0:F),1,zero_ne_one⟩)
  exact (div_ne_zero (by exact_mod_cast (show q-1≠0 by linarith))
    (pow_ne_zero _ (by exact_mod_cast (show q≠0 by linarith)))) hh

theorem genuine_mode (β : I→ℝ) (a : I→ℕ) (ha : 2*copies a≤Fintype.card F) (l : Option F) :
    H β a ha * resolution (some l) = (energy β a ha l:ℂ) • resolution (some l) := by
  unfold H AffinePhysical.H
  rw [sum_mul]
  simp_rw [Matrix.smul_mul,resolution_orthogonal,Option.some.injEq,smul_ite,smul_zero]
  rw [Finset.sum_ite_eq' _ _]
  simp

theorem zero_mode (β : I→ℝ) (a : I→ℕ) (ha : 2*copies a≤Fintype.card F) :
    H β a ha * resolution none=0 := by
  unfold H AffinePhysical.H
  rw [sum_mul]
  simp_rw [Matrix.smul_mul,resolution_orthogonal,Option.some_ne_none,if_false,smul_zero]
  simp

theorem correct_rank (β : I→ℝ) (hb : LinearIndependent ℚ β) (a : I→ℕ)
    (ha : 2*copies a≤Fintype.card F) (hap : ∀ i,0<a i) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range (energy β a ha)))=Fintype.card I := by
  rw [energy_span β a ha hap]
  exact finrank_span_eq_card hb

theorem spectrum_iff (β : I→ℝ) (a : I→ℕ) (ha : 2*copies a≤Fintype.card F) (r : ℂ) :
    r ∈ spectrum ℂ (H β a ha) ↔ r=0 ∨ ∃ l,r=(energy β a ha l:ℂ) := by
  rw [spectrum.mem_iff]
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    let e := OrthogonalExp.resolutionHom (resolution (F:=F)) resolution_orthogonal resolution_complete
    let f : Option (Option F) → ℂ := fun l=>Option.elim l 0 (fun l=>(energy β a ha l:ℂ))
    have hf : e f=H β a ha := by
      change (∑ j,f j • resolution j)=H β a ha
      rw [Fintype.sum_option]
      simp [f,H,AffinePhysical.H]
    have hc : e (fun _=>r)=algebraMap ℂ (Matrix V V ℂ) r := by
      change (∑ j,r • resolution j)=_
      rw [← smul_sum,resolution_complete,Algebra.algebraMap_eq_smul_one]
    let u : Option (Option F)→ℂ := fun j=>r-f j
    have hu : ∀ j,u j≠0 := by
      intro j
      cases j with
      | none => simpa [u,f] using hn.1
      | some l => exact sub_ne_zero.mpr (hn.2 l)
    have hmap : e u=algebraMap ℂ (Matrix V V ℂ) r-H β a ha := by
      change e ((fun _=>r)-f)=_
      rw [map_sub,hc,hf]
    apply h
    apply IsUnit.of_mul_eq_one (e (fun j=>(u j)⁻¹))
    rw [← hmap,← map_mul]
    have he : u*(fun j=>(u j)⁻¹)=1 := by
      funext j
      change u j*(u j)⁻¹=1
      exact mul_inv_cancel₀ (hu j)
    rw [he,map_one]
  · intro h hunit
    rw [Algebra.algebraMap_eq_smul_one] at hunit
    rcases h with h|⟨l,h⟩
    · subst r
      have hz : ((0:ℂ) • (1:Matrix V V ℂ)-H β a ha)*resolution none=0 := by
        rw [sub_mul,Matrix.smul_mul,zero_smul,zero_sub,zero_mode,neg_zero]
      have he := hunit.mul_left_cancel (hz.trans (mul_zero _).symm)
      have hh := congrArg (fun M : Matrix V V ℂ=>M (0,0) (0,0)) he
      rw [h0] at hh
      change 1/(q:ℂ)^2=0 at hh
      exact (div_ne_zero one_ne_zero (pow_ne_zero _ (qne (F:=F)))) hh
    · subst r
      have hz : ((energy β a ha l:ℂ) • (1:Matrix V V ℂ)-H β a ha)*resolution (some l)=0 := by
        rw [sub_mul,Matrix.smul_mul,Matrix.one_mul,genuine_mode,sub_self]
      exact mode_nonzero l (hunit.mul_left_cancel (hz.trans (mul_zero _).symm))

#print axioms correct_rank
#print axioms spectrum_iff
#print axioms energy_span
#print axioms mode_nonzero
#print axioms genuine_mode
#print axioms zero_mode
end PairedSpectrum
