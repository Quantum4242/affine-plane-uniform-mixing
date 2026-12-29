import PairedClassification

/-! Single exported theorem of the construction. It states existence of
a connected real (Hermitian with real entries) loopless weighted Hamiltonian
and the four physical mixing classifications. -/
noncomputable section
namespace PairedMaster
open Finset MeasureTheory
open scoped Matrix
variable {I F : Type} [Fintype I] [Field F] [Fintype F] [DecidableEq F]
local notation "V" => F × F
local notation "q" => (Fintype.card F:ℝ)

def M (H : Matrix V V ℂ) (t : ℝ) (i j : V) : ℝ :=
  ‖CyclePilotMatrix.evolution H t i j‖^2

theorem four_mixing_thresholds (β : I→ℝ) (hb : LinearIndependent ℚ β)
    (hd : 1<Fintype.card I) (a : I→ℕ) (hap : ∀ i,0<a i)
    (ha : 2*PairedLabels.copies a≤Fintype.card F) :
    ∃ H : Matrix V V ℂ,
      H.IsHermitian ∧
      (∀ i j,(H i j).im=0) ∧
      (∀ i,H i i=0) ∧
      (∀ x y,x≠y→H x y≠0∨∃ z,H x z≠0∧H z y≠0) ∧
      ((∃ t>0,∀ i j,M H t i j=1/q^2) ↔ q<4*∑ i,(a i:ℝ)) ∧
      ((∃ μ : Measure ℝ,IsProbabilityMeasure μ∧∀ i j,(∫ t,M H t i j ∂μ)=1/q^2)
        ↔ q<4*∑ i,(a i:ℝ)) ∧
      ((∀ ε>0,∃ t>0,∀ i j,|M H t i j-1/q^2|<ε) ↔ q≤4*∑ i,(a i:ℝ)) ∧
      ((∀ ε>0,∃ μ : Measure ℝ,IsProbabilityMeasure μ ∧
        ∀ i j,|(∫ t,M H t i j ∂μ)-1/q^2|<ε) ↔ q≤4*∑ i,(a i:ℝ)) := by
  have hq : 1<q := by
    exact_mod_cast (Fintype.one_lt_card_iff.mpr ⟨(0:F),1,zero_ne_one⟩)
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp hd
  have hβ : β i≠0 := hb.ne_zero i
  refine ⟨PairedHamiltonian.H β a ha,PairedHamiltonian.symmetry β a ha,?_,
    PairedHamiltonian.diagonal_zero β a ha,
    PairedHamiltonian.connected_two_hops β a ha i (hap i) hβ,?_,?_,?_,?_⟩
  · intro u v
    by_cases h : u=v
    · subst v
      rw [PairedHamiltonian.diagonal_zero,Complex.zero_im]
    · rw [PairedHamiltonian.offdiag _ _ _ _ _ h,Complex.ofReal_im]
  · exact PairedClassification.exact_global β a ha hq hb hd hap
  · exact PairedClassification.exact_borel β a ha hq hb hd hap
  · exact PairedClassification.approx_global β a ha hq hb hd hap
  · exact PairedClassification.approx_borel β a ha hq hb hd hap

#print axioms four_mixing_thresholds
end PairedMaster
