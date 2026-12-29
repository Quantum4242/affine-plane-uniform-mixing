import CyclePilotOrbitClosure

/-! Minimal density bridge for the affine paper.
The previous general exact-sign modules include unused algebraic and
transcendence machinery; this file extracts only unconditional tools. -/
noncomputable section
namespace AffineLateSign
open Set Finset CyclePilotPhaseCriterion CyclePilotOrbitClosure CyclePilotApproxCriterion
variable {I : Type} [Fintype I]

theorem legal_independent (β : I→ℝ) (hb : LinearIndependent ℚ β) (z : Phase (n:=I)) :
    legal β z := by
  classical
  intro w hw
  have hq : ∑ i ∈ Finset.univ,(w i:ℚ) • β i=0 := by
    simpa [Rat.smul_def] using hw
  have h0 (i : I) : w i=0 := by
    have hh := (linearIndependent_iff'.mp hb) Finset.univ (fun i=>(w i:ℚ)) hq i (mem_univ i)
    exact_mod_cast hh
  simp [h0]

theorem timePhase_continuous (β : I→ℝ) : Continuous (timePhase β) :=
  continuous_pi fun i=>Circle.exp.continuous.comp (continuous_const_mul _)

theorem late_sign (β : I → ℝ) (hβ : LinearIndependent ℚ β)
    (f : Phase (n := I) → ℝ) (hf : Continuous f)
    (y : Phase (n := I)) (hy : f y < 0) (B : ℝ) (hB : 0 ≤ B) :
    ∃ t : ℝ, B < t ∧ f (timePhase β t) < 0 := by
  have hc : y ∈ closure ((timePhase β) '' Ioi B) := by
    rw [legal_phase_closure β B hB]
    exact legal_independent β hβ y
  have hO : IsOpen {z : Phase (n := I) | f z < 0} :=
    isOpen_lt hf continuous_const
  have hne := (mem_closure_iff.mp hc) _ hO hy
  obtain ⟨_, hs, ⟨t, ht, rfl⟩⟩ := hne
  exact ⟨t, ht, hs⟩

#print axioms legal_independent
#print axioms late_sign
end AffineLateSign
