import AffineProjectors
import AffineWitness
import AffinePhaseClassification

/-! Concrete affine-plane Hamiltonian. Bridges the finite-field construction
to actual matrix exponentiation and finite random-time mixing. -/
noncomputable section
namespace AffineConcrete
open Finset AffinePlaneGeometry AffineProjectors
open scoped Matrix
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "V" => F × F
local notation "q" => (Fintype.card F:ℝ)

def direction (x y : V) : Option F :=
  if h : x≠y then Classical.choose (unique_direction x y h).exists else none

theorem direction_spec (x y : V) (h : x≠y) (l : Option F) :
    line l x=line l y ↔ l=direction x y := by
  unfold direction
  rw [dif_pos h]
  have hu := Classical.choose_spec (unique_direction x y h).exists
  obtain ⟨a,ha,he⟩ := unique_direction x y h
  constructor
  · intro hl
    exact (he l hl).trans (he _ hu).symm
  · intro he
    rw [he]
    exact hu

theorem h0 (x y : V) : resolution none x y=1/(q:ℂ)^2 := by
  simp [resolution,P0,J,Matrix.smul_apply,smul_eq_mul]

theorem hd (l : Option F) (x : V) :
    resolution (some l) x x=((q-1:ℝ):ℂ)/(q:ℂ)^2 := by
  simp [resolution,P,P0,E,J,Matrix.smul_apply,smul_eq_mul]
  push_cast
  field_simp [qne (F:=F)]

theorem ho (l : Option F) (x y : V) (h : x≠y) :
    resolution (some l) x y=(if l=direction x y then 1/(q:ℂ) else 0)-1/(q:ℂ)^2 := by
  simp [resolution,P,P0,E,J,Matrix.smul_apply,smul_eq_mul,direction_spec x y h l]

theorem finite_random_iff (hq : 1<q) (lam : Option F → ℝ)
    (i : V) (l : Option F) (hz : lam l=0)
    {T : Type} [Fintype T] (time : T → ℝ) (p : T → ℝ)
    (hp : ∀ t,0≤p t) (hp1 : ∑ t,p t=1) :
    (∀ j, (∑ t,p t*‖CyclePilotMatrix.evolution (AffinePhysical.H resolution lam) (time t) i j‖^2)=1/q^2)
        ↔ ∀ t,0<p t → AffinePhysical.phaseSum lam (time t)=1 := by
  have hex : ∃ j : V,i≠j ∧ line l i=line l j := by
    cases l with
    | none => refine ⟨(i.1,i.2+1),?_,rfl⟩
              intro hh
              have hi := congrArg Prod.snd hh
              dsimp at hi
              exact one_ne_zero (by linear_combination -hi)
    | some s =>
      refine ⟨(i.1+1,i.2+s),?_,?_⟩
      · intro hh
        have hi := congrArg Prod.fst hh
        dsimp at hi
        exact one_ne_zero (by linear_combination -hi)
      · simp [line,mul_add]
  obtain ⟨j,hij,he⟩ := hex
  have hdir := (direction_spec i j hij l).mp he
  have hz' : lam (direction i j)=0 := by rw [← hdir,hz]
  exact AffineWitness.finite_random_mixing resolution lam resolution_orthogonal resolution_complete
    q hq direction h0 hd ho time p hp hp1 i j hij hz'

#print axioms direction_spec
#print axioms h0
#print axioms hd
#print axioms ho
#print axioms finite_random_iff
end AffineConcrete
