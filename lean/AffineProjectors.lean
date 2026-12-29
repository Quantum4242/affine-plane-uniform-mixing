import AffinePlaneGeometry

noncomputable section
namespace AffineProjectors
open Finset AffinePlaneGeometry
open scoped Matrix
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

local notation "V" => F × F
local notation "q" => (Fintype.card F:ℂ)

def E (l : Option F) : Matrix V V ℂ := fun x y=>if line l x=line l y then 1 else 0
def J : Matrix V V ℂ := fun _ _=>1
def P0 : Matrix V V ℂ := (1/q^2) • (J : Matrix V V ℂ)
def P (l : Option F) : Matrix V V ℂ := (1/q) • E l - P0
def resolution : Option (Option F) → Matrix V V ℂ := fun l=>Option.elim l P0 P

theorem qne : q≠0 := by
  exact_mod_cast Fintype.card_ne_zero

theorem sum_fiber (l : Option F) (a : F) :
    (∑ x : V, if line l x=a then (1:ℂ) else 0)=q := by
  have h := fiber_card l a
  rw [Fintype.card_subtype,Finset.card_filter] at h
  exact_mod_cast h

theorem mul_same (l : Option F) : E l*E l=q • E l := by
  ext x y
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases h : line l x=line l y
  · simp only [E,h,ite_true,mul_one]
    calc
      _=∑ z : V,if line l z=line l y then (1:ℂ) else 0 := by
        apply sum_congr rfl
        intro z _
        by_cases hz : line l z=line l y
        · simp [hz]
        · simp [hz,Ne.symm hz]
      _=q := sum_fiber l (line l y)
  · simp only [E,h,ite_false,mul_zero]
    apply sum_eq_zero
    intro z _
    by_cases hz : line l x=line l z
    · have hz' : line l z≠line l y := fun he=>h (hz.trans he)
      simp [hz,hz']
    · simp [hz]

theorem mul_distinct (l k : Option F) (h : l≠k) : E l*E k=J := by
  ext x y
  rw [Matrix.mul_apply]
  obtain ⟨z,hz,hu⟩ := unique_intersection l k h (line l x) (line k y)
  rw [Finset.sum_eq_single z]
  · simp [E,J,hz.1.symm,hz.2]
  · intro b _ hb
    by_cases h1 : line l x=line l b
    · have h2 : line k b≠line k y := fun h2=>hb (hu b ⟨h1.symm,h2⟩)
      simp [E,h1,h2]
    · simp [E,h1]
  · simp

theorem mul_J (l : Option F) : E l*J=q • (J : Matrix V V ℂ) := by
  ext x y
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [J,E,mul_one]
  simp_rw [eq_comm (a:=line l x)]
  rw [sum_fiber]

theorem J_mul (l : Option F) : (J : Matrix V V ℂ)*E l=q • J := by
  ext x y
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [J,E,one_mul]
  rw [sum_fiber,mul_one]

theorem J_square : (J : Matrix V V ℂ)*J=q^2 • J := by
  ext x y
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  simp [J,Fintype.card_prod,pow_two,Nat.cast_mul]

theorem sum_E : (∑ l : Option F,E l)=q • (1:Matrix V V ℂ)+J := by
  ext x y
  rw [Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases h : x=y
  · subst y
    simp [E,J,Fintype.card_option]
  · obtain ⟨l,hl,hu⟩ := unique_direction x y h
    rw [Finset.sum_eq_single l]
    · simp [E,J,h,hl]
    · intro k _ hk
      simp [E,show line k x≠line k y from fun hm=>hk (hu k hm)]
    · simp

theorem P0_square : (P0 : Matrix V V ℂ)*P0=P0 := by
  simp only [P0,Matrix.smul_mul,Matrix.mul_smul,smul_smul,J_square]
  ext x y
  simp only [Matrix.smul_apply,smul_eq_mul]
  field_simp [qne (F:=F)]

theorem P0_P (l : Option F) : (P0 : Matrix V V ℂ)*P l=0 := by
  simp only [P,P0,mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_smul,J_mul,J_square]
  ext x y
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.zero_apply,smul_eq_mul]
  field_simp [qne (F:=F)]
  ring

theorem P_P0 (l : Option F) : P l*P0=0 := by
  simp only [P,P0,sub_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_J,J_square]
  ext x y
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.zero_apply,smul_eq_mul]
  field_simp [qne (F:=F)]
  ring

theorem P_same (l : Option F) : P l*P l=P l := by
  simp only [P,P0,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_same,mul_J,J_mul,J_square]
  ext x y
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  field_simp [qne (F:=F)]
  ring

theorem P_distinct (l k : Option F) (h : l≠k) : P l*P k=0 := by
  simp only [P,P0,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_distinct l k h,mul_J,J_mul,J_square]
  ext x y
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.zero_apply,smul_eq_mul]
  field_simp [qne (F:=F)]
  ring

theorem resolution_orthogonal (j k : Option (Option F)) :
    resolution j * resolution k=if j=k then resolution j else 0 := by
  cases j <;> cases k
  · simpa [resolution] using P0_square (F:=F)
  · simpa [resolution] using P0_P _
  · simpa [resolution] using P_P0 _
  · rename_i l k
    by_cases h : l=k
    · subst k; simpa [resolution] using P_same l
    · simpa [resolution,h] using P_distinct l k h

theorem resolution_complete : ∑ j,resolution (F:=F) j=1 := by
  rw [Fintype.sum_option]
  simp only [resolution,Option.elim,P,sum_sub_distrib,← smul_sum,sum_const,
    Finset.card_univ,Fintype.card_option,sum_E,P0,smul_add,smul_smul]
  ext x y
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  field_simp [qne (F:=F)]
  ring

#print axioms resolution_orthogonal
#print axioms resolution_complete
#print axioms mul_same
#print axioms mul_distinct
#print axioms mul_J
#print axioms J_mul
#print axioms J_square
#print axioms sum_E
end AffineProjectors
