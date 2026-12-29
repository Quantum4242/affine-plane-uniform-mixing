import AffinePhysical
import Mathlib.Data.Fintype.EquivFin

/-! Actual affine-plane coordinates over any finite field.
No prime-order enumeration is used. -/
noncomputable section
namespace AffinePlaneGeometry
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev Point := F × F

def line (l : Option F) (p : Point (F:=F)) : F :=
  match l with
  | none => p.1
  | some s => p.2-s*p.1

def fiberEquiv (l : Option F) (a : F) : F ≃ {p : Point (F:=F) // line l p=a} where
  toFun x := match l with
    | none => ⟨(a,x),rfl⟩
    | some s => ⟨(x,a+s*x),by simp [line]⟩
  invFun p := match l with
    | none => p.1.2
    | some _ => p.1.1
  left_inv := by intro x; cases l <;> rfl
  right_inv := by
    intro p
    rcases p with ⟨⟨x,y⟩,h⟩
    cases l with
    | none =>
      change x=a at h
      subst x
      rfl
    | some s =>
      apply Subtype.ext
      simp only [line] at h
      apply Prod.ext
      · rfl
      · change a+s*x=y
        linear_combination -h

theorem fiber_card (l : Option F) (a : F) :
    Fintype.card {p : Point (F:=F) // line l p=a}=Fintype.card F :=
  (Fintype.card_congr (fiberEquiv l a)).symm

theorem unique_intersection (l k : Option F) (h : l≠k) (a b : F) :
    ∃! p : Point (F:=F), line l p=a ∧ line k p=b := by
  cases l with
  | none =>
    cases k with
    | none => exact (h rfl).elim
    | some s =>
      refine ⟨(a,b+s*a),by simp [line],?_⟩
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      change x=a at hx
      subst x
      simp only [line] at hy
      congr 1
      linear_combination hy
  | some s =>
    cases k with
    | none =>
      refine ⟨(b,a+s*b),by simp [line],?_⟩
      rintro ⟨x,y⟩ ⟨hy,hx⟩
      change x=b at hx
      subst x
      simp only [line] at hy
      congr 1
      linear_combination hy
    | some t =>
      have hst : t-s≠0 := sub_ne_zero.mpr (by
        intro he; apply h; rw [he])
      let x := (a-b)/(t-s)
      have hx : (t-s)*x=a-b := by dsimp [x]; field_simp
      refine ⟨(x,a+s*x),⟨by simp [line],?_⟩,?_⟩
      · change a+s*x-t*x=b
        linear_combination -hx
      · rintro ⟨u,v⟩ ⟨ha,hb⟩
        change v-s*u=a at ha
        change v-t*u=b at hb
        have hux : (t-s)*(u-x)=0 := by linear_combination ha-hb-hx
        have he : u=x := sub_eq_zero.mp ((mul_eq_zero.mp hux).resolve_left hst)
        subst u
        congr 1
        linear_combination ha

theorem unique_direction (p q : Point (F:=F)) (h : p≠q) :
    ∃! l : Option F, line l p=line l q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  by_cases he : x=u
  · subst u
    refine ⟨none,rfl,?_⟩
    intro l hl
    cases l with
    | none => rfl
    | some s =>
      change y-s*x=v-s*x at hl
      have hh : y=v := by linear_combination hl
      exact (h (by rw [hh])).elim
  · let s := (y-v)/(x-u)
    have hs : s*(x-u)=y-v := by dsimp [s]; field_simp [sub_ne_zero.mpr he]
    refine ⟨some s,?_ ,?_⟩
    · change y-s*x=v-s*u
      linear_combination -hs
    · intro l hl
      cases l with
      | none => exact (he hl).elim
      | some t =>
        change y-t*x=v-t*u at hl
        have hh : (t-s)*(x-u)=0 := by linear_combination -hl-hs
        have ht : t=s := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr he))
        simp [ht]

#print axioms fiber_card
#print axioms unique_intersection
#print axioms unique_direction
end AffinePlaneGeometry
