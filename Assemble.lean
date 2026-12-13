import Windows
/-! Choose the pair counts and apply the boundary estimates, including both effects of e. -/

open scoped Classical
open Finset CaroZarb CaroZarb.CliqueSchedule
noncomputable section
namespace Sharp
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {n d k L h s : ℕ}

variable {S T J : Finset ℕ} {p r A B U V P Q x c y z v t e : ℕ}

/-- Allocation, including both effects of each repair when the pairs are limited. -/
theorem budget (hc : Caps p r U V B A)
    (hx : x ≤ A-B-r) (hy : 2*x+y+c = U)
    (choice : (y=0 ∧ c ≤ p) ∨ (x=A-B-r ∧ c=0))
    (hz : z ≤ A-x-B) (hv : v ≤ A-y)
    (he : e ≤ r) (ht : 2*(z+v)+t=V)
    (full : t+e ≤ r ∨ z+v = A-x-B+(A-y)) :
    x+c+z+B ≤ A+c+e ∧ y+v ≤ A ∧ (x+t+e ≤ A ∨ x+t+e+c+e ≤ A+2*p) ∧
      v ≤ A ∧ z-e ≤ A := by
  obtain ⟨h0,h1,h2⟩ := hc
  have hy' : y ≤ A := by omega
  refine ⟨by omega,by omega,?_,by omega,by omega⟩
  rcases full with h|h
  · left; omega
  rcases h2 with h2|⟨rfl,h2,h3⟩
  · left; omega
  right
  rcases choice with ⟨ha,hb⟩|⟨ha,hb⟩ <;> omega

theorem assemble (hk : k+1=h) (hs : ∀ j ∈ S, j<h ∧ j<L) (ht : ∀ j ∈ T, j<h ∧ j+h<L)
    (dis : Disjoint (batch L h S) (batch L h T))
    (dis' : Disjoint (batch L h S ∪ batch L h T) J)
    (cover : batch L h S ∪ batch L h T ∪ J = range L)
    (hd : d = S.card+2*T.card) (hm : S.card+T.card = min h d)
    (hc : Caps S.card T.card (units L h 1 S) (units L h 2 T) J.card A) :
    MT (d+L) d k ≤ S.card + A + d := by
  have hh : 0 < h := by omega
  let p := S.card
  let r := T.card
  let B := J.card
  let U := units L h 1 S
  let V := units L h 2 T
  let P := slots L h 1 S
  let Q := slots L h 2 T
  let x := min P (A-B-r)
  let c := if x=P then U-2*P else 0
  let y := U-(2*x+c)
  have hu : 2*P ≤ U := cap_le _ _ _ _
  have hx : x ≤ P := min_le_left _ _
  have hx' : x ≤ A-B-r := min_le_right _ _
  have hcc : c+2*P ≤ U := by unfold c; split <;> omega
  obtain ⟨hc1,hc2,one⟩ := oneMany hh hs hx hcc
  change c ≤ p at hc1
  change 2*x+c ≤ U at hc2
  have ch : (y=0 ∧ c ≤ p) ∨ (x=A-B-r ∧ c=0) := by
    by_cases h : x=P
    · left; refine ⟨?_,hc1⟩; unfold y; rw [show c=U-2*P by simp [c,h],h,Nat.add_sub_of_le hu,Nat.sub_self]
    · right; exact ⟨(min_choice _ _).resolve_left h,if_neg h⟩
  let z := min Q (A-x-B)
  let v := min (Q-z) (A-y)
  let t := V-2*(z+v)
  have hz : z ≤ Q := min_le_left _ _
  have hz' : z ≤ A-x-B := min_le_right _ _
  have hv : v ≤ Q-z := min_le_left _ _
  have hv' : v ≤ A-y := min_le_right _ _
  obtain ⟨e,hez,hee,her,hv2,two⟩ := twoMany hh ht (z:=z) (y:=v) (by change z+v ≤ Q; omega)
  have full : t+e ≤ r ∨ z+v = A-x-B+(A-y) := by
    change e+V ≤ 2*Q+r at hee
    change 2*(z+v) ≤ V at hv2
    have zc : z=Q ∨ z=A-x-B := min_choice _ _
    have vc : v=Q-z ∨ v=A-y := min_choice _ _
    omega
  have ht' : 2*(z+v)+t=V := Nat.add_sub_of_le hv2
  have hy : 2*x+y+c=U := by omega
  obtain ⟨h0,h1,h2,h3,h4⟩ := budget hc hx' hy ch hz' hv' her ht' full
  apply windows hk hd hm (c:=c) (e:=e) (by omega) _ h0 h1 h2 h3 h4
  rw [← cover]
  apply ((one.plus two dis).plus (blank J) dis').cast (by omega) (by omega) (by omega)
  intro w
  change oneF h x y c w + twoF h z v t e w + B*w 0 =
    levels h (x+c+z+B) (y+v) (x+t+e) v (z-e) w
  unfold oneF twoF levels
  ring
end Sharp
