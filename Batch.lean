import Profiles
/-! Partition the times by residue modulo h. Distribute pairs and exceptional singletons
by induction on the set of rows, preserving the profile and all parity bounds. -/

open scoped Classical
open Finset CaroZarb CaroZarb.CliqueSchedule
noncomputable section
namespace Sharp
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {n d k L h s : ℕ}

variable {S T : Finset ℕ} {j i m u x y z r t e c : ℕ}

def len (L h j : ℕ) := (L+h-1-j)/h
def strip (L h j : ℕ) := row j h (len L h j)
def batch (L h : ℕ) (S : Finset ℕ) := S.biUnion (strip L h)
def mass (L h : ℕ) (S : Finset ℕ) := ∑ j ∈ S, len L h j
def units (L h q : ℕ) (S : Finset ℕ) := ∑ j ∈ S, (len L h j - q)
def slots (L h q : ℕ) (S : Finset ℕ) := ∑ j ∈ S, (len L h j - q)/2

theorem llt (hh : 0<h) : i < len L h j ↔ j+i*h < L := by
  unfold len
  rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hh, Nat.succ_mul]; omega
theorem lenEnd (hh : 0<h) (L j : ℕ) : L ≤ j + len L h j*h :=
  le_of_not_gt (fun he => (lt_irrefl _ ((llt hh).mpr he)))
theorem in_strip (hh : 0<h) (hj : j<h) : i ∈ strip L h j ↔ i<L ∧ i%h=j := by
  rw [strip,mem_row]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨(llt hh).mp hv,by simp [Nat.mod_eq_of_lt hj]⟩
  · rintro ⟨hi,rfl⟩
    have e : i%h + i/h*h = i := by rw [Nat.mul_comm]; exact Nat.mod_add_div i h
    exact ⟨i/h,(llt hh).mpr (by rw [e]; exact hi),e⟩
theorem in_batch (hh : 0<h) (hs : ∀ j ∈ S, j<h) :
    i ∈ batch L h S ↔ i<L ∧ i%h ∈ S := by
  rw [batch,mem_biUnion]
  constructor
  · rintro ⟨v,hv,h⟩
    obtain ⟨ht,rfl⟩ := (in_strip hh (hs _ hv)).mp h
    exact ⟨ht,hv⟩
  · exact fun ⟨hi,hv⟩ => ⟨_,hv,(in_strip hh (hs _ hv)).mpr ⟨hi,rfl⟩⟩
theorem stripD (hh : 0<h) (hs : ∀ j ∈ S, j<h) (hj : j<h) (hn : j ∉ S) :
    Disjoint (strip L h j) (batch L h S) := by
  apply disjoint_left.mpr
  intro i hi ht
  exact hn (((in_strip hh hj).mp hi).2 ▸ ((in_batch hh hs).mp ht).2)
theorem batch_card (hh : 0<h) (hs : ∀ j ∈ S, j<h) (L : ℕ) :
    (batch L h S).card = mass L h S := by
  induction S using Finset.induction_on with
  | empty => simp [batch,mass]
  | @insert j S hn ih =>
    have hj := hs _ (mem_insert_self _ _)
    have hs' := fun i (hi : i ∈ S) => hs _ (mem_insert_of_mem hi)
    rw [batch, biUnion_insert]
    change #(strip L h j ∪ batch L h S) = _
    rw [card_union_of_disjoint (stripD hh hs' hj hn)]
    rw [ih hs',mass,mass,sum_insert hn,strip,row,card_image_of_injective,card_range]
    intro i k e
    exact Nat.eq_of_mul_eq_mul_right hh (Nat.add_left_cancel e)

theorem cap_le (q L h : ℕ) (S : Finset ℕ) : 2*slots L h q S ≤ units L h q S := by
  rw [slots, mul_sum,units]
  exact sum_le_sum fun i _ => by omega

theorem oneMany (hh : 0 < h) (hs : ∀ j ∈ S, j<h ∧ j<L)
    (hx : x ≤ slots L h 1 S) (hc : c+2*slots L h 1 S ≤ units L h 1 S) :
    c ≤ S.card ∧ 2*x+c ≤ units L h 1 S ∧
    Profile L h (batch L h S) S.card (2*S.card-c) c
      (oneF h x (units L h 1 S - (2*x+c)) c) := by
  induction S using Finset.induction_on generalizing x c with
  | empty =>
    simp [slots,units] at hx hc
    subst x; subst c
    simp [batch,units]
    exact (blank ∅).cast rfl rfl rfl (by simp [oneF])
  | @insert j S hn ih =>
    have ⟨hj,hj'⟩ := hs _ (mem_insert_self _ _)
    have hs' := fun i (hi : i ∈ S) => hs _ (mem_insert_of_mem hi)
    have hd := stripD (L:=L) hh (fun i hi => (hs' i hi).1) hj hn
    let u := len L h j-1
    have hu : len L h j = u+1 := by
      have : 0 < len L h j := (llt hh).mpr (by simpa)
      omega
    have hslt : slots L h 1 (insert j S) = u/2 + slots L h 1 S := by
      rw [slots,sum_insert hn]; rfl
    have hut : units L h 1 (insert j S) = u + units L h 1 S := by
      rw [units,sum_insert hn]; rfl
    rw [hslt] at hx hc
    rw [hut] at hc ⊢
    let a := min x (u/2)
    let b := min c (u%2)
    have hx0 := cap_le 1 L h S
    have hbm : b ≤ u%2 := min_le_right _ _
    have hbm2 : b = c ∨ b = u%2 := min_choice _ _
    obtain ⟨h1,h2,h3⟩ := ih hs' (x:=x-a) (c:=c-b) (by omega) (by omega)
    have H := oneRow (x:=a) (c:=b) (y:=u-(2*a+b)) hh hj
      (show L ≤ j+(u+1)*h by rw [←hu]; exact lenEnd hh L j) (by omega) (by omega)
    rw [← hu] at H
    rw [card_insert_of_notMem hn, batch, biUnion_insert]
    refine ⟨by omega,by omega,?_⟩
    apply (H.plus h3 hd).cast (by omega) (by omega) (by omega)
    intro w
    have h4 : u+units L h 1 S-(2*x+c) =
        (u-(2*a+b)) + (units L h 1 S - (2*(x-a)+(c-b))) := by omega
    simp only [oneF,h4,add_mul]
    have h5 := congrArg (fun t => t*w 0) (show a+(x-a)=x by omega)
    have h6 := congrArg (fun t => t*w 0) (show b+(c-b)=c by omega)
    have h7 := congrArg (fun t => t*w (2*h)) (show a+(x-a)=x by omega)
    simp only [add_mul] at h5 h6 h7
    omega


theorem twoMany (hh : 0<h) (hs : ∀ j ∈ S, j<h ∧ j+h<L)
    (hx : z+y ≤ slots L h 2 S) :
    ∃ e, e ≤ z ∧ e + units L h 2 S ≤ 2*slots L h 2 S + S.card ∧
      e ≤ S.card ∧ 2*(z+y) ≤ units L h 2 S ∧
      Profile L h (batch L h S) (2*S.card) (2*S.card-e) (2*S.card+e)
        (twoF h z y (units L h 2 S - 2*(z+y)) e) := by
  induction S using Finset.induction_on generalizing z y with
  | empty =>
    simp [slots] at hx
    obtain ⟨rfl,rfl⟩ := hx
    refine ⟨0,by omega,by simp [slots,units],by simp,by simp,?_⟩
    simp [batch,units]
    exact (blank ∅).cast rfl rfl rfl (by simp [twoF])
  | @insert j S hn ih =>
    have ⟨hj,hj'⟩ := hs _ (mem_insert_self _ _)
    have hs' := fun i (hi : i ∈ S) => hs _ (mem_insert_of_mem hi)
    have hd := stripD (L:=L) hh (fun i hi => (hs' i hi).1) hj hn
    let u := len L h j-2
    have hu : len L h j = u+2 := by
      have : 1 < len L h j := (llt hh).mpr (by simpa)
      omega
    have hslt : slots L h 2 (insert j S) = u/2 + slots L h 2 S := by
      rw [slots,sum_insert hn]; rfl
    have hut : units L h 2 (insert j S) = u + units L h 2 S := by
      rw [units,sum_insert hn]; rfl
    rw [hslt] at hx
    let a := min z (u/2)
    let b := min y (u/2-a)
    obtain ⟨E,h1,h2,h3,h4,h5⟩ := ih hs' (z:=z-a) (y:=y-b) (by omega)
    obtain ⟨e,he,he',H⟩ := twoRow (z:=a) (y:=b) (t:=u-2*(a+b)) hh hj
      (show L ≤ j+(u+2)*h by rw [←hu]; exact lenEnd hh L j)
      ((llt hh).mp (by omega)) (by omega)
    rw [← hu] at H
    rw [card_insert_of_notMem hn, batch, biUnion_insert,hslt,hut]
    refine ⟨e+E,by omega,by omega,by omega,by omega,?_⟩
    apply (H.plus h5 hd).cast (by omega) (by omega) (by omega)
    intro w
    have ha : u+units L h 2 S-2*(z+y)+(e+E) =
      (u-2*(a+b)+e)+(units L h 2 S-2*(z-a+(y-b))+E) := by omega
    have hb : z-(e+E) = (a-e)+(z-a-E) := by omega
    simp only [twoF,ha,hb]
    conv_rhs =>
      lhs; lhs; lhs; lhs; lhs; rw [show z=a+(z-a) by omega]
    conv_rhs =>
      lhs; lhs; lhs; rhs; lhs; rw [show y=b+(y-b) by omega]
    conv_rhs =>
      lhs; rhs; lhs; rw [show y=b+(y-b) by omega]
    ring
end Sharp
