import Assemble
/-! Compare the average lengths of early and late rows. Combine all finite-order cases. -/

open scoped Classical
open Finset CaroZarb CaroZarb.CliqueSchedule
noncomputable section
namespace Sharp
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {n d k L h s : ℕ}

variable {S T : Finset ℕ} {q : ℕ}
theorem average (hST : ∀ i ∈ S, ∀ j ∈ T, i ≤ j) (L h : ℕ) :
    S.card * mass L h T ≤ mass L h S * T.card := by
  calc
    _ = ∑ _i ∈ S, ∑ j ∈ T, len L h j := by simp [mass]
    _ ≤ ∑ i ∈ S, ∑ _j ∈ T, len L h i := by
      apply sum_le_sum; intro i hi
      apply sum_le_sum; intro j hj
      exact Nat.div_le_div_right (Nat.sub_le_sub_left (hST i hi j hj) _)
    _ = _ := by simp [mass,mul_comm,Finset.mul_sum]
theorem mass_units (ok : ∀ i ∈ S, q ≤ len L h i) :
    mass L h S = units L h q S + S.card*q := by
  rw [units,sum_tsub_distrib _ ok, sum_const,smul_eq_mul,mass]
  symm; apply Nat.sub_add_cancel
  simpa using sum_le_sum ok

theorem large (hd : d<L) (hk : k+1=h) (hh : d<2*h) :
    MT (d+L) d k ≤ MD (d+L) d k + d := by
  have hpos : 0<h := by omega
  let r := d-h
  let w := min h d
  let S := Ico r w
  let T := range r
  let R := Ico w h
  let J := batch L h R
  have hs : ∀ j ∈ S, j<h ∧ j<L := by
    intro j hj; have := mem_Ico.mp hj; omega
  have ht : ∀ j ∈ T, j<h ∧ j+h<L := by
    intro j hj; have := mem_range.mp hj; omega
  have hr : ∀ j ∈ R, j<h := fun _ hj => (mem_Ico.mp hj).2
  have m1 (i : ℕ) : i ∈ batch L h S ↔ i<L ∧ r ≤ i%h ∧ i%h < w := by
    rw [in_batch hpos (fun j hj => (hs j hj).1),mem_Ico]
  have m2 (i : ℕ) : i ∈ batch L h T ↔ i<L ∧ i%h<r := by
    rw [in_batch hpos (fun j hj => (ht j hj).1),mem_range]
  have m3 (i : ℕ) : i ∈ J ↔ i<L ∧ w ≤ i%h ∧ i%h < h := by
    rw [show J=batch L h R from rfl,in_batch hpos hr,mem_Ico]
  have dis : Disjoint (batch L h S) (batch L h T) := by
    apply disjoint_left.mpr
    intro i hi h'; rw [m1] at hi; rw [m2] at h'; omega
  have dis' : Disjoint (batch L h S ∪ batch L h T) J := by
    apply disjoint_left.mpr
    intro i hi h'; rw [mem_union,m1,m2] at hi; rw [m3] at h'; omega
  have cover : batch L h S ∪ batch L h T ∪ J = range L := by
    ext i; rw [mem_union,mem_union,m1,m2,m3,mem_range]
    have := Nat.mod_lt i hpos; omega
  have cs : S.card = w-r := Nat.card_Ico _ _
  have ct : T.card = r := card_range _
  have cr : R.card = h-w := Nat.card_Ico _ _
  have ms : mass L h S = units L h 1 S + S.card := by
    simpa using mass_units (q:=1) (L:=L) (h:=h) (S:=S) (by
      intro j hj; exact (llt hpos).mpr (by simpa using (hs j hj).2))
  have mt : mass L h T = units L h 2 T + T.card*2 := by
    apply mass_units
    intro j hj; exact (llt hpos (i:=1)).mpr (by simpa using (ht j hj).2)
  have mr : J.card = mass L h R := batch_card hpos hr L
  have total : units L h 1 S + S.card + (units L h 2 T + T.card*2) + J.card = L := by
    have eq := congrArg Finset.card cover
    rw [card_union_of_disjoint dis',card_union_of_disjoint dis,
      batch_card hpos (fun j hj => (hs j hj).1),batch_card hpos (fun j hj => (ht j hj).1),
      ms,mt,card_range L] at eq
    exact eq
  have H : ∃ A, MD (d+L) d k = S.card+A ∧
      Caps S.card T.card (units L h 1 S) (units L h 2 T) J.card A := by
    by_cases he : d ≤ h
    · have hw : w=d := min_eq_right he
      have ht0 : T=∅ := by simp [T,show r=0 by omega]
      have h0 : units L h 2 T = 0 := by simp [ht0,units]
      have av := average (S:=S) (T:=R) (by
        intro i hi j hj; exact (mem_Ico.mp hi).2.le.trans (mem_Ico.mp hj).1) L h
      rw [ms,←mr,cr] at av
      have hsc : S.card=d := by omega
      rw [hsc,h0,show T.card=0 by omega]
      apply wideCaps (by omega) hk (by omega)
      rw [hsc,hw] at av
      have hL := congrArg (fun i => d*i) (show L=d+units L h 1 S+J.card by omega)
      have hH := congrArg (fun i => (units L h 1 S + d)*i) (show h=h-d+d by omega)
      linarith
    · have hw : w=h := min_eq_left (by omega)
      have hj : J.card=0 := by simp [mr,mass,R,hw]
      have av := average (S:=T) (T:=S) (by
        intro i hi j hj; exact (mem_range.mp hi).le.trans (mem_Ico.mp hj).1) L h
      rw [ms,mt] at av
      rw [hj]
      apply midCaps (by omega) hk (by omega) (by omega) (by omega)
      have a1 := congrArg (fun i => (units L h 1 S + S.card)*i) (show h=S.card+T.card by omega)
      rw [hj,add_zero] at total
      have a2 := congrArg (fun i => S.card*i) total
      linarith only [av,a1,a2]
  obtain ⟨A,hA,caps⟩ := H
  rw [hA]
  exact assemble hk hs ht dis dis' cover (by omega) (by omega) caps

theorem upper (hd : d < n) (k : ℕ) :
    MT n d k ≤ MD n d k + d := by
  rw [show n=d+(n-d) by omega]
  by_cases h : n-d ≤ d
  · exact dense (by omega) h k
  · by_cases h' : 2*(k+1) ≤ d
    · exact (narrow (by omega : d < n-d) k).trans (by omega)
    · exact large (by omega) rfl (by omega)

#print axioms upper
end Sharp
