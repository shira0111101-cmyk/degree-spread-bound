import Narrow
/-! Obtain the window capacity inequality by summing truncated height estimates.
Only integer inequalities are used, with the common positive factor h cleared. -/

open scoped Classical
open Finset CaroZarb CaroZarb.CliqueSchedule
noncomputable section
namespace Sharp
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {n d k L h s : ℕ}

def tri (t : ℕ) := ∑ i ∈ range t, (i+1)
theorem capacity (hL : 0<L) (hk : k+1=h) (d t : ℕ) :
    t*(d+L)*h ≤ d*(L-1) + tri t * MD (d+L) d k * h := by
  obtain ⟨G,hG,hmin⟩ := exists_minimal_maximalDegenerate (Nat.le_add_right d L) k
  obtain ⟨o,ho⟩ := isMaximalDegenerate_iff_exists_saturatedOrder.mp hG
  let a := fun i => G.degree i - d
  let I := fun (j : ℕ) i => if a i < (j+1)*h then 1 else 0
  have cover (j : ℕ) : ∑ i, I j i ≤ (j+1)*MD (d+L) d k := by
    have aux (r : ℕ) :
        ∑ i, (if a i < r*h then 1 else 0) ≤ r*MD (d+L) d k := by
      induction r with
      | zero => simp
      | succ r ih =>
        have H := G.card_degreeWindow_le_degreeSpread k (d+r*h)
        rw [windowSum,hmin] at H
        rw [Nat.succ_mul r (MD _ _ _)]
        refine le_trans ?_ (Nat.add_le_add ih H)
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro i _
        have := ho.degree_ge (by omega) i
        rw [Nat.succ_mul]
        unfold a wt
        split_ifs <;> omega
    exact aux (j+1)
  have point (i : Fin (d+L)) : t*h ≤ a i + (∑ j ∈ range t, I j i)*h := by
    induction t with
    | zero => simp
    | succ t ih =>
      by_cases hh : a i < (t+1)*h
      · rw [sum_range_succ,show I t i = 1 by simp [I,hh],Nat.succ_mul t,Nat.succ_mul]
        omega
      · omega
  have low := sum_le_sum (s:=univ) (fun i _ => point i)
  have high := sum_le_sum (s:=range t) (fun i _ => cover i)
  rw [sum_const,card_fin,smul_eq_mul,sum_add_distrib,← sum_mul,sum_comm] at low
  rw [←sum_mul] at high
  have total : ∑ i, a i = d*(L-1) := by
    simpa [a] using hG.sum_degree_excess
  rw [total] at low
  rw [mul_comm t, mul_assoc]
  exact low.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ high) _)

def Caps (p r U V B A : ℕ) : Prop :=
  B+r ≤ A ∧ U+2*B+4*r ≤ 3*A ∧
  (V=0 ∨ (B=0 ∧ 2*U+V+8*r ≤ 6*A+2*p ∧ 3*U+2*V+12*r ≤ 10*A+4*p))

theorem wideCaps {U B : ℕ} (hL : 0<L) (hk : k+1=h)
    (size : L = d+U+B) (avg : d*L ≤ (U+d)*h) :
    ∃ A, MD (d+L) d k = d+A ∧ Caps d 0 U 0 B A := by
  have p1 := capacity hL hk d 1
  have p2 := capacity hL hk d 2
  rw [show tri 1 = 1 by decide] at p1
  rw [show tri 2 = 3 by decide] at p2
  have hh : 0 < h := by omega
  have sub : d*(L-1)+d=d*L := by rw [← Nat.mul_succ, show (L-1).succ=L by omega]
  let s := MD (d+L) d k
  have a : d+B ≤ s := by
    apply le_of_mul_le_mul_right _ hh
    unfold s; nlinarith [congrArg (fun x => x*h) size]
  have b : 3*d+U+2*B ≤ 3*s := by
    apply le_of_mul_le_mul_right _ hh
    unfold s; nlinarith [congrArg (fun x => x*h) size]
  exact ⟨s-d,by omega,by omega,by omega,Or.inl rfl⟩

theorem midCaps {U V p r : ℕ} (hL : 0<L) (hk : k+1=h) (hh : h=p+r) (hd : d=p+2*r)
    (size : L=d+U+V) (avg : (U+p)*h ≤ p*L) :
    ∃ A, MD (d+L) d k = p+A ∧ Caps p r U V 0 A := by
  have p2 := capacity hL hk d 2
  have p3 := capacity hL hk d 3
  have p4 := capacity hL hk d 4
  rw [show tri 2 = 3 by decide] at p2
  rw [show tri 3 = 6 by decide] at p3
  rw [show tri 4 = 10 by decide] at p4
  have hpos : 0 < h := by omega
  have sub : d*(L-1)+d=d*L := by rw [← Nat.mul_succ, show (L-1).succ=L by omega]
  have rel : d*L+p*L=2*L*h := by rw [hd,hh]; ring
  have dh := congrArg (fun x => x*h) hd
  have sh := congrArg (fun x => x*h) size
  let s := MD (d+L) d k
  have b : 3*p+U+4*r ≤ 3*s := by
    apply le_of_mul_le_mul_right _ hpos
    unfold s; linarith [Nat.zero_le (p*h)]
  have c : 6*p+2*U+V+8*r ≤ 6*s+2*p := by
    apply le_of_mul_le_mul_right _ hpos
    unfold s; linarith [Nat.zero_le (p*h)]
  have e : 10*p+3*U+2*V+12*r ≤ 10*s+4*p := by
    apply le_of_mul_le_mul_right _ hpos
    unfold s; linarith [Nat.zero_le (p*h)]
  exact ⟨s-p,by omega,by omega,by omega,Or.inr ⟨rfl,by omega,by omega⟩⟩
end Sharp
