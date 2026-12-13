import Bridge
/-! Use saturated labels and Hall's prescribed differences theorem for all L > d.
Handle L ≤ d separately by rotating out L different seeds. -/

open scoped Classical
open Finset CaroZarb CaroZarb.CliqueSchedule
noncomputable section
namespace Sharp
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {n d k L h s : ℕ}

theorem rangePlan (e : Fin L → Fin L) (he : Function.Bijective e)
    (z : Fin L → Bool) (hl : ∀ i, z i = false → i.val ≤ (e i).val) :
    Plan (range L) (range L) (fun w b c => ∑ i, if z i then b i.val + c (e i).val
        else w ((e i).val - i.val)) := by
  let f := fun i => if h : i < L then (e ⟨i,h⟩).val else 0
  let t := fun i => if h : i < L then z ⟨i,h⟩ else false
  refine ⟨f,t,?_,?_,?_⟩
  · ext i
    rw [mem_image, mem_range]
    constructor
    · rintro ⟨j,hj,rfl⟩
      simp [f,mem_range.mp hj]
    · intro hi
      obtain ⟨j,hj⟩ := he.2 ⟨i,hi⟩
      exact ⟨j,mem_range.mpr j.isLt,by simp [f,hj]⟩
  · intro i hi
    simpa [t,f,mem_range.mp hi] using hl ⟨i,mem_range.mp hi⟩
  · intro w b c
    rw [sum_range]
    simp [bill,t,f]

theorem wt_one (a k x : ℕ) : wt a k x ≤ 1 := by unfold wt; split <;> omega

theorem thin {α : Type} [Fintype α] (f : α → ℕ) (inj : Function.Injective f) (a k : ℕ) :
    ∑ i, wt a k (f i) ≤ k+1 := by
  unfold wt
  rw [← card_filter]
  calc
    _ ≤ #(Icc a (a+k)) := card_le_card_of_injOn f
      (fun i hi => mem_Icc.mpr (mem_filter.mp hi).2) inj.injOn
    _ = k+1 := by rw [Nat.card_Icc]; omega

theorem rim (e : Fin L → Fin L) (he : Function.Bijective e) (d k a : ℕ) :
    ∑ i, (tailW L (win d k a) i.val + win d k a (e i).val) ≤ 2*(k+1) := by
  rw [sum_add_distrib]
  have h1 := thin (fun i : Fin L => d+(L-1-i.val)) (by
    intro i j h; apply Fin.ext; dsimp at h; omega) a k
  have h2 := thin (fun i : Fin L => d+(e i).val) (by
    intro i j h; exact he.1 (Fin.ext (Nat.add_left_cancel h))) a k
  exact (Nat.add_le_add h1 h2).trans (by omega)

theorem trivialMT (hn : d ≤ n) (k : ℕ) : MT n d k ≤ n := by
  obtain ⟨G,hG,h⟩ := exists_minimal_dTree hn k
  rw [← h]
  apply SimpleGraph.degreeSpread_le_iff.mpr
  intro a
  simpa only [Fintype.card_fin] using card_le_univ (G.degreeWindow k a)

theorem dense (hL : 0 < L) (hd : L ≤ d) (k : ℕ) :
    MT (d+L) d k ≤ MD (d+L) d k + d := by
  by_cases hh : 2*(k+1) ≤ L
  · have pl := rangePlan (L:=L) id Function.bijective_id (fun _ => true) (by simp)
    apply realize pl (by simpa [fee] using hd)
    intro a
    simp only [fee,if_true,add_zero,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    have := rim (L:=L) id Function.bijective_id d k a
    omega
  · obtain ⟨G,hG,hmin⟩ := exists_minimal_maximalDegenerate (Nat.le_add_right d L) k
    obtain ⟨o,ho⟩ := isMaximalDegenerate_iff_exists_saturatedOrder.mp hG
    have hc : (univ : Finset (Fin (d+L))) ⊆ G.degreeWindow k d ∪ G.degreeWindow k (d+k+1) := by
      intro v _
      have := ho.degree_ge (by omega) v
      have hu := G.degree_lt_card_verts v
      rw [Fintype.card_fin] at hu
      simp only [mem_union, SimpleGraph.degreeWindow,mem_filter,mem_univ,true_and]
      omega
    have hx := (card_le_card hc).trans ((card_union_le _ _).trans
      (Nat.add_le_add (G.card_degreeWindow_le_degreeSpread k d)
        (G.card_degreeWindow_le_degreeSpread k (d+k+1))))
    rw [card_fin] at hx
    exact (trivialMT (Nat.le_add_right d L) k).trans (by omega)

/-- Saturate all altered entries except possibly one. -/
theorem fill {α : Type} [Nonempty α] (S : Finset α) (a : α → ℕ) (ha : ∀ i, a i ≤ L)
    (t : ℕ) (lo : ∑ i ∈ S, a i ≤ t) (hi : t ≤ S.card * L) :
    ∃ (b : α → ℕ) (u : α), (∑ i ∈ S, b i) = t ∧
      ∀ i ∈ S, b i ≤ L ∧ (b i = a i ∨ b i = L ∨ (i = u ∧ 0 < b i)) := by
  induction S using Finset.induction_on generalizing t with
  | empty =>
    simp at hi
    exact ⟨a,Classical.arbitrary _,by simp [hi],by simp⟩
  | @insert i S h ih =>
    rw [sum_insert h] at lo
    rw [card_insert_of_notMem h,add_mul,one_mul] at hi
    by_cases hh : L + ∑ j ∈ S, a j ≤ t
    · obtain ⟨b,u,hb,hu⟩ := ih (t-L) (by omega) (by omega)
      refine ⟨Function.update b i L,u,?_,?_⟩
      · rw [sum_insert h, Function.update_self, sum_congr (show S = S from rfl)
          (fun j hj => Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) L b)]
        rw [hb]; omega
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · simp
        · rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
          exact hu _ hj
    · let v := t - ∑ j ∈ S, a j
      refine ⟨Function.update a i v,i,?_,?_⟩
      · rw [sum_insert h, Function.update_self, sum_congr (show S = S from rfl)
          (fun j hj => Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) v a)]
        change v + (∑ j ∈ S, a j) = t
        omega
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · rw [Function.update_self]
          refine ⟨by omega, ?_⟩
          by_cases hp : 0 < v
          · exact Or.inr (Or.inr ⟨rfl,hp⟩)
          · exact Or.inl (by omega)
        · rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
          exact ⟨ha j, Or.inl rfl⟩


theorem narrow (hL : d < L) (k : ℕ) :
    MT (d+L) d k ≤ MD (d+L) d k + 2*(k+1) := by
  have hp : 0 < L := by omega
  letI : NeZero L := ⟨by omega⟩
  obtain ⟨G,hG,hmin⟩ := exists_minimal_maximalDegenerate (Nat.le_add_right d L) k
  obtain ⟨o,ho⟩ := isMaximalDegenerate_iff_exists_saturatedOrder.mp hG
  let v : Fin L → Fin (d+L) := Fin.natAdd d
  have hv : Function.Injective v := by intro i j h; exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  let α := fun i => G.degree (v i) - d
  have small (i) : α i ≤ L := by
    have := G.degree_lt_card_verts (v i)
    rw [Fintype.card_fin] at this
    unfold α; omega
  have low : ∑ i, α i ≤ d*L := by
    have h := sum_le_sum_of_subset (subset_univ (univ.image v))
      (f := fun i => G.degree i - d)
    rw [sum_image hv.injOn,hG.sum_degree_excess] at h
    exact h.trans (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨b,u,hb,hcap⟩ := fill univ α small (d*L) low (by rw [card_fin]; gcongr)
  obtain ⟨p,plast,bi,sm,_⟩ := exists_label_order_with_wrapper_bound hp b u hb
  let e := endpointRemainder hp (b ∘ p)
  let z := fun i : Fin L => decide (L ≤ i.val + b (p i))
  have full (i : Fin L) : b (p i) ≤ L := (hcap _ (mem_univ _)).1
  have norm (i : Fin L) (h : z i = false) :
      (e i).val = i.val + b (p i) ∧ b (p i) = α (p i) := by
    have hi : i.val + b (p i) < L := by simpa [z] using h
    refine ⟨Nat.mod_eq_of_lt hi,?_⟩
    rcases (hcap (p i) (mem_univ _)).2 with H|H|⟨H,hpos⟩
    · exact H
    · omega
    · have hh : i.val = L-1 := congrArg Fin.val (p.injective (H.trans plast.symm))
      omega
  have pl := rangePlan e bi z (fun i hi => by have := (norm i hi).1; omega)
  have cost : (∑ i : Fin L, if z i then 1+0 else 0) = d := by
    rw [← sm]
    apply sum_congr rfl
    intro i _
    change _ = (i.val + b (p i)) / L
    split
    · rename_i h
      have h' : L ≤ i.val + b (p i) := of_decide_eq_true h
      have hl := full i
      exact (Nat.div_eq_of_lt_le (k:=1) (by omega) (by omega)).symm
    · rename_i h
      exact ((Nat.div_eq_zero_iff_lt hp).mpr (by simpa [z] using h)).symm
  apply realize pl cost.le
  intro a
  simp only [fee,cost,Nat.sub_self,add_zero]
  let w := win d k a
  let g := fun i => wt a k (G.degree (v (p i)))
  have cap : ∑ i, g i ≤ MD (d+L) d k := by
    rw [← hmin]
    apply le_trans _ (G.card_degreeWindow_le_degreeSpread k a)
    rw [windowSum]
    have H := sum_le_sum_of_subset (subset_univ (univ.image (v ∘ p)))
      (f:= fun i => wt a k (G.degree i))
    rw [sum_image (hv.comp p.injective).injOn] at H
    exact H
  have hh := Nat.add_le_add cap (rim e bi d k a)
  rw [← sum_add_distrib] at hh
  apply le_trans _ hh
  apply sum_le_sum
  intro i _
  by_cases h : z i = true
  · rw [if_pos h]; exact Nat.le_add_left _ _
  · rw [if_neg h]
    obtain ⟨hi,he⟩ := norm i (Bool.not_eq_true _ |>.mp h)
    rw [hi,Nat.add_sub_cancel_left,he]
    have hg : win d k a (α (p i)) = g i := by
      unfold win α g; rw [Nat.add_sub_of_le (ho.degree_ge (by omega) _)]
    rw [hg]
    exact Nat.le_add_right _ _
end Sharp
