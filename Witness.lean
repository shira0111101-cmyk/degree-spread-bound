import Builder
/-! Partition the seed clique into m equal blocks of size b. Label special times by
d + b + g*m + v with 0 ≤ v < g. The seed block g is omitted at exactly g times. -/

open scoped Classical
open Finset CaroZarb CaroZarb.CliqueSchedule
noncomputable section
namespace Sharp
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {n d k L h s : ℕ}

namespace Witness
variable {m b i j g : ℕ}

def box (b g : ℕ) := Ico (g*b) (g*b+b)
def times (d b m g : ℕ) := Ico (d+b+g*m) (d+b+g*m+g)
def tag (d b m j : ℕ) := (j-(d+b))/m
def Special (d b m j : ℕ) := j ∈ times d b m (tag d b m j)
def R (d b m : ℕ) : Rows := fun j =>
  if j<d then range j else if Special d b m j then
    range (d+b) \ box b (tag d b m j) else range d

theorem block (hb : 0<b) : i ∈ box b g ↔ i/b = g := by
  rw [box,mem_Ico, Nat.div_eq_iff hb]
  omega
theorem tag_bound (hm : 0<m) (hb : b=m*m) (hj : j<d+b+b) :
    tag d b m j < m := by
  have := Nat.mul_pos hm hm
  unfold tag; rw [Nat.div_lt_iff_lt_mul hm]; omega
theorem seed_bound (hb : 0<b) (hd : d=m*b) (hi : i<d) : i/b < m :=
  (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
theorem boxes (hd : d=m*b) (hg : g<m) : box b g ⊆ range d := by
  intro a ha
  have := Nat.mul_le_mul_right b (show g+1≤m from hg)
  rw [Nat.succ_mul] at this
  rw [mem_range]
  have h := mem_Ico.mp ha; omega
theorem timeFacts (hm : 0<m) (hb : b=m*m) (hg : g<m) (hj : j ∈ times d b m g) :
    d+b ≤ j ∧ j < d+b+b ∧ tag d b m j = g := by
  have ht := mem_Ico.mp hj
  have hx := Nat.mul_le_mul_right m (show g+1≤m from hg)
  rw [Nat.succ_mul] at hx
  refine ⟨by omega,by omega,?_⟩
  rw [tag,Nat.div_eq_iff hm]
  omega
theorem late (hj : Special d b m j) : d+b ≤ j := by have := mem_Ico.mp hj; omega

theorem older (_hm : 0<m) (_hb : b=m*m) (d : ℕ) : Older (d+b+b) (R d b m) := by
  intro j hj i hi
  simp only [R] at hi
  split at hi
  · exact hi
  · split at hi
    · rename_i h
      exact range_mono (late h) (mem_sdiff.mp hi).1
    · exact range_mono (by omega) hi

theorem widths (hm : 0<m) (hb : b=m*m) (hd : d=m*b) :
    ∀ j < d+b+b, (R d b m j).card = min d j := by
  intro j hj
  simp only [R]
  split
  · rw [card_range,min_eq_right (by omega)]
  · rw [min_eq_left (by omega)]
    split
    · have sub := (boxes hd (tag_bound hm hb hj)).trans (range_mono (Nat.le_add_right d b))
      rw [card_sdiff_of_subset sub,card_range,box,Nat.card_Ico]; omega
    · rw [card_range]

theorem earlyDegree (hm : 0<m) (hb : b=m*m) (hd : d=m*b)
    (i : Fin (d+b+b)) (hi : i.val<d) :
    (build (older hm hb d)).degree i + (i.val/b) = d+b+b-1 := by
  have hb' : 0<b := by rw [hb]; exact Nat.mul_pos hm hm
  have hg := seed_bound hb' hd hi
  let M := times d b m (i.val/b)
  have sub : M ⊆ Ico (i.val+1) (d+b+b) := by
    intro j hj
    have := timeFacts hm hb hg hj
    rw [mem_Ico]; omega
  have eq : later (d+b+b) (R d b m) i = Ico (i.val+1) (d+b+b) \ M := by
    ext j
    have mem : j ∈ M ↔ Special d b m j ∧ i.val/b = tag d b m j := by
      constructor
      · intro hj
        have he := (timeFacts hm hb hg hj).2.2
        exact ⟨by unfold Special; rw [he]; exact hj,he.symm⟩
      · rintro ⟨hs,he⟩
        unfold M; rw [he]; exact hs
    simp only [later,mem_filter,mem_sdiff,mem_range,mem_Ico,mem,R]
    by_cases hj : j<d
    · have ns : ¬Special d b m j := fun h => by have := late h; omega
      simp only [if_pos hj,mem_range,ns,false_and,not_false_eq_true,and_true]; omega
    · rw [if_neg hj]
      split
      · rw [mem_sdiff,block hb',mem_range]; simp_all only [true_and]; omega
      · rw [mem_range]; simp_all only [false_and,not_false_eq_true,and_true]; omega
  rw [degree,widths hm hb hd i i.isLt,eq,card_sdiff_of_subset sub,show M.card=i.val/b by simp [M,times],Nat.card_Ico, min_eq_right hi.le]
  have : m ≤ b := by rw [hb]; nlinarith
  omega
end Witness
end Sharp
