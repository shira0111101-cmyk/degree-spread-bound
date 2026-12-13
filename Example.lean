import Witness
/-! The later two blocks have distinct small degrees, the initial blocks distinct larger
degrees. Every equal-degree set injects into a block of size b. -/

open scoped Classical
open Finset CaroZarb CaroZarb.CliqueSchedule
noncomputable section
namespace Sharp
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {n d k L h s : ℕ}

namespace Witness
variable {m b : ℕ}

def events (d b m : ℕ) := (Ico (d+b) (d+b+b)).filter (Special d b m)
theorem event_count (d : ℕ) (hm : 3≤m) (hb : b=m*m) :
    0 < (events d b m).card ∧ (events d b m).card ≤ b := by
  constructor
  · apply card_pos.mpr
    have hj : d+b+1*m ∈ times d b m 1 := by simp [times]
    obtain ⟨h1,h2,h3⟩ := timeFacts (by omega) hb (by omega) hj
    refine ⟨_,mem_filter.mpr ⟨mem_Ico.mpr ⟨h1,h2⟩,?_⟩⟩
    unfold Special; rw [h3]; exact hj
  · exact (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Ico]; omega)

theorem newDegree (hm : 0<m) (hb : b=m*m) (hd : d=m*b)
    (i : Fin (d+b+b)) (hi : d ≤ i.val) :
    (build (older hm hb d)).degree i = d + if i.val < d+b then (events d b m).card else 0 := by
  rw [degree,widths hm hb hd i i.isLt,min_eq_left hi]
  have test (j : ℕ) (hj : j < d+b+b) : i.val ∈ R d b m j ↔ i.val < d+b ∧ Special d b m j := by
    unfold R
    split
    · rename_i h
      have ns : ¬Special d b m j := fun hs => by have := late hs; omega
      rw [mem_range]; simp [ns]; omega
    · split
      · rename_i hs
        have hn : i.val ∉ box b (tag d b m j) :=
          fun h => hi.not_gt (mem_range.mp (boxes hd (tag_bound hm hb hj) h))
        simp [hn,hs]
      · rename_i hs
        simp [hs,hi.not_gt]
  split
  · rename_i hh
    congr 2
    ext j
    simp only [later,events,mem_filter,mem_range,mem_Ico]
    by_cases hj : j < d+b+b
    · rw [test j hj]
      exact ⟨fun ⟨a,_,c⟩ => ⟨⟨late c,a⟩,c⟩,fun ⟨⟨_,a⟩,c⟩ => ⟨a,hh,c⟩⟩
    · simp [hj]
  · rename_i hh
    congr 1
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    exact hh (((test j (mem_range.mp h1)).mp h2).1)

theorem exampleBound (hm : 3≤m) (hb : b=m*m) (hd : d=m*b) :
    MD (d+b+b) d 0 ≤ b := by
  have hm' : 0<m := by omega
  let G := build (older hm' hb d)
  have hs := saturated (older hm' hb d) (widths hm' hb hd)
  apply (md_le_degreeSpread hs 0).trans
  apply SimpleGraph.degreeSpread_le_iff.mpr
  intro a
  have hm2 : m < b := by rw [hb]; nlinarith
  have hb' : 0<b := by omega
  have hdeg (v : Fin (d+b+b)) (hv : v ∈ G.degreeWindow 0 a) : G.degree v = a := by
    obtain ⟨_,l,u⟩ := mem_filter.mp hv
    omega
  obtain ⟨h1,h2⟩ := event_count d hm hb
  let N := (events d b m).card
  have h3 (v : Fin (d+b+b)) (hv : v ∈ G.degreeWindow 0 a) (hi : v.val < d) :
      a + v.val/b = d+b+b-1 ∧ d+b < a := by
    have he : G.degree v + v.val/b = d+b+b-1 := earlyDegree hm' hb hd v hi
    rw [hdeg _ hv] at he
    have := seed_bound hb' hd hi
    exact ⟨he,by omega⟩
  have h4 (v : Fin (d+b+b)) (hv : v ∈ G.degreeWindow 0 a) (hi : d ≤ v.val) :
      a = d + if v.val < d+b then N else 0 := by
    rw [← hdeg _ hv]; exact newDegree hm' hb hd v hi
  let target := if d+b < a then box b (d+b+b-1-a)
    else if a=d then Ico (d+b) (d+b+b) else Ico d (d+b)
  have ct : target.card = b := by unfold target; split_ifs <;> simp [box]
  apply le_trans _ ct.le
  apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
  intro v hv
  change v ∈ G.degreeWindow 0 a at hv
  change v.val ∈ target
  unfold target
  by_cases hi : v.val < d
  · obtain ⟨h5,h6⟩ := h3 v hv hi
    rw [if_pos h6,block hb']
    rw [← h5,Nat.add_sub_cancel_left]
  · have he := h4 v hv (by omega)
    change 0<N at h1
    change N≤b at h2
    split_ifs at he ⊢ <;> simp only [mem_Ico,block hb'] <;> omega

end Witness
end Sharp
