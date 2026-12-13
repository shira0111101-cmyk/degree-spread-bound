import Bridge
/-! Any new d-clique extension can omit at most one previously universal vertex. -/

open scoped Classical
open Finset CaroZarb CaroZarb.CliqueSchedule
noncomputable section
namespace Sharp
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {n d k L h s : ℕ}

variable {G : SimpleGraph (Fin n)} {o : Fin n ≃ Fin n}

theorem cliqueCap (hs : IsSaturatedOrder G d o) (S : Finset (Fin n))
    (h : G.IsClique (S : Set (Fin n))) : S.card ≤ d+1 := by
  by_cases hh : S.Nonempty
  · obtain ⟨v,hv,top⟩ := S.exists_max_image (fun v => o.symm v) hh
    have sub : S.erase v ⊆ backNeighbors G o (o.symm v) := by
      intro x hx
      obtain ⟨hne,hm⟩ := mem_erase.mp hx
      rw [mem_backNeighbors,Equiv.apply_symm_apply]
      exact ⟨h hv hm (Ne.symm hne),lt_of_le_of_ne (top _ hm) (fun h0 => hne (o.symm.injective h0))⟩
    have hc := card_le_card sub
    rw [hs,card_erase_of_mem hv] at hc
    omega
  · simp [not_nonempty_iff_eq_empty.mp hh]

def UniversalBefore (G : SimpleGraph (Fin n)) (o : Fin n ≃ Fin n) (t : ℕ)
    (v : Fin n) := (o.symm v).val < t ∧ ∀ u, (o.symm u).val < t → v ≠ u → G.Adj v u

theorem manyUniversal (hs : IsSaturatedOrder G d o)
    (ht : ∀ i, d ≤ i.val → G.IsClique (backNeighbors G o i : Set (Fin n)))
    (t : ℕ) (hdt : d < t) (htn : t ≤ n) :
    ∃ S : Finset (Fin n), 2*d+2 ≤ S.card+t ∧ ∀ v ∈ S, UniversalBefore G o t v := by
  induction t, hdt using Nat.le_induction with
  | base =>
    let i : Fin n := ⟨d,by omega⟩
    refine ⟨(Iic i).map o.toEmbedding,by rw [card_map,Fin.card_Iic]; dsimp [i]; omega,?_⟩
    have adj (v u : Fin n) (h : o.symm u < o.symm v) (hv : (o.symm v).val ≤ d) : G.Adj v u := by
      have hm : u ∈ backNeighbors G o (o.symm v) := by
        rw [hs.backNeighbors_eq_earlierVertices hv]
        exact mem_earlierVertices.mpr h
      simpa using (mem_backNeighbors.mp hm).1
    intro v hv
    have hv' : (o.symm v).val ≤ d := show o.symm v ≤ i from mem_Iic.mp (mem_map_equiv.mp hv)
    refine ⟨by omega,?_⟩
    intro u hu hne
    rcases lt_or_gt_of_ne (fun h => hne (o.symm.injective h)) with h|h
    · exact (adj u v h (by omega)).symm
    · exact adj v u h hv'
  | succ t hdt ih =>
    obtain ⟨S,hsize,good⟩ := ih (by omega)
    let i : Fin n := ⟨t,by omega⟩
    let B := backNeighbors G o i
    let X := S.filter (fun v => ¬G.Adj (o i) v)
    have dis : Disjoint X B := by
      apply disjoint_left.mpr
      exact fun v hv hb => (mem_filter.mp hv).2 (mem_backNeighbors.mp hb).1
    have old (v) (hv : v ∈ X ∪ B) : (o.symm v).val < t := by
      rcases mem_union.mp hv with a|a
      · exact (good v (mem_filter.mp a).1).1
      · exact (mem_backNeighbors.mp a).2
    have clique : G.IsClique (↑(X ∪ B) : Set (Fin n)) := by
      intro v hv u hu hne
      have gv := old v hv
      have gu := old u hu
      rcases mem_union.mp hv with a|a
      · exact (good v (mem_filter.mp a).1).2 u gu hne
      rcases mem_union.mp hu with b|b
      · exact ((good u (mem_filter.mp b).1).2 v gv hne.symm).symm
      · exact ht i (by dsimp [i]; omega) a b hne
    have cap := cliqueCap hs _ clique
    have bc : B.card=d := (hs i).trans (min_eq_left (by dsimp [i]; omega))
    rw [card_union_of_disjoint dis,bc] at cap
    refine ⟨S \ X,?_,?_⟩
    · rw [card_sdiff_of_subset (show X ⊆ S from filter_subset _ _)]
      omega
    intro v hv
    obtain ⟨a,b⟩ := mem_sdiff.mp hv
    obtain ⟨h1,h2⟩ := good v a
    refine ⟨by omega,?_⟩
    intro u hu hn
    by_cases h : (o.symm u).val < t
    · exact h2 u h hn
    · have he : o.symm u = i := Fin.ext (by dsimp [i]; omega)
      rw [show u = o i by rw [← he,Equiv.apply_symm_apply]]
      exact (of_not_not (fun hh => b (mem_filter.mpr ⟨a,hh⟩)) : G.Adj (o i) v).symm

theorem forced (hd : d<n) : 2*d+2 ≤ MT n d 0 + n := by
  obtain ⟨G,⟨_,o,hs,ht⟩,hmin⟩ := exists_minimal_dTree hd.le 0
  obtain ⟨S,hsize,good⟩ := manyUniversal hs ht n hd le_rfl
  have sub : S ⊆ G.degreeWindow 0 (n-1) := by
    intro v hv
    have he : G.neighborFinset v = univ.erase v := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset,mem_erase,mem_univ,and_true]
      exact ⟨fun h => h.ne.symm,fun h => (good v hv).2 u (o.symm u).isLt h.symm⟩
    simp [SimpleGraph.degreeWindow,← SimpleGraph.card_neighborFinset_eq_degree,he,
      card_erase_of_mem (mem_univ v)]
    omega
  have h := (card_le_card sub).trans (G.card_degreeWindow_le_degreeSpread _ _)
  omega
#print axioms forced
end Sharp
