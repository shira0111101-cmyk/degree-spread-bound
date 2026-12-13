-- Adapted from the-omega-institute/trureturing (Apache-2.0), see NOTICE.md.
/- GID: D5/S3/Combinatorics/Graph/DegreeSpread/CaroZarb
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/DegreeSpread/CaroZarb
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform additive degree spread comparison and common normalized limits. -/

import D5.S3.Combinatorics.Graph.DegreeSpread.GraphClasses
import D5.S3.Combinatorics.Graph.DegreeSpread.CliqueSchedule
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Lattice.Nat

/-! # Caro–Zarb's degree spread comparison

The finite comparison proves the uniform additive conjecture following
[Problem 35](https://arxiv.org/html/2612.16300v1#Thmtheorem35). Gluing `d`-trees
along their initial cliques gives the subadditivity estimate for the common limit.
-/

set_option autoImplicit false

noncomputable section FiniteComparison

open scoped BigOperators Classical

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The vertices whose degrees lie in the inclusive window `[a, a + k]`. -/
def degreeWindow (G : SimpleGraph V) (k a : ℕ) : Finset V :=
  Finset.univ.filter fun v => a ≤ G.degree v ∧ G.degree v ≤ a + k

/-- The largest number of vertices in a degree window of `k + 1` consecutive integers. -/
def degreeSpread (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (Finset.range (Fintype.card V + 1)).sup fun a => (G.degreeWindow k a).card

theorem card_degreeWindow_le_degreeSpread (G : SimpleGraph V) (k a : ℕ) :
    (G.degreeWindow k a).card ≤ G.degreeSpread k := by
  by_cases ha : a < Fintype.card V + 1
  · exact Finset.le_sup (f := fun b => (G.degreeWindow k b).card) (Finset.mem_range.mpr ha)
  · have hEmpty : G.degreeWindow k a = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      change v ∈ Finset.univ.filter (fun w => a ≤ G.degree w ∧ G.degree w ≤ a + k) at hv
      have hLower := (Finset.mem_filter.mp hv).2.1
      have hUpper := SimpleGraph.degree_lt_card_verts (G := G) v
      omega
    simp [hEmpty]

theorem degreeSpread_le_iff {G : SimpleGraph V} {k b : ℕ} :
    G.degreeSpread k ≤ b ↔ ∀ a, (G.degreeWindow k a).card ≤ b :=
  ⟨fun h a => (G.card_degreeWindow_le_degreeSpread k a).trans h,
    fun h => Finset.sup_le fun a _ => h a⟩

/-- A degree-preserving injection outside `unmatched` bounds each window separately. -/
theorem card_degreeWindow_le_add_of_degree_match (H : SimpleGraph V) (G : SimpleGraph W)
    (unmatched : Finset V) (f : V → W)
    (hf : Set.InjOn f {v | v ∉ unmatched})
    (hdegree : ∀ v ∉ unmatched, H.degree v = G.degree (f v)) (k a : ℕ) :
    (H.degreeWindow k a).card ≤ (G.degreeWindow k a).card + unmatched.card := by
  let window := H.degreeWindow k a
  let target := G.degreeWindow k a
  have hMatched : (window \ unmatched).card ≤ target.card := by
    apply Finset.card_le_card_of_injOn f
    · intro v hv
      obtain ⟨hvWindow, hvUnmatched⟩ := Finset.mem_sdiff.mp (show v ∈ window \ unmatched from hv)
      change f v ∈ target
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hdegree v hvUnmatched]
      exact (Finset.mem_filter.mp hvWindow).2
    · intro u hu v hv heq
      exact hf (Finset.mem_sdiff.mp (show u ∈ window \ unmatched from hu)).2
        (Finset.mem_sdiff.mp (show v ∈ window \ unmatched from hv)).2 heq
  calc
    window.card ≤ (window \ unmatched).card + unmatched.card := Finset.card_le_card_sdiff_add_card
    _ ≤ target.card + unmatched.card := Nat.add_le_add_right hMatched _

/-- The same exceptional set bounds the spread at every window width. -/
theorem degreeSpread_le_add_of_degree_match (H : SimpleGraph V) (G : SimpleGraph W)
    (unmatched : Finset V) (f : V → W)
    (hf : Set.InjOn f {v | v ∉ unmatched})
    (hdegree : ∀ v ∉ unmatched, H.degree v = G.degree (f v))
    (k b : ℕ) (hUnmatched : unmatched.card ≤ b) :
    H.degreeSpread k ≤ G.degreeSpread k + b := by
  apply degreeSpread_le_iff.mpr
  intro a
  exact (H.card_degreeWindow_le_add_of_degree_match G unmatched f hf hdegree k a).trans
    (Nat.add_le_add (G.card_degreeWindow_le_degreeSpread k a) hUnmatched)

end SimpleGraph

namespace CaroZarb

open CaroZarb.CliqueSchedule
open ColorableInducedSubgraph (earlierNeighbors)

variable {d L n : ℕ}

/-- The schedule graph indexed by positions, with the seeds first. -/
def graphOfSchedule (retire : Fin L → Fin d ⊕ Fin L) : SimpleGraph (Fin (d + L)) :=
  (scheduleGraph retire).comap (@finSumFinEquiv d L).symm

theorem graphOfSchedule_degree (retire : Fin L → Fin d ⊕ Fin L)
    (v : Fin d ⊕ Fin L) :
    (graphOfSchedule retire).degree (finSumFinEquiv v) = (scheduleGraph retire).degree v := by
  let e := @finSumFinEquiv d L
  let iso : graphOfSchedule retire ≃g scheduleGraph retire :=
    SimpleGraph.Iso.comap e.symm (scheduleGraph retire)
  have hVertex : iso (e v) = v := e.symm_apply_apply v
  exact (iso.degree_eq (e v)).symm.trans
    (congrArg (fun x => (scheduleGraph retire).degree x) hVertex)

theorem schedulePosition_eq_val (v : Fin d ⊕ Fin L) :
    schedulePosition v = (finSumFinEquiv v).val := by
  cases v <;> rfl

theorem graphOfSchedule_backNeighbors (retire : Fin L → Fin d ⊕ Fin L) (i : Fin L) :
    backNeighbors (graphOfSchedule retire) (Equiv.refl _) (finSumFinEquiv (.inr i)) =
      (activeBefore retire i.val).map (@finSumFinEquiv d L).toEmbedding := by
  ext v
  rw [mem_backNeighbors, Finset.mem_map_equiv, ← scheduleGraph_earlierNeighbors retire i]
  simp only [graphOfSchedule, SimpleGraph.comap_adj, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply, earlierNeighbors, Finset.mem_filter,
    SimpleGraph.mem_neighborFinset, schedulePosition_eq_val, Fin.lt_def]

theorem graphOfSchedule_isDTree (retire : Fin L → Fin d ⊕ Fin L)
    (hActive : ∀ i : Fin L, (activeBefore retire i.val).card = d ∧
      (scheduleGraph retire).IsClique (activeBefore retire i.val : Set (Fin d ⊕ Fin L))) :
    IsDTree (graphOfSchedule retire) d := by
  let e := @finSumFinEquiv d L
  refine ⟨Nat.le_add_right d L, Equiv.refl _, ?_, ?_⟩
  · intro i
    obtain ⟨v, rfl⟩ := e.surjective i
    cases v with
    | inl seed =>
      have hRow :
          backNeighbors (graphOfSchedule retire) (Equiv.refl _) (e (.inl seed)) =
            earlierVertices (Equiv.refl _) (e (.inl seed)) := by
        ext v
        rw [mem_backNeighbors, mem_earlierVertices]
        simp only [Equiv.refl_symm, Equiv.refl_apply]
        refine ⟨And.right, fun hlt => ⟨?_, hlt⟩⟩
        obtain ⟨w, rfl⟩ := e.surjective v
        change (scheduleGraph retire).Adj (e.symm (e (.inl seed))) (e.symm (e w))
        rw [e.symm_apply_apply (.inl seed), e.symm_apply_apply w]
        cases w with
        | inl other =>
          exact (scheduleGraph_adj_seed_seed_iff retire seed other).mpr
            (fun h => hlt.ne (by rw [h]))
        | inr j =>
          change d + j.val < seed.val at hlt
          have hs := seed.isLt
          omega
      rw [hRow, card_earlierVertices]
      exact (min_eq_right seed.isLt.le).symm
    | inr j =>
      rw [graphOfSchedule_backNeighbors retire j, Finset.card_map, (hActive j).1]
      exact (min_eq_left (Nat.le_add_right d j.val)).symm
  · intro i hi
    obtain ⟨v, rfl⟩ := e.surjective i
    cases v with
    | inl seed =>
      change d ≤ seed.val at hi
      exact (Nat.not_le_of_lt seed.isLt hi).elim
    | inr j =>
      rw [graphOfSchedule_backNeighbors retire j]
      intro u hu v hv hne
      change u ∈ (activeBefore retire j.val).map e.toEmbedding at hu
      change v ∈ (activeBefore retire j.val).map e.toEmbedding at hv
      exact (hActive j).2 (Finset.mem_map_equiv.mp hu) (Finset.mem_map_equiv.mp hv)
        (fun h => hne (e.symm.injective h))

theorem exists_dTree (hn : d ≤ n) : ∃ G : SimpleGraph (Fin n), IsDTree G d := by
  rw [show n = d + (n - d) by omega]
  let retire : Fin (n - d) → Fin d ⊕ Fin (n - d) := Sum.inr
  refine ⟨graphOfSchedule retire, graphOfSchedule_isDTree retire fun i => ⟨?_, ?_⟩⟩
  · exact card_activeBefore retire (fun _ _ h => Sum.inr.inj h)
      (fun step i h => (congrArg Fin.val (show step = i from Sum.inr.inj h)).ge) i.val
  · exact scheduleGraph_activeBefore_isClique retire i.val

/-- The attainable spreads over edge-maximal `d`-degenerate graphs. -/
def maximalDegenerateSpreads (n d k : ℕ) : Set ℕ :=
  {s | ∃ G : SimpleGraph (Fin n), IsMaximalDegenerate G d ∧ G.degreeSpread k = s}

/-- The attainable spreads over `d`-trees. -/
def dTreeSpreads (n d k : ℕ) : Set ℕ :=
  {s | ∃ G : SimpleGraph (Fin n), IsDTree G d ∧ G.degreeSpread k = s}

/-- The paper's `MD(n,d,k)`, attained when `d ≤ n`. -/
def MD (n d k : ℕ) : ℕ := sInf (maximalDegenerateSpreads n d k)

/-- The paper's `MT(n,d,k)`, attained when `d ≤ n`. -/
def MT (n d k : ℕ) : ℕ := sInf (dTreeSpreads n d k)

theorem exists_minimal_maximalDegenerate (hn : d ≤ n) (k : ℕ) :
    ∃ G : SimpleGraph (Fin n), IsMaximalDegenerate G d ∧ G.degreeSpread k = MD n d k := by
  obtain ⟨G, hG⟩ := exists_dTree hn
  change MD n d k ∈ maximalDegenerateSpreads n d k
  exact Nat.sInf_mem (s := maximalDegenerateSpreads n d k)
    ⟨G.degreeSpread k, G, hG.isMaximalDegenerate, rfl⟩

theorem exists_minimal_dTree (hn : d ≤ n) (k : ℕ) :
    ∃ G : SimpleGraph (Fin n), IsDTree G d ∧ G.degreeSpread k = MT n d k := by
  obtain ⟨G, hG⟩ := exists_dTree hn
  change MT n d k ∈ dTreeSpreads n d k
  exact Nat.sInf_mem (s := dTreeSpreads n d k) ⟨G.degreeSpread k, G, hG, rfl⟩

theorem md_le_degreeSpread {G : SimpleGraph (Fin n)} (hG : IsMaximalDegenerate G d) (k : ℕ) :
    MD n d k ≤ G.degreeSpread k :=
  Nat.sInf_le (s := maximalDegenerateSpreads n d k) ⟨G, hG, rfl⟩

theorem mt_le_degreeSpread {G : SimpleGraph (Fin n)} (hG : IsDTree G d) (k : ℕ) :
    MT n d k ≤ G.degreeSpread k :=
  Nat.sInf_le (s := dTreeSpreads n d k) ⟨G, hG, rfl⟩

theorem md_le_mt (hn : d ≤ n) (k : ℕ) : MD n d k ≤ MT n d k := by
  obtain ⟨G, hG, hMin⟩ := exists_minimal_dTree hn k
  exact (md_le_degreeSpread hG.isMaximalDegenerate k).trans_eq hMin

end CaroZarb
end FiniteComparison
