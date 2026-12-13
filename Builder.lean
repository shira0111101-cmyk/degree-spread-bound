import Bridge
/-! Describe simple graphs by finite sets of earlier neighbours and count degrees directly. -/

open scoped Classical
open Finset CaroZarb CaroZarb.CliqueSchedule
noncomputable section
namespace Sharp
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {n d k L h s : ℕ}

abbrev Rows := ℕ → Finset ℕ
def Older (n : ℕ) (R : Rows) := ∀ j < n, R j ⊆ range j
variable {R : Rows}

def build (ho : Older n R) : SimpleGraph (Fin n) where
  Adj i j := j.val ∈ R i ∨ i.val ∈ R j
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by
    intro i h
    exact (lt_irrefl _ (mem_range.mp (ho _ i.isLt (h.elim id id))))⟩

theorem saturated (ho : Older n R) (hc : ∀ j < n, (R j).card = min d j) :
    IsMaximalDegenerate (build ho) d := by
  apply isMaximalDegenerate_iff_exists_saturatedOrder.mpr
  refine ⟨Equiv.refl _,?_⟩
  intro i
  rw [← hc i i.isLt]
  apply card_bij (fun j _ => j.val)
  · intro j hj
    obtain ⟨a,b⟩ := mem_backNeighbors.mp hj
    change j.val ∈ R i ∨ i.val ∈ R j at a
    change j.val < i.val at b
    exact a.resolve_right (fun h => (mem_range.mp (ho j j.isLt h)).not_ge b.le)
  · exact fun _ _ _ _ => Fin.ext
  · intro a ha
    have h := mem_range.mp (ho _ i.isLt ha)
    exact ⟨⟨a,h.trans i.isLt⟩,mem_backNeighbors.mpr ⟨Or.inl ha,h⟩,rfl⟩

def later (n : ℕ) (R : Rows) (i : ℕ) := (range n).filter fun j => i ∈ R j
theorem degree (ho : Older n R) (i : Fin n) :
    (build ho).degree i = (R i).card + (later n R i).card := by
  have eq : ((build ho).neighborFinset i).image Fin.val = R i ∪ later n R i := by
    ext a
    simp only [mem_image, SimpleGraph.mem_neighborFinset, build,mem_union,later,mem_range,mem_filter]
    constructor
    · rintro ⟨v,h,rfl⟩; exact h.imp_right (fun m => ⟨v.isLt,m⟩)
    · rintro (ha|⟨h,ha⟩)
      · exact ⟨⟨a,(mem_range.mp (ho _ i.isLt ha)).trans i.isLt⟩,Or.inl ha,rfl⟩
      · exact ⟨⟨a,h⟩,Or.inr ha,rfl⟩
  have dis : Disjoint (R i) (later n R i) := by
    apply disjoint_left.mpr
    intro j hj hm
    obtain ⟨h1,h2⟩ := mem_filter.mp hm
    exact (mem_range.mp (ho _ i.isLt hj)).not_ge (mem_range.mp (ho _ (mem_range.mp h1) h2)).le
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_image_of_injective _ Fin.val_injective,
    eq,card_union_of_disjoint dis]
end Sharp
