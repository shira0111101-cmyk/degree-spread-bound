import D5.S3.Combinatorics.Graph.DegreeSpread.CaroZarb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-! Model a retirement schedule by a permutation and a Boolean flag. Prove its score bounds the
actual degree spread of an explicitly realised d-tree. -/

open scoped Classical
open Finset CaroZarb CaroZarb.CliqueSchedule
noncomputable section
namespace Sharp
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {n d k L h s : ℕ}

/-- The initial vertices have excess exactly their exit time. -/
theorem seedDegree (r : Fin L → Fin d ⊕ Fin L) (hi : Function.Injective r)
    (j : Fin L) (v : Fin d) (hj : r j = .inl v) :
    (scheduleGraph r).degree (.inl v) = d + j.val := by
  have he : (scheduleGraph r).neighborFinset (.inl v) =
      (univ.erase v).disjSum (Iic j) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | inl a => simp [scheduleGraph_adj_seed_seed_iff, ne_comm]
    | inr a =>
      change Sum.inl v ∈ activeBefore r a.val ↔ _
      rw [inr_mem_disjSum, mem_Iic]
      simp only [activeBefore, mem_sdiff, inl_mem_disjSum, mem_univ, true_and, mem_image]
      simp only [← hj, hi.eq_iff, exists_eq_right, stepsBefore, mem_filter, mem_univ, true_and, not_lt, Fin.le_def]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, card_disjSum, card_erase_of_mem
    (mem_univ _),card_fin,Fin.card_Iic]
  have := v.isLt
  omega

def wt (a k x : ℕ) := if a ≤ x ∧ x ≤ a+k then 1 else 0
theorem windowSum {V : Type} [Fintype V] (G : SimpleGraph V) (a k : ℕ) :
    (G.degreeWindow k a).card = ∑ v, wt a k (G.degree v) := by
  simp only [SimpleGraph.degreeWindow, card_filter, wt]

abbrev W := ℕ → ℕ
abbrev Score := W → W → W → ℕ
def bill (f : ℕ → ℕ) (z : ℕ → Bool) (i : ℕ) (w b c : W) :=
  if z i then b i + c (f i) else w (f i - i)

/-- A permutation of expiry slots. Flagged positions retire a seed instead. -/
def Plan (S T : Finset ℕ) (q : Score) : Prop :=
  ∃ (f : ℕ → ℕ) (z : ℕ → Bool), S.image f = T ∧
    (∀ i ∈ S, z i = false → i ≤ f i) ∧
    ∀ w b c, (∑ i ∈ S, bill f z i w b c) = q w b c

def win (d k a : ℕ) : W := fun i => wt a k (d+i)
def tailW (L : ℕ) (w : W) : W := fun i => w (L-1-i)
def fee (q : Score) := q (fun _ => 0) (fun _ => 1) (fun _ => 0)

theorem realize {q : Score} (plan : Plan (range L) (range L) q) (cost : fee q ≤ d)
    (bound : ∀ a, let w := win d k a; q w (tailW L w) w + (d - fee q) ≤ s) :
    MT (d+L) d k ≤ s := by
  obtain ⟨f,z,im,legal,score⟩ := plan
  let F : Fin L → Fin L := fun i =>
    ⟨f i,mem_range.mp (im ▸ mem_image_of_mem f (mem_range.mpr i.isLt) : f i ∈ range L)⟩
  have hs : Function.Surjective F := by
    intro j
    have hj := mem_range.mpr j.isLt
    rw [← im] at hj
    obtain ⟨i,hi,he⟩ := mem_image.mp hj
    exact ⟨⟨i,mem_range.mp hi⟩,Fin.ext he⟩
  let e := Equiv.ofBijective F (Finite.surjective_iff_bijective.mp hs)
  let Z := fun i : Fin L => z i.val = true
  have hz : Fintype.card (Subtype Z) = fee q := by
    rw [Fintype.card_subtype, fee, ← score, sum_range]
    simp only [card_filter, bill, add_zero]
  let g := (Fintype.equivFinOfCardEq hz).toEmbedding.trans (Fin.castLEEmb cost)
  let t : Fin L → Fin d ⊕ Fin L := fun i =>
    if h : Z i then .inl (g ⟨i,h⟩) else .inr i
  let r := t ∘ e.symm
  have hi : Function.Injective r := by
    apply Function.Injective.comp _ e.symm.injective
    intro i j he
    unfold t at he
    split at he <;> split at he
    · exact congrArg Subtype.val (g.injective (Sum.inl.inj he))
    · cases he
    · cases he
    · exact Sum.inr.inj he
  let dur := fun i : Fin L => if Z i then L else f i - i.val
  have ex (j i : Fin L) : r j = .inr i ↔ j.val = i.val + dur i := by
    have aux : r j = .inr i ↔ ¬Z i ∧ j.val = f i := by
      change t (e.symm j) = .inr i ↔ ¬Z i ∧ j.val = (e i).val
      rw [← Fin.ext_iff, ← e.symm_apply_eq]
      unfold t
      split <;> simp_all only [Sum.inl_ne_inr, Sum.inr.injEq] <;> grind
    rw [aux]
    by_cases h : Z i
    · simp [dur,h]; omega
    · have := legal i (mem_range.mpr i.isLt) (Bool.not_eq_true _ |>.mp h)
      simp [dur,h,Nat.add_sub_of_le this]
  have width := card_activeBefore r hi (fun j i h => by have := (ex j i).mp h; omega)
  have tree := graphOfSchedule_isDTree r
    (fun i => ⟨width i.val, scheduleGraph_activeBefore_isClique r _⟩)
  apply (mt_le_degreeSpread tree k).trans
  apply SimpleGraph.degreeSpread_le_iff.mpr
  intro a
  let w := win d k a
  let b := tailW L w
  let A := fun i : Fin L => wt a k ((scheduleGraph r).degree (.inr i))
  let C := fun v : Fin d => wt a k ((scheduleGraph r).degree (.inl v))
  have seed (i : Subtype Z) : C (g i) = w (f i.val) := by
    have hr : r (e i.val) = .inl (g i) := by simp [r,t,i.property]
    unfold C
    rw [seedDegree r hi _ _ hr]
    rfl
  have seeds : (∑ v, C v) ≤ (∑ i : Fin L, if Z i then w (f i) else 0) + (d - fee q) := by
    rw [← sum_filter, sum_subtype _ (by simp : ∀ x, x ∈ univ.filter Z ↔ Z x)]
    rw [← sum_add_sum_compl (univ.map g) C, sum_map]
    apply Nat.add_le_add
    · exact (sum_congr rfl fun i _ => seed i).le
    · calc
        _ ≤ ∑ _v ∈ (univ.map g)ᶜ, (1 : ℕ) := sum_le_sum fun i _ => by
          unfold C wt; split <;> omega
        _ = d - fee q := by simp [card_compl, hz]
  have arr (i : Fin L) : (if Z i then w (f i) else 0) + A i = bill f z i.val w b w := by
    unfold A
    rw [scheduleGraph_degree_arrival dur r ex i (width _)]
    change _ + w _ = _
    by_cases h : Z i
    · simp [dur,h,bill,show z i = true from h,b,tailW,min_eq_right (show L-1-i.val ≤ L by omega),add_comm]
    · have hh := show f i < L from (F i).isLt
      have h' : z i = false := Bool.not_eq_true _ |>.mp h
      simp [dur,h,bill,h',min_eq_left (show f i-i.val ≤ L-1-i.val by omega)]
  rw [windowSum, ← (@finSumFinEquiv d L).sum_comp, Fintype.sum_sum_type]
  simp only [graphOfSchedule_degree]
  change (∑ v, C v) + ∑ i, A i ≤ _
  have bb := bound a
  change q w b w + (d - fee q) ≤ s at bb
  rw [← score, sum_range, ← sum_congr (show (univ : Finset (Fin L)) = univ from rfl) (fun i _ => arr i), sum_add_distrib] at bb
  omega
end Sharp
