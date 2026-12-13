import Narrow
/-! Build local matchings by inserting one link or flagged slot at a time.
In a block of four positions, swap (0,2) and (1,3). -/

open scoped Classical
open Finset CaroZarb CaroZarb.CliqueSchedule
noncomputable section
namespace Sharp
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {n d k L h s : ℕ}

variable {S T U V : Finset ℕ} {p q : Score} {i j m u x y z : ℕ}

theorem Plan.change (hp : Plan S T p) (he : ∀ w b c, p w b c = q w b c) : Plan S T q := by
  rwa [show q=p from (funext fun w => funext fun b => funext fun c => he w b c).symm]

theorem Plan.join (hs : Plan S T p) (hu : Plan U V q) (dis : Disjoint S U) :
    Plan (S ∪ U) (T ∪ V) (fun w b c => p w b c + q w b c) := by
  obtain ⟨f,z,hf,hz,hp⟩ := hs
  obtain ⟨g,t,hg,ht,hq⟩ := hu
  let F := fun i => if i ∈ S then f i else g i
  let Z := fun i => if i ∈ S then z i else t i
  have nd : ∀ i ∈ U, i ∉ S := fun _ h hh => disjoint_left.mp dis hh h
  refine ⟨F,Z,?_,?_,?_⟩
  · rw [image_union, image_congr (s:=S) (f:=F) (g:=f) (by intro i hi; change i ∈ S at hi; simp [F,hi]),
       image_congr (s:=U) (f:=F) (g:=g) (by intro i hi; simp [F,nd i hi]),hf,hg]
  · intro i hi
    rcases mem_union.mp hi with h|h
    · simpa [F,Z,h] using hz i h
    · simpa [F,Z,nd i h] using ht i h
  · intro w b c
    dsimp only
    rw [sum_union dis, ← hp, ← hq]
    congr 1
    · apply sum_congr rfl; intro i hi; simp [F,Z,bill,hi]
    · apply sum_congr rfl; intro i hi; simp [F,Z,bill,nd i hi]

theorem link (hij : i ≤ j) : Plan {i} {j} (fun w _ _ => w (j-i)) := by
  exact ⟨fun _ => j, fun _ => false, by simp, by simpa, by simp [bill]⟩

theorem cross (i j : ℕ) : Plan {i} {j} (fun _ b c => b i + c j) := by
  exact ⟨fun _ => j, fun _ => true, by simp, by simp, by simp [bill]⟩

theorem Plan.put (hp : Plan S T p) (h : i ∉ S) (hij : i ≤ j) :
    Plan (insert i S) (insert j T) (fun w b c => w (j-i) + p w b c) := by
  simpa using Plan.join (link hij) hp (by simpa)

theorem Plan.wrap (hp : Plan S T p) (h : i ∉ S) (j : ℕ) :
    Plan (insert i S) (insert j T) (fun w b c => b i + c j + p w b c) := by
  simpa using Plan.join (cross i j) hp (by simpa)

theorem idle (S : Finset ℕ) : Plan S S (fun w _ _ => S.card * w 0) :=
  ⟨id, fun _ => false, by simp, by simp, by simp [bill]⟩

def row (j h u : ℕ) := (range u).image fun i => j + i*h
theorem mem_row {a : ℕ} : a ∈ row j h u ↔ ∃ i < u, j+i*h = a := by
  simp [row]
theorem row_min {a : ℕ} (ha : a ∈ row j h u) : j ≤ a := by
  obtain ⟨i,_,rfl⟩ := mem_row.mp ha; omega
theorem small_out {a : ℕ} (ha : a < j) : a ∉ row j h u :=
  fun hm => ha.not_ge (row_min hm)

@[simp] theorem row_zero : row j h 0 = ∅ := by simp [row]
theorem row_succ : row j h (u+1) = insert j (row (j+h) h u) := by
  ext a
  rw [mem_row, mem_insert, mem_row]
  constructor
  · rintro ⟨_|i,h1,h2⟩
    · left; simpa using h2.symm
    · right; rw [Nat.succ_mul] at h2; exact ⟨i,by omega,by omega⟩
  · rintro (rfl|⟨i,hi,rfl⟩)
    · exact ⟨0,by omega,by simp⟩
    · exact ⟨i+1,by omega,by rw [Nat.succ_mul]; omega⟩
theorem row_last : row j h (u+1) = insert (j+u*h) (row j h u) := by
  simp [row,range_add_one]

theorem out_last (hh : 0 < h) : j+u*h ∉ row j h u := by
  rw [mem_row]
  rintro ⟨i,hi,he⟩
  have := Nat.mul_lt_mul_of_pos_right hi hh
  omega



theorem singles (hh : 0 < h) (j t m : ℕ) :
    Plan (row j h m) (row (j+t) h m) (fun w _ _ => m*w t) := by
  induction m generalizing j with
  | zero => simpa  using idle ∅
  | succ m ih =>
    rw [row_succ,row_succ,add_right_comm j t h]
    apply Plan.change ((ih (j+h)).put (small_out (by omega : j < j+h)) (Nat.le_add_right j t))
    intro w b c
    simp [ Nat.succ_mul,add_comm]

/-- Single-step transpositions producing a low and a high endpoint. -/
theorem pairs (hh : 0 < h) (j t x y : ℕ) :
    Plan (row j h (y+2*x)) (row (j+h+t) h (y+2*x))
      (fun w _ _ => x*(w t + w (2*h+t)) + y*w (h+t)) := by
  induction x generalizing j with
  | zero => simpa [add_assoc] using singles hh j (h+t) y
  | succ x ih =>
    rw [show y+2*(x+1)=y+2*x+1+1 by omega, row_succ,row_succ,row_succ,row_succ]
    have P := (ih (j+h+h)).put (small_out (by omega : j+h < j+h+h))
      (show j+h ≤ j+h+t by omega)
    have Q := P.put (by simp only [mem_insert]; exact not_or.mpr ⟨by omega,small_out (by omega)⟩ :
       j ∉ insert (j+h) (row (j+h+h) h (y+2*x))) (show j ≤ j+h+t+h by omega)
    rw [insert_comm (j+h+t),show j+h+t+h+h=j+h+h+h+t by omega]
    apply Q.change
    intro w b c
    rw [show j+h+t+h-j=2*h+t by omega,Nat.add_sub_cancel_left,Nat.succ_mul x]
    omega


theorem lead3 (hh : 0 < h) {t : ℕ} (hp : Plan (row (j+h+h+h) h t) (row (j+h+h+h+h+h) h t) p) :
    Plan (row j h (t+1+1+1)) (row (j+h+h) h (t+1+1+1))
       (fun w b c => w (4*h) + w (2*h) + w (0*h) + p w b c) := by
    have A2 := hp.put (by simp only [mem_row]; grind : j+h+h ∉ row (j+h+h+h) h t) (show j+h+h ≤ j+h+h by omega)
    have A1 := A2.put (by simp only [mem_insert,mem_row]; grind : j+h ∉ insert (j+h+h) (row (j+h+h+h) h t)) (show j+h ≤ j+h+h+h by omega)
    have A0 := A1.put (by simp only [mem_insert,mem_row]; grind : j ∉ insert (j+h) (insert (j+h+h) (row (j+h+h+h) h t))) (show j ≤ j+h+h+h+h by omega)
    simp only [row_succ]
    have hset : insert (j+h+h+h+h) (insert (j+h+h+h) (insert (j+h+h) (row (j+h+h+h+h+h) h t))) = insert (j+h+h) (insert (j+h+h+h) (insert (j+h+h+h+h) (row (j+h+h+h+h+h) h t))) := by
      ext a; simp only [mem_insert]; tauto
    rw [hset] at A0
    apply A0.change
    intro w b c
    have e0 : j+h+h+h+h - (j) = 4*h := by omega
    have e1 : j+h+h+h - (j+h) = 2*h := by omega
    have e2 : j+h+h - (j+h+h) = 0*h := by omega
    rw [e0,e1,e2]
    omega

theorem lead4 (hh : 0 < h) {t : ℕ} (hp : Plan (row (j+h+h+h+h) h t) (row (j+h+h+h+h+h+h) h t) p) :
    Plan (row j h (t+1+1+1+1)) (row (j+h+h) h (t+1+1+1+1))
       (fun w b c => w (4*h) + w (4*h) + w (0*h) + w (0*h) + p w b c) := by
    have A3 := hp.put (by simp only [mem_row]; grind : j+h+h+h ∉ row (j+h+h+h+h) h t) (show j+h+h+h ≤ j+h+h+h by omega)
    have A2 := A3.put (by simp only [mem_insert,mem_row]; grind : j+h+h ∉ insert (j+h+h+h) (row (j+h+h+h+h) h t)) (show j+h+h ≤ j+h+h by omega)
    have A1 := A2.put (by simp only [mem_insert,mem_row]; grind : j+h ∉ insert (j+h+h) (insert (j+h+h+h) (row (j+h+h+h+h) h t))) (show j+h ≤ j+h+h+h+h+h by omega)
    have A0 := A1.put (by simp only [mem_insert,mem_row]; grind : j ∉ insert (j+h) (insert (j+h+h) (insert (j+h+h+h) (row (j+h+h+h+h) h t)))) (show j ≤ j+h+h+h+h by omega)
    simp only [row_succ]
    have hset : insert (j+h+h+h+h) (insert (j+h+h+h+h+h) (insert (j+h+h) (insert (j+h+h+h) (row (j+h+h+h+h+h+h) h t)))) = insert (j+h+h) (insert (j+h+h+h) (insert (j+h+h+h+h) (insert (j+h+h+h+h+h) (row (j+h+h+h+h+h+h) h t)))) := by
      ext a; simp only [mem_insert]; tauto
    rw [hset] at A0
    apply A0.change
    intro w b c
    have e0 : j+h+h+h+h - (j) = 4*h := by omega
    have e1 : j+h+h+h+h+h - (j+h) = 4*h := by omega
    have e2 : j+h+h - (j+h+h) = 0*h := by omega
    have e3 : j+h+h+h - (j+h+h+h) = 0*h := by omega
    rw [e0,e1,e2,e3]
    omega

theorem double (hh : 0 < h) (j z y t : ℕ) (ok : z%2 ≤ t) :
    Plan (row j h (t+2*y+2*z)) (row (j+h+h) h (t+2*y+2*z))
      (fun w _ _ => z*(w 0+w (4*h)) + y*(w h+w (3*h)) + t*w (2*h)) := by
  induction z using Nat.twoStepInduction generalizing j t with
  | zero =>
    simpa [show 2*h+h=3*h by omega, show h+h=2*h by omega, add_assoc] using pairs hh j h y t
  | one =>
    obtain _|t := t
    · norm_num at ok
    rw [show t.succ+2*y+2*1=t+2*y+1+1+1 by omega]
    apply (lead3 hh (pairs hh (j+h+h+h) h y t)).change
    intro w b c
    simp only [zero_mul,show 2*h+h=3*h by omega,show h+h=2*h by omega,one_mul,Nat.succ_mul t]
    omega
  | more z ih _ =>
    rw [show t+2*y+2*(z+2)=t+2*y+2*z+1+1+1+1 by omega]
    apply (lead4 hh (ih (j+h+h+h+h) t (by omega))).change
    intro w b c
    simp only [zero_mul, Nat.add_mul z]
    omega

end Sharp
