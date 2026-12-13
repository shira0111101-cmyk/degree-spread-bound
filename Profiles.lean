import Blocks
/-! Profiles bound weights on the two parts of the boundary. X is the bound for the first
h exits and last h arrivals, Y for the remaining boundary. The functions oneF and
twoF count the internal layers. The parameter e tracks full rows with an odd repair. -/

open scoped Classical
open Finset CaroZarb CaroZarb.CliqueSchedule
noncomputable section
namespace Sharp
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {n d k L h s : ℕ}

variable {S T : Finset ℕ} {p q : Score} {i j m u x y z r t e c : ℕ}
abbrev Shape := W → ℕ
def Profile (L h : ℕ) (S : Finset ℕ) (d lo hi : ℕ) (F : Shape) : Prop :=
  ∃ q, Plan S S q ∧ fee q = d ∧
    ∀ (w b c : W) (X Y : ℕ),
      (∀ i, b i ≤ if L ≤ i+h then X else Y) →
      (∀ i, c i ≤ if i < h then X else Y) →
      q w b c ≤ F w + lo*X + hi*Y

variable {lo hi lo' hi' d' : ℕ} {F G : Shape}

theorem Profile.plus (ps : Profile L h S d lo hi F) (pt : Profile L h T d' lo' hi' G)
    (hd : Disjoint S T) :
    Profile L h (S ∪ T) (d+d') (lo+lo') (hi+hi') (fun w => F w + G w) := by
  obtain ⟨p,hp,rfl,ap⟩ := ps
  obtain ⟨q,hq,rfl,aq⟩ := pt
  refine ⟨_,hp.join hq hd,rfl,?_⟩
  intro w b c X Y hb hc
  have := ap w b c X Y hb hc
  have := aq w b c X Y hb hc
  simp only [add_mul]
  omega

theorem Profile.cast (ps : Profile L h S d lo hi F) (hd : d = d') (hl : lo=lo')
    (hu : hi=hi') (hf : ∀ w, F w = G w) : Profile L h S d' lo' hi' G := by
  rwa [← hd, ← hl, ← hu, ← funext hf]

theorem blank (S : Finset ℕ) : Profile L h S 0 0 0 (fun w => S.card*w 0) :=
  ⟨_,idle S,by simp [fee],by simp⟩

theorem Profile.pre (ps : Profile L h (row (j+h) h u) d lo hi F) (hh : 0 < h) :
    Profile L h (row j h (u+1)) d lo hi (fun w => w 0 + F w) := by
  rw [row_succ]
  simpa using (blank (L:=L) (h:=h) {j}).plus ps (by simp [small_out (show j < j+h by omega)])

def oneF (h x y c : ℕ) : Shape := fun w => (x+c)*w 0 + y*w h + x*w (2*h)
def twoF (h z y t e : ℕ) : Shape :=
  fun w => z*w 0 + y*w h + (t+e)*w (2*h) + y*w (3*h) + (z-e)*w (4*h)

theorem first (hh : 0 < h) (j x y : ℕ) (last : L ≤ j+(y+2*x)*h+h) :
    Profile L h (row j h (y+2*x+1)) 1 (1+if j<h then 1 else 0)
      (if j<h then 0 else 1) (oneF h x y 0) := by
  have p := (pairs hh j 0 x y).wrap (out_last hh) j
  simp only [add_zero] at p
  rw [← row_last, ← row_succ] at p
  refine ⟨_,p,by simp [fee],?_⟩
  intro w b c X Y hb hc
  have hb' := hb (j+(y+2*x)*h)
  have hc' := hc j
  rw [if_pos last] at hb'
  unfold oneF
  split_ifs at * <;> nlinarith

theorem second (hh : 0 < h) (j z y t : ℕ) (ok : z%2 ≤ t)
    (last : L ≤ j+(t+2*y+2*z+1)*h+h) (prev : j+(t+2*y+2*z+1)*h < L) :
    Profile L h (row j h (t+2*y+2*z+1+1)) 2 (1+if j<h then 1 else 0)
      (2+if j<h then 0 else 1) (twoF h z y t 0) := by
  have p := ((double hh j z y t ok).wrap (out_last hh) (j+h))
  rw [← row_last, ← row_succ] at p
  have q := p.wrap (out_last hh) j
  rw [← row_last, ← row_succ] at q
  refine ⟨_,q,by simp [fee],?_⟩
  intro w b c X Y hb hc
  have h1 := hb (j+(t+2*y+2*z+1)*h)
  rw [if_pos last] at h1
  have h2 := hb (j+(t+2*y+2*z)*h)
  rw [Nat.succ_mul] at prev
  rw [if_neg (by omega)] at h2
  have h3 := hc (j+h)
  rw [if_neg (by omega)] at h3
  have h4 := hc j
  unfold twoF
  simp only [Nat.sub_zero,add_zero]
  split_ifs at * <;> nlinarith


theorem oneRow (hh : 0 < h) (hj : j < h) (last : L ≤ j+(u+1)*h)
    (size : u = 2*x+y+c) (hc : c ≤ 1) :
    Profile L h (row j h (u+1)) 1 (2-c) c (oneF h x y c) := by
  rcases c with _|c
  · rw [show u=y+2*x by omega] at last ⊢
    simpa [hj] using first (L:=L) hh j x y (by rw [Nat.succ_mul] at last; omega)
  · have eq : c=0 := by omega
    subst c
    rw [show u=y+2*x+1 by omega] at last ⊢
    have p := first (L:=L) hh (j+h) x y (by simp only [Nat.succ_mul] at last ⊢; omega)
    apply (p.pre hh).cast rfl (by rw [if_neg (by omega)]) (by rw [if_neg (by omega)])
    intro w
    simp only [oneF]
    ring

theorem twoRow (hh : 0 < h) (hj : j < h) (last : L ≤ j+(u+2)*h)
    (prev : j+(u+1)*h < L) (size : u = 2*z+2*y+t) :
    ∃ e, e ≤ z ∧ e + u%2 ≤ 1 ∧
      Profile L h (row j h (u+2)) 2 (2-e) (2+e) (twoF h z y t e) := by
  by_cases hz : z%2 ≤ t
  · refine ⟨0, by omega, by omega, ?_⟩
    rw [show u=t+2*y+2*z by omega] at last prev ⊢
    simpa [hj] using second hh j z y t hz (by simp only [Nat.succ_mul] at last ⊢; omega) prev
  · have ht : t=0 := by omega
    subst t
    obtain _|z := z
    · omega
    refine ⟨1, by omega, by omega, ?_⟩
    rw [show u=1+2*y+2*z+1 by omega] at last prev ⊢
    have p := second (L:=L) hh (j+h) z y 1 (by omega)
      (by simp only [Nat.succ_mul] at last ⊢; omega)
      (by simp only [Nat.succ_mul] at prev ⊢; omega)
    apply (p.pre hh).cast rfl (by rw [if_neg (by omega)]) (by rw [if_neg (by omega)])
    intro w
    simp only [twoF,Nat.sub_zero,Nat.add_sub_cancel]
    ring

end Sharp
