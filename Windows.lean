import Capacity
import Batch
/-! Bound a sliding window using the profile and the distinct endpoint times.
Isolate the window at zero and the windows containing excess 2h. -/

open scoped Classical
open Finset CaroZarb CaroZarb.CliqueSchedule
noncomputable section
namespace Sharp
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {n d k L h s : ℕ}

variable {q : Score} {p r A B x c y z v t e : ℕ}

theorem planRim (hpl : Plan (range L) (range L) q) (d k a : ℕ) :
    let w := win d k a
    q w (tailW L w) w ≤ q w (fun _ => 0) (fun _ => 0) + 2*(k+1) := by
  intro w
  obtain ⟨f,z,im,legal,score⟩ := hpl
  have hf := card_image_iff.mp (show ((range L).image f).card = (range L).card by rw [im])
  have he := rim (L:=L) id Function.bijective_id d k a
  have hs : ∑ i ∈ range L, (tailW L w i + w (f i)) ≤ 2*(k+1) := by
    rw [sum_add_distrib,← sum_image hf, im, sum_range, sum_range]
    rw [sum_add_distrib] at he
    exact he
  rw [← score,← score]
  refine le_trans ?_ (Nat.add_le_add_left hs _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold bill
  split <;> omega

def levels (h a b c d e : ℕ) : Shape :=
  fun w => a*w 0 + b*w h + c*w (2*h) + d*w (3*h) + e*w (4*h)

theorem levelsBound {a b c d e i : ℕ} (hk : k+1=h) (h1 : b ≤ A)
    (h3 : d ≤ A) (h4 : e ≤ A) (h0 : i > s) (h2 : ¬(s+2*h ≤ i+k ∧ i ≤ s+2*h)) :
    levels h a b c d e (win s k i) ≤ A := by
  unfold levels win wt
  split_ifs <;> simp only [mul_zero,mul_one] <;> omega

theorem windows {a b g l m : ℕ} (hk : k+1=h) (hd : d=p+2*r)
    (hm : p+r=min h d) (hfee : c+e ≤ 2*(p+r))
    (hp : Profile L h (range L) d (2*(p+r)-(c+e)) (2*r+c+e) (levels h a b g l m))
    (h0 : a ≤ A+c+e) (h1 : b ≤ A) (h2 : g ≤ A ∨ g+c+e ≤ A+2*p)
    (h3 : l ≤ A) (h4 : m ≤ A) :
    MT (d+L) d k ≤ p+A+d := by
  obtain ⟨q,pl,fe,hh⟩ := hp
  apply realize pl fe.le
  intro i
  let w := win d k i
  let b' := tailW L w
  simp only [fe,Nat.sub_self,add_zero]
  have hw (j) : w j ≤ 1 := wt_one _ _ _
  have ht (j) : b' j ≤ 1 := wt_one _ _ _
  have all : q w b' w ≤ levels h a b g l m w + 2*(p+r) := by
    by_cases hle : d ≤ h
    · have := hh w b' w 1 1 (by simpa using ht) (by simpa using hw)
      simp only [mul_one] at this
      omega
    · have hb := hh w (fun _ => 0) (fun _ => 0) 0 0 (by simp) (by simp)
      have ha : q w b' w ≤ q w (fun _ => 0) (fun _ => 0) + 2*(k+1) := planRim pl d k i
      simp only [mul_zero,add_zero] at hb
      omega
  change q w b' w ≤ _
  by_cases hi : i ≤ d
  · have H := hh w b' w 1 0 (by
      intro j; split
      · exact ht j
      · unfold b' tailW w win wt; split <;> omega) (by
      intro j; split
      · exact hw j
      · unfold w win wt; split <;> omega)
    have hs : levels h a b g l m w ≤ a := by
      unfold levels w win wt
      split_ifs <;> simp only [mul_zero,mul_one] <;> omega
    simp only [mul_zero,mul_one] at H
    omega
  by_cases hg : d+2*h ≤ i+k ∧ i ≤ d+2*h
  · have hs : levels h a b g l m w ≤ g := by
      unfold levels w win wt
      split_ifs <;> simp only [mul_zero,mul_one] <;> omega
    have H := hh w b' w 0 1 (by
      intro j; split
      · unfold b' tailW w win wt; split <;> omega
      · exact ht j) (by
      intro j; split
      · unfold w win wt; split <;> omega
      · exact hw j)
    simp only [mul_zero,mul_one] at H
    omega
  · have hs : levels h a b g l m w ≤ A := levelsBound hk h1 h3 h4 (by omega) hg
    omega

end Sharp
