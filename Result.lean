import Upper
import Forced
import Example
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! The full finite-order statement, with the actual spread minima and real supremum. -/
open scoped Classical
open Finset CaroZarb CaroZarb.CliqueSchedule
noncomputable section
namespace Sharp
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {n d k L h s : ℕ}

/-- All legal triples. The last inequality is the stronger sparse-order bound. -/
theorem comparison (n d k : ℕ) (_hd : 1 ≤ d) (hn : d+1 ≤ n) :
    MD n d k ≤ MT n d k ∧ MT n d k ≤ MD n d k + d ∧
    (2*d < n → MT n d k ≤ MD n d k + 2*(k+1)) := by
  refine ⟨md_le_mt (by omega) k, upper hn k, ?_⟩
  intro h
  rw [show n=d+(n-d) by omega]
  exact narrow (by omega) k

/-- The witness has d = m³, n = d + 2m², k = 0. -/
theorem witness (m : ℕ) (hm : 3 ≤ m) :
    let b := m*m
    let d := m*b
    let n := d+b+b
    MD n d 0 ≤ b ∧ d+2 ≤ MT n d 0 + 2*b := by
  intro b d n
  have hb : 0 < b := Nat.mul_pos (by omega) (by omega)
  have h : d<n := by unfold n; omega
  have hx := forced h
  unfold n at hx ⊢
  exact ⟨Witness.exampleBound hm rfl rfl,by omega⟩

/-- Cast before subtracting so the numerator is a genuine real difference. -/
def ratios : Set ℝ := {x | ∃ n d k : ℕ, 1 ≤ d ∧ d+1 ≤ n ∧
    x = ((MT n d k : ℝ) - (MD n d k : ℝ)) / (d : ℝ)}

theorem optimal : IsLUB ratios 1 := by
  constructor
  · rintro _ ⟨n,d,k,hd,hn,rfl⟩
    have hd' : (0:ℝ)<d := by exact_mod_cast hd
    have u := (comparison n d k hd hn).2.1
    have u' : (MT n d k : ℝ) ≤ (MD n d k : ℝ) + d := by exact_mod_cast u
    rw [div_le_iff₀ hd']
    linarith
  · intro C hub
    by_contra! hC
    have hp : 0 < 1-C := by linarith
    obtain ⟨m,hm⟩ := exists_nat_gt (max 3 (3/(1-C)))
    obtain ⟨h3,h4⟩ := max_lt_iff.mp hm
    have hm3 : 3 ≤ m := by exact_mod_cast h3.le
    have hx := (div_lt_iff₀ hp).mp h4
    let b := m*m
    let d := m*b
    let n := d+b+b
    have hb : 0 < b := Nat.mul_pos (by omega) (by omega)
    have hd : 0 < d := Nat.mul_pos (by omega) hb
    have hn : d<n := by unfold n; omega
    have ub : ((MT n d 0 : ℝ) - (MD n d 0 : ℝ)) / (d : ℝ) ≤ C :=
      hub ⟨n,d,0,hd,hn,rfl⟩
    have hu := (div_le_iff₀ (show (0:ℝ)<d by exact_mod_cast hd)).mp ub
    have hgap : d+2 ≤ MT n d 0 + 2*b := (witness m hm3).2
    have hlow : MD n d 0 ≤ b := (witness m hm3).1
    have gap : (d:ℝ)+2 ≤ (MT n d 0:ℝ) + 2*(b:ℝ) := by exact_mod_cast hgap
    have low : (MD n d 0:ℝ) ≤ (b:ℝ) := by exact_mod_cast hlow
    have hp' : 3*(b:ℝ) < (d:ℝ)*(1-C) := by
      have H := mul_lt_mul_of_pos_right hx (show (0:ℝ)<b by exact_mod_cast hb)
      rw [show (d : ℝ) = (m:ℝ)*(b:ℝ) by simp [d]]
      linarith
    linarith

theorem supremum : sSup ratios = 1 :=
  optimal.csSup_eq ⟨_,2,1,0,by decide,by decide,rfl⟩

#print axioms Sharp.comparison
#print axioms Sharp.witness
#print axioms Sharp.optimal
#print axioms Sharp.supremum
end Sharp
