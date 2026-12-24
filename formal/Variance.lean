module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The sliding count of integer Sidon marks with an arbitrary set of shifts. -/
@[expose] public section
open Finset
namespace BinarySidon
set_option autoImplicit false
noncomputable section

namespace Smoothing

def shifted (S : Finset ℤ) (u : ℤ) := S.image (fun i => i + u)

def sidon (S : Finset ℤ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S, i+j = k+l →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k)

variable {S J I : Finset ℤ} {u v : ℤ}

theorem size (S : Finset ℤ) (u : ℤ) : #(shifted S u) = #S :=
  card_image_of_injective _ (fun _ _ h => add_right_cancel h)

theorem overlap (h : sidon S) (hne : u ≠ v) : #(shifted S u ∩ shifted S v) ≤ 1 := by
  refine card_le_one.mpr ?_
  intro a ha b hb
  obtain ⟨i,hi,hi'⟩ := mem_image.mp (mem_inter.mp ha).1
  obtain ⟨j,hj,hj'⟩ := mem_image.mp (mem_inter.mp ha).2
  obtain ⟨k,hk,hk'⟩ := mem_image.mp (mem_inter.mp hb).1
  obtain ⟨l,hl,hl'⟩ := mem_image.mp (mem_inter.mp hb).2
  have := h i hi l hl k hk j hj (by omega)
  omega

def hit (S : Finset ℤ) (u j : ℤ) : ℝ := if j ∈ shifted S u then 1 else 0
def count (S I : Finset ℤ) (j : ℤ) : ℝ := ∑ u ∈ I, hit S u j

theorem crossing (S J : Finset ℤ) (u v : ℤ) :
    ∑ j ∈ J, hit S u j * hit S v j = (#(J ∩ (shifted S u ∩ shifted S v)) : ℝ) := by
  have h (j : ℤ) : hit S u j * hit S v j = if j ∈ shifted S u ∩ shifted S v then (1:ℝ) else 0 := by
    by_cases a : j ∈ shifted S u <;> by_cases b : j ∈ shifted S v <;> simp [hit,a,b]
  simp_rw [h]
  simpa using sum_ite_mem J (shifted S u ∩ shifted S v) (fun _ => (1:ℝ))

theorem total (hJ : ∀ u ∈ I, shifted S u ⊆ J) :
    ∑ j ∈ J, count S I j = (#I : ℝ) * #S := by
  unfold count
  rw [sum_comm]
  have h (u : ℤ) (hu : u ∈ I) : ∑ j ∈ J, hit S u j = (#S : ℝ) := by
    simp [inter_eq_right.mpr (hJ u hu),size,hit]
  rw [sum_congr rfl h]
  simp

theorem square_bound (hs : sidon S) (I J : Finset ℤ) :
    ∑ j ∈ J, (count S I j)^2 ≤ (#I:ℝ) * (#S + (#I:ℝ) - 1) := by
  have h (u v : ℤ) : ∑ j ∈ J, hit S u j * hit S v j ≤
      (if u = v then (#S:ℝ)-1 else 0) + 1 := by
    rw [crossing]
    split_ifs with e
    · subst v
      rw [inter_self, sub_add_cancel]
      have h : #(J ∩ shifted S u) ≤ #(shifted S u) := card_le_card inter_subset_right
      rw [size] at h
      exact Nat.cast_le.mpr h
    · rw [zero_add]
      have h : #(J ∩ (shifted S u ∩ shifted S v)) ≤ 1 :=
        (card_le_card inter_subset_right).trans (overlap hs e)
      exact_mod_cast h
  have by_row (u : ℤ) (hu : u ∈ I) :
      ∑ v ∈ I, ∑ j ∈ J, hit S u j * hit S v j ≤ (#S:ℝ) + #I - 1 := by
    refine (sum_le_sum (fun v _ => h u v)).trans ?_
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left hu]
    simp
    linarith
  calc
    _ = ∑ u ∈ I, ∑ v ∈ I, ∑ j ∈ J, hit S u j * hit S v j := by
      simp only [count, sq, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ _u ∈ I, ((#S:ℝ) + #I - 1) := sum_le_sum by_row
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem variance (hs : sidon S) (hJ : ∀ u ∈ I, shifted S u ⊆ J) (m : ℝ) :
    ∑ j ∈ J, (count S I j - m)^2 ≤
      (#I:ℝ) * (#S + (#I:ℝ) - 1) - 2*m*#I*#S + #J*m^2 := by
  have e (j : ℤ) : (count S I j - m)^2 = count S I j^2 - 2*m*count S I j + m^2 := by ring
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum,total hJ, sum_const,nsmul_eq_mul]
  linarith only [square_bound hs I J]

end Smoothing

end
end BinarySidon
