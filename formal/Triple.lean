module
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring

/-! Cyclic pairs and binary columns. -/
@[expose] public section
open Finset
namespace BinarySidon
set_option autoImplicit false
noncomputable section

/-- Three possible positions, read cyclically. -/
inductive Pos where
| a | b | c
deriving DecidableEq

instance : Fintype Pos := ⟨{Pos.a, Pos.b, Pos.c}, by intro i; cases i <;> simp⟩

open Pos

theorem three : Fintype.card Pos = 3 := by decide

def next : Pos → Pos
| a => b
| b => c
| c => a

theorem next_ne (i : Pos) : next i ≠ i := by cases i <;> decide

theorem orient {i j : Pos} (h : i ≠ j) : j = next i ∨ i = next j := by
  cases i <;> cases j <;> first | exact (h rfl).elim | decide

def Two (P : Pos → Prop) : Prop := ∃ i, P i ∧ P (next i)

theorem majority (P : Pos → Prop) (h : ¬ Two P) : Two (fun i => ¬ P i) := by
  by_cases ha : P a
  · exact ⟨b, fun hb => h ⟨a, ha, hb⟩, fun hc => h ⟨c, hc, ha⟩⟩
  by_cases hb : P b
  · exact ⟨c, fun hc => h ⟨b, hb, hc⟩, ha⟩
  exact ⟨a, ha, hb⟩

theorem cover {α ι β : Type*} [Fintype ι] (s : Finset α)
    (f : ι → α → β) (u : ι → Finset β) (n : ℕ)
    (hc : ∀ a ∈ s, ∃ i, f i a ∈ u i)
    (hi : ∀ i, Set.InjOn (f i) (s : Set α)) (hn : ∀ i, #(u i) ≤ n) :
    #s ≤ Fintype.card ι * n := by
  classical
  let t (i : ι) := s.filter (fun a => f i a ∈ u i)
  have ht (i : ι) : #(t i) ≤ n := by
    refine le_trans (card_le_card_of_injOn (f i) ?_ ?_) (hn i)
    · exact fun _ ha => (mem_filter.mp ha).2
    · exact (hi i).mono (show (t i : Set α) ⊆ s from fun _ ha => (mem_filter.mp ha).1)
  have hs : s ⊆ univ.biUnion t := by
    intro x hx
    obtain ⟨i, h⟩ := hc x hx
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hx, h⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  simpa using sum_le_sum (s := (univ : Finset ι)) (fun i _ => ht i)

variable {K : Type*} [Field K]

def tri (x y : K) : Pos → K
| a => x
| b => y
| c => x + y

theorem triple_ext {x y u v : K} (i : Pos) (h : tri x y i = tri u v i)
    (k : tri x y (next i) = tri u v (next i)) : x = u ∧ y = v := by
  cases i <;> simp only [next, tri] at h k
  · exact ⟨h, k⟩
  · exact ⟨add_right_cancel (h ▸ k : x + v = u + v), h⟩
  · exact ⟨k, add_left_cancel (k ▸ h : u + y = u + v)⟩

theorem tri_mul (x y t : K) (i : Pos) : tri (x*t) (y*t) i = tri x y i * t := by
  cases i <;> simp [tri, add_mul]

theorem mul_tri (x y t : K) (i : Pos) : tri (t*x) (t*y) i = t * tri x y i := by
  cases i <;> simp [tri, mul_add]

variable [CharP K 2]

theorem sums {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≠ y) :
    x + y ≠ 0 ∧ x + y ≠ x ∧ x + y ≠ y := by
  refine ⟨fun e => h (add_right_cancel (e.trans (CharTwo.add_self_eq_zero y).symm)), ?_, ?_⟩
  · simpa using hy
  · simpa using hx

theorem tri_regular {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≠ y) (i : Pos) :
    tri x y i ≠ 0 ∧ tri x y i ≠ tri x y (next i) := by
  obtain ⟨hs, hl, hr⟩ := sums hx hy h
  cases i
  · exact ⟨hx,h⟩
  · exact ⟨hy,hr.symm⟩
  · exact ⟨hs,hl⟩

def row (z : K) := tri 1 z

theorem row_regular {z : K} (hz : z ≠ 0) (ho : z ≠ 1) (i : Pos) :
    row z i ≠ 0 ∧ row z i ≠ row z (next i) :=
  tri_regular one_ne_zero hz ho.symm i

omit [CharP K 2] in
theorem col_ext {z w t u : K} (ht : t ≠ 0) (i : Pos)
    (h : row z i*t = row w i*u) (k : row z (next i)*t = row w (next i)*u) :
    z = w ∧ t = u := by
  unfold row at h k
  rw [← tri_mul, ← tri_mul, one_mul, one_mul] at h k
  obtain ⟨e, d⟩ := triple_ext i h k
  rw [← e] at d
  exact ⟨mul_right_cancel₀ ht d, e⟩

end
end BinarySidon
