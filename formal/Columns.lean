module
public import Triple
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Charging columns containing two deleted entries. -/
@[expose] public section
open Finset
namespace BinarySidon
set_option autoImplicit false
noncomputable section

open Pos

variable {K : Type*} [Field K] [DecidableEq K]

/-- The nonzero part of a finite binary subspace, and a set of retained marks. -/
structure Window (K : Type*) [Field K] [DecidableEq K] where
  U : Finset K
  V : Finset K
  nz : ∀ s ∈ U, s ≠ 0
  add : ∀ s ∈ U, ∀ t ∈ U, s ≠ t → s+t ∈ U
  subset : V ⊆ U
  ratio : ∀ z : K, z ≠ 0 → z ≠ 1 → #((V ×ˢ V).filter fun p => p.1 = z*p.2) ≤ 2
  prod : ∀ t : K, t ≠ 0 → #((V ×ˢ V).filter fun p => p.1*p.2 = t) ≤ 4

namespace Window
variable (W : Window K)

def removed := W.U \ W.V
def col (z : K) := W.U.filter fun t => z*t ∈ W.U

theorem mem {z t : K} : t ∈ W.col z ↔ t ∈ W.U ∧ z*t ∈ W.U := mem_filter

theorem nz_col {z t : K} (h : t ∈ W.col z) : t ≠ 0 := W.nz _ ((W.mem).mp h).1

theorem closed {z s t : K} (hz : z ≠ 0) (hs : s ∈ W.col z)
    (ht : t ∈ W.col z) (hne : s ≠ t) : s+t ∈ W.col z := by
  obtain ⟨a,b⟩ := W.mem.mp hs
  obtain ⟨c,d⟩ := W.mem.mp ht
  rw [W.mem, mul_add]
  exact ⟨W.add _ a _ c hne, W.add _ b _ d (fun e => hne (mul_left_cancel₀ hz e))⟩

theorem entry {z t : K} (ho : z ≠ 1) (ht : t ∈ W.col z) (i : Pos) :
    row z i * t ∈ W.U := by
  have hn := W.nz_col ht
  obtain ⟨a,b⟩ := W.mem.mp ht
  cases i
  · simpa only [row, tri, one_mul] using a
  · exact b
  · simp only [row, tri, add_mul, one_mul]
    exact W.add _ a _ b (fun e => ho (mul_right_cancel₀ hn (e.symm.trans (one_mul t).symm)))

theorem fixed_pair {s : Finset K} {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≠ y)
    (hg : ∀ t ∈ s, x*t ∈ W.V ∧ y*t ∈ W.V) : #s ≤ 2 := by
  have ho : x / y ≠ 1 := fun e => h (by rw [← div_mul_cancel₀ x hy, e, one_mul])
  refine le_trans (card_le_card_of_injOn (fun t => (x*t,y*t)) ?_ ?_)
    (W.ratio _ (div_ne_zero hx hy) ho)
  · intro t ht
    exact mem_filter.mpr ⟨mem_product.mpr (hg t ht), by
      change x*t = x/y*(y*t)
      rw [← mul_assoc, div_mul_cancel₀ x hy]⟩
  · intro a _ b _ e
    exact mul_left_cancel₀ hx (congrArg Prod.fst e)

def bad (z : K) : Finset K := by
  classical
  exact (W.col z).filter fun t => Two (fun i => row z i * t ∉ W.V)

theorem mem_bad {z t : K} : t ∈ W.bad z ↔
    t ∈ W.col z ∧ Two (fun i => row z i * t ∉ W.V) := by
  classical
  exact mem_filter

theorem bad_total (S : Finset K) (hS : ∀ z ∈ S, z ≠ 1) :
    ∑ z ∈ S, #(W.bad z) ≤ 3 * (#W.removed)^2 := by
  let f (i : Pos) (p : Σ _ : K, K) := (row p.1 i*p.2, row p.1 (next i)*p.2)
  rw [← card_sigma, ← three]
  apply cover _ f (fun _ => W.removed ×ˢ W.removed)
  · intro p hp
    obtain ⟨hz,hb⟩ := mem_sigma.mp hp
    obtain ⟨hc,i,a,b⟩ := W.mem_bad.mp hb
    exact ⟨i, mem_product.mpr ⟨mem_sdiff.mpr ⟨W.entry (hS _ hz) hc i,a⟩,
      mem_sdiff.mpr ⟨W.entry (hS _ hz) hc (next i),b⟩⟩⟩
  · rintro i ⟨z,t⟩ ha ⟨w,u⟩ _ e
    have ht := W.nz_col (W.mem_bad.mp (mem_sigma.mp ha).2).1
    obtain ⟨rfl,rfl⟩ := col_ext ht i (congrArg Prod.fst e) (congrArg Prod.snd e)
    rfl
  · intro i
    rw [card_product, sq]

variable [CharP K 2]

theorem column_bound {z : K} (hz : z ≠ 0) (ho : z ≠ 1) :
    #(W.col z) ≤ #(W.bad z) + 6 := by
  classical
  let t (i : Pos) := (W.col z).filter fun u => row z i*u ∈ W.V ∧ row z (next i)*u ∈ W.V
  have ht (i : Pos) : #(t i) ≤ 2 := by
    obtain ⟨a,b⟩ := row_regular hz ho i
    exact W.fixed_pair a (row_regular hz ho (next i)).1 b (fun _ h => (mem_filter.mp h).2)
  have hc : W.col z ⊆ W.bad z ∪ univ.biUnion t := by
    intro u hu
    by_cases h : Two (fun i => row z i * u ∉ W.V)
    · exact mem_union_left _ (W.mem_bad.mpr ⟨hu,h⟩)
    obtain ⟨i,ha,hb⟩ := majority _ h
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ i, mem_filter.mpr
      ⟨hu, not_not.mp ha, not_not.mp hb⟩⟩)
  have hb : #(univ.biUnion t) ≤ 6 := by
    refine card_biUnion_le.trans ?_
    have h := sum_le_sum (s := (univ : Finset Pos)) (fun i _ => ht i)
    simpa [three] using h
  exact (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add_left hb _))

theorem positive_cost (S : Finset K) (hS : ∀ z ∈ S, z ≠ 0 ∧ z ≠ 1 ∧ 0 < #(W.bad z)) :
    ∑ z ∈ S, (#(W.col z) - 1) ≤ 18 * (#W.removed)^2 := by
  have h : ∑ z ∈ S, (#(W.col z) - 1) ≤ 6 * ∑ z ∈ S, #(W.bad z) := by
    rw [mul_sum]
    refine sum_le_sum fun z hz => ?_
    obtain ⟨a,b,c⟩ := hS z hz
    have := W.column_bound a b
    omega
  have k := W.bad_total S (fun z hz => (hS z hz).2.1)
  omega

end Window

end
end BinarySidon
