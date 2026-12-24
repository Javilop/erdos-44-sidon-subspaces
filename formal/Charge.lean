module
public import Rectangles

/-! Counting the labelled grids, with an explicit deletion bound. -/
@[expose] public section
open Finset
namespace BinarySidon
set_option autoImplicit false
noncomputable section

open Pos Grid
namespace Window
variable {K : Type*} [Field K] [DecidableEq K] (W : Window K)

/-- First record the two deleted entries. Then record the two retained entries. -/
def choices : Finset (Σ _ : K × K, K × K) :=
  (W.removed ×ˢ W.removed).sigma fun a =>
    (W.V ×ˢ W.V).filter fun b => b.1 * b.2 = a.1 * a.2

theorem cost_choices : #W.choices ≤ 4 * (#W.removed)^2 := by
  rw [choices, card_sigma]
  calc
    _ ≤ ∑ _a ∈ W.removed ×ˢ W.removed, (4 : ℕ) := by
      refine sum_le_sum fun u hu => ?_
      obtain ⟨hl,hr⟩ := mem_product.mp hu
      exact W.prod _ (mul_ne_zero (W.nz _ (mem_sdiff.mp hl).1) (W.nz _ (mem_sdiff.mp hr).1))
    _ = _ := by simp [card_product, sq, Nat.mul_comm]

variable {W} {p : Grid K}

theorem Valid.pair (g : W.Valid p) {i j k : Pos}
    (hj : cell p i j ∉ W.V) (hk : cell p (next i) k ∉ W.V) :
    rectangle p i j k ∈ W.choices := by
  have a : cell p i j ∈ W.removed := mem_sdiff.mpr ⟨g.entry _ _,hj⟩
  have b : cell p (next i) k ∈ W.removed := mem_sdiff.mpr ⟨g.entry _ _,hk⟩
  have c : cell p i k ∈ W.V := by_contra (fun he => g.safe i k ⟨he,hk⟩)
  have d : cell p (next i) j ∈ W.V := by_contra (fun he => g.safe i j ⟨hj,he⟩)
  exact mem_sigma.mpr ⟨mem_product.mpr ⟨a,b⟩,mem_filter.mpr
    ⟨mem_product.mpr ⟨c,d⟩,cross p i j k⟩⟩

variable [CharP K 2]
theorem Valid.capture (g : W.Valid p) : ∃ d, encode d p ∈ W.choices := by
  obtain ⟨i,⟨j,hj⟩,k,hk⟩ := g.holes
  have h : j ≠ k := fun e => g.safe i k ⟨e ▸ hj,hk⟩
  rcases orient h with rfl | rfl
  · exact ⟨(i,j,false),g.pair hj hk⟩
  · exact ⟨(i,k,true),g.pair hj hk⟩

variable (W)

theorem sparse_count (S : Finset K)
    (hS : ∀ z ∈ S, z ≠ 0 ∧ z ≠ 1 ∧ #(W.bad z) = 0) :
    ∑ z ∈ S, #(W.col z) * (#(W.col z) - 1) ≤ 72 * (#W.removed)^2 := by
  have valid (p : Grid K) (hp : p ∈ W.grids S) : W.Valid p := by
    obtain ⟨hz,h⟩ := mem_sigma.mp hp
    obtain ⟨hs,ht⟩ := mem_sigma.mp h
    obtain ⟨hne,hu⟩ := mem_erase.mp ht
    obtain ⟨a,b,c⟩ := hS _ hz
    exact ⟨a,b,hs,hu,hne.symm,c⟩
  have h := cover (W.grids S) encode (fun _ => W.choices) _
    (fun p hp => (valid p hp).capture)
    (fun d p hp _ _ e => encode_ext d (valid p hp).nonzero e) (fun _ => W.cost_choices)
  rw [W.card_grids, Fintype.card_prod, Fintype.card_prod, three, Fintype.card_bool] at h
  omega

theorem scale {z : K} (hz : z ≠ 0) :
    3 * (#(W.col z) - 1) ≤ #(W.col z) * (#(W.col z) - 1) := by
  by_cases h : 1 < #(W.col z)
  · obtain ⟨s,hs,t,ht,hne⟩ := one_lt_card.mp h
    obtain ⟨_,hl,hr⟩ := sums (W.nz_col hs) (W.nz_col ht) hne
    have hk : 2 < #(W.col z) := two_lt_card.mpr
      ⟨s,hs,t,ht,s+t,W.closed hz hs ht hne,hne,hl.symm,hr.symm⟩
    exact Nat.mul_le_mul_right _ hk
  · rw [Nat.sub_eq_zero_of_le (not_lt.mp h)]
    simp

/-- All ratios, including columns containing at least two deleted marks. -/
theorem excess (S : Finset K) (hS : ∀ z ∈ S, z ≠ 0 ∧ z ≠ 1) :
    ∑ z ∈ S, (#(W.col z) - 1) ≤ 42 * (#W.removed)^2 := by
  let f (z : K) := 0 < #(W.bad z)
  let A := S.filter f
  let B := S.filter fun z => ¬ f z
  have pa (z : K) (h : z ∈ A) : z ≠ 0 ∧ z ≠ 1 ∧ 0 < #(W.bad z) := by
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact ⟨(hS _ h).1,(hS _ h).2,h'⟩
  have pb (z : K) (h : z ∈ B) : z ≠ 0 ∧ z ≠ 1 ∧ #(W.bad z) = 0 := by
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact ⟨(hS _ h).1,(hS _ h).2,Nat.eq_zero_of_not_pos h'⟩
  have big := W.positive_cost A pa
  have small : 3 * ∑ z ∈ B, (#(W.col z) - 1) ≤ 72 * (#W.removed)^2 := by
    rw [mul_sum]
    exact (sum_le_sum (fun z hz => W.scale (pb z hz).1)).trans (W.sparse_count B pb)
  rw [← sum_filter_add_sum_filter_not S f]
  change ∑ z ∈ A, (#(W.col z) - 1) + ∑ z ∈ B, (#(W.col z) - 1) ≤ _
  omega

end Window

end
end BinarySidon
