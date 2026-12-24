module
public import Labels
public import Mathlib.GroupTheory.OrderOfElement

/-! The deletion bound for binary subspaces and integer Sidon windows. -/
@[expose] public section
open Finset
namespace BinarySidon
set_option autoImplicit false
noncomputable section

variable {K : Type*} [Field K] [DecidableEq K]

/-- Count a ratio by its denominator. -/
theorem denominators (D : Finset K) (z : K) :
    #((D ×ˢ D).filter fun p => p.1 = z*p.2) = #(D.filter fun t => z*t ∈ D) := by
  refine card_nbij' Prod.snd (fun t => (z*t,t)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_product.mp a).2,b ▸ (mem_product.mp a).1⟩
  · intro t h
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,rfl⟩
  · intro p h
    exact Prod.ext (mem_filter.mp h).2.symm rfl
  · exact fun _ _ => rfl

variable [CharP K 2] [Fintype K]

/-- Finite deletion inequality in the product and ratio formulation, Section 5.
The constant 42 results from charging at most six excess representations per
bad column when there is a bad column. -/
theorem deletion (U V : Finset K) (hadd : ∀ x ∈ U, ∀ y ∈ U, x+y ∈ U)
    (hV : V ⊆ U.erase 0)
    (hquot : ∀ z : K, z ≠ 0 → z ≠ 1 → #((V ×ˢ V).filter fun p => p.1 = z*p.2) ≤ 2)
    (hprod : ∀ t : K, t ≠ 0 → #((V ×ˢ V).filter fun p => p.1*p.2 = t) ≤ 4) :
    ∑ z : K with z ≠ 0 ∧ z ≠ 1,
      (#(((U.erase 0) ×ˢ (U.erase 0)).filter fun p => p.1 = z*p.2) - 1) ≤
    42 * (#(U.erase 0) - #V)^2 := by
  let W : Window K := {
    U := U.erase 0
    V := V
    nz := fun _ h => (mem_erase.mp h).1
    add := fun _ h _ k e => mem_erase.mpr
      ⟨CharTwo.add_eq_zero.not.mpr e,hadd _ (mem_erase.mp h).2 _ (mem_erase.mp k).2⟩
    subset := hV
    ratio := hquot
    prod := hprod }
  simp_rw [denominators]
  rw [← card_sdiff_of_subset hV]
  exact W.excess _ (fun _ hz => (mem_filter.mp hz).2)

/-- Integer Sidon sets in a single period. The generator is any unit,
the window may start anywhere and repeated summands are allowed. -/
theorem integer_sidon (U : Finset K) (hadd : ∀ x ∈ U, ∀ y ∈ U, x+y ∈ U)
    (g : Kˣ) (L : ℤ) (T : Finset ℤ)
    (hT : ∀ i ∈ T, L ≤ i ∧ i < L + (orderOf g : ℤ))
    (hmark : ∀ i ∈ T, (↑(g^i) : K) ∈ U)
    (hs : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, i+j = k+l →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k)) :
    ∑ z : K with z ≠ 0 ∧ z ≠ 1,
      (#(((U.erase 0) ×ˢ (U.erase 0)).filter fun p => p.1 = z*p.2) - 1) ≤
    42 * (#(U.erase 0) - #T)^2 := by
  have sep (i j : ℤ) (h : (↑(g^i) : K) = ↑(g^j))
      (a : i < j + (orderOf g : ℤ)) (b : j < i + (orderOf g : ℤ)) : i = j := by
    have d : (orderOf g : ℤ) ∣ i - j := by
      rw [orderOf_dvd_iff_zpow_eq_one,zpow_sub,Units.ext h,mul_inv_cancel]
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
    omega
  let A : Labels K := {
    T := T
    L := L
    N := orderOf g
    f := fun i => ↑(g^i)
    nz := fun i => Units.ne_zero _
    mul := fun i j => by simp [zpow_add]
    width := hT
    sidon := hs
    sep := sep }
  have hV : A.values ⊆ U.erase 0 := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨A.nz i,hmark i hi⟩
  have h := deletion U A.values hadd hV (fun z _ e => A.ratios z e) (fun w _ => A.products w)
  rw [A.size] at h
  exact h

end
end BinarySidon
