module
public import Deletion
public import Endpoints

/-! Exact missing-quotient identity and transfer to a power saving. -/
@[expose] public section
open Finset
namespace BinarySidon
set_option autoImplicit false
noncomputable section

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

def ratios (K : Type*) [Field K] [DecidableEq K] [Fintype K] :=
  (univ : Finset K).filter fun z => z ≠ 0 ∧ z ≠ 1

def multiplicity (U : Finset K) (z : K) :=
  #(((U.erase 0) ×ˢ (U.erase 0)).filter fun p => p.1 = z*p.2)

def missing (U : Finset K) := (ratios K).filter fun z => multiplicity U z = 0

theorem total_reps (U : Finset K) :
    ∑ z ∈ ratios K, multiplicity U z =
      #(U.erase 0) * #(U.erase 0) - #(U.erase 0) := by
  let D := U.erase 0
  let f (p : K × K) := p.1 / p.2
  have hn {x : K} (hx : x ∈ D) : x ≠ 0 := (mem_erase.mp hx).1
  have he (z : K) : ((D ×ˢ D).filter fun p => p.1 = z*p.2) =
      ((D ×ˢ D).filter fun p => f p = z) := by
    refine filter_congr fun p hp => ?_
    exact (div_eq_iff (hn (mem_product.mp hp).2)).symm
  have hD : ((D ×ˢ D).filter fun p => f p ∈ ratios K) = D.offDiag := by
    ext p
    rw [mem_filter,mem_product,mem_offDiag]
    constructor
    · rintro ⟨⟨a,b⟩,h⟩
      exact ⟨a,b,(div_eq_one_iff_eq (hn b)).not.mp (mem_filter.mp h).2.2⟩
    · rintro ⟨a,b,h⟩
      exact ⟨⟨a,b⟩,mem_filter.mpr ⟨mem_univ _,div_ne_zero (hn a) (hn b),
        (div_eq_one_iff_eq (hn b)).not.mpr h⟩⟩
  change ∑ z ∈ ratios K, #((D ×ˢ D).filter fun p => p.1 = z*p.2) = #D * #D - #D
  simp_rw [he]
  rw [sum_card_fiberwise_eq_card_filter,hD,offDiag_card]

theorem ratios_card (K : Type*) [Field K] [DecidableEq K] [Fintype K] :
    #(ratios K) + 2 = Fintype.card K := by
  have h : ratios K = (univ.erase (0:K)).erase 1 := by
    ext z
    simp [ratios,and_comm]
  have e := card_erase_add_one (s := (univ : Finset K)) (mem_univ (0:K))
  have g := card_erase_add_one (s := (univ : Finset K).erase 0)
    (mem_erase.mpr ⟨one_ne_zero,mem_univ (1:K)⟩)
  rw [h]
  rw [card_univ] at e
  omega

theorem missing_eq (U : Finset K) (hz : 0 ∈ U) (hu : Fintype.card K = (#U)^2) :
    #(missing U) + 4 = 3 * #U + ∑ z ∈ ratios K, (multiplicity U z - 1) := by
  have hcount : #(missing U) + ∑ z ∈ ratios K, multiplicity U z =
      #(ratios K) + ∑ z ∈ ratios K, (multiplicity U z - 1) := by
    rw [missing,card_filter,← sum_add_distrib]
    calc
      _ = ∑ z ∈ ratios K, (1 + (multiplicity U z - 1)) := by
        refine sum_congr rfl fun z _ => ?_
        split <;> omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [total_reps] at hcount
  have hd := card_erase_add_one hz
  have hq := ratios_card K
  rw [hu,← hd] at hq
  have h := Nat.le_mul_self #(U.erase 0)
  rw [sq,add_mul,mul_add,mul_one,one_mul] at hq
  omega

variable [CharP K 2]

/-- From a missing-quotient estimate to the exact deletion cost in a period.
The hypothesis here is the asymptotic input of Theorem 1 in finite form. -/
theorem transfer (U : Finset K) (hz : 0 ∈ U) (hu : Fintype.card K = (#U)^2)
    (hadd : ∀ x ∈ U, ∀ y ∈ U, x+y ∈ U) (g : Kˣ) (L : ℤ) (T : Finset ℤ)
    (hT : ∀ i ∈ T, L ≤ i ∧ i < L + (orderOf g : ℤ))
    (hmark : ∀ i ∈ T, (↑(g^i) : K) ∈ U)
    (hs : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, i+j = k+l →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k))
    (d : ℝ) (lower : 3 * (#U:ℝ) + 42*d^2 ≤ #(missing U) + (4:ℝ)) :
    d ≤ ((#(U.erase 0) - #T : ℕ) : ℝ) := by
  have h := integer_sidon U hadd g L T hT hmark hs
  have h' : #(missing U) + 4 ≤ 3 * #U + 42 * (#(U.erase 0) - #T)^2 := by
    rw [missing_eq U hz hu]
    exact Nat.add_le_add_left h _
  have bound : (#(missing U):ℝ) + 4 ≤ 3 * (#U:ℝ) + 42 * ((#(U.erase 0) - #T : ℕ):ℝ)^2 := by
    exact_mod_cast h'
  nlinarith only [lower,bound,Nat.cast_nonneg (α := ℝ) (#(U.erase 0) - #T)]

end
end BinarySidon
