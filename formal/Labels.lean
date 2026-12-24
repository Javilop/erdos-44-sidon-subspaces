module
public import Charge

/-! One period of integer marks. Sum and difference lifts. -/
@[expose] public section
open Finset
namespace BinarySidon
set_option autoImplicit false
noncomputable section

variable {K : Type*} [Field K] [DecidableEq K]

/-- A Sidon set of integer labels in one period. The last condition is
injectivity of the labelling on all intervals of length N. -/
structure Labels (K : Type*) [Field K] where
  T : Finset ℤ
  L : ℤ
  N : ℤ
  f : ℤ → K
  nz : ∀ i, f i ≠ 0
  mul : ∀ i j, f (i+j) = f i * f j
  width : ∀ i ∈ T, L ≤ i ∧ i < L+N
  sidon : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, i+j = k+l →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k)
  sep : ∀ i j, f i = f j → i < j+N → j < i+N → i = j

namespace Labels
variable (A : Labels K)

def values := A.T.image A.f
def label (x : K) : ℤ := by
  classical
  exact if h : ∃ i ∈ A.T, A.f i = x then h.choose else 0

theorem lift {x : K} (hx : x ∈ A.values) :
    A.label x ∈ A.T ∧ A.f (A.label x) = x := by
  have h := mem_image.mp hx
  unfold label
  rw [dite_eq_left h]
  exact h.choose_spec

theorem size : #A.values = #A.T := by
  apply card_image_of_injOn
  intro i hi j hj h
  have a := A.width i hi
  have b := A.width j hj
  exact A.sep i j h (by omega) (by omega)

omit [DecidableEq K] in
theorem one_difference {z : K} (ho : z ≠ 1)
    {i j k l : ℤ} (hi : i ∈ A.T) (hj : j ∈ A.T) (hk : k ∈ A.T) (hl : l ∈ A.T)
    (h : A.f i = z * A.f j) (e : A.f k = z * A.f l)
    (lt : i ≤ j ↔ k ≤ l) : i = k ∧ j = l := by
  have w : A.f (i+l) = A.f (k+j) := by
    rw [A.mul, A.mul, h, e]
    ac_rfl
  have a := A.width i hi
  have b := A.width j hj
  have c := A.width k hk
  have d := A.width l hl
  have eq := A.sep _ _ w (by omega) (by omega)
  rcases A.sidon i hi l hl k hk j hj eq with ⟨r,s⟩ | ⟨r,_⟩
  · exact ⟨r,s.symm⟩
  · rw [r] at h
    exact (ho (mul_right_cancel₀ (A.nz j) (h.symm.trans (one_mul _).symm))).elim

omit [DecidableEq K] in
theorem one_sum {i j k l : ℤ} (hi : i ∈ A.T) (hj : j ∈ A.T)
    (hk : k ∈ A.T) (hl : l ∈ A.T) (h : A.f i * A.f j = A.f k * A.f l)
    (lt : i ≤ j ↔ k ≤ l) (cut : i+j < 2*A.L + A.N ↔ k+l < 2*A.L + A.N) :
    i = k ∧ j = l := by
  have a := A.width i hi
  have b := A.width j hj
  have c := A.width k hk
  have d := A.width l hl
  rw [← A.mul, ← A.mul] at h
  have eq := A.sep _ _ h (by omega) (by omega)
  rcases A.sidon i hi j hj k hk l hl eq with r | r
  · exact r
  · omega

def sign (x : K × K) := decide (A.label x.1 ≤ A.label x.2)
def side (x : K × K) := decide (A.label x.1 + A.label x.2 < 2*A.L + A.N)

theorem lift_ext {p q : K × K} (hp : p ∈ A.values ×ˢ A.values)
    (hq : q ∈ A.values ×ˢ A.values)
    (h : A.label p.1 = A.label q.1 ∧ A.label p.2 = A.label q.2) : p = q := by
  obtain ⟨a,b⟩ := mem_product.mp hp
  obtain ⟨c,d⟩ := mem_product.mp hq
  exact Prod.ext (((A.lift a).2.symm.trans (congrArg A.f h.1)).trans (A.lift c).2)
    (((A.lift b).2.symm.trans (congrArg A.f h.2)).trans (A.lift d).2)

theorem ratios (z : K) (ho : z ≠ 1) :
    #((A.values ×ˢ A.values).filter fun p => p.1 = z*p.2) ≤ 2 := by
  rw [← Fintype.card_bool, ← card_univ]
  apply card_le_card_of_injOn A.sign (fun _ _ => mem_univ _)
  intro p hp q hq h
  obtain ⟨a,c⟩ := mem_filter.mp hp
  obtain ⟨b,d⟩ := mem_filter.mp hq
  apply A.lift_ext a b
  obtain ⟨ha,wa⟩ := A.lift (mem_product.mp a).1
  obtain ⟨hb,wb⟩ := A.lift (mem_product.mp a).2
  obtain ⟨hc,wc⟩ := A.lift (mem_product.mp b).1
  obtain ⟨hd,wd⟩ := A.lift (mem_product.mp b).2
  refine A.one_difference ho ha hb hc hd ?_ ?_ ?_
  · rw [wa,wb,c]
  · rw [wc,wd,d]
  · simpa only [sign, decide_eq_decide] using h

theorem products (w : K) :
    #((A.values ×ˢ A.values).filter fun p => p.1*p.2 = w) ≤ 4 := by
  have card : #(univ : Finset (Bool × Bool)) = 4 := by simp
  rw [← card]
  apply card_le_card_of_injOn (fun p => (A.sign p,A.side p)) (fun _ _ => mem_univ _)
  intro p hp q hq h
  obtain ⟨a,c⟩ := mem_filter.mp hp
  obtain ⟨b,d⟩ := mem_filter.mp hq
  apply A.lift_ext a b
  obtain ⟨ha,wa⟩ := A.lift (mem_product.mp a).1
  obtain ⟨hb,wb⟩ := A.lift (mem_product.mp a).2
  obtain ⟨hc,wc⟩ := A.lift (mem_product.mp b).1
  obtain ⟨hd,wd⟩ := A.lift (mem_product.mp b).2
  have he : A.sign p = A.sign q ∧ A.side p = A.side q := Prod.mk.inj h
  refine A.one_sum ha hb hc hd ?_ ?_ ?_
  · rw [wa,wb,wc,wd,c,d]
  · simpa only [sign, decide_eq_decide] using he.1
  · simpa only [side, decide_eq_decide] using he.2

end Labels

end
end BinarySidon
