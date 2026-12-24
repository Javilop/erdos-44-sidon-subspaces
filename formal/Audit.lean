module
public import Missing

/-! Independent theorem signatures. No local abbreviations in the five main bounds. -/
@[expose] public section
open Finset
namespace BinarySidon
set_option autoImplicit false
noncomputable section

namespace Check

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F] [CharP F 2]

/-- Every additive subgroup. No assumption on the dimension or on a basis. -/
theorem fullGrid (A T : Finset F) (closed : ∀ a ∈ A, ∀ b ∈ A, a + b ∈ A)
    (part : T ⊆ A.erase 0)
    (rat : ∀ x : F, x ≠ 0 → x ≠ 1 → #{u ∈ T ×ˢ T | u.1 = x * u.2} ≤ 2)
    (mul : ∀ x : F, x ≠ 0 → #{u ∈ T ×ˢ T | u.1 * u.2 = x} ≤ 4) :
    ∑ x : F with x ≠ 0 ∧ x ≠ 1,
      (#{u ∈ A.erase 0 ×ˢ A.erase 0 | u.1 = x * u.2} - 1) ≤
      42 * (#(A.erase 0) - #T)^2 :=
  deletion A T closed part rat mul

theorem integers (A : Finset F) (cl : ∀ a ∈ A, ∀ b ∈ A, a + b ∈ A)
    (g : Fˣ) (b : ℤ) (S : Finset ℤ)
    (len : ∀ i ∈ S, b ≤ i ∧ i < b + (orderOf g : ℤ))
    (mark : ∀ i ∈ S, (↑(g ^ i) : F) ∈ A)
    (sid : ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S, x + y = u + v →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
    ∑ z : F with z ≠ 0 ∧ z ≠ 1,
      (#{t ∈ A.erase 0 ×ˢ A.erase 0 | t.1 = z * t.2} - 1) ≤
      42 * (#(A.erase 0) - #S)^2 :=
  integer_sidon A cl g b S len mark sid

theorem conditional (A : Finset F) (zero : 0 ∈ A) (half : Fintype.card F = (#A)^2)
    (stable : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A)
    (g : Fˣ) (b : ℤ) (S : Finset ℤ)
    (len : ∀ i ∈ S, b ≤ i ∧ i < b + (orderOf g : ℤ))
    (mark : ∀ i ∈ S, (↑(g ^ i) : F) ∈ A)
    (sid : ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S, x + y = u + v →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u))
    (d : ℝ)
    (loss : 3 * (#A:ℝ) + 42*d^2 ≤
      (#{z ∈ (univ : Finset F).filter (fun z => z ≠ 0 ∧ z ≠ 1) |
        #{p ∈ A.erase 0 ×ˢ A.erase 0 | p.1 = z * p.2} = 0} : ℝ) + 4) :
    d ≤ ((#(A.erase 0) - #S : ℕ) : ℝ) :=
  transfer A zero half stable g b S len mark sid d loss

theorem centered {S I J : Finset ℤ}
    (hs : ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S, x + y = u + v →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u))
    (hj : ∀ i ∈ I, S.image (fun x => x+i) ⊆ J) (m : ℝ) :
    ∑ j ∈ J, ((∑ i ∈ I, if j ∈ S.image (fun x => x+i) then (1:ℝ) else 0) - m)^2 ≤
      (#I:ℝ) * (#S + (#I:ℝ) - 1) - 2*m*#I*#S + #J*m^2 :=
  Smoothing.variance hs hj m

theorem ends {S I J T B : Finset ℤ}
    (hs : ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S, x + y = u + v →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u))
    (hj : ∀ i ∈ I, S.image (fun x => x+i) ⊆ J) (sub : T ⊆ S) (cut : B ⊆ J)
    (ha : ∀ i ∈ I, T.image (fun x => x+i) ⊆ B) (m : ℝ) :
    (max 0 ((#I:ℝ)*#T - #B*m))^2 ≤
      (#B:ℝ) * ((#I:ℝ) * (#S + (#I:ℝ) - 1) - 2*m*#I*#S + #J*m^2) :=
  Smoothing.tails hs hj sub cut ha m

theorem constant (c w s r : ℝ) (hc : 0 ≤ c) (hw : w ≤ 2*c)
    (hr : 0 ≤ r) (sq : r^2 = 2)
    (e : s^2 = c*w) (h : 1 ≤ c + w/2 + s) :
    1 - r/2 ≤ c :=
  Smoothing.endpoint_bound c w s r hc hw hr sq e h

end Check

end
end BinarySidon
