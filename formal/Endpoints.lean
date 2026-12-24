module
public import Variance

/-! A finite endpoint discrepancy bound and the limiting coefficient. -/
@[expose] public section
open Finset
namespace BinarySidon
set_option autoImplicit false
noncomputable section

namespace Smoothing

variable {S J I T A : Finset ℤ}

theorem smaller (h : T ⊆ S) (I : Finset ℤ) (j : ℤ) : count T I j ≤ count S I j := by
  apply sum_le_sum
  intro u _
  unfold hit
  by_cases a : j ∈ shifted T u
  · have b : j ∈ shifted S u := image_mono (fun i : ℤ => i + u) h a
    simp [a,b]
  · simp [a]
    split <;> simp

theorem cauchy {J A : Finset ℤ} (ha : A ⊆ J) (f : ℤ → ℝ) :
    (∑ j ∈ A, f j)^2 ≤ (#A:ℝ) * ∑ j ∈ J, f j^2 := by
  have h := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => sq_nonneg _)) (by positivity))

/-- The window lemma before choosing the smoothing scale. Here T consists
of the endpoint marks, I is the set of shifts, and A contains all shifts
of T. The estimate remains valid for any such finite sets. -/
theorem tails (hs : sidon S) (hJ : ∀ u ∈ I, shifted S u ⊆ J)
    (ht : T ⊆ S) (ha : A ⊆ J) (hA : ∀ u ∈ I, shifted T u ⊆ A) (m : ℝ) :
    (max 0 ((#I:ℝ)*#T - #A*m))^2 ≤
    (#A:ℝ) * ((#I:ℝ) * (#S + (#I:ℝ) - 1) - 2*m*#I*#S + #J*m^2) := by
  have l : (#I:ℝ) * #T - #A*m ≤ ∑ j ∈ A, (count S I j - m) := by
    rw [← total hA,sum_sub_distrib,sum_const,nsmul_eq_mul]
    exact sub_le_sub (sum_le_sum fun j _ => smaller ht I j) le_rfl
  have z : (max 0 ((#I:ℝ)*#T - #A*m))^2 ≤ (∑ j ∈ A, (count S I j - m))^2 := by
    by_cases h : 0 ≤ (#I:ℝ)*#T - #A*m
    · rw [max_eq_right h]
      exact pow_le_pow_left₀ h l _
    · rw [max_eq_left (le_of_not_ge h)]
      simpa using sq_nonneg (∑ j ∈ A, (count S I j - m))
  exact z.trans ((cauchy ha (fun j => count S I j - m)).trans
    (mul_le_mul_of_nonneg_left (variance hs hJ m) (by positivity)))

/-- The optimal coefficient from the two endpoint estimates. -/
theorem endpoint_bound (c t s r : ℝ) (hc : 0 ≤ c) (ht : t ≤ 2*c)
    (hr : 0 ≤ r) (hr₂ : r^2 = 2)
    (hs : s^2 = c*t) (h : 1 ≤ c + t/2 + s) :
    1 - r/2 ≤ c := by
  have le : s ≤ c*r := by
    by_contra! h'
    have h₀ : 0 ≤ c*r := mul_nonneg hc hr
    have e : (c*r)^2 = c*(2*c) := by rw [mul_pow,hr₂]; ring
    nlinarith only [mul_le_mul_of_nonneg_left ht hc,
      pow_lt_pow_left₀ h' h₀ (show (2:ℕ) ≠ 0 by decide),e,hs]
  have low : 1 ≤ (2+r)*c := by linarith
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2+r by linarith)
  nlinarith

end Smoothing

end
end BinarySidon
