module
public import Columns

/-! Rank-one rectangles. Two holes occur on opposite corners. -/
@[expose] public section
open Finset
namespace BinarySidon
set_option autoImplicit false
noncomputable section

open Pos
variable {K : Type*} [Field K]

abbrev Grid (K : Type*) := Σ _ : K, Σ _ : K, K

namespace Grid

def label (p : Grid K) := tri p.2.1 p.2.2
def cell (p : Grid K) (i j : Pos) := row p.1 i * label p j
def first (i : Pos) (b : Bool) := if b then next i else i
def second (i : Pos) (b : Bool) := if b then i else next i

def rectangle (p : Grid K) (i j k : Pos) : Σ _ : K × K, K × K :=
  ⟨(cell p i j, cell p (next i) k), cell p i k, cell p (next i) j⟩

def encode (d : Pos × Pos × Bool) (p : Grid K) :=
  rectangle p d.1 (first d.2.1 d.2.2) (second d.2.1 d.2.2)

theorem rectangle_ext {p q : Grid K} {i j k : Pos} (h : j ≠ k)
    (hj : label p j ≠ 0) (hk : label p k ≠ 0)
    (he : rectangle p i j k = rectangle q i j k) : p = q := by
  have h₁ := congrArg (fun r : Σ _ : K × K, K × K => r.1.1) he
  have h₂ := congrArg (fun r : Σ _ : K × K, K × K => r.1.2) he
  have h₃ := congrArg (fun r : Σ _ : K × K, K × K => r.2.1) he
  have h₄ := congrArg (fun r : Σ _ : K × K, K × K => r.2.2) he
  have hj' := col_ext (z := p.1) (w := q.1) (u := label q j) hj i h₁ h₄
  have hk' := col_ext (z := p.1) (w := q.1) (u := label q k) hk i h₃ h₂
  have hh : p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 := by
    rcases orient h with rfl | rfl
    · exact triple_ext j hj'.2 hk'.2
    · exact triple_ext k hk'.2 hj'.2
  obtain ⟨z,s,t⟩ := p
  obtain ⟨w,u,v⟩ := q
  exact congrArg₂ (fun z r => (⟨z,r⟩ : Grid K)) hj'.1
    (congrArg₂ (fun s t => (⟨s,t⟩ : Σ _ : K, K)) hh.1 hh.2)

theorem encode_ext {p q : Grid K} (d : Pos × Pos × Bool) (h : ∀ j, label p j ≠ 0)
    (e : encode d p = encode d q) : p = q := by
  have ne : first d.2.1 d.2.2 ≠ second d.2.1 d.2.2 := by
    cases hb : d.2.2
    · exact (next_ne _).symm
    · exact next_ne _
  exact rectangle_ext ne (h _) (h _) e

theorem cross (p : Grid K) (i j k : Pos) :
    cell p i k * cell p (next i) j = cell p i j * cell p (next i) k := by
  unfold cell
  ac_rfl

end Grid

namespace Window
open Grid
variable [DecidableEq K] (W : Window K)

/-- Each ordered choice of two distinct columns completes to a grid. -/
def grids (S : Finset K) : Finset (Grid K) :=
  S.sigma fun z => (W.col z).sigma fun s => (W.col z).erase s

theorem card_grids (S : Finset K) :
    #(W.grids S) = ∑ z ∈ S, #(W.col z) * (#(W.col z) - 1) := by
  rw [grids, card_sigma]
  refine sum_congr rfl fun z _ => ?_
  rw [card_sigma]
  calc
    _ = ∑ _s ∈ W.col z, (#(W.col z) - 1) :=
      sum_congr rfl fun _ hs => card_erase_of_mem hs
    _ = _ := by simp

structure Valid (p : Grid K) : Prop where
  hz : p.1 ≠ 0
  ho : p.1 ≠ 1
  left : p.2.1 ∈ W.col p.1
  right : p.2.2 ∈ W.col p.1
  ne : p.2.1 ≠ p.2.2
  clean : #(W.bad p.1) = 0

variable {W} {p : Grid K}

theorem Valid.column (g : W.Valid p) (j : Pos) : label p j ∈ W.col p.1 := by
  cases j
  · exact g.left
  · exact g.right
  · exact W.closed g.hz g.left g.right g.ne

theorem Valid.nonzero (g : W.Valid p) (j : Pos) : label p j ≠ 0 :=
  W.nz_col (g.column j)

theorem Valid.entry (g : W.Valid p) (i j : Pos) : cell p i j ∈ W.U :=
  W.entry g.ho (g.column j) i

theorem Valid.safe (g : W.Valid p) (i j : Pos) :
    ¬ (cell p i j ∉ W.V ∧ cell p (next i) j ∉ W.V) := by
  intro h
  have m : label p j ∈ W.bad p.1 := W.mem_bad.mpr ⟨g.column j,i,h⟩
  exact (ne_of_gt (card_pos.mpr ⟨_,m⟩)) g.clean

variable [CharP K 2]

theorem Valid.holes (g : W.Valid p) :
    Two (fun i => ∃ j, cell p i j ∉ W.V) := by
  by_contra hn
  obtain ⟨i,hi,hk⟩ := majority _ hn
  obtain ⟨ha,hb⟩ := row_regular g.hz g.ho i
  have hc := (row_regular g.hz g.ho (next i)).1
  let t : Finset K := {label p a, label p b, label p c}
  have bound : #t ≤ 2 := by
    apply W.fixed_pair ha hc hb
    intro x hx
    have H (j : Pos) : cell p i j ∈ W.V ∧ cell p (next i) j ∈ W.V :=
      ⟨by_contra (fun he => hi ⟨j,he⟩), by_contra (fun he => hk ⟨j,he⟩)⟩
    simp only [t, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact H a
    · exact H b
    · exact H c
  obtain ⟨_,hl,hr⟩ := sums (W.nz_col g.left) (W.nz_col g.right) g.ne
  have large : 2 < #t := two_lt_card.mpr
    ⟨label p a, by simp [t],label p b, by simp [t],label p c, by simp [t],
      g.ne,hl.symm,hr.symm⟩
  exact large.not_ge bound

end Window

end
end BinarySidon
