module

import Silmaril.SSA.NamedRunScripts.Thms
import Silmaril.SSA.PoolScripts.Standard.Thms

/-!
# A moving heap cell on Neel Krishnaswami's standard SC machine

Each quiet move changes the heap of the observer. Its address is fresh
for the scheduler and the whole heap. No token changes hands.
-/

namespace SSA.NamedRunScripts.Client

open Nom SepAlg Pool PoolScripts Designated.SC.Std
open scoped ProdAlg

noncomputable section

private abbrev M := (model ℕ).Mt
private abbrev F := (thr ℕ).Fml
private abbrev sem := (thr ℕ).sem
private abbrev P := Part ℕ (Heap ℕ) F
local instance : SepAlg P := NomSepAlg.toSepAlg ℕ
local instance : SepAlg (Tok ℕ F) := NomSepAlg.toSepAlg ℕ

private def cell (a : ℕ) : P := (Heap.single a (.num 0), emp)

private theorem heap_names (a : ℕ) : supp (𝔸 := ℕ) (cell a).1 = {a} := by
  simp only [cell, Heap.supp_single, Val.supp_num, Finset.insert_empty]

private theorem cell_support (a : ℕ) : Supports (↑({a} : Finset ℕ) : Set ℕ) (cell a) := by
  intro π fix
  exact Prod.ext (by rw [cell, Prod.smul_fst, Heap.smul_single, fix a (by simp), Val.smul_num])
    (NomSepAlg.smul_emp π)

private def stream : Script ℕ (Heap ℕ) F ℕ :=
  ⟨fun i => cell (i+1), fun i => ⟨{i+2}, {i+2}, .quiet, some false⟩, fun _ => True⟩

private theorem visible : Visible stream {1} := by
  have h : Exposure stream {1} (fun i => {i+1}) := {
    start := Finset.Subset.refl _
    initial := cell_support 1
    known := fun _ _ => Finset.Subset.refl _
    fresh := fun _ _ => Finset.empty_subset _
    next := fun _ _ => Finset.subset_union_right.trans Finset.subset_union_left
    part := fun i _ => cell_support (i+2)
    label := fun _ _ π _ => MvLbl.smul_quiet π
  }
  exact h.visible (fun _ _ => trivial)

private abbrev pool : Cfg ℕ (model ℕ).sig (Heap ℕ) F ℕ := Cfg.closed 0 (Tree.ret 0) emp

private def state (i : ℕ) : Core ℕ (model ℕ).sig (Heap ℕ) F ℕ := (Finset.range (i+2), pool)

private theorem fit (i : ℕ) : FitsAt sem pool (cell i) (cell i) :=
  fitsAt_closed (sem := sem) (w := Heap.single i (.num 0)) (join_comm (join_emp (cell i)))

private theorem pass (i : ℕ) :
    Pass M sem (state i) (stream.frame i) (stream.line i) (state (i+1)) (stream.frame (i+1)) := by
  refine ⟨_, _, .refl, fit (i+1), .quiet rfl, ⟨_, fit (i+2)⟩, ?_, ?_⟩
  · change Disjoint {i+2} (Finset.range (i+2) ∪ supp (𝔸 := ℕ) (cell (i+1)).1)
    rw [heap_names, Finset.disjoint_singleton_left]
    simp
  · change Finset.range ((i+2)+1) = Finset.range (i+2) ∪ {i+2} ∪ supp (𝔸 := ℕ) (cell (i+1)).1
    rw [heap_names]
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton]
    omega

private theorem play : Play M sem stream {1} (fun _ => True) state (fun _ => 1) := by
  refine ⟨rfl, fun _ _ => trivial, fun _ _ => rfl, fun i _ => ?_⟩
  simpa [stream, Line.rename] using pass i

/-- The machine has an infinite marked run beside the observer, though
none of the original outside marks is true. -/
theorem reads_forever :
    (observer stream {1}).Named ∅ ∧
    (sys M sem (observer stream {1})).Inf ((state 0).withEnv (stream.atPos {1} 0)) ∧
    ¬ stream.marked := by
  refine ⟨named visible, play.inf (fun _ => trivial), fun marks => ?_⟩
  obtain ⟨_, _, _, hm⟩ := marks 0
  cases hm

/-- Every prefix has exactly the announced scheduler and cursor in the old test too. -/
theorem reaches_prefix (n : ℕ) :
    (sys M sem (stream.test {1})).Reach ((state 0).withEnv (stream.atPos {1} 0))
      ((state n).withEnv (stream.atPos {1} n)) := by
  have h := play.reach (n := n) (fun _ _ => trivial)
  rw [one_smul] at h
  exact reach_test_iff.mp h

/-- Every position uses a single cell, but there is no finite support
common to the frames of the entire stream. -/
theorem no_uniform_support : ¬ ∃ H : Finset ℕ, ∀ i, Supports (↑H : Set ℕ) (stream.frame i) := by
  rintro ⟨H, supports⟩
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (insert 0 H)
  cases a with
  | zero => exact ha (Finset.mem_insert_self _ _)
  | succ i =>
    have hs : Supports (↑H : Set ℕ) (cell (i+1)).1 :=
      fun π fix => congrArg Prod.fst (supports i π fix)
    have sub := supp_subset hs
    rw [heap_names] at sub
    exact ha (Finset.mem_insert_of_mem (sub (Finset.mem_singleton_self _)))

/-- Even the first read has other spellings. Renaming its new address
keeps the source fixed but changes both the made set and the next cell. -/
theorem first_read_has_alternative :
    ∃ τ : FinPerm ℕ, τ 1 = 1 ∧ τ 2 ≠ 2 ∧
      (observer stream {1}).move (stream.atPos {1} 0) {τ 2} {τ 2} .quiet true
        (τ • stream.atPos {1} 1) := by
  have m : (observer stream {1}).move (stream.atPos {1} 0) {2} {2} .quiet true
      (stream.atPos {1} 1) := Read.literal trivial trivial
  obtain ⟨τ, fix, ne, next⟩ := alternative (named visible) (Finset.empty_subset _)
    (realizes visible).start m (by simp)
  rw [Finset.map_singleton, MvLbl.smul_quiet] at next
  exact ⟨τ, fix 1 (by simp), fun eq => ne (by simp [eq]), next⟩

/-- Leaving the new address only in the learnt set breaks realizability. -/
private def hidden : Script ℕ (Heap ℕ) F ℕ :=
  { stream with line := fun i => { stream.line i with made := ∅ } }

theorem learnt_is_insufficient (E : Pool.Env ℕ (Heap ℕ) F ℕ)
    [MulAction (FinPerm ℕ) E.Q] (q : ℕ → E.Q) : ¬ Realizes hidden {1} E q := by
  intro r
  have h := (r.visible (fun _ _ => trivial)).part 0 trivial
  have hs : Supports (↑(hidden.seen {1} 1) : Set ℕ) (cell 2).1 :=
    fun π fix => congrArg Prod.fst (h π fix)
  have sub := supp_subset hs
  rw [heap_names] at sub
  have := sub (Finset.mem_singleton_self 2)
  change 2 ∈ ({1} : Finset ℕ) ∪ ∅ ∪ ∅ at this
  simp at this

end

end SSA.NamedRunScripts.Client
