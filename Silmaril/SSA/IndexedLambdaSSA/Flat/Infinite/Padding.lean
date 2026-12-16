module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Defs

/-!
# Inserting unreachable blocks before the external exits

The original block numbers are unchanged. Exit offsets are measured from
the new block count. The inserted bodies may contain arbitrary binary code.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite

open Silmaril.Isotope

universe u
variable {Φ : Type u} {p : Profile} {b B e n k : Nat}

/-- Inject the old label space, leaving the interval from `b` to `B` empty. -/
def relocate (le : b ≤ B) (i : Fin (b + e)) : Fin (B + e) :=
  if h : i.val < b then ⟨i.val, by omega⟩ else ⟨B + (i.val - b), by omega⟩

@[simp] theorem relocate_block (le : b ≤ B) (i : Fin b) :
    relocate le (i.castAdd e) = (i.castLE le).castAdd e := by
  apply Fin.ext
  simp [relocate, i.isLt]

@[simp] theorem relocate_exit (le : b ≤ B) (i : Fin e) :
    relocate le (i.natAdd b) = i.natAdd B := by
  apply Fin.ext
  simp [relocate, Nat.not_lt_of_ge (Nat.le_add_right b i.val)]

/-- A syntactic description of a padded lowering. Only the entry and
the original blocks are constrained. -/
structure Padding (g : FiniteCFG p Φ b e n) (h : LambdaSSA.FiniteCFG Φ B e n) where
  le : b ≤ B
  target : Fin (B + e)
  entry : h.entry = g.entry.expandTo (relocate le) target
  block : ∀ i : Fin b, h.block (i.castLE le) = (g.block i).expandTo (relocate le) target

/-- Append arbitrary binary blocks. Their code already uses the enlarged
label space. An empty switch may use any label as its abort target. -/
def appendBlocks (g : FiniteCFG p Φ b e n) (target : Fin (b + k + e))
    (extra : Fin k → LambdaSSA.Flat Φ (b + k + e) (n + 1)) : LambdaSSA.FiniteCFG Φ (b + k) e n :=
  let ι := relocate (e := e) (Nat.le_add_right b k)
  ⟨g.entry.expandTo ι target, Fin.addCases (fun i => (g.block i).expandTo ι target) extra⟩

def Padding.appendBlocks (g : FiniteCFG p Φ b e n) (target : Fin (b + k + e))
    (extra : Fin k → LambdaSSA.Flat Φ (b + k + e) (n + 1)) :
    Padding g (Infinite.appendBlocks g target extra) :=
  ⟨Nat.le_add_right b k, target, rfl, fun i => by
    change (Infinite.appendBlocks g target extra).block (i.castAdd k) = _
    simp only [Infinite.appendBlocks, Fin.addCases_left]⟩

theorem relocate_self (le : b ≤ b) : relocate (e := e) le = id := by
  funext i
  apply Fin.ext
  unfold relocate; split <;> dsimp; omega

def Padding.expand (g : FiniteCFG p Φ b e n) (target : Fin (b + e)) :
    Padding g (g.expand target) :=
  ⟨le_rfl, target, by rw [relocate_self]; rfl, fun _ => by rw [relocate_self]; rfl⟩

def Padding.pad (g : FiniteCFG p Φ 0 0 n) : Padding g g.pad :=
  ⟨Nat.zero_le 1, 0, by
    have h : relocate (e := 0) (Nat.zero_le 1) = Fin.elim0 := funext (fun i => i.elim0)
    rw [h]; rfl, fun i => i.elim0⟩

end Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite
