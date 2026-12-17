module

public import Silmaril.SSA.RAOpenRuns.Transfer.Thms

/-!
# Histories and actions of an open non-atomic pool

Independent definitions using Neel Krishnaswami's `Over` and `CurAt`.
-/

@[expose] public section

namespace SSA.RAOpenRuns

open Nom SepAlg Pool RAV
open scoped ProdAlg

variable {A W Mem F X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  [Nominal A F] [Nominal A X] {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {sem : F → Set (Part A W F)}

/-- One global history, with a view for each owner and each saved publication. -/
structure History (A Mem : Type) where
  mem : Mem
  view : Slot A → RA.View A

/-- One possible initial history over an erased whole. -/
def History.init (R : Over M Mem) (w : W) : History A Mem :=
  ⟨R.lift w, fun _ => R.vlift w⟩

/-- A synchronization updates views but leaves the entire history intact. -/
def History.sync (h : History A Mem) (r : Transfer A) : History A Mem :=
  ⟨h.mem, r.apply h.view⟩

/-- A memory action changes only the acting view. -/
def History.update (h : History A Mem) (i : Slot A) (m : Mem) (V : RA.View A) : History A Mem :=
  ⟨m, Function.update h.view i V⟩

/-- Each view need only be current on its own part. The name bounds
allow the exact SC fresh names to be used without renaming the history. -/
structure Current (R : Over M Mem) (D : Finset A) (σ : Cfg A S W F X)
    (g : Part A W F) (h : History A Mem) : Prop where
  whole : BigJoin (owned σ g) σ.slots (R.erase h.mem)
  cur : ∀ i, R.CurAt (h.view i) (owned σ g i) h.mem
  memory : supp (𝔸 := A) h.mem ⊆ D
  views : ∀ i, supp (𝔸 := A) (h.view i) ⊆ D

/-- A quiet observer transition can specify an actual instruction and its
response, or use the abstract change of owned part in `Pool.Move.quiet`. -/
inductive Command (S : ActSig.{0})
  | exchange
  | act (k : S.Kind) (arg : S.Arg k) (result : S.Ret k)

/-- The SC obligations for a concrete instruction, at one frame. The result
and any private names must belong to this very step. -/
def Command.Allowed (M : Machine A S W) (D D' B : Finset A) (p w w' : W) : Command S → Prop
  | .exchange => True
  | .act k a b => supp (𝔸 := A) a ⊆ D ∧ supp (𝔸 := A) b ⊆ D' ∧
      M.step ⟨k, a⟩ p ≠ none ∧ M.ActStep ⟨k, a⟩ w B b w'

/-- Execute on the whole memory at the owner's view. An abstract exchange
of unequal parts imports fresh history on that part only. Equal parts
stutter in exchange mode. Use `.act` for writes that preserve the value. -/
def Executes (R : Over M Mem) (i : Slot A) (h : History A Mem) (p p' : W)
    (B : Finset A) (cmd : Command S) (h' : History A Mem) : Prop :=
  match cmd with
  | .act k a b => ∃ V' m', R.MR.ActStep ⟨k, (a, h.view i)⟩ h.mem B (b, V') m' ∧
      h' = h.update i m' V'
  | .exchange => (p = p' ∧ h' = h) ∨ (p ≠ p' ∧ ∃ old frame m',
      Join old frame h.mem ∧ R.erase old = p ∧ Join (R.lift p') frame m' ∧
      h' = h.update i m' (h.view i ⊔ R.vlift p'))

end SSA.RAOpenRuns
