module

public import Silmaril.SSA.RAPrograms.Defs
public import Silmaril.SSA.KrishnaswamiDec16.Std.Example.Thms

/-!
# Exposing the interval before a first data write

Neel Krishnaswami's `Std.prog1D16` is the program with private initialization.
The altered parent and the observation of a pending location are new.
-/

@[expose] public section

namespace SSA.RAF.Program

open Nom Ref SSA.Std
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

namespace Initialization

/-- A typed region with just the new address free. -/
abbrev Body (A : Type) [DecidableEq A] [Infinite A] (T : sigD16.Ty) :=
  CTmD16 (thrD16 A) [Ty.base SBase.loc] (.arr T) .reg

def atLoc {T : sigD16.Ty} (r : Body A T) (x : A) : Code .region A ((modelD16 A).ty T) :=
  Tree.forget (r.den ((PUnit.unit, x) : (modelD16 A).env [Ty.base SBase.loc]))

/-- Run this explicit initializer as the sole thread immediately after the marker. -/
def eager {T : sigD16.Ty} (n : ℕ) (r : Body A T) : Body A T :=
  .op SEOpD16.write (.pair (.var .z) (numTD16 n)) r.wk

/-- Fold the preceding marker and write into the standard initialized allocation. -/
def folded {T : sigD16.Ty} (n : ℕ) (r : Body A T) : CTmD16 (thrD16 A) [] (.arr T) .reg :=
  .op SEOpD16.alloc (numTD16 n) r

/-- The original parent continuation, factored out to specify which write moved. -/
def parent : CTmD16 (thrD16 A) [Ty.base SBase.tid, Ty.base SBase.loc] (.arr (.base .val)) .reg :=
  .join (.var .z) (.op SEOpD16.read (.var (.s .z))
    (.op SEOpD16.free (.var (.s (.s .z))) (.app .stoup (.var (.s .z)))))

def joined : Body A (.base .val) :=
  .fork (cellFD16 .z 0) (cellFD16 .z 1) child1D16 parent

/-- After the marker, fork the original child. Initialize in the parent before joining. -/
def delayed : Body A (.base .val) :=
  .fork (cellFD16 .z 0) (cellFD16 .z 1) child1D16
    (.op SEOpD16.write (.pair (.var (.s .z)) (numTD16 0)) parent.wk)

def exposed (x : A) : Code .region A (Val A) := atLoc delayed x

def hidden (A : Type) [DecidableEq A] [Infinite A] : Code .region A (Val A) := region (prog1D16 (𝔸 := A))

/-- Initial state after one virgin marker write with no previous threads or data. -/
def marked (x : A) (a : ℕ) : Archive A := push (fun _ => .empty) .zero x a .allocated

def entry {X : Type} [Nominal A X] (body : A → Code .region A X) (x : A) (a : ℕ) :
    Control .region A X × RAV.Views A := (St.init (body x), .init (RA.View.zero.set x a))

variable {X : Type} [Nominal A X]

/-- Before the first data write, ordinary steps can proceed elsewhere.
This rules out even an *attempt* to read the pending address on any such prefix. -/
def NoEarlyRead (body : A → Code .region A X) : Prop :=
  ∀ x a, 0 < a → ∀ c J, Reaches {x} (entry body x a) (marked x a) c J →
    ∀ i (κ : Val A → Code .region A X), c.1.tree i ≠ some (Tree.node ⟨.inl (.inl SEOpD16.read), x⟩ κ)

/-- The one additional successful action at a pending address. The first
writer may be any thread whose view permits the non-atomic write. -/
inductive FirstWrite (x : A) : Control .region A X × RAV.Views A → Archive A →
    Control .region A X × RAV.Views A → Archive A → Prop where
  | write {σ : Control .region A X} {U : RAV.Views A} {i : Thr A} {v : Val A}
      {κ : PUnit → Code .region A X} {J t W} :
      σ.tree i = some (Tree.node ⟨.inl (.inl SEOpD16.write), (x, v)⟩ κ) →
      (J x).tip = some (.allocated, W) → (J x).writes ((U.view i).ts x) t →
      FirstWrite x (σ, U) J (σ.setTree i (κ PUnit.unit), U.setView i ((U.view i).set x t))
        (push J (U.view i) x t (.data v))

/-- Observations of the pool *after* a successful first write. Keep the reserve
from the entire prefix, including newly forked thread IDs. -/
inductive AfterInit (x : A) (Q : Finset A → Control .region A X × RAV.Views A → Archive A → Prop) :
    Finset A → Control .region A X × RAV.Views A → Archive A → Prop where
  | write {D c J f K} : FirstWrite x c J f K → Q (reserve D ∅ c.1) f K → AfterInit x Q D c J
  | step {D c J B f K} : Step D c J B f K → AfterInit x Q (reserve D B c.1) f K → AfterInit x Q D c J

/-- Prefix the typed continuation with one fresh allocation marker at empty memory. -/
def SplitMay {T : sigD16.Ty} (r : Body A T)
    (Q : Finset A → Control .region A ((modelD16 A).ty T) × RAV.Views A → Archive A → Prop) : Prop :=
  ∃ x a, 0 < a ∧ AfterInit x Q {x} (entry (atLoc r) x a) (marked x a)

/-- A child poised to write 1 on a live cell containing 0 with a stale view. -/
def StaleChild (x : A) (c : Control .region A X × RAV.Views A) (K : Archive A) : Prop :=
  ∃ j W, ∃ (κ : PUnit → Code .region A X), (K x).tip = some (.data (.num 0), W) ∧
    c.1.tree (.inl j) = some (Tree.node ⟨.inl (.inl SEOpD16.write), (x, Val.num 1)⟩ κ) ∧
    (c.2.view (.inl j)).ts x < (K x).na

end Initialization
end
end SSA.RAF.Program
