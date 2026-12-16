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

/-- The original parent continuation, factored out to specify which write moved. -/
def parent : CTmD16 (thrD16 A) [Ty.base SBase.tid, Ty.base SBase.loc] (.arr (.base .val)) .reg :=
  .join (.var .z) (.op SEOpD16.read (.var (.s .z))
    (.op SEOpD16.free (.var (.s (.s .z))) (.app .stoup (.var (.s .z)))))

/-- After the marker, fork the original child. Initialize in the parent before joining. -/
def delayed : CTmD16 (thrD16 A) [Ty.base SBase.loc] (.arr (.base .val)) .reg :=
  .fork (cellFD16 .z 0) (cellFD16 .z 1) child1D16
    (.op SEOpD16.write (.pair (.var (.s .z)) (numTD16 0)) parent.wk)

def exposed (x : A) : Code .region A (Val A) :=
  Tree.forget (delayed.den ((PUnit.unit, x) : (modelD16 A).env [Ty.base SBase.loc]))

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

/-- A sufficient witness for a fault in an exposed program. No access
to the uninitialized marker is counted as the fault. -/
def FaultAfterFirst (body : A → Code .region A X) (x : A) (a : ℕ) : Prop :=
  0 < a ∧ ∃ c J f K, Reaches {x} (entry body x a) (marked x a) c J ∧
    FirstWrite x c J f K ∧ (K x).live ∧ Fault f K

end Initialization
end
end SSA.RAF.Program
