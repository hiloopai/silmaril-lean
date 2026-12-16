module

public import Silmaril.SSA.SafeTransfer.Thms

/-!
# Clients of Neel Krishnaswami's SSA safety judgments

These are new examples for K3. The base machine draws arbitrary public
names and leaves the world alone. Lock operations are the real thread nodes.
-/

@[expose] public section

namespace SSA.Machine.SafeTransfer.Examples

open Nom SepAlg
open scoped ProdAlg

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

abbrev World := FMap 𝔸 (Excl 𝔸)

abbrev sig : ActSig where
  Kind := Unit
  Arg _ := Unit
  Ret _ := 𝔸

def draw : (sig 𝔸).Act := ⟨(), ()⟩

/-- Any name can be observed, including one already known. No private names. -/
def machine : Machine 𝔸 (sig 𝔸) (World 𝔸) where
  step _ w := some (Set.range fun a : 𝔸 => Res.mk ∅ (a, w))

/-- Both observations are used, even when they differ. -/
noncomputable def twice : Tree (sig 𝔸).R (𝔸 × 𝔸) :=
  Tree.node (draw 𝔸) fun a => Tree.node (draw 𝔸) fun b => Tree.ret (a, b)

/-- A productive infinite tree. Every reply starts the next round. -/
noncomputable def spin : Tree (sig 𝔸).R 𝔸 :=
  Tree.dagger (fun _ : Unit => Tree.node (draw 𝔸) fun _ => Tree.ret (Sum.inr ())) ()

/-- The returned names are known. The caller's owned map has not changed. -/
def observed (h : World 𝔸) (D : Finset 𝔸) : Set ((𝔸 × 𝔸) × World 𝔸) :=
  {y | y.1.1 ∈ D ∧ y.1.2 ∈ D ∧ y.2 = h}

/-- Allocate a lock and return the fresh name. The tree mentions no formula. -/
noncomputable def lockTree : Tree (thrSig 𝔸 (sig 𝔸)).R 𝔸 :=
  Tree.node ⟨.inr .newlock, ()⟩ Tree.ret

/-- A formula can name an atom or be closed. All these formulas denote the same precise assertion. -/
def emptySem (_ : 𝔸 ⊕ Unit) : Set (Part 𝔸 (World 𝔸) (𝔸 ⊕ Unit)) := {emp}

/-- The exit part must mention a name besides the returned lock id.
The postcondition itself singles out no atom and never reads the known set. -/
def otherName : Set (𝔸 × Part 𝔸 (World 𝔸) (𝔸 ⊕ Unit)) :=
  {y | ∃ a ∈ supp y.2, a ≠ y.1}

/-- Each invariant owns the handle bearing its formula's name. -/
def handleSem (a : 𝔸) : Set (Part 𝔸 (World 𝔸) 𝔸) := {hdl (World 𝔸) a a}

/-- After depositing the handle, the caller owns the full, unheld lock cell. -/
def lockPost (a : 𝔸) : Set (𝔸 × Part 𝔸 (World 𝔸) 𝔸) :=
  {y | y.2 = cell (World 𝔸) y.1 (LCell.full false a)}

/-- Join the given child and return unit. -/
noncomputable def joinTree (a : 𝔸) : Tree (thrSig 𝔸 (sig 𝔸)).R Unit :=
  Tree.node ⟨.inr .join, a⟩ fun _ => Tree.ret ()

/-- A name-sensitive level function permitted by the abstract model. -/
def levelAt (a : 𝔸) (φ : 𝔸 ⊕ Unit) : ℕ := if φ = .inl a then 0 else 1

end SSA.Machine.SafeTransfer.Examples
