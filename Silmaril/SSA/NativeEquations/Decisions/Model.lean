module

public import Silmaril.SSA.NativeEquations.Decisions.Defs

/-! # A common separating interpretation in Neel Krishnaswami's action trees -/

@[expose] public section

namespace SSA.NativeEquations.Decisions

attribute [local instance] types effects

variable (E : Type)

abbrev Reply : Option E → Type := fun _ => Unit ⊕ Unit
noncomputable abbrev M := Tree.contMonad (Reply E)
noncomputable abbrev C := Continuous.Run (M E)

noncomputable def model : Interp (sig E) (Tree.indexedElgotFreyd (Reply E)) where
  base := Empty.elim
  pop p := Empty.elim p
  eop f := fun _ => Tree.node f Tree.ret

abbrev D := Silmaril.Ty.denote (Empty.elim : Empty → Type)

noncomputable def instructions : Silmaril.Isotope.Semantics.InstructionModel D (Option E) (C E) where
  eval f _ := Tree.node f Tree.ret

variable {E} {X A : Type}

/-- Substitute a computation for each kind of leaf, retaining every response. -/
noncomputable def expand (done again : Tree (Reply E) X) : Body E → Tree (Reply E) X
  | .leaf false => done
  | .leaf true => again
  | .node e l r => Tree.node (some e) (Sum.elim (fun _ => expand done again l)
    (fun _ => expand done again r))

/-- The distinguished call is observable even though its response is discarded. -/
noncomputable def marked (b : Body E) (done again : Tree (Reply E) X) : Tree (Reply E) X :=
  Tree.node none (fun _ => expand done again b)

/-- The same iteration for unit or encoded CFG payloads. -/
noncomputable def run (b : Body E) (x : X) (a : A) : Tree (Reply E) X :=
  (M E).iter (fun _ : Unit × A => marked b (Tree.ret (.inl x)) (Tree.ret (.inr a))) ((), a)

open Silmaril.Isotope Silmaril.Isotope.LambdaSSA.Semantics

abbrev Atom := Sigma (Empty.elim : Empty → Type)

/-- The same responses, tagged as native SSA values. -/
noncomputable def raw : Erasure.Primitive (C E) (Option E) Atom :=
  fun f _ => Tree.node f fun z => Tree.ret (Silmaril.Isotope.Semantics.encodeValue Empty.elim Bit z)

/-- A fallback for malformed native values. Typed execution of our CFG
always dispatches a left or right injection. -/
noncomputable def bad : C E X := (⊥ : Tree (Reply E) X)

/-- Evaluate the native region in the common action-tree model. -/
noncomputable def evaluate (b : Body E) : Tree (Reply E) (Interaction.Transfer Atom) :=
  Erasure.region (m := C E) bad bad raw (fun _ => .unit) (region b)

end SSA.NativeEquations.Decisions
