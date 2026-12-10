module

public import Silmaril.Calculi.Forsp.Storage
public import Silmaril.Calculi.ForspTyped.Partial.Defs
public import Silmaril.Semantics.ITree.Thms

/-! # Unbounded Forsp semantics in weak interaction trees -/

@[expose] public section
namespace Silmaril.Calculi.ForspITree
open Forsp

variable {S D P W : Type}

abbrev Reply (S D P W : Type) := (Carriers.lists S D P W).Reply

/-- No primitive interpretation is needed to build the tree. -/
inductive Event (S D P W : Type) : Type → Type where
  | prim (op : P) (store : ListStore S D P W) : Event S D P W (Reply S D P W)

/-- Both normal and exceptional returns retain the complete store. -/
abbrev Outcome := ForspTyped.Partial.Outcome
abbrev Tree (S D P W : Type) := Elgot.ITree.Tree (Event S D P W) (Outcome S D P W)

/-- Return on the left, silent iteration on the right. -/
def classify : ListResult S D P W → Outcome S D P W ⊕ ListConfig S D P W
  | .more c => .inr c
  | .done st => .inl (.ok st)
  | .error e st => .inl (.error (e, st))

variable [DecidableEq S] (rules : Rules S W)

/-- A single layer of the machine. The continuation receives the entire
reply, including control effects and changes to the primitive's store. -/
def body (c : ListConfig S D P W) :
    Elgot.ITree.Tree (Event S D P W) (Outcome S D P W ⊕ ListConfig S D P W) :=
  match dispatch rules c with
  | .transition r => Elgot.ITree.ret (classify r)
  | .request p rest =>
    Elgot.ITree.vis (.prim p c.store) fun a => Elgot.ITree.ret (classify (resume rest c.kont a))

/-- Complete iteration erases finite silent delays and represents an
infinite sequence of silent steps as bottom. It never chooses a handler. -/
noncomputable def denote : ListConfig S D P W → Tree S D P W :=
  Elgot.ITree.iterate (body rules)

/-- Unrestricted code, interpreted as a computation from the current store. -/
noncomputable def code (program : Obj S D P) (st : ListStore S D P W) : Tree S D P W :=
  denote rules ⟨.code program, st, []⟩

/-! ## Bundled implementations -/

variable (A : Carriers) [EnvOps A.S A.Value A.E] [StackOps A.Value A.K]

/-- Retain native storage on recursive calls. Expose the list view on return. -/
def classifyStored : A.Result → Outcome A.S A.D A.P A.W ⊕ A.Config
  | .more c => .inr c
  | .done st => .inl (.ok (st.view id))
  | .error e st => .inl (.error (e, st.view id))

variable [DecidableEq A.S] (g : Rules A.S A.W)

/-- A round on native storage with a portable primitive boundary. -/
def storedBody (c : A.Config) :
    Elgot.ITree.Tree (Event A.S A.D A.P A.W) (Outcome A.S A.D A.P A.W ⊕ A.Config) :=
  match dispatch g c with
  | .transition r => Elgot.ITree.ret (classifyStored A r)
  | .request p rest =>
    Elgot.ITree.vis (.prim p (c.store.view id)) fun a =>
      Elgot.ITree.ret (classifyStored A (resume rest c.kont (a.1, a.2.load)))

noncomputable def denoteStored : A.Config → Tree A.S A.D A.P A.W :=
  Elgot.ITree.iterate (storedBody A g)

end Silmaril.Calculi.ForspITree
