module

public import Silmaril.SSA.RoundSides.Run.Thms
public import Silmaril.SSA.RoundSides.Standard.Thms
public import Silmaril.SSA.PoolScripts.Runs.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlong.Thms

/-! An independent test of unrestricted (X-one) on Neel Krishnaswami's
standard SC heap. A donor passes a pointer. A child returns instead of
stopping, so its observer can use its run token. -/

@[expose] public section

namespace SSA.Pool.RoundSides.Transfer

open Nom SepAlg
open scoped Pointwise ProdAlg

abbrev Formula := Std.Fml Nat
abbrev Resource := Part Nat (Heap Nat) Formula
noncomputable abbrev sig := (Designated.SC.Std.model Nat).sig
noncomputable abbrev machine := (Designated.SC.Std.model Nat).Mt
abbrev Code := Tree (thrSigF Nat Formula sig).R PUnit

/-- Parent 0, pre-existing donor 1 and heap address 4. Lock 2 and child 3 are fresh. -/
def cut : Finset Nat := {0, 1, 4}

/-- The donor can send any value through address 4. -/
def dataPost : Formula := ⟨.ptAny 4, 0⟩

/-- The free lock protects the empty part. -/
def emptyPost : Formula := ⟨.emp, 0⟩

/-- A stopped child must leave the entire unheld share of this lock. -/
def keyPost (a : Nat) : Formula := ⟨.lock 1 zero_lt_one le_rfl a .emp 0, 1⟩

def dataPart : Resource := Std.statePart (Heap.single 4 (.name 2))
def keyPart : Resource := cell (Heap Nat) 2 (LCell.full false emptyPost)
def donor : Resource := hdl (Heap Nat) 1 dataPost

/-- The parent joins its child. The child returns the data cell, without stopping. -/
noncomputable def branches : Nat ⊕ PUnit → Code
  | .inl t => Tree.node ⟨.inr .join, t⟩ fun _ => Tree.ret .unit
  | .inr _ => Tree.ret .unit

/-- Only the value read from the donated heap cell selects the child's postcondition. -/
noncomputable def spawn : Val Nat → Code
  | .name a => Tree.node ⟨.inr .fork, (dataPost, keyPost a)⟩ branches
  | .num _ => Tree.ret .unit

noncomputable def load : Code := Tree.node ⟨.inl (.inl Std.SEOpD16.read), (4 : Nat)⟩ spawn
noncomputable def parent : Code := Tree.node ⟨.inr .join, (1 : Nat)⟩ fun _ => load

/-- A single selected thread with the donor's handle. -/
noncomputable def start := Cfg.one (Tbl.nil.thIns 1 (dataPost, .running)) 0 parent donor none

/-- Outside resources during the two stops and the intervening child receipt. -/
def frame (h : Heap Nat) (t : Nat) (Q : Formula) : Resource :=
  (h, FMap.empty, keyPart.2.2.1, (runTok (Heap Nat) t Q).2.2.2)

/-- The observer creates its lock, sends the address as data, collects
the child's result and offers the lock share using the child's run token. -/
def script : PoolScripts.Script Nat (Heap Nat) Formula PUnit where
  frame
    | 0 => runTok (Heap Nat) 1 dataPost
    | 1 => frame emp 1 dataPost
    | 2 => frame dataPart.1 1 dataPost
    | 3 => keyPart
    | 4 => frame dataPart.1 3 (keyPost 2)
    | _ => dataPart
  line
    | 0 => ⟨{2}, {2}, .node (.newlock 2 emptyPost (@emp Resource (NomSepAlg.toSepAlg Nat))), some true⟩
    | 1 => ⟨∅, ∅, .quiet, some true⟩
    | 2 => ⟨∅, ∅, .node (.stop 1 dataPart), some true⟩
    | 3 => ⟨∅, ∅, .cont 3 .unit dataPart (some (keyPost 2)), some true⟩
    | _ => ⟨∅, ∅, .node (.stop 3 keyPart), some true⟩
  active i := i < 5

end SSA.Pool.RoundSides.Transfer
