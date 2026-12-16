module

public import Silmaril.SSA.ExecGhost.Choice.Thms
public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PiSafeTEqPsi.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms

/-! A test of the earlier T4 proposal to allow deterministic forks.
Neel Krishnaswami describes the problem in `notes/concurrent/theorems.md`
and `lean/SSA/Thread/PiSafeTEqPsi.lean`. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.ConcurrentAudit.Ends

open Nom SepAlg Machine
open scoped ProdAlg

noncomputable section

abbrev S := ExecGhost.withFlip (heapSig ℕ)
abbrev M := ExecGhost.choiceMachine (heapMachine ℕ)
abbrev W := Heap ℕ
abbrev P := Part ℕ W Unit
abbrev input : P := @emp P (inferInstance : NomSepAlg ℕ P).toSepAlg
abbrev TS := thrSigF ℕ Unit S
abbrev T := Tree TS.R Unit

/-- The sole formula is precise and transfers no resources. -/
def sem (_ : Unit) : Set P := {input}

/-- Hypothetical generators admitting fork and stop. -/
def gen (a : TS.Act) (_ : P) : Prop := a.kind = .inr .fork ∨ a.kind = .inr .stop

/-- The continuations differ only on a reply already in the known set. -/
def reply (b : Bool) : ℕ ⊕ PUnit → T
  | .inl a => if b = true ∧ a = 0 then ⊥ else Tree.ret ()
  | .inr _ => stopTree ℕ Unit S Unit

def fork (b : Bool) : T := Tree.node ⟨.inr .fork, ((), ())⟩ (reply b)

/-- At false the choice is redundant. At true there are two literal node ends. -/
def pick (b : Bool) : T :=
  Tree.node ⟨.inl (.inr ()), ()⟩ (Sum.elim (fun _ => fork false) (fun _ => fork b))

end
end SSA.ConcurrentAudit.Ends
