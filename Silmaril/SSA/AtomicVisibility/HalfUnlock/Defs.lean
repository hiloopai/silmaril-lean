module

public import Silmaril.SSA.AtomicVisibility.Unlock.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Inst.Thms

/-! New client of Neel Krishnaswami's bit-lock protocol from
*ssa-v2*, concurrent `ra/cas.md` §7.1. -/

@[expose] public section

namespace SSA.AtomicVisibility.HalfUnlock

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Return the location and the reply to the acquisition attempt. -/
abbrev Reply (A : Type) := A × (Val A ⊕ PUnit.{1})

/-- On success the parent has exactly a half token, the protected
bit and the child's handle. No condition on a mismatch. -/
def post (c : A) (x : Reply A) : VAssn A (IFam A) (IFml A) :=
  fun V => {p | x.2 = .inr .unit → ∃ a, p ∈ vstar
    (vstar (atTok (IFml A) (1/2) x.1 (.lock c)) (bitAt (IFam A) (IFml A) c))
    (hdlA (IFam A) a (.tok (1/2) x.1 (.lock c))) V}

/-- The parent requests the protected bit. -/
noncomputable def take (l : A) : Tree (thrSigF A (IFml A) (Atomic.asig A)).R (Reply A) :=
  Tree.bind (opA (IFml A) (.inr .cas) (l, Val.num 0, Val.num 1)) fun b => Tree.ret (l, b)

/-- The child keeps its half at the initial publication of the lock. -/
noncomputable def split (c l : A) : Tree (thrSigF A (IFml A) (Atomic.asig A)).R (Reply A) :=
  let half := IFml.tok (1/2) l (.lock c)
  Tree.node ⟨.inr .fork, (half, half)⟩ (Sum.elim (fun _ => take l) fun _ => stopT A (IFml A) (Reply A))

/-- Deposit a private bit, divide the token, then attempt acquisition. -/
noncomputable def program (c : A) : Tree (thrSigF A (IFml A) (Atomic.asig A)).R (Reply A) :=
  Tree.bind (newlockAt (IFml A)) (split c)

/-- One ordinary cell, no protocol cells, no handles and no locks. -/
noncomputable def start (c : A) : World A (IFam A) (IFml A) (Reply A) :=
  let V := RA.View.pt c 1
  let p := hpt (IFam A) (IFml A) c (Hist.one 1 Nat.zero_lt_one (.num 0, V))
  initial (fun _ => .emp) (fun _ => .emp) (insert c (supp p ∪ supp V)) V (program c) p p

end SSA.AtomicVisibility.HalfUnlock
