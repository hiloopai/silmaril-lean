module

public import Silmaril.SSA.KrishnaswamiMessage.RA.Atomic.Flip.Thms
public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.LockCas.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Msg.lean
   Revision a2ebf544f396e3308a97fe978015623e04822480. See docs/ssa/ssa-v2/krishnaswami-message.md. -/

/-!
# Message passing, with a `cas` for the read (notes/concurrent/ra/cas.md 7.4)

```
msg_pass() = let x = alloc(0); let y = alloc_at[Q_x](0);
             let a = fork[x ↦ 0 ∗ at_½(y, Q_x), at_½(y, Q_x)] { write(x, 37); xchg(y, 1) };
             repeat { cas(y, 1, 2) = ιr () };
             let r = read(x); join a; unshare(y); free(y); ret r
```

with `Q_x(1) = x ↦ 37` and `Q_x(v) = emp` at the other values.  The triple
`{ emp } msg_pass() { r. r = 37 ∧ ∃x. x ↦ 37 }` (`MsgSem.msgPass_triple`), at the level of the
model, for every meaning of formulas with what the example uses (`MsgSem`).

* `MsgSem`: the family `fam x`, the two formulas of the `fork`, and what they mean.
  `MsgSem.fam_precise`, `tok_precise`, `pre_precise`: the precisions that the clauses ask, derived.
* `recvBody`, `recv`, `msgEnd`, `msgJoin`, `msgTail`, `msgChild`, `msgFork`, `msgAt`, `msgPass`:
  the pieces of the program as functions of their names; each is equivariant (`smul_recv`, …).
* `MsgSem.send_triple`: the send, by the rule of `xchg` with `P = x ↦ 37`, `R(v) = emp`.
  `MsgSem.recv_triple`: the receive, a loop over the rule of `cas` with `P = emp`, `R = x ↦ 37`;
  its invariant is the token.  `MsgSem.msgChild_thread`, `msgEnd_triple`, `msgJoin_triple`,
  `msgTail_triple`, `msgFork_triple`, `msgAt_triple`, `msgPass_triple`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

/-! ## What the example asks of the model -/

/-- **What `msg_pass` uses of the model.**  For each location `x`, a family `fam x` that is
`x ↦ 37` at `1` and the empty part at every other value; for each `x` and `y`, the two formulas of
the `fork`: `pre x y` means `x ↦ 0 ∗ at_½(y, fam x)`, what the child takes, and `tok x y` means
`at_½(y, fam x)`, what it gives back.  Both are equivariant, since they are in the trees; and the
meaning of formulas grows with the view. -/
structure MsgSem (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml) where
  /-- the family `Q_x` -/
  fam : 𝔸 → Fam
  /-- the formula `x ↦ 0 ∗ at_½(y, Q_x)` -/
  pre : 𝔸 → 𝔸 → Fml
  /-- the formula `at_½(y, Q_x)` -/
  tok : 𝔸 → 𝔸 → Fml
  pre_smul : ∀ (π : FinPerm 𝔸) (x y : 𝔸), π • pre x y = pre (π x) (π y)
  tok_smul : ∀ (π : FinPerm 𝔸) (x y : 𝔸), π • tok x y = tok (π x) (π y)
  mono : semR.Mono
  /-- `Q_x(1) = x ↦ 37` -/
  full : ∀ x V, semR (app (fam x) (Val.num 1)) V = ptsTo Fam Fml x (Val.num 37) V
  /-- `Q_x(v) = emp` at the other values -/
  other : ∀ x (v : Val 𝔸), v ≠ Val.num 1 → ∀ V, semR (app (fam x) v) V = {emp}
  pre_sem : ∀ x y V,
    semR (pre x y) V = vstar (ptsTo Fam Fml x (Val.num 0)) (atTok Fml (1 / 2) y (fam x)) V
  tok_sem : ∀ x y V, semR (tok x y) V = atTok Fml (1 / 2) y (fam x) V

/-! ## The program, in pieces that are functions of their names -/

section Prog

variable (Fml) (pre tok : 𝔸 → 𝔸 → Fml)

/-- One round of the receive: `cas(y, 1, 2)`, and stop if it wrote. -/
noncomputable def recvBody (y : 𝔸) :
    PUnit.{1} → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (PUnit.{1} ⊕ PUnit.{1}) := fun _ =>
  Tree.bind (opA Fml (.inr .cas) (y, Val.num 1, Val.num 2)) (casCont 𝔸 Fml)

/-- The receive: `repeat { cas(y, 1, 2) = ιr () }`. -/
noncomputable def recv (y : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R PUnit.{1} :=
  Tree.dagger (recvBody Fml y) PUnit.unit

/-- `let v = unshare(y); free(y); ret r`. -/
noncomputable def msgEnd (y : 𝔸) (r : Val 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (opA Fml (.inr .unshare) y) fun _ =>
    Tree.bind (opA Fml (.inl SEOpD16.free) y) fun _ => Tree.ret r

/-- `join a; …`. -/
noncomputable def msgJoin (y a : 𝔸) (r : Val 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (joinOp Fml a) fun _ => msgEnd Fml y r

/-- `repeat { cas(y, 1, 2) = ιr () }; let r = read(x); …`. -/
noncomputable def msgTail (x y a : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (recv Fml y) fun _ => Tree.bind (opA Fml (.inl SEOpD16.read) x) (msgJoin Fml y a)

/-- The child: `write(x, 37); xchg(y, 1)`, then `stop`. -/
noncomputable def msgChild (x y : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (opA Fml (.inl SEOpD16.write) (x, Val.num 37)) fun _ =>
    Tree.bind (opA Fml (.inr .xchg) (y, Val.num 1)) fun _ => stopT 𝔸 Fml (Val 𝔸)

/-- `let a = fork[x ↦ 0 ∗ at_½(y, Q_x), at_½(y, Q_x)] { write(x, 37); xchg(y, 1) }; …`. -/
noncomputable def msgFork (x y : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.node (R := (thrSigF 𝔸 Fml (asig 𝔸)).R) ⟨.inr .fork, (pre x y, tok x y)⟩
    (Sum.elim (fun a : 𝔸 => msgTail Fml x y a) fun _ : PUnit.{1} => msgChild Fml x y)

/-- `let y = alloc_at(0); …`. -/
noncomputable def msgAt (x : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (opA Fml (.inr .allocAt) (Val.num 0)) fun y => msgFork Fml pre tok x y

/-- **`msg_pass`.** -/
noncomputable def msgPass : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (opA Fml (.inl SEOpD16.alloc) (Val.num 0)) fun x => msgAt Fml pre tok x

end Prog

end Atomic

end RAV

end SSA
