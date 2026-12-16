module

public import Silmaril.SSA.KrishnaswamiMessage.RA.Atomic.Msg.Defs
import Silmaril.Proofs.SSA.KrishnaswamiMessage.RA.Atomic.Msg

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Msg.lean
   Revision a2ebf544f396e3308a97fe978015623e04822480. See docs/ssa/ssa-v2/krishnaswami-message.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

namespace MsgSem

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} (S : MsgSem semR app)

include S in
/-- Each formula of the family is precise: one history at `x`, or the empty part. -/
theorem fam_precise (x : 𝔸) (u : Val 𝔸) : RPrecise semR (app (S.fam x) u) :=
  proof_fam_precise S x u

include S in
/-- The formula of the half token is precise. -/
theorem tok_precise (x y : 𝔸) : RPrecise semR (S.tok x y) := fun V z p p' hp hp' hs hs' => by
  rw [S.tok_sem] at hp hp'
  exact atTok_precise hp hp' hs hs'

include S in
/-- The formula that the child takes is precise: a product of two precise assertions. -/
theorem pre_precise (x y : 𝔸) : RPrecise semR (S.pre x y) :=
  proof_pre_precise S x y

end MsgSem

/-! ## The pieces are equivariant -/

section Smul

variable {pre tok : 𝔸 → 𝔸 → Fml}

omit [Infinite 𝔸] in
theorem smul_recvBody (π : FinPerm 𝔸) (y : 𝔸) (u : PUnit.{1}) :
    π • recvBody Fml y u = recvBody Fml (π y) (π • u) :=
  proof_smul_recvBody π y u

omit [Infinite 𝔸] in
theorem recvBody_funSupports {y : 𝔸} {D : Finset 𝔸} (hy : y ∈ D) :
    FunSupports (↑D : Set 𝔸) (recvBody Fml y) :=
  proof_recvBody_funSupports hy

omit [Infinite 𝔸] in
/-- The receive is equivariant. -/
theorem smul_recv (π : FinPerm 𝔸) (y : 𝔸) : π • recv Fml y = recv Fml (π y) :=
  proof_smul_recv π y

omit [Infinite 𝔸] in
theorem smul_msgEnd (π : FinPerm 𝔸) (y : 𝔸) (r : Val 𝔸) :
    π • msgEnd Fml y r = msgEnd Fml (π y) (π • r) :=
  proof_smul_msgEnd π y r

omit [Infinite 𝔸] in
theorem smul_msgJoin (π : FinPerm 𝔸) (y a : 𝔸) (r : Val 𝔸) :
    π • msgJoin Fml y a r = msgJoin Fml (π y) (π a) (π • r) :=
  proof_smul_msgJoin π y a r

omit [Infinite 𝔸] in
theorem msgJoin_funSupports {y a : 𝔸} {D : Finset 𝔸} (hy : y ∈ D) (ha : a ∈ D) :
    FunSupports (↑D : Set 𝔸) (msgJoin Fml y a) :=
  proof_msgJoin_funSupports hy ha

omit [Infinite 𝔸] in
theorem smul_msgTail (π : FinPerm 𝔸) (x y a : 𝔸) :
    π • msgTail Fml x y a = msgTail Fml (π x) (π y) (π a) :=
  proof_smul_msgTail π x y a

omit [Infinite 𝔸] in
theorem smul_msgChild (π : FinPerm 𝔸) (x y : 𝔸) :
    π • msgChild Fml x y = msgChild Fml (π x) (π y) :=
  proof_smul_msgChild π x y

omit [Infinite 𝔸] in
theorem smul_msgFork (hpre : ∀ (π : FinPerm 𝔸) (x y : 𝔸), π • pre x y = pre (π x) (π y))
    (htok : ∀ (π : FinPerm 𝔸) (x y : 𝔸), π • tok x y = tok (π x) (π y))
    (π : FinPerm 𝔸) (x y : 𝔸) :
    π • msgFork Fml pre tok x y = msgFork Fml pre tok (π x) (π y) :=
  proof_smul_msgFork hpre htok π x y

omit [Infinite 𝔸] in
theorem smul_msgAt (hpre : ∀ (π : FinPerm 𝔸) (x y : 𝔸), π • pre x y = pre (π x) (π y))
    (htok : ∀ (π : FinPerm 𝔸) (x y : 𝔸), π • tok x y = tok (π x) (π y))
    (π : FinPerm 𝔸) (x : 𝔸) : π • msgAt Fml pre tok x = msgAt Fml pre tok (π x) :=
  proof_smul_msgAt hpre htok π x

end Smul

/-! ## The triples -/

namespace MsgSem

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {s : Finset 𝔸}
  (S : MsgSem semR app)

include S

/-- **The send.**  `{ at_q(y, Q_x) ∗ x ↦ 37 } xchg(y, 1) { at_q(y, Q_x) }`, by the rule of `xchg`
with `P = x ↦ 37` and `R(v) = emp`.  At `v = 1` the premise holds since `x ↦ 37 ∗ x ↦ 37` is
false; at the other values `Q_x(v)` is the empty part. -/
theorem send_triple {q : ℚ} {x y : 𝔸} (hy : y ∈ s) :
    Protocols.ATriple semR app s (vstar (atTok Fml q y (S.fam x)) (ptsTo Fam Fml x (Val.num 37)))
      (opA Fml (.inr .xchg) (y, Val.num 1)) fun _ => atTok Fml q y (S.fam x) :=
  proof_send_triple S hy

/-- **The receive.**  `{ at_q(y, Q_x) } repeat { cas(y, 1, 2) = ιr () } { at_q(y, Q_x) ∗ x ↦ 37 }`,
a loop over the rule of `cas` with `P = emp`, `R = x ↦ 37` and no pure premise.  The invariant is
the token: a `cas` that fails keeps it, and nothing else. -/
theorem recv_triple {q : ℚ} {x y : 𝔸} (hy : y ∈ s) :
    Protocols.ATriple semR app s (atTok Fml q y (S.fam x)) (recv Fml y) fun _ =>
      vstar (atTok Fml q y (S.fam x)) (ptsTo Fam Fml x (Val.num 37)) :=
  proof_recv_triple S hy

/-- **The child**, from `x ↦ 0 ∗ at_½(y, Q_x)` to `at_½(y, Q_x)`: it writes `37`, and sends the
cell of `x` with the value `1`. -/
theorem msgChild_thread {x y : 𝔸} (hx : x ∈ s) (hy : y ∈ s) :
    AThread semR app s (semR (S.pre x y)) (msgChild Fml x y) (S.tok x y) :=
  proof_msgChild_thread S hx hy

/-- `{ at₁(y, Q_x) ∗ x ↦ 37 } let v = unshare(y); free(y); ret r { r'. r' = r ∧ x ↦ 37 }`.  The
value `v` of `y` is any value: at `1` there would be a second `x ↦ 37`, and at the others `Q_x(v)`
is the empty part. -/
theorem msgEnd_triple {x y : 𝔸} {r : Val 𝔸} (hy : y ∈ s) (hr : supp (𝔸 := 𝔸) r ⊆ s) :
    Protocols.ATriple semR app s (vstar (atTok Fml 1 y (S.fam x)) (ptsTo Fam Fml x (Val.num 37)))
      (msgEnd Fml y r) fun r' V => {p | r' = r ∧ p ∈ ptsTo Fam Fml x (Val.num 37) V} :=
  proof_msgEnd_triple S hy hr

/-- `{ at_½(y, Q_x) ∗ handle(a, at_½(y, Q_x)) ∗ x ↦ 37 } join a; … { r'. r' = r ∧ x ↦ 37 }`: the
two halves of the token are joined. -/
theorem msgJoin_triple {x y a : 𝔸} {r : Val 𝔸} (hy : y ∈ s) (ha : a ∈ s)
    (hr : supp (𝔸 := 𝔸) r ⊆ s) :
    Protocols.ATriple semR app s
      (vstar (vstar (atTok Fml (1 / 2) y (S.fam x)) (hdlA Fam a (S.tok x y)))
        (ptsTo Fam Fml x (Val.num 37)))
      (msgJoin Fml y a r) fun r' V => {p | r' = r ∧ p ∈ ptsTo Fam Fml x (Val.num 37) V} :=
  proof_msgJoin_triple S hy ha hr

/-- **The parent after the `fork`.**  It waits for the message, which is the cell of `x`; reads it;
and ends.  The read gives `37`: the cell came with the view of the write. -/
theorem msgTail_triple {x y a : 𝔸} (hx : x ∈ s) (hy : y ∈ s) (ha : a ∈ s) :
    Protocols.ATriple semR app s (vstar (atTok Fml (1 / 2) y (S.fam x)) (hdlA Fam a (S.tok x y)))
      (msgTail Fml x y a) fun r V =>
        {p | r = Val.num 37 ∧ p ∈ ptsTo Fam Fml x (Val.num 37) V} :=
  proof_msgTail_triple S hx hy ha

/-- **The `fork`**, from `x ↦ 0` and the whole token, which is cut in two. -/
theorem msgFork_triple {x y : 𝔸} (hx : x ∈ s) (hy : y ∈ s) :
    Protocols.ATriple semR app s (vstar (ptsTo Fam Fml x (Val.num 0)) (atTok Fml 1 y (S.fam x)))
      (msgFork Fml S.pre S.tok x y) fun r V =>
        {p | r = Val.num 37 ∧ p ∈ ptsTo Fam Fml x (Val.num 37) V} :=
  proof_msgFork_triple S hx hy

/-- From `x ↦ 0`: the atomic location is made, with the value `0` and the empty part, which is
`Q_x(0)`. -/
theorem msgAt_triple {x : 𝔸} (hx : x ∈ s) :
    Protocols.ATriple semR app s (ptsTo Fam Fml x (Val.num 0)) (msgAt Fml S.pre S.tok x) fun r V =>
      {p | r = Val.num 37 ∧ p ∈ ptsTo Fam Fml x (Val.num 37) V} :=
  proof_msgAt_triple S hx

/-- **`msg_pass`.**  `{ emp } msg_pass() { r. r = 37 ∧ ∃x. x ↦ 37 }`: the program is RA-safe from
the empty part, its result is `37`, and it ends with the cell that it allocated, which has the
value `37`, and nothing else: no token is left. -/
theorem msgPass_triple :
    Protocols.ATriple semR app s (vpure 𝔸 Fam Fml True) (msgPass Fml S.pre S.tok) fun r V =>
      {p | r = Val.num 37 ∧ ∃ x, p ∈ ptsTo Fam Fml x (Val.num 37) V} :=
  proof_msgPass_triple S

end MsgSem

end Atomic

end RAV

end SSA
