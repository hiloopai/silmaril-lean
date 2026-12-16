module

public import Silmaril.SSA.ExecutionComparison.Exchange.Defs
import Silmaril.Proofs.SSA.ExecutionComparison.Exchange.Local
import Silmaril.Proofs.SSA.ExecutionComparison.Exchange.Transfer
import Silmaril.Proofs.SSA.ExecutionComparison.Exchange.Rules
import Silmaril.Proofs.SSA.ExecutionComparison.Exchange.Typing

/-! New execution lemmas for Neel Krishnaswami’s λ_lab. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ExecutionComparison.Exchange

open Nom Ref PrimitiveExchange
variable {Γ : Ctx sig} {l : sig.LTy}

/-- Steps are equivariant. -/
theorem equiv : I.mach.Equivariant :=
  Proofs.equiv

/-- No real action invents a free name. -/
theorem names : I.mach.NoInvent :=
  Proofs.names

/-- Every contract is valid, including in arbitrary frames. -/
theorem valid (k : Op) : (shared.sp k).Valid (shared.fresh k) :=
  Proofs.valid k

/-- Strong locality holds even outside specified states. -/
theorem localAct (a : actions.Act) : I.mach.LocalAct a :=
  Proofs.localAct a

/-- The local interpretation satisfies (I9). -/
theorem exactFrame : LocalOutcomes.I9 shared :=
  Proofs.exactFrame

/-- Every derivation reinterprets, including derivations using par internally. -/
theorem transfer {j : Judg I grades} (d : Der shared grades j) :
    Der target effects (judge j) :=
  Proofs.transfer d

/-- Soundness in the local interpretation. -/
theorem sound {j : Judg I grades} (d : Der shared grades j) : j.Valid :=
  Proofs.sound d

/-- Every derivation also holds after translation to the balance machine. -/
theorem separating {j : Judg I grades} (d : Der shared grades j) : (judge j).Valid :=
  Proofs.separating d

/-- All primitive pairs commute on all states with arbitrary supported continuations. -/
theorem independence {k f : Op} {X : Type} [Nominal ℕ X]
    (a : I.ty (sig.esrc k)) (b : I.ty (sig.esrc f)) {D : Finset ℕ}
    (d : I.ty (sig.etrg k) × I.ty (sig.etrg f) → I.T X)
    (hd : FunSupports (↑D : Set ℕ) d) (w : State) :
    I.M.out (Tree.bind (I.act k a) fun x => Tree.bind (I.act f b) fun y => d (x,y)) w =
    I.M.out (Tree.bind (I.act f b) fun y => Tree.bind (I.act k a) fun x => d (x,y)) w :=
  Proofs.independence a b d hd w

/-- Every locally agreeing typed instance of a translated PrimitiveExchange rule is available. -/
theorem registered {L : LTyR I Γ l} {P : Assn I Γ} {m : Mode} {ε : grades.E Γ}
    {r s : RTm I Γ l .reg} (ht : Der shared grades (.reg m L r P ε))
    (ha : AgreeReg r s P) (hr : Rule (pred P) (term r) (term s)) : shared.ax L r s P :=
  Proofs.registered ht ha hr

/-- In particular the signature registers every derivably typed primitive swap. -/
theorem primitive {k f : Op} {L : LTyR I Γ l} {P : Assn I Γ} {m : Mode} {ε : grades.E Γ}
    (v : Tm sig .pure Γ (sig.esrc k)) (u : Tm sig .pure Γ (sig.esrc f))
    (r : RTm I (sig.etrg f :: sig.etrg k :: Γ) l .reg)
    (ht : Der shared grades (.reg m L (.op k v (.op f (u.ren Ren.wk) r)) P ε)) :
    shared.ax L (.op k v (.op f (u.ren Ren.wk) r))
      (.op f u (.op k (v.ren Ren.wk) (r.ren Ren.swap))) P :=
  Proofs.primitive v u r ht

/-- The tick loop is a partial prefix. -/
theorem loop_typed : Der shared grades (.reg .part exits loop .top (grade .tick)) :=
  Proofs.loop_typed

/-- Seal is a second partial prefix. -/
theorem commit_typed : Der shared grades (.reg .part exits commit .top (grade .seal)) :=
  Proofs.commit_typed

/-- The common continuation accepts the separated postconditions. -/
theorem done_typed : Der shared grades (.reg .part exits.wk.wk done
    (((Assn.top.wk).star (Assn.top.ren Ren.wk.lift)).star Assn.emp.wk.wk) grades.one) :=
  Proofs.done_typed

/-- Both prefixes compose in the original order. -/
theorem before_typed :
    Der shared grades (.reg .part exits before inputs (grade .tick ∪ grade .seal : Set Generator)) :=
  Proofs.before_typed

/-- The permuted order has the same grade. -/
theorem after_typed :
    Der shared grades (.reg .part exits after inputs (grade .tick ∪ grade .seal : Set Generator)) :=
  Proofs.after_typed

/-- Both prefix effects are nonblocking. -/
theorem grade_nb (c : Cmd) : grades.pred (Γ := []) .nb (grade c) :=
  Proofs.grade_nb c

/-- Semantic M8, by locality. -/
theorem holds : EqReg exits before after inputs :=
  Proofs.holds

/-- Theory §8.2. (I9) does not entail admissibility of M8 in the pinned Der calculus. -/
theorem underivable : ¬ Der shared grades (.eqReg exits before after inputs) :=
  Proofs.underivable

end SSA.ExecutionComparison.Exchange
