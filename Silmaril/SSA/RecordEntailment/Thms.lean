module

public import Silmaril.SSA.RecordEntailment.Defs
public import Silmaril.SSA.EntryExchange.Defs
import Silmaril.Proofs.SSA.RecordEntailment.Constant

/-! # Record equations for clients sharing an entry map

New derivations in Neel Krishnaswami's base SSA calculus. The [guide](README.md)
explains which round trip is needed and gives public clients.
-/

public section

namespace SSA.RecordEntailment

open Ref SSA.Std BasePreservation.Escape RecordBasis RecordSaturation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy} {Y : sig.Ty}
  {L : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k} {K J : LTyR (model N) Γ j}
  {t u : RTm (model N) Γ l (.lab j)} {f : RTm (model N) Γ j (.lab k)}
  {R : LTyR (model N) (Y :: Γ) k} {V : LTyR (model N) (Y :: Γ) j}

/-- Invert any typing of a stoup let. Both operands type at a single
intermediate record in the original context and at the original exits. -/
theorem split {m : Mode} (d : Proven (.lab m L (.slet t f) M)) :
    ∃ T : LTyR (model N) Γ j, Proven (.lab .part L t (T.set .none)) ∧
      Proven (.lab .part (T.set .none) f (M.set .none)) :=
  Proofs.split d

/-- Every handler input reproduced by the probe is admitted by any
interface in the split. No separate typing of the handler is needed. -/
theorem HasSection.handler {m : Mode} (s : HasSection f M K) (d : Proven (.lab m L (.slet t f) M)) :
    Proven (.lab .part L t (K.set .none)) :=
  Proofs.handler s d

/-- Recover a handler equation without opening either client under a new binder. -/
theorem HasSection.reflect (s : HasSection f M K) (d : Proven (.eqLab L (.slet t f) (.slet u f) M)) :
    Proven (.eqLab L t u K) :=
  Proofs.reflect s d

/-- Two different probes can establish meet at the original entry record.
Test only the handler domains for visibility, recovery or cell exchange. -/
theorem meet (a : HasSection f M K) (b : HasSection f U J) (ok : EntryExchange.MeetEntries K J)
    (d : Proven (.eqLab L (.slet t f) (.slet u f) M)) (e : Proven (.eqLab L (.slet t f) (.slet u f) U)) :
    Proven (.eqLab L (.slet t f) (.slet u f) (M.meet U)) :=
  Proofs.meet a b ok d e

/-- Hide a witness of any sort. The probe and interface may use the
witness, including when the input to the client is a private address. -/
theorem ex (a : HasSection f.wk R V) (ok : EntryExchange.ExEntries V)
    (d : Proven (.eqLab L.wk (RTm.slet t f).wk (RTm.slet u f).wk R)) :
    Proven (.eqLab L (.slet t f) (.slet u f) R.ex) :=
  Proofs.ex a ok d

namespace View
variable {A B : sig.Ty} (v : View N Γ A B) {P Q : Assn (model N) (A :: Γ)}
  {S : Assn (model N) (A :: Y :: Γ)} {p q : RTm (model N) Γ l (.lab (.arr B))}

/-- An equivariant observation of the view needs no owned cells. -/
theorem forward (P : Assn (model N) (A :: Γ)) :
    Proven (.lab .part (.arr B (v.image P) .none) v.run (.arr A P .none)) :=
  Proofs.forward v P

theorem run_lift (Y : sig.Ty) : v.run.wk = (v.lift Y).run :=
  Proofs.run_lift v Y

/-- If the handler domain determines the heap, an inhabited argument
sort suffices. No uniqueness or visibility of the argument is needed. -/
theorem representatives_of_exact (ha : Nonempty ((model N).ty A)) (hp : HeapTypicality.Exact (v.image P)) :
    v.Representatives P :=
  Proofs.exact_image v P ha hp

/-- Synthesize the probe even when choosing a single representative
equivariantly is impossible. -/
theorem hasSection (ok : v.Representatives P) :
    HasSection v.run (.arr A P .none) (.arr B (v.image P) .none) :=
  Proofs.section_view v P ok

/-- Use an ordinary jump when its argument computes the view on the
admitted inputs. The client code then needs no ghost observation. -/
theorem pureSection (b : Tm sig .pure (A :: Γ) B)
    (h : ∀ γ x, (P.sat (γ, x)).Nonempty → v.get γ x = (model N).val b (γ, x)) (ok : v.Representatives P) :
    HasSection (.lam (.app .stoup b)) (.arr A P .none) (.arr B (v.image P) .none) :=
  Proofs.section_pure v P b h ok

/-- Meet two inputs of clients observing a common view. -/
theorem meet (a : v.Representatives P) (b : v.Representatives Q)
    (ok : EntryExchange.Staged (core (v.image P) (v.image Q)))
    (d : EqAt L (.slet p v.run) (.slet q v.run) P) (e : EqAt L (.slet p v.run) (.slet q v.run) Q) :
    EqAt L (.slet p v.run) (.slet q v.run) (P.or Q) :=
  (RecordEntailment.meet (v.hasSection a) (v.hasSection b) ok d e).effEqLab rfl rfl

/-- Hide a witness after testing the view of the hidden domain. -/
theorem ex (a : (v.lift Y).Representatives S) (ok : EntryExchange.Staged (basis (hidden ((v.lift Y).image S))))
    (d : EqAt L.wk (RTm.slet p v.run).wk (RTm.slet q v.run).wk S) :
    EqAt L (.slet p v.run) (.slet q v.run) (hidden S) :=
  RecordEntailment.ex (R := .arr A S .none) (V := .arr B ((v.lift Y).image S) .none)
    (f := v.run) ((v.run_lift Y).symm ▸ (v.lift Y).hasSection a) ok d

end View

variable {A : sig.Ty} {P Q : Assn (model N) (A :: Γ)} {S : Assn (model N) (A :: Y :: Γ)}
  {r s : RTm (model N) Γ l .reg}

/-- Compare the **unshifted** bodies on every heap admitted at some
argument. This does not require reflecting the equation at a new name. -/
theorem reflect_constant (h : (View.forget N Γ A).Representatives P)
    (d : EqAt L (.lam r.wk) (.lam s.wk) P) : Proven (.eqReg L r s P.ex) :=
  Proofs.reflect_constant h d

/-- Direct meet for inlined clients that discard the argument.
The two domains can depend on it and use different representatives. -/
theorem meet_constant (h : (View.forget N Γ A).Representatives P) (g : (View.forget N Γ A).Representatives Q)
    (d : EqAt L (.lam r.wk) (.lam s.wk) P) (e : EqAt L (.lam r.wk) (.lam s.wk) Q) :
    EqAt L (.lam r.wk) (.lam s.wk) (P.or Q) :=
  Proofs.meet_constant h g d e

/-- The representative may depend on the witness. No uniform
representative for the hidden predicate is needed. -/
theorem ex_constant (h : (View.forget N (Y :: Γ) A).Representatives S)
    (d : EqAt L.wk (RTm.lam (A := A) r.wk).wk (RTm.lam (A := A) s.wk).wk S) :
    EqAt L (.lam r.wk) (.lam s.wk) (hidden S) :=
  Proofs.ex_constant h d

end SSA.RecordEntailment
