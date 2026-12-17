module

public import Silmaril.SSA.LabelHandoffs.Defs
public import Silmaril.SSA.RecordDerivations.Thms
public import Silmaril.SSA.BasePreservation.ChangeExits.Thms
import Silmaril.Proofs.SSA.LabelHandoffs.Records
import Silmaril.Proofs.SSA.LabelHandoffs.Inline

/-! # Normalizing label equations across stoup lets and loops

New proofs for Neel Krishnaswami's *ssa-v2*, base §4.11 and theory §1.9.
See `NOTICES/KrishnaswamiSSA` for the original release and attribution.
-/

public section
namespace SSA.LabelHandoffs
open Ref SSA.Std BaseStructure BasePreservation.Escape RecordDerivations

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}
    {A Y : sig.Ty} {b c : Bool} {m : Mode} {j : Site.J N} {r : Rule}
    {L K : LTyR (model N) Γ l} {M V : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}
    {B : LTyR (model N) (Y :: Γ) k} {X : LTyR (model N) (Y :: Γ) l}

/-- Use a typing inference from the original rule table. -/
theorem Flow.typeStep (a : Step (specs N) (HeapTypicality.effects N) (Flow b) r (.lab m L t M))
    (ok : internal r = true → b = true := by first | exact fun _ => rfl | intro h; cases h) :
    Flow b (.lab m L t M) :=
  .lab ok a (fun _ h => h)

/-- Use an equation inference from the original rule table. -/
theorem Flow.step (a : Step (specs N) (HeapTypicality.effects N) (Flow b) r (.eqLab L t u M))
    (ok : internal r = true → b = true := by first | exact fun _ => rfl | intro h; cases h) :
    Flow b (.eqLab L t u M) :=
  .eqLab ok a (fun _ h => h)

/-- Check the handoff by two typings. The equation may use arbitrary exits
and need not have a proof under the name restriction. -/
theorem Flow.forward {s v : RTm (model N) (A :: Γ) l .reg} {P : Assn (model N) (A :: Γ)}
    {φ ε δ : Fx} {H : LTyR (model N) (A :: Γ) l}
    (a : Proven (.reg .part (Names.arg.inputs L.wk) s P ε))
    (d : Proven (.reg .part (Names.arg.inputs L.wk) v P δ)) (e : Proven (.eqReg H s v P)) :
    Flow true (.eqLab L (.lam s) (.lam v) (.arr A P φ)) :=
  .congLam (BasePreservation.ChangeExits.region a d e)

/-- Compare a stoup let to one region by changing both operands and
inlining the changed handler. All three region equations are unrestricted.
Only the two senders need forwarding typings. -/
theorem Flow.inlineVia {B : sig.Ty}
    {P : Assn (model N) (A :: Γ)} {Q : Assn (model N) (B :: Γ)}
    {h v : RTm (model N) (B :: Γ) l .reg} {u : RTm (model N) (A :: Γ) l .reg}
    {r s : RTm (model N) (A :: Γ) (.arr B) .reg} {H : LTyR (model N) (A :: Γ) (.arr B)}
    (e : Proven (.eqReg L.wk h v Q))
    (a : Proven (.reg .part (Names.arg.inputs (LTyR.arr B Q .none).wk) r P Fx.none))
    (d : Proven (.reg .part (Names.arg.inputs (LTyR.arr B Q .none).wk) s P Fx.none))
    (f : Proven (.eqReg H r s P))
    (g : Proven (.eqReg L.wk (s.ssubst (RTm.lam v).wk) u P)) :
    Flow false (.eqLab L (.slet (.lam h) (.lam r)) (.lam u) (.arr A P .none)) :=
  Proofs.inlineVia e a d f g

/-- Forget the annotations without changing any judgement. -/
theorem Flow.derive (a : Flow b j) : Proven j :=
  Proofs.derive a

/-- Ordinary substitution on the programs and contracts. Restrict entry
arguments and, for a forwarding proof, exit arguments to carry the
tracked names. Keeps the mode and every grade. -/
theorem Flow.substitute_type (a : Flow b (.lab m L t M)) (σ : Subst Γ Δ) (D : Names N Δ)
    (h : D.Covers σ) :
    Proven (.lab m (D.outputs b (L.substS σ)) (t.subst σ) (D.inputs (M.substS σ))) :=
  Proofs.works a σ D h

/-- The same restricted substitution through a whole label equation. -/
theorem Flow.substitute (a : Flow b (.eqLab L t u M)) (σ : Subst Γ Δ) (D : Names N Δ)
    (h : D.Covers σ) :
    Proven (.eqLab (D.outputs b (L.substS σ)) (t.subst σ) (u.subst σ) (D.inputs (M.substS σ))) :=
  Proofs.works a σ D h

/-- Only the inputs carrying the added parameter's names are needed for η. -/
theorem Flow.opened (a : Flow b (.eqLab L t u M)) (C : sig.Ty) :
    Proven (.eqLab (L.wk (A := C)) t.wk u.wk (Names.arg.inputs M.wk)) :=
  Proofs.opened a C

/-- At the actual argument, the restriction disappears. -/
theorem Flow.call {t u : RTm (model N) Γ l (.lab (.arr A))} {P : Assn (model N) (A :: Γ)} {φ : Fx}
    (a : Flow b (.eqLab L t u (.arr A P φ))) :
    Proven (.eqReg L.wk (.app t.wk (.var .z)) (.app u.wk (.var .z)) P) :=
  Proofs.call a

/-- Eliminate stoup and loop inferences from the outer proof. Region
equations and typings in the result may still use all the rules. -/
theorem Flow.normalize (a : Flow b (.eqLab L t u M)) : Outer RecordRule (.eqLab L t u M) :=
  Proofs.normalize a

/-- Eliminating the outer stoup and loop inferences from *every*
label equation is equivalent to S2 for all four original judgments.
This does not assert a converse from meet or existential hiding. -/
theorem normalization_iff :
    (∀ {Γ : Ctx sig} {l k : sig.LTy} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
      {t u : RTm (model N) Γ l (.lab k)}, Proven (.eqLab L t u M) → Outer RecordRule (.eqLab L t u M)) ↔
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) :=
  Proofs.normalization_iff

/-- Both stoups and both entries may differ. -/
theorem join (a : Flow b (.eqLab L t u M)) (d : Flow c (.eqLab K t u V)) :
    Proven (.eqLab (L.meet K) t u (M.meet V)) :=
  join_record a.normalize d.normalize

/-- The original binary rule for two independently annotated derivations. -/
theorem meet (a : Flow b (.eqLab L t u M)) (d : Flow c (.eqLab L t u V)) :
    Proven (.eqLab L t u (M.meet V)) :=
  meet_record a.normalize d.normalize

/-- The original existential rule. A cut may use the witness at any depth. -/
theorem ex (a : Flow b (.eqLab L.wk t.wk u.wk B)) : Proven (.eqLab L t u B.ex) :=
  ex_record a.normalize

/-- The stoup too may depend on the witness. -/
theorem hide (a : Flow b (.eqLab X t.wk u.wk B)) : Proven (.eqLab X.ex t u B.ex) :=
  RecordDerivations.hide (.record a.normalize)

end SSA.LabelHandoffs
