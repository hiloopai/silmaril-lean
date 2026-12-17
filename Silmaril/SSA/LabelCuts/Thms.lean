module

public import Silmaril.SSA.LabelCuts.Defs
import Silmaril.Proofs.SSA.LabelCuts.Hide

/-! # Existential label equations across cuts in a stoup let or loop

New proofs in Neel Krishnaswami's original 123-rule SSA calculus.
See the [hypotheses and public clients](../../../docs/ssa/ssa-v2/comparisons/label-cuts.md).
-/

public section
namespace SSA.LabelCuts
open Ref SSA.Std Nom BasePreservation.Escape RecordDerivations
open Silmaril.SSA.AssertionFlowcharts.Nested (Pure)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy} {Y : sig.Ty}
    {f : Form} {L : LTyR (model N) Γ l} {B : LTyR (model N) (Y :: Γ) j}
    {r s : RTm (model N) Γ (f.target k j) (.lab j)} {t u : RTm (model N) Γ l (.lab k)}

/-- The chain is a proof in the original calculus. -/
theorem Chain.derive {D : Site.J N → Prop} {M : LTyR (model N) Γ j}
    (c : Chain f D L M t r u s) (lift : ∀ i, D i → Proven i) :
    Proven (.eqLab L (f.apply t r) (f.apply u s) M) :=
  Proofs.derive lift c

/-- Hide any witness through arbitrarily many cuts. Only the first
and last bodies must be pure. Check support on actual transfers to
the handler. Recursive calls are exempt. Both kinds of operand proof
may use every rule, including replacement and effect transfer. -/
theorem Chain.ex (c : Chain f Proven L.wk B t.wk r.wk u.wk s.wk) (p : Pure r) (q : Pure s)
    (v : ∀ γ z w, Returns f B r.wk γ z w → supp (𝔸 := N) z ⊆ supp γ) :
    Proven (.eqLab L (f.apply t r) (f.apply u s) B.ex) :=
  Proofs.hide c p q v

/-- No support test on the incoming or outgoing argument. Check only
the outer label inferences of each handler comparison. Intermediate
terms can depend on the witness, and interfaces can be incomparable. -/
theorem Chain.ex_record (c : Chain f (Outer RecordRule) L.wk B t.wk r.wk u.wk s.wk)
    (p : Pure r) (q : Pure s) : Proven (.eqLab L (f.apply t r) (f.apply u s) B.ex) :=
  Proofs.record c p q

end SSA.LabelCuts
