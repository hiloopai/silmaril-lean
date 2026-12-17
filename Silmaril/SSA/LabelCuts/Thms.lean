module

public import Silmaril.SSA.LabelCuts.Defs
import Silmaril.Proofs.SSA.LabelCuts.Hide
import Silmaril.Proofs.SSA.LabelCuts.Ordered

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

/-- The interfaces may be incomparable. Each input on the second one
after hiding must have *some* witness admitting that input on both.
Check the four operand proofs only down to regions and typings. -/
theorem ex_overlap {K J : LTyR (model N) (Y :: Γ) k}
    {v : RTm (model N) (Y :: Γ) l (.lab k)} {w : RTm (model N) (Y :: Γ) (f.target k j) (.lab j)}
    (p : Outer RecordRule (.eqLab L.wk t.wk v K))
    (a : Outer RecordRule (.eqLab (f.ports K B) r.wk w B))
    (q : Outer RecordRule (.eqLab L.wk v u.wk J))
    (b : Outer RecordRule (.eqLab (f.ports J B) w s.wk B))
    (h : ∀ γ z c, c ∈ J.ex.at γ z → ∃ y, c ∈ K.at (γ, y) z ∧ c ∈ J.at (γ, y) z) :
    Proven (.eqLab L (f.apply t r) (f.apply u s) B.ex) :=
  Proofs.overlap p a q b h

/-- For two consecutive comparisons at nested interfaces there is no
purity or support test on either operand. Change the body on the larger
domain and the handler on the smaller one. The common middle operands
may both use the witness. Reverse the chain for the opposite inclusion. -/
theorem ex_ordered {K J : LTyR (model N) (Y :: Γ) k}
    {v : RTm (model N) (Y :: Γ) l (.lab k)} {w : RTm (model N) (Y :: Γ) (f.target k j) (.lab j)}
    (p : Outer RecordRule (.eqLab L.wk t.wk v K))
    (a : Outer RecordRule (.eqLab (f.ports K B) r.wk w B))
    (q : Outer RecordRule (.eqLab L.wk v u.wk J))
    (b : Outer RecordRule (.eqLab (f.ports J B) w s.wk B))
    (h : ∀ γ z, J.at γ z ⊆ K.at γ z) :
    Proven (.eqLab L (f.apply t r) (f.apply u s) B.ex) :=
  Proofs.overlap p a q b (Proofs.included h)

end SSA.LabelCuts
