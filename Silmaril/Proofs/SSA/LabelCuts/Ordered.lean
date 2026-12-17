module

public import Silmaril.Proofs.SSA.LabelCuts.Image
import Silmaril.SSA.BasePreservation.Endpoints.Thms

/-! For nested domains, change the body and handler at different interfaces.
The intermediate composite after hiding uses only operands of the two endpoints. -/

public section
namespace SSA.LabelCuts.Proofs
open Ref SSA.Std BasePreservation.Escape RecordDerivations

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy} {Y : sig.Ty}
    {f : Form} {L : LTyR (model N) Γ l} {B : LTyR (model N) (Y :: Γ) j}
    {K J : LTyR (model N) (Y :: Γ) k} {r s : RTm (model N) Γ (f.target k j) (.lab j)}
    {t u : RTm (model N) Γ l (.lab k)}
    {v : RTm (model N) (Y :: Γ) l (.lab k)} {w : RTm (model N) (Y :: Γ) (f.target k j) (.lab j)}

private theorem ports_ex : (f.ports K B).ex = f.ports K.ex B.ex := by cases f <;> rfl

private theorem ports_sub (h : SubD K J) : SubD (f.ports K B) (f.ports J B) := by
  cases f
  · exact h
  · exact .prod h (.refl B)

private theorem ports_set : (f.ports J B).set .none = (f.ports (J.set .none) B).set .none := by
  cases f
  · exact (LTyR.set_set J .none .none).symm
  · exact congrArg (fun V => LTyR.prod V (B.set .none)) (LTyR.set_set J .none .none).symm

private theorem self {X : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
    (dt : Proven (.lab .part X t (M.set .none))) : Outer RecordRule (.eqLab X t t M) :=
  Outer.step (.effEqLab (Outer.step (.reflLab (.lab dt)) trivial) rfl (LTyR.set_set ..)) trivial

theorem ordered (p : Outer RecordRule (.eqLab L.wk t.wk v K))
    (a : Outer RecordRule (.eqLab (f.ports K B) r.wk w B))
    (q : Outer RecordRule (.eqLab L.wk v u.wk J))
    (b : Outer RecordRule (.eqLab (f.ports J B) w s.wk B))
    (h : ∀ γ z, J.at γ z ⊆ K.at γ z) :
    Proven (.eqLab L (f.apply t r) (f.apply u s) B.ex) := by
  have narrow := restrict h
  have p' : Outer RecordRule (.eqLab L.wk t.wk v J) :=
    Outer.step (.effEqLab (Outer.step (.subEq p narrow) trivial) rfl (LTyR.set_set ..)) trivial
  have b' : Outer RecordRule (.eqLab (f.ports K B) w s.wk B) :=
    Outer.step (.narrowEqLab (Outer.step (.effEqLab b ports_set rfl) trivial) (ports_sub narrow)) trivial
  have handlers := ex_record (Outer.step (.transLab p' q) trivial)
  have bodies := RecordDerivations.hide (.record (Outer.step (.transLab a b') trivial))
  have tK := ex_record (self (BasePreservation.Endpoints.label (fun _ _ _ _ d => d) p.derive).1)
  have sJ := RecordDerivations.hide (.record (self (BasePreservation.Endpoints.label (fun _ _ _ _ d => d) b.derive).2))
  rw [ports_ex] at bodies sJ
  exact (congruent tK bodies).transLab (congruent handlers sJ)

end SSA.LabelCuts.Proofs
