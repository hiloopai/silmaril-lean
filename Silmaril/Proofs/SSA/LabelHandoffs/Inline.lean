module

public import Silmaril.SSA.LabelHandoffs.Defs
public import Silmaril.SSA.BasePreservation.ChangeExits.Thms

public noncomputable section
namespace SSA.LabelHandoffs.Proofs
open Ref SSA.Std BasePreservation.Escape
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy} {A B : sig.Ty}
    {L : LTyR (model N) Γ l} {P : Assn (model N) (A :: Γ)} {Q : Assn (model N) (B :: Γ)}
    {h v : RTm (model N) (B :: Γ) l .reg} {u : RTm (model N) (A :: Γ) l .reg}
    {r s : RTm (model N) (A :: Γ) (.arr B) .reg} {H : LTyR (model N) (A :: Γ) (.arr B)}

theorem inlineVia (e : Proven (.eqReg L.wk h v Q))
    (a : Proven (.reg .part (Names.arg.inputs (LTyR.arr B Q .none).wk) r P Fx.none))
    (d : Proven (.reg .part (Names.arg.inputs (LTyR.arr B Q .none).wk) s P Fx.none))
    (f : Proven (.eqReg H r s P))
    (g : Proven (.eqReg L.wk (s.ssubst (RTm.lam v).wk) u P)) :
    Flow false (.eqLab L (.slet (.lam h) (.lam r)) (.lam u) (.arr A P .none)) := by
  let K := LTyR.arr B Q Fx.none
  let M := LTyR.arr A P Fx.none
  have c : Flow false (.eqLab L (.slet (.lam h) (.lam r)) (.slet (.lam v) (.lam s)) M) :=
    .bind (.congLam (φ := .none) e) (.congLam (BasePreservation.ChangeExits.region a d f))
  have t : Flow false (.lab .part L (.lam v) K) :=
    .lam (BasePreservation.Endpoints.region (fun _ _ _ _ p => p) e).2
  have w : Flow false (.lab .part L ((RTm.lam s).ssubst (.lam v)) M) :=
    .lam (BasePreservation.Endpoints.region (fun _ _ _ _ p => p) g).1
  have a' : Flow true (.lab .part K (.lam s) M) := .lam d
  have β := Flow.eqLab (by simp [internal]) (.stoupBetaLab (.slet t a') w) (fun _ z => z)
  have e' := Flow.eqLab (by simp [internal]) (.transLab c β) (fun _ z => z)
  exact Flow.eqLab (by simp [internal]) (.transLab e' (.congLam g)) (fun _ z => z)

end SSA.LabelHandoffs.Proofs
