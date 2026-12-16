module

public import Silmaril.Proofs.SSA.RecordDerivations.Hiding

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref BasePreservation.Escape BaseStructure RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}

theorem erase {a : Site.J N} (d : Scoped a) : Proven a := by
  induction d with
  | reg h | lab h | eqReg h => exact h
  | record d => exact derive d
  | cut _ _ _ a b => exact a.transLab b
  | eqLab _ h _ ih =>
    have g := step_mono ih h
    cases g <;> rule_by_tag SSA.Ref.Der <;> assumption

theorem promote {a : Site.J N} (d : Outer NoCut a) : Scoped a := by
  induction d with
  | reg h => exact .reg h
  | lab h => exact .lab h
  | eqReg h => exact .eqReg h
  | eqLab ok e _ ih => exact .eqLab ok e ih

/-- Descent quantifies over preimages of the endpoints only. The intermediate
stoup may depend on the witness. Its existential closure preserves the
interface used on both sides of a composition. -/
def Descent : Site.J N → Prop
  | .eqLab (Γ := Y :: Γ) (l := l) (k := k) X r s B =>
      ∀ (_ : (model N).ty Y) (t u : RTm (model N) Γ l (.lab k)),
        t.wk = r → u.wk = s → Holds X.ex t u B.ex
  | _ => True

def Checked (a : Site.J N) : Prop := Proven a ∧ Descent a

end SSA.RecordDerivations.Proofs
