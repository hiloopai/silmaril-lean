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
  | eqLab h _ ih =>
    have g := step_mono (fun i a => ih i a.2) h
    cases g <;> rule_by_tag SSA.Ref.Der <;> assumption

private theorem ordinary {b : Rule} (h : NoAuxiliary b) (a : Site.J N) : Check b a := by
  cases a with
  | reg | eqReg => trivial
  | lab => exact fun e => (h.2 e).elim
  | eqLab => exact fun e => (h.1 e).elim

theorem promote {a : Site.J N} (d : Outer NoAuxiliary a) : Scoped a := by
  induction d with
  | reg h => exact .reg h
  | lab h => exact .lab h
  | eqReg h => exact .eqReg h
  | eqLab ok e _ ih =>
    exact .eqLab (step_mono (fun i w => ⟨ordinary ok i, w⟩) e) ih

variable {Y : sig.Ty} {X : LTyR (model N) (Y :: Γ) l} {B : LTyR (model N) (Y :: Γ) k}
    {v : RTm (model N) Γ l (.lab k)}

theorem scoped_trans (d : Scoped (.eqLab X t.wk v.wk B)) (e : Scoped (.eqLab X v.wk u.wk B)) :
    Scoped (.eqLab X t.wk u.wk B) :=
  .eqLab (X := Scoped) (.transLab ⟨fun _ => ⟨t, rfl⟩, d⟩ ⟨fun _ => ⟨v, rfl⟩, e⟩) (fun _ a => a)

/-- Descent quantifies over preimages of the endpoints only. The intermediate
stoup may depend on the witness. Its existential closure preserves the
interface used on both sides of a composition. -/
def Descent : Site.J N → Prop
  | .eqLab (Γ := Y :: Γ) (l := l) (k := k) X r s B =>
      ∀ (_ : (model N).ty Y) (t u : RTm (model N) Γ l (.lab k)),
        t.wk = r → u.wk = s → Holds X.ex t u B.ex
  | _ => True

def Checked (b : Rule) (a : Site.J N) : Prop := Check b a ∧ Proven a ∧ Descent a

end SSA.RecordDerivations.Proofs
