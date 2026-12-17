module

public import Silmaril.Proofs.SSA.LabelHandoffs.Compare
public import Silmaril.SSA.BasePreservation.ChangeExits.Thms

@[expose] public noncomputable section
namespace SSA.LabelHandoffs.Proofs
open Ref Nom SSA.Std BaseStructure BasePreservation.Escape SepAlg
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}
    {A : sig.Ty} {σ : Subst Γ Δ} {b : Bool}

variable {j : Site.J N}

theorem works (d : Flow b j) : Works b j := by
  induction d with
  | lam a => exact fun _ _ h => lambda a h
  | congLam a => exact fun _ _ h => bodies a h
  | lab e a _ ih => exact typeStep e (step_mono ih a)
  | eqLab e a _ ih => exact eqStep e (step_mono ih a)
  | done _ ih => exact drop ih
  | slet _ _ a e => exact fun σ D h => .sletLab (a σ D h) (e σ D h)
  | bind _ _ a e => exact fun σ D h => .congSletLab (a σ D h) (e σ D h)
  | fix _ _ a e => exact fun σ D h => .fix (a σ D h) (e σ D h)
  | loop _ _ a e => exact fun σ D h => .congFix (a σ D h) (e σ D h)
  | recheck _ _ _ a e f =>
    intro Δ σ D h
    have p := a σ D h
    have q := e σ D h
    rw [subst_set, set] at p q
    exact RecordSaturation.change_exits p q (f σ D h)

private theorem release (D : Names N Γ) (L : LTyR (model N) Γ l) : SubD L (D.outputs b L) := by
  cases b
  · exact SubD.refl _
  · exact relax ..

theorem derive (d : Flow b j) : Proven j := by
  induction d with
  | lam a => exact .lam (a.narrowReg (release ..))
  | congLam a => exact .congLam (a.narrowEq (release ..))
  | lab _ a _ ih | eqLab _ a _ ih =>
    have g := step_mono ih a
    cases g <;> rule_by_tag SSA.Ref.Der <;> assumption
  | done _ a => exact a
  | slet _ _ a e => exact .sletLab a e
  | bind _ _ a e => exact .congSletLab a e
  | fix _ _ a e => exact .fix a e
  | loop _ _ a e => exact .congFix a e
  | recheck _ _ _ a e f => exact RecordSaturation.change_exits a e f

end SSA.LabelHandoffs.Proofs
