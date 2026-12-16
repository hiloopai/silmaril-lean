module

public import Silmaril.Proofs.SSA.RecordDerivations.Inputs
public import Silmaril.SSA.BasePreservation.ChangeExits.Thms

/-! Typings and equations through record projections. -/

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref BasePreservation Escape
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k} {t u : RTm (model N) Γ l (.lab k)}

private def Project (L : LTyR (model N) Γ l) :
    {k : sig.LTy} → RTm (model N) Γ l (.lab k) → LTyR (model N) Γ k → Prop
  | _, .fst t, M => ∃ V, Proven (.lab .part L t (.prod M V))
  | _, .snd t, M => ∃ V, Proven (.lab .part L t (.prod V M))
  | _, _, _ => True

private def Projection : Site.J N → Prop
  | .lab _ L t M => Project L t M
  | _ => True

private theorem part {μ} (d : Proven (.lab μ L t M)) : Proven (.lab .part L t M) :=
  BaseStructure.toMode_lab d (.part _)

private theorem retag {v : RTm (model N) Γ l (.lab (.prod k j))}
    {B C : LTyR (model N) Γ (.prod k j)}
    (d : Proven (.lab .part L v B)) (h : B.set .none = C.set .none)
    (e : Proven (.lab .part L (.pair (.fst v) (.snd v)) C)) : Proven (.lab .part L v C) := by
  cases B
  have f := (Der.andEta (.pair d.fst d.snd) d).symmLab
  exact .eqEffectLab d h (f.effEqLab rfl h) e

private theorem projections {i : Site.J N} (d : Proven i) : Projection i := by
  induction d
  all_goals try exact trivial
  case fst a _ | snd a _ => exact ⟨_, part a⟩
  case subLab t _ h ih =>
    cases t <;> try exact trivial
    all_goals obtain ⟨v, q⟩ := ih
    · exact ⟨v, q.subLab (.prod h (SubD.refl v))⟩
    · exact ⟨v, q.subLab (.prod (SubD.refl v) h)⟩
  case narrowLab t _ h ih =>
    cases t <;> try exact trivial
    all_goals obtain ⟨v, q⟩ := ih; exact ⟨v, q.narrowLab h⟩
  case meet t _ _ ih ik =>
    cases t <;> try exact trivial
    all_goals obtain ⟨v, q⟩ := ih; obtain ⟨w, b⟩ := ik; exact ⟨v.meet w, q.meet b⟩
  case exLab t _ ih =>
    cases t <;> try exact trivial
    all_goals obtain ⟨v, q⟩ := ih; exact ⟨v.ex, Der.exLab q⟩
  case frameLab t _ F ih =>
    cases t <;> try exact trivial
    all_goals obtain ⟨v, q⟩ := ih; exact ⟨v.star F, q.frameLab F⟩
  case thenLab t _ φ ih =>
    cases t <;> try exact trivial
    all_goals obtain ⟨v, q⟩ := ih; exact ⟨v.seq φ, q.thenLab φ⟩
  case forgetLab ih => exact ih
  case eqEffectLab t _ a he e b ih _ _ =>
    have f := part (a.eqEffectLab he e b)
    cases t <;> try exact trivial
    all_goals obtain ⟨v, q⟩ := ih
    · exact ⟨v, retag q (congrArg (fun x => x.prod (v.set .none)) he) (.pair f q.snd)⟩
    · exact ⟨v, retag q (congrArg (fun x => (v.set .none).prod x) he) (.pair q.fst f)⟩

/-- Bidirectional retyping of projection reductions at every interface. -/
def Move (t u : RTm (model N) Γ l (.lab k)) :=
  ∀ {L M}, Proven (.lab .part L t M) → Proven (.lab .part L u M) ∧ Holds L t u M

def Same (t u : RTm (model N) Γ l (.lab k)) := Move t u ∧ Move u t

theorem Same.id (t : RTm (model N) Γ l (.lab k)) : Same t t :=
  ⟨fun a => ⟨a, a.reflLab⟩, fun a => ⟨a, a.reflLab⟩⟩

theorem Same.flip (a : Same t u) : Same u t := ⟨a.2, a.1⟩

private theorem Move.comp {v : RTm (model N) Γ l (.lab k)} (a : Move t u) (b : Move u v) :
    Move t v := by
  intro K B h
  obtain ⟨d, e⟩ := a h
  obtain ⟨f, g⟩ := b d
  exact ⟨f, e.transLab g⟩

theorem Same.comp {v : RTm (model N) Γ l (.lab k)} (a : Same t u) (b : Same u v) : Same t v :=
  ⟨Move.comp a.1 b.1, Move.comp b.2 a.2⟩

private theorem Move.fst {t u : RTm (model N) Γ l (.lab (.prod k j))} (a : Move t u) :
    Move (.fst t) (.fst u) := by
  intro K B h
  obtain ⟨_, d⟩ := projections h
  obtain ⟨f, g⟩ := a d
  exact ⟨f.fst, g.congFst⟩

private theorem Move.snd {t u : RTm (model N) Γ l (.lab (.prod k j))} (a : Move t u) :
    Move (.snd t) (.snd u) := by
  intro K B h
  obtain ⟨_, d⟩ := projections h
  obtain ⟨f, g⟩ := a d
  exact ⟨f.snd, g.congSnd⟩

private theorem Move.pair {s v : RTm (model N) Γ l (.lab j)} (a : Move t u) (b : Move s v) :
    Move (.pair t s) (.pair u v) := by
  intro K B h
  cases B
  obtain ⟨c, d⟩ := RootBeta.pair_iff.mp h
  exact ⟨.pair (a c).1 (b d).1, .congPair (a c).2 (b d).2⟩

theorem Same.fst {t u : RTm (model N) Γ l (.lab (.prod k j))} (a : Same t u) :
    Same (.fst t) (.fst u) := ⟨Move.fst a.1, Move.fst a.2⟩

theorem Same.snd {t u : RTm (model N) Γ l (.lab (.prod k j))} (a : Same t u) :
    Same (.snd t) (.snd u) := ⟨Move.snd a.1, Move.snd a.2⟩

theorem Same.pair {s v : RTm (model N) Γ l (.lab j)} (a : Same t u) (b : Same s v) :
    Same (.pair t s) (.pair u v) := ⟨Move.pair a.1 b.1, Move.pair a.2 b.2⟩

theorem beta (b : BaseStructure.LabBeta t u) (h : RootBeta.projection t) : Same t u :=
  ⟨fun d => RootBeta.project b h d, fun d =>
    let a := RootBeta.expand b h d
    ⟨a.1, a.2.symmLab⟩⟩

end SSA.RecordDerivations.Proofs
