module

public import Silmaril.Proofs.SSA.LabelHandoffs.Body

@[expose] public noncomputable section
namespace SSA.LabelHandoffs.Proofs
open Ref Nom SSA.Std BaseStructure BasePreservation.Escape SepAlg
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}
    {A : sig.Ty} {σ : Subst Γ Δ} {b : Bool}

def Works (b : Bool) : Site.J N → Prop
  | .lab (Γ := Γ) m L t M => ∀ {Δ} (σ : Subst Γ Δ) (D : Names N Δ), D.Covers σ →
      Proven (.lab m (D.outputs b (L.substS σ)) (t.subst σ) (D.inputs (M.substS σ)))
  | .eqLab (Γ := Γ) L t u M => ∀ {Δ} (σ : Subst Γ Δ) (D : Names N Δ), D.Covers σ →
      Proven (.eqLab (D.outputs b (L.substS σ)) (t.subst σ) (u.subst σ) (D.inputs (M.substS σ)))
  | _ => False

variable {c : Rule} {m : Mode} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}

theorem drop {j : Site.J N} (d : Works true j) : Works false j := by
  cases j with
  | reg | eqReg => exact d
  | lab => exact fun σ D h => (d σ D h).narrowLab (relax ..)
  | eqLab => exact fun σ D h => (d σ D h).narrowEqLab (relax ..)

theorem out_sub (D : Names N Γ) {K : LTyR (model N) Γ l} (h : SubD K L) :
    SubD (D.outputs b K) (D.outputs b L) := by
  cases b
  · exact h
  · exact sub D h

theorem out_star (D : Names N Γ) (K : LTyR (model N) Γ l) (F : Assn (model N) Γ) :
    D.outputs b (K.star F) = (D.outputs b K).star F := by
  cases b
  · rfl
  · exact star ..

theorem in_eq (σ : Subst Γ Δ) (D : Names N Δ) {K : LTyR (model N) Γ l}
    (h : L.set .none = K.set .none) :
    (D.inputs (L.substS σ)).set .none = (D.inputs (K.substS σ)).set .none := by
  rw [← set, ← set, ← subst_set, ← subst_set, h]

theorem typeStep (test : internal c = true → b = true)
    (a : Step (specs N) (HeapTypicality.effects N) (Works b) c (.lab m L t M)) :
    Works b (.lab m L t M) := by
  cases a with
  | lam a => exact a.elim
  | stoup =>
    intro Δ σ D _
    cases b
    · exact Der.subLab .stoup (relax D _)
    · exact .stoup
  | top => exact fun _ _ _ => .top
  | fst a => exact fun σ D h => .fst (a σ D h)
  | snd a => exact fun σ D h => .snd (a σ D h)
  | pair a e => exact fun σ D h => .pair (a σ D h) (e σ D h)
  | sletLab a e =>
    cases test rfl
    exact fun σ D h => .sletLab (a σ D h) (e σ D h)
  | fix a e =>
    cases test rfl
    exact fun σ D h => .fix (a σ D h) (e σ D h)
  | fixTotal ρ hρ wf a e =>
    cases test rfl
    intro Δ σ D h
    have body := e σ.lift D.wk (lift h)
    simp only [csubst, Names.outputs, ↓reduceIte, Names.inputs, subst_wk, lower, weak] at body
    rw [LTyR.substS_ex, hide]
    exact .fixTotal ρ hρ wf (a σ D h) body
  | subLab a e => exact fun σ D h => .subLab (a σ D h) (sub D (e.substS σ))
  | narrowLab a e => exact fun σ D h => .narrowLab (a σ D h) (out_sub D (e.substS σ))
  | meet a e =>
    intro Δ σ D h
    rw [LTyR.substS_meet, union]
    exact .meet (a σ D h) (e σ D h)
  | exLab a =>
    intro Δ σ D h
    have p := a σ.lift D.wk (lift h)
    rw [LTyR.substS_wk, subst_wk] at p
    rw [LTyR.substS_ex, hide]
    cases b
    · exact .exLab p
    · simp only [Names.outputs, ↓reduceIte, weak] at p; exact .exLab p
  | frameLab a F =>
    intro Δ σ D h
    rw [LTyR.substS_star, LTyR.substS_star, star, out_star]
    exact .frameLab (a σ D h) _
  | eqEffectLab a eq e f =>
    exact fun σ D h => .eqEffectLab (a σ D h) (in_eq σ D eq) (e σ D h) (f σ D h)
  | thenLab a φ =>
    intro Δ σ D h
    rw [LTyR.substS_seq, LTyR.substS_seq, seq]
    cases b
    · exact .thenLab (a σ D h) φ
    · simp only [Names.outputs, ↓reduceIte, seq]; exact .thenLab (a σ D h) φ
  | forgetLab a => exact fun σ D h => .forgetLab (a σ D h)

end SSA.LabelHandoffs.Proofs
