module

public import Silmaril.SSA.DataImplementation.Rules.Thms

/-! # Reindex an effect family at the image of each context -/

@[expose] public section

namespace SSA.Ref.DataImplementation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W} (V : Values F I J) (D : EffAlg J)

/-- Read-only and determinacy classify machine steps globally in the
port. A total implementation under one precondition need not imply either. -/
structure Cost where
  act : ∀ {Γ} (f : S.EOp), Tm S .pure Γ (S.esrc f) → D.E (F.ctx Γ)
  ro : ∀ {Γ f} (v : Tm S .pure Γ (S.esrc f)), D.pred .ro (act f v) → I.ReadOnly f
  det : ∀ {Γ f} (v : Tm S .pure Γ (S.esrc f)), D.pred .det (act f v) → I.Deterministic f

variable (a : Cost (F := F) (I := I) D)

/-- Use target grades over the interpreted context. For an implemented
action the cost is its body grade *after* substituting the argument. -/
def grades : EffAlg I where
  E Γ := D.E (F.ctx Γ)
  one := D.one
  seq := D.seq
  join := D.join
  star := D.star
  act := a.act
  inhale := D.inhale
  exhale := D.exhale
  observe := D.observe
  new := D.new
  par := D.par
  wk := D.wk
  le P := D.le (V.assn P)
  pred := D.pred
  pred_seq := D.pred_seq
  pred_join := D.pred_join
  pred_star := D.pred_star
  pred_wk := D.pred_wk
  pred_le p P := D.pred_le p (V.assn P)
  ro_act _ := a.ro
  det_act _ := a.det
  not_inhale := D.not_inhale
  not_ro_exhale := D.not_ro_exhale
  not_ro_new := D.not_ro_new
  not_par := D.not_par

/-- Reindexing discharges all the algebraic conditions on the effect map. -/
def gradeMap : Effects V (grades V D a) D where
  send := id
  one := rfl
  seq _ _ := rfl
  join _ _ := rfl
  star _ := rfl
  wk _ := rfl
  inhale := rfl
  exhale := rfl
  observe := rfl
  new := rfl
  par := rfl
  le h := h
  pred _ _ := Iff.rfl

end SSA.Ref.DataImplementation
