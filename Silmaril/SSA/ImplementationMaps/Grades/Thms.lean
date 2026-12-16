module

public import Silmaril.SSA.ImplementationMaps.Grades.Defs
import Silmaril.Proofs.SSA.ImplementationMaps.Grades

/-! Discharge the action attributes and interpret complete derivations in the reduct. -/

public section

namespace SSA.Ref.ImplementationMaps

open Machine Silmaril.SSA.SeparationInstitution

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {F : Syntax I} {E D : EffAlg I} {G : Effects F E D} {U V : Specs I}
  (keep : F.body I.sched.ch.kind = none)

/-- The lifted order contains every represented source comparison. -/
theorem grades_le (G : Effects F E D) (h : Attributes keep E)
    {Γ : Ctx S} {P : Assn I Γ} {a b : E.E Γ} (e : E.le P a b) :
    (grades keep G h).le (predicate F keep P) (G.send a) (G.send b) :=
  G.le e

theorem grades_fx (G : Effects F E D) (h : Attributes keep E) {Γ : Ctx S} (a : E.E Γ) :
    (grades keep G h).fx (G.send a) = E.fx a :=
  G.fx a

/-- Derive the global attributes from typed implementations on covered inputs. -/
theorem typed_attributes (H : Actions G U V) (K : Logic F) (m : ValidModel V)
    (cover : ∀ f, (F.body f).isSome → Covers F keep U f)
    (openInput : ∀ f, (F.body f).isSome → ∀ {Γ} (v : Tm S .pure Γ (S.esrc f)) π, π ≠ .nb →
      E.pred π (E.act f v) → E.pred π (E.act f (input U f))) : Attributes keep E :=
  Proofs.typed_attributes keep H K m cover openInput

/-- Value implementations and retained primitives discharge all three machine tests under (I0). -/
theorem computed_maps (E : EffAlg I) (h0 : Silmaril.SSA.SpawnLaws.Progress I)
    (pure : ∀ f t, F.body f = some t → ∃ p, t = returning p) :
    Progress F ∧ Unblocked F ∧ Attributes keep E :=
  Proofs.computed_maps keep E h0 pure

/-- Institutional satisfaction for all four represented judgements. -/
theorem represented_iff (G : Effects F E D) (a : Attributes keep E)
    (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    (hp : Progress F) {j : Judg I E} (hj : SeqJudgement j) (hu : mode j = .tot → Unblocked F) :
    Native.Refined.Holds (represented keep G a j) ↔ Native.Refined.Holds (G.judgement j) :=
  Proofs.represented_iff keep G a he hi hw hp hj hu

/-- Progress suffices for reflection, even at total mode. -/
theorem reflect_judgement (G : Effects F E D) (a : Attributes keep E)
    (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    (hp : Progress F) {j : Judg I E} (hj : SeqJudgement j) (h : Native.Refined.Holds (G.judgement j)) :
    Native.Refined.Holds (represented keep G a j) :=
  Proofs.reflect_judgement keep G a he hi hw hp hj h

/-- Soundness in the reduct follows from syntactic translation and reflection.
The input derivation may use intermediate equations or terms with parallelism.
Only the conclusion has to be sequential. -/
theorem Rules.reduct_sound (H : Rules G U V) (m : ValidModel V) (a : Attributes keep E)
    (hp : Progress F) {j : Judg I E} (hj : SeqJudgement j) (d : Der U E j) :
    Native.Refined.Holds (represented keep G a j) :=
  reflect_judgement keep G a m.equivariant m.noInvent m.w1 hp hj
    (Native.Refined.sound m.equivariant m.noInvent m.w1 m.w2 m.specs m.axioms (preserve H d))

end SSA.Ref.ImplementationMaps
