module

public import Silmaril.SSA.RestrictiveExits.Sequential.Defs

/-! The two-sided sequential question and one local β-conversion. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open _root_.SSA.Conservativity.Sequential (embed)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

/-- Return the result of an instruction through a freshly bound continuation. -/
def call {A : S.Ty} (r : Reg S (A :: Γ) l) : Reg S (A :: Γ) l :=
  .app (.lam r.wk₁) (.var .z)

/-- Two typings at the same refinements, with independently chosen region grades. -/
def Lifts (Sg : Specs I) (E : EffAlg I) (μ ν : Mode) :=
  ∀ {Γ l p} {L : LTyR I Γ l} {M : Entry I Γ p} {u v : LTm S Γ l p},
    LEqv u v → Typed Sg E μ L u M → Typed Sg E ν L v M → Der Sg E (equation E L u v M)

/-- One concrete conversion, with no arbitrary equation as premise. The
continuation's parameter is the very result of the fresh action. -/
def FreshBeta (Sg : Specs I) (E : EffAlg I) :=
  ∀ {Γ l} {L : LTyR I Γ l} {P : Assn I Γ} {f : S.EOp}
    {v : Tm S .pure Γ (S.esrc f)} {r : Reg S (S.etrg f :: Γ) l},
    Sg.fresh f → Typed Sg E .part L (.op f v r) P →
    Der Sg E (.eqReg L (embed I (.op f v (call r))) (embed I (.op f v r)) P)

end Silmaril.SSA.RestrictiveExits.Sequential
