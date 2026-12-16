module

public import Silmaril.SSA.RestrictiveExits.Allocating
public import Silmaril.SSA.Krishnaswami.Lab.Fix.Thms
public import Silmaril.SSA.Krishnaswami.Conc.CtxTy.Thms
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms

/-! Threaded S8 and its loop instance in Neel Krishnaswami's pinned calculus. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Uniform

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m n : S.LTy} {p : S.CTy}

/-- Threaded S8 as a question about regions. Both endpoints have the same
refinements. The partial grades need not be equal. -/
def RegionS8 (Sg : Specs I) (E : CEffAlg T) (Ax : CAx T) (b : Bool) : Prop :=
  ∀ {Γ l} {r s : Reg S Γ l} {L : LTyR T.parts Γ l} {P : CAssn T Γ},
    LEqv r s → Typed Sg E Ax L r P → Typed Sg E Ax L s P →
    CDer Sg E Ax (.eqReg b L (r.emb T) (s.emb T) P)

/-- The comparison maps a recursive entry; an ordinary exit passes through. -/
def route (k : S.LTy) (h : Lbl S Γ n m) : Lbl S Γ (.prod k n) (.prod k m) :=
  .pair (.fst .stoup) (h.ssubst (.snd .stoup))

/-- Just the pure loop equation, with identity exit adapter and the entire
calculated input for a fixed ghost sort. The comparison already solves
the first loop's unfolding equation in the refined calculus. -/
def LoopS8 (Sg : Specs I) (E : CEffAlg T) (Ax : CAx T) (b : Bool) : Prop :=
  ∀ {Γ k m n} (h : Lbl S Γ n m) (t : Lbl S Γ (.prod k m) m) (u : Lbl S Γ (.prod k n) n)
    (K : LTyR T.parts Γ k) (M : LTyR T.parts Γ m) (B : S.Ty),
    h.Pure → LEqv (t.ssubst (route k h)) (h.ssubst u) →
    (∀ γ, M.at γ = wp Sg B ((LTm.fix .stoup t).emb T) γ (K.at γ)) →
    CDer Sg E Ax (.eqLab b K ((h.ssubst (.fix .stoup u)).emb T)
      ((t.ssubst (.pair .stoup (h.ssubst (.fix .stoup u)))).emb T) M) →
    CDer Sg E Ax (.eqLab b K ((LTm.fix .stoup t).emb T)
      ((h.ssubst (.fix .stoup u)).emb T) M)

namespace Stages

open _root_.SSA.Std

variable {Γ : Ctx sig}

abbrev ret : sig.LTy := .arr .unit
abbrev live : sig.LTy := .prod ret ret

/-- The second block recurs to the first, which passes its input to the exit. -/
def body : Lbl sig Γ (.prod ret live) live :=
  .pair (.fst .stoup) (.fst (.snd .stoup))

/-- Enter the second block. -/
def short : Reg sig Γ ret := .app (.snd (.fix .stoup body)) .unit

/-- An extra recursive component always calls itself. It is unreachable. -/
def padded : Reg sig Γ ret :=
  .app (.snd (.fst (.fix .stoup (.pair (LTm.dropR (N := ret) body) (.snd (.snd .stoup)))))) .unit

end Stages

namespace Scheduler

open _root_.SSA.Std

/-- A choice whose two results both go back to the same entry. -/
def body : Lbl sig [] (.prod .top (.arr .unit)) (.arr .unit) :=
  .lam (.op .ch .unit (.app (.snd .stoup) .unit))

/-- The single-entry loop. -/
def one : Reg sig [] .top := .app (.fix .top body) .unit

/-- Add a dead recursive component to the loop and call the live one. -/
def two : Reg sig [] .top :=
  .app (.fst (.fix .top (.pair (LTm.dropR (N := .arr .unit) body) (.snd (.snd .stoup))))) .unit

end Scheduler
end Silmaril.SSA.RestrictiveExits.Uniform
