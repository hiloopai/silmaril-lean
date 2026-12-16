module

public import Silmaril.SSA.Krishnaswami.Ref.Judge.Thms

/-!
# Comparing the effects of two label types

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/syntax.md` §3.4.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.LawsAudit.Labels

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

/-- Compare the effect promises even at arrows with no possible argument. -/
def SameGrades : {l : S.LTy} → LTyR I Γ l → LTyR I Γ l → Prop
  | _, .arr _ _ a, .arr _ _ b => a = b
  | _, .prod l r, .prod l' r' => SameGrades l l' ∧ SameGrades r r'
  | _, .top, .top => True

end SSA.LawsAudit.Labels
