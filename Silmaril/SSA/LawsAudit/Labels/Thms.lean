module

public import Silmaril.SSA.LawsAudit.Labels.Defs
import Silmaril.Proofs.SSA.LawsAudit.Labels.Thms

/-!
# When the label meet is a greatest lower bound

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md` §3.4.
See `NOTICES/KrishnaswamiSSA`. In the pinned order the grade test is
independent of the entry assertion.
-/

public section

namespace SSA.LawsAudit.Labels

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {L M N : LTyR I Γ l}

/-- The exact criterion at every shape. If the grades differ, at least
one of the two projections of the proposed meet fails. -/
theorem meet_iff (L M : LTyR I Γ l) :
    (∀ N, SubD N (L.meet M) ↔ SubD N L ∧ SubD N M) ↔ SameGrades L M :=
  Proofs.meet_iff L M

/-- The stronger claim of subtyping into any unenterable arrow fails. -/
theorem bottom_iff {A : S.Ty} (P : Assn I (A :: Γ)) (a b : Fx) :
    SubD (.arr A P a) (.arr A .bot b) ↔ a.le b :=
  Proofs.bottom_iff P a b

end SSA.LawsAudit.Labels
