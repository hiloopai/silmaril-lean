module

public import Silmaril.SSA.ContextsComparison.UpTo.Thms
import Silmaril.Proofs.SSA.LawsAudit.Branch.Thms

/-!
# Moving havoc into a case

New derivation of Neel Krishnaswami's *ssa-v2*, `notes/concurrent/equations.md`
§4.11. See `NOTICES/KrishnaswamiSSA`. The injection test is pure, so it
stays in the frame through the reset. Sum η exposes two β redexes.
-/

public section

namespace SSA.LawsAudit.Branch

open Ref Nom ContextsComparison
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B C : S.Ty} {b : Bool}
  {Q : Assn I Γ} {F : CAssn T Γ} {ε δ : E.E Γ} {v : Tm S .pure Γ (.sum A B)}
  {r : CTm T (A :: Γ) l .reg} {s : CTm T (B :: Γ) l .reg}

local notation "D" => CDer Sg E Ax

/-- Distribute a reset through a case at either equation flag. The ordinary
branch typings suffice, including the injection facts in their preconditions. -/
theorem havoc_case (cl : CLaw.SubstClosed E Ax)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (hr : D (.reg .part L.wk r (((liftA T Q).star F).wk.and (Assn.inlTop v)) (E.wk ε)))
    (hs : D (.reg .part L.wk s (((liftA T Q).star F).wk.and (Assn.inrTop v)) (E.wk δ))) :
    D (.eqReg b L (CTm.havoc Q (.case v r s))
      (.case v (CTm.havoc Q.wk r) (CTm.havoc Q.wk s)) ((liftA T Q).star F)) :=
  Proofs.havoc_case cl hd hr hs

end SSA.LawsAudit.Branch
