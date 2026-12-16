module

public import Silmaril.SSA.SignatureTransport.Jump.Defs
import Silmaril.Proofs.SSA.SignatureTransport.JumpProof

/-!
# Detecting reflection of grade predicates at an arrow

New Silmaril proofs on Neel Krishnaswami's `ssa-v2`, concurrent model §5.14 and
theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.SignatureTransport

open Designated.Ref Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S U : Sig} {B : S.BaseDes} {B' : U.BaseDes} {N : S.ThrDes}
  {h : S.Hom U} {D : Model A B' W}
  (p : Restriction h D B) (V : ThrModel D.toInterpretation (h.thr N))
  {Γ Δ : Ctx S} {X Y : S.Ty} {l : S.LTy}

namespace Jump

open SSA.Ref (CRuleD16)
open Specified.Ref (OpSpecs)
open Lockset.Ref (CDerOn)

variable {K : OpSpecs V} {H : CEffAlg V} {Ay : CAx V}

variable {G : OpSpecs (p.thread V)} {E : CEffAlg (p.thread V)} {Ax : CAx (p.thread V)}
  (u : ∀ {Γ : Ctx S}, E.E Γ → H.E (h.ctx Γ))

/-- For an arbitrary grade function, reflection of the recorded predicates
is necessary and sufficient to preserve judgments under these two rules. -/
theorem transport_iff :
    (∀ j, CDerOn G E Ax rules j → CDerOn K H Ay rules ((p.annotations V).image u j)) ↔
      (∀ {Γ : Ctx S} (ε : E.E Γ), (E.fx ε).le (H.fx (u ε))) :=
  Proofs.transport_iff p V u

/-- Forward predicate preservation is part of a grade map. The two-rule
fragment forces the reverse implications, hence equality. -/
theorem fx_iff (m : Grades p V E H) :
    (∀ j, CDerOn G E Ax rules j → CDerOn K H Ay rules ((p.annotations V).image m.grade j)) ↔
      (∀ {Γ : Ctx S} (ε : E.E Γ), H.fx (m.grade ε) = E.fx ε) :=
  Proofs.fx_iff p V m

end Jump
end SSA.SignatureTransport
