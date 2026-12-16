module

public import Silmaril.SSA.ActionTransport.Defs
import Silmaril.Proofs.SSA.ActionTransport

/-!
# Transport under an action grade bound

Neel Krishnaswami, *ssa-v2*, concurrent model §5.14 and theorems §6.6 (X1).
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.ActionTransport
open Designated Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}

variable {H : CEffAlg T} (C : Actions H)
variable {G : OpSpecs T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop}

/-- Transport any of the four judgements. Both flags use their original rule sets.
Only the two operation typing rules may need an additional inference. -/
theorem Actions.transport (ok : C.Allowed R)
    {j : CJudg T C.source} (h : Lockset.Ref.CDerOn G C.source Ax R j) :
    Lockset.Ref.CDerOn G H Ax R (C.map j) :=
  Proofs.transport C ok h

/-- Strict agreement of the action generators suffices for every rule set. -/
theorem Actions.of_eq
    (eq : ∀ {Γ : Ctx S} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)), H.act f v = C.act f v)
    {j : CJudg T C.source} (h : Lockset.Ref.CDerOn G C.source Ax R j) :
    Lockset.Ref.CDerOn G H Ax R (C.map j) :=
  C.transport (fun _ f v => .inl (eq f v)) h

/-- Under the generator inequality, one permission at the typing flag suffices. -/
theorem Actions.of_le (bound : C.Bounded) (weaken : R false .subEffectReg)
    {j : CJudg T C.source} (h : Lockset.Ref.CDerOn G C.source Ax R j) :
    Lockset.Ref.CDerOn G H Ax R (C.map j) :=
  C.transport (fun P f v => .inr ⟨weaken, bound P f v⟩) h

end SSA.ActionTransport
