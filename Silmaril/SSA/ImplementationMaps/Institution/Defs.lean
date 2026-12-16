module

public import Silmaril.SSA.ImplementationMaps.Observation.Thms
public import Silmaril.SSA.SeparationInstitution.Native.Refined

/-! # Sequential code names for the source and target of Neel Krishnaswami's (H4) -/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

open Silmaril.SSA.SpawnLaws

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

/-- Names in the source institution. Only source interleaving is excluded. -/
abbrev SeqTerm (I : Model 𝔸 S W) (Γ : Ctx S) (l : S.LTy) (p : S.CTy) :=
  {t : RTm I Γ l p // Sequential t}

variable {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {p : S.CTy}

def image (F : Syntax I) (r : SeqTerm I Γ l p) : RTm I Γ l p := F.term r.val

noncomputable def source (F : Syntax I) (keep : F.body I.sched.ch.kind = none)
    (r : SeqTerm I Γ l p) : RTm (reduct F keep) Γ l p := represent F keep r.val

end SSA.Ref.ImplementationMaps
