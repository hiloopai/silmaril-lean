module

public import Silmaril.SSA.ImplementationDerivations.Syntax.Thms
public import Silmaril.SSA.ImplementationMaps.Denotation.Thms

/-! Share sequential bodies with the threaded calculus of Neel Krishnaswami. -/

@[expose] public section

namespace SSA.Ref.ImplementationDerivations

open Nom Silmaril.SSA.SpawnLaws

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} (T : ThrModel I)

/-- Include the common syntax in the threaded calculus. No parallel
join is silently serialized. -/
def embed : {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} →
    (t : RTm I Γ l p) → Sequential t → CTm T Γ l p
  | _, _, _, .stoup, _ => .stoup
  | _, _, _, .fst t, h => .fst (embed t h)
  | _, _, _, .snd t, h => .snd (embed t h)
  | _, _, _, .pair t u, h => .pair (embed t h.1) (embed u h.2)
  | _, _, _, .top, _ => .top
  | _, _, _, .lam r, h => .lam (embed r h)
  | _, _, _, .fix s t, h => .fix (embed s h.1) (embed t h.2)
  | _, _, _, .app t v, h => .app (embed t h) v
  | _, _, _, .let_ v r, h => .let_ v (embed r h)
  | _, _, _, .op f v r, h => .op f v (embed r h)
  | _, _, _, .letpair v r, h => .letpair v (embed r h)
  | _, _, _, .case v r s, h => .case v (embed r h.1) (embed s h.2)
  | _, _, _, .abort v, _ => .abort v
  | _, _, _, .slet t u, h => .slet (embed t h.1) (embed u h.2)
  | _, _, _, .inhale A P r, h => .inhale A P (embed r h)
  | _, _, _, .exhale A P r, h => .exhale A P (embed r h)
  | _, _, _, .observe A P r, h => .observe A P (embed r h)
  | _, _, _, .new r, h => .new (embed r h)
  | _, _, _, .par .., h => False.elim h

variable (A : ImplementationMaps.Syntax I) (keep : A.body I.sched.ch.kind = none)

/-- From the atomic source to the original implementation machine. -/
noncomputable def fromReduct (seq : ∀ f c, A.body f = some c → Sequential c) :
    Translation ((Runtime.atomic A keep).threads T) (Runtime.atomic A keep).reverse where
  body f := (A.body f).pmap (embed T) (seq f)

end SSA.Ref.ImplementationDerivations
