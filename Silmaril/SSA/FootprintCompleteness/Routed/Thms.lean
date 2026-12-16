module

public import Silmaril.SSA.FootprintCompleteness.Blocks.Thms
public import Silmaril.SSA.FootprintCompleteness.Dispatch.Thms
import Silmaril.Proofs.SSA.FootprintCompleteness.Routed

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.FootprintCompleteness

open Nom SepAlg Ref SSA.Std HeapTypicality VectorTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
open Silmaril.SSA.AssertionCompleteness

variable {l : sig.LTy} {P : Assn (model N) Γ} {L : LTyR (model N) Γ l}
  {r s : RTm (model N) Γ (.arr l.erase) .reg} {d n e m : ℕ}

/-- Syntactic C2 at any finite exit type, for tagged blocks in dispatch
form. Exit assertions and effects may differ at each leaf. -/
theorem routed_iff (hr : Block l.erase d n r) (hs : Block l.erase e m s) (hp : Named P) :
    EqReg L (route l r) (route l s) P ↔
      Der (vectorSpecs N) (effects N) (.eqReg L (route l r) (route l s) P) :=
  Proofs.routed_iff hr hs hp

/-- Syntactic C2 simultaneously for unbounded inputs and multiple exits. -/
theorem routed_based_iff (hr : Block l.erase d n r) (hs : Block l.erase e m s)
    {k : ℕ} (hp : Based k P) (hu : Upward (packed L)) :
    EqReg L (route l r) (route l s) P ↔
      Der (vectorSpecs N) (effects N) (.eqReg L (route l r) (route l s) P) :=
  Proofs.routed_based_iff hr hs hp hu

/-- For one live name on the small inputs, use the unmodified pinned
rule table even at multiple exits on unbounded heaps. -/
theorem pinned_routed_iff (hr : Block l.erase d n r) (hs : Block l.erase e m s)
    {k : ℕ} (hp : Based k P) (hu : Upward (packed L)) (hb : OneLive n r (small k P)) :
    EqReg L (route l r) (route l s) P ↔
      Der (specs N) (effects N) (.eqReg L (route l r) (route l s) P) :=
  Proofs.pinned_routed_iff hr hs hp hu hb

/-- More general compared inputs may exclude every core and have
non-upward exit assertions. -/
theorem routed_cover_iff {C F : Assn (model N) Γ} {V : Assn (model N) (l.erase :: Γ)}
    (hr : Block l.erase d n r) (hs : Block l.erase e m s)
    (hc : Named C) (cover : P.Entails (C.star F))
    (post : (V.star F.wk).Entails (packed L)) (ok : LocalPost n r C V)
    (safe : ∀ γ w, w ∈ C.sat γ → ¬ (model N).M.Faults (s.den γ) w) :
    EqReg L (route l r) (route l s) P ↔
      Der (vectorSpecs N) (effects N) (.eqReg L (route l r) (route l s) P) :=
  Proofs.routed_cover_iff hr hs hc cover post ok safe

end SSA.FootprintCompleteness
