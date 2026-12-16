module

public import Silmaril.SSA.FootprintCompleteness.Basis.Thms
public import Silmaril.SSA.FootprintCompleteness.Cancellation.Thms
public import Silmaril.SSA.LocalOutcomes.Typing.Thms
import Silmaril.Proofs.SSA.FootprintCompleteness.Blocks

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.FootprintCompleteness

open Nom SepAlg Ref SSA.Std HeapTypicality VectorTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
variable {A : sig.Ty} {C P F : Assn (model N) Γ} {U V : Assn (model N) (A :: Γ)}
  {r s : RTm (model N) Γ (.arr A) .reg} {d n e m : ℕ} {φ : Fx}

/-- A block safe on the named core is local there for all external frames. -/
theorem local_block (hr : Block A d n r) (hc : Named C)
    (ok : ∀ γ w, w ∈ C.sat γ → ¬ (model N).M.Faults (r.den γ) w) :
    LocalOutcomes.Region r C :=
  Proofs.local_block hr hc ok

/-- Semantic reflection to the core. This result has no syntax, size
or termination requirement beyond locality. -/
theorem reflect {l : sig.LTy} {t u : RTm (model N) Γ l .reg}
    (tested : Tested C P) (hr : LocalOutcomes.Region t C) (hs : LocalOutcomes.Region u C)
    (ha : ∀ γ w, w ∈ P.sat γ → (model N).M.out (t.den γ) w = (model N).M.out (u.den γ) w) :
    AgreeReg t u C :=
  Proofs.reflect tested hr hs ha

/-- Frame and weaken a core derivation. This step works with either rule table. -/
theorem extend {Sg : Specs (model N)}
    (cover : P.Entails (C.star F)) (post : (V.star F.wk).Entails U)
    (he : Der Sg (effects N) (.eqReg (.arr A V φ) r s C)) :
    Der Sg (effects N) (.eqReg (.arr A U φ) r s P) :=
  Proofs.extend cover post he

/-- Bare comparisons on the large inputs suffice. Test the block actions
for safety on the cores, and specify just the left post there. -/
theorem cover_complete (hr : Block A d n r) (hs : Block A e m s)
    (hc : Named C) (cover : P.Entails (C.star F))
    (post : (V.star F.wk).Entails U) (ok : LocalPost n r C V)
    (safe : ∀ γ w, w ∈ C.sat γ → ¬ (model N).M.Faults (s.den γ) w)
    (ha : ∀ γ w, w ∈ P.sat γ → (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w) :
    Der (vectorSpecs N) (effects N) (.eqReg (.arr A U φ) r s P) :=
  Proofs.cover_complete hr hs hc cover post ok safe ha

/-- The same conclusion in the pinned calculus when the left block
has at most one live private name on the core. -/
theorem pinned_complete (hr : Block A d n r) (hs : Block A e m s)
    (hc : Named C) (cover : P.Entails (C.star F))
    (post : (V.star F.wk).Entails U) (ok : LocalPost n r C V)
    (safe : ∀ γ w, w ∈ C.sat γ → ¬ (model N).M.Faults (s.den γ) w) (hb : OneLive n r C)
    (ha : ∀ γ w, w ∈ P.sat γ → (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w) :
    Der (specs N) (effects N) (.eqReg (.arr A U φ) r s P) :=
  Proofs.pinned_complete hr hs hc cover post ok safe hb ha

/-- For a bounded basis and an upward post, validity alone suffices.
The precondition need not be upward and may admit arbitrarily large heaps. -/
theorem based_iff (hr : Block A d n r) (hs : Block A e m s)
    {k : ℕ} (hp : Based k P) (hu : Upward U) :
    EqReg (.arr A U φ) r s P ↔ Der (vectorSpecs N) (effects N) (.eqReg (.arr A U φ) r s P) :=
  Proofs.based_iff hr hs hp hu

end SSA.FootprintCompleteness
