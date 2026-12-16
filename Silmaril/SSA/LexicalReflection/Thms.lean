module

public import Silmaril.SSA.LexicalReflection.RoundTrip.Thms
public import Silmaril.SSA.LexEquations.Reflection.Thms

/-!
# The region converse of (E3)

**Neel Krishnaswami**, *ssa-v2*, `notes/ssa.md` §§2.1, 2.7 and §5 point 3,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`. See `NOTICES/KrishnaswamiSSA`.
These new proofs use the independent two-effect region presentation of
Ghalayini and Krishnaswami's equations. No rule is added to that presentation.
-/

public section

namespace SSA.LexicalReflection

open LexEquations

variable {S : Sig} {Γ L : Ctx S} {r s : Rgn S Γ L} {u v : Reg S Γ (lty L)}

/-- Reflect inherited equality into the paper rules. Only the endpoints
must have iteration-free expressions. Recursive groups are unrestricted. -/
theorem reflect (hr : IsPaper r) (hs : IsPaper s) (h : Rgn.Eqv r s) : RegionEq r s :=
  (recover_tr r hr).symm.trans ((recover_congr h).trans (recover_tr s hs))

/-- The independent and inherited region theories coincide on lexical SSA. -/
theorem region_iff_inherited (hr : IsPaper r) (hs : IsPaper s) :
    RegionEq r s ↔ Rgn.Eqv r s :=
  ⟨RegionEq.sound, reflect hr hs⟩

/-- Exact domain on the larger port grammar, which allows expression loops. -/
theorem region_iff : RegionEq r s ↔ IsPaper r ∧ IsPaper s ∧ Rgn.Eqv r s :=
  ⟨fun h => ⟨h.endpoints.1, h.endpoints.2, h.sound⟩, fun h => reflect h.1 h.2.1 h.2.2⟩

/-- The pinned structural readback and quotation via λ_iter agree. -/
theorem recover_eq_readback (u : Reg S Γ (lty L)) : RegionEq (recover u) (readback u) :=
  (recover_congr (tr_readback u).symm).trans (recover_tr _ (readback_paper u))

/-- Translation is also a left inverse to quotation with dispatch, in λ_lab. -/
theorem tr_recover (u : Reg S Γ (lty L)) : LEqv (recover u).tr u :=
  LEqv.trans (recover_eq_readback u).sound (tr_readback u)

/-- First obligation in `LexEquations.reflection_iff`, in both directions. -/
theorem readback_iff_lab : RegionEq (readback u) (readback v) ↔ LEqv u v :=
  (region_iff_inherited (readback_paper u) (readback_paper v)).trans readback_iff

/-- Second obligation in `LexEquations.reflection_iff` for the original exits. -/
theorem readback_tr (r : Rgn S Γ L) (hr : IsPaper r) : RegionEq (readback r.tr) r :=
  reflect (readback_paper _) hr (tr_readback r.tr)

end SSA.LexicalReflection
