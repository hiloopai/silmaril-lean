module

public import Silmaril.SSA.Krishnaswami.EEC.DualSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/DualEqv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# EEC†: the self-translation preserves the equations (proofs.md §7.5)

* Purity: if `t` is pure then so is `tᶜ` (`Val.isPure_dv`, `Cmp.isPure_dc`).  The converse
  fails: `(v[abort w])ᶜ` is `abort wᵛ`.
* `VEq.dv` and `CEq.dc`: if `v = v'` then `vᵛ = v'ᵛ`, and if `t = t'` then `tᶜ = t'ᶜ`.

## The side condition

The equational theory is parametrized by the side condition `U : Side S` of the two uniformity
rules.  The translation of iter-unif is an instance of fix-unif for the map `hᶜ`, and
conversely, so the translation takes the theory `U` to a theory `U'` whenever the side
condition of `U` on `h` gives the side condition of `U'` on `hᶜ`.  This is the hypothesis
`Side.Dual U U'`.  The translation `hᶜ` is typed at `S₁.toCᶜ`, which is the label type
`S₁.dl.toC` only propositionally, so `Side.Dual` states the condition of `U'` for the transport
of `hᶜ` along `RTy.dl_toC` (resp. `LTy.dr_toC`), by `Cmp.cast`.

`Side.Dual` holds for `Side.pure` (`Side.pure_dual`, by the purity lemma) and for `Side.none`
(`Side.none_dual`), so the theorem is unconditional for the theory of the notes
(`VEq.dv_pure`, `CEq.dc_pure`) and for the theory without uniformity (`VEq.dv_none`,
`CEq.dc_none`).  Stability of the side condition under renaming is not needed.

## The proof

Induction on the derivation, following the table of proofs.md §7.5.  "(S)" there is
`CEq.dc_ssubst` (7.4(b)) and the term identities of 7.4(a).  Each iter axiom is translated to
an instance of the fix axiom of the same name, at propositionally equal types
(`CEq.fixAt_beta`, …), and each fix axiom to an instance of the iter axiom.
-/

@[expose] public section


namespace SSA

namespace EEC

variable {S : Sig}

/-! ## Side conditions and the translation -/

/-- `U.Dual U'`: the side condition `U` on a map `h` gives the side condition `U'` on its
translation `hᶜ`.  The map of an iter-unif becomes the map of a fix-unif and conversely.  The
translation `hᶜ` is transported to the label types `S₁'.dl`, `S₁.dl` (resp. the returner types
`M.dr`, `M'.dr`) along `RTy.dl_toC` (resp. `LTy.dr_toC`). -/
structure Side.Dual (U U' : Side S) : Prop where
  ret : ∀ {Γ : Ctx S} {S₁ S₁' : RTy S.Base} (h : Cmp S Γ (some S₁.toC) S₁'.toC), U.ret h →
    U'.lab (M' := S₁'.dl) (M := S₁.dl)
      (h.dc.cast rfl (congrArg some S₁'.dl_toC.symm) S₁.dl_toC.symm)
  lab : ∀ {Γ : Ctx S} {M' M : LTy S.Base} (h : Cmp S Γ (some M'.toC) M.toC), U.lab h →
    U'.ret (S₁ := M.dr) (S₁' := M'.dr)
      (h.dc.cast rfl (congrArg some M.dr_toC.symm) M'.dr_toC.symm)

end EEC

end SSA
