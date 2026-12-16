module

public import Silmaril.SSA.KrishnaswamiRevised.Compatibility.Subtyping.Defs
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Spawn.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Compatibility.Subtyping.Basic

/-!
# From unconditional to state-dependent label subtyping

Neel Krishnaswami's `ssa-v2` defines the two judgments in
`lean/SSA/Ref/{Assn,Judge,Sound,Spawn}.lean` at
`80df7eaef18731316a51ccf036a32b6eb662b033` and
`dc2923236a7349a66e9b3a9670d6590f23c112b5`. These are new Silmaril
comparison and completeness proofs for his sequential calculus.

The revised effect check is conditional on a state satisfying the target
assertion. For each arrow, either such a state exists somewhere and forces
the usual effect comparison, or the added `SubDRev.bot` rule applies.
Assertions here are interpreted predicates and the arrow rules already
take semantic entailments as premises. Completeness below concerns these
label subtyping rules only.

`Der.toRevised` and `DerS.toRevised` keep the judgment, model, specification
and effect algebra unchanged. They translate derivations without requiring
the hypotheses of the semantic soundness theorems.
-/

public section

namespace SSA.Ref

open Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {L M : LTyR I Γ l}

/-- Every unconditional comparison satisfies the revised exit condition. -/
theorem LTyR.Sub.toRevised (h : L.Sub M) : L.SubRev M :=
  ⟨h.1, fun _ e _ => h.2 e⟩

/-- The unconditional check follows if each exit admits a state in some
environment. Different exits may use different environments. -/
theorem LTyR.SubRev.toPinned (h : L.SubRev M) (hs : ∀ e, ∃ γ, (M.at γ e).Nonempty) :
    L.Sub M :=
  ⟨h.1, fun e => (hs e).elim fun γ hγ => h.2 γ e hγ⟩

/-- The pinned subtyping derivation uses only rules retained in the revision. -/
theorem SubD.toRevised (h : SubD L M) : SubDRev L M :=
  Proofs.Subtyping.subD_toRevised h

/-- A witness for each target arrow rules out every use of the added rule.
The condition excludes empty argument types, for which the semantic
comparison would have no exits to check. -/
theorem SubDRev.toPinned (h : SubDRev L M) (hs : M.ArrowsSatisfiable) : SubD L M :=
  Proofs.Subtyping.subD_toPinned h hs

/-- Every revised semantic label comparison can be derived with the revised rules. -/
theorem SubDRev.complete (h : L.SubRev M) : SubDRev L M :=
  Proofs.Subtyping.complete h

/-- The revised rules characterize semantic subtyping for all label shapes. -/
theorem SubDRev.iff_subRev : SubDRev L M ↔ L.SubRev M :=
  ⟨SubDRev.sound, SubDRev.complete⟩

/-- One witness per target arrow also suffices for the semantic converse. -/
theorem LTyR.SubRev.toPinned_of_arrowsSatisfiable (h : L.SubRev M)
    (hs : M.ArrowsSatisfiable) : L.Sub M :=
  ((SubDRev.complete h).toPinned hs).sound

/-- Strictness even at a closed unit label. The target demands every effect
predicate but its assertion has no states. The unconditional comparison
already fails on the read-only predicate at the unique unit exit. By soundness
this also rules out a pinned subtyping derivation. -/
theorem SubDRev.strict (I : Model 𝔸 S W) :
    let L : LTyR I [] (.arr .unit) := .arr .unit .top Fx.none
    let M : LTyR I [] (.arr .unit) := .arr .unit .bot Fx.one
    SubDRev L M ∧ ¬ L.Sub M :=
  ⟨.bot (fun _ _ hw => hw), fun h => (h.2 PUnit.unit).1 True.intro⟩

/-- The pinned rules are incomplete at an empty argument type. Both assertions
are `top`, yet there are no exits and the semantic checks are vacuous. The
pinned arrow rule still requires an impossible comparison of the effects. -/
theorem SubD.incomplete_zero (I : Model 𝔸 S W) :
    let L : LTyR I [] (.arr .zero) := .arr .zero .top Fx.none
    let M : LTyR I [] (.arr .zero) := .arr .zero .top Fx.one
    L.Sub M ∧ ¬ SubD L M := by
  refine ⟨⟨fun _ e => e.elim, fun e => e.elim⟩, fun h => ?_⟩
  cases h with
  | arr _ hφ => exact hφ.1 True.intro

variable {Sg : Specs I} {𝓔 : EffAlg I}

/-- Pinned sequential typings and equations translate at the same judgment. -/
theorem Der.toRevised {j : Judg I 𝓔} (h : Der Sg 𝓔 j) : DerRev Sg 𝓔 j :=
  Proofs.Subtyping.der_toRevised h

/-- The translation extends to spawning regions, including their sequential leaves. -/
theorem DerS.toRevised {s : STm I Γ l} {P : Assn I Γ} (h : DerS Sg 𝓔 L s P) :
    DerSRev Sg 𝓔 L s P :=
  Proofs.Subtyping.derS_toRevised h

end SSA.Ref
