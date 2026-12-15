module

public import Silmaril.SSA.Krishnaswami.Lab.Eqv.Thms
public import Silmaril.SSA.Krishnaswami.Trans.EmbedSubst.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Derived.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Trans.LabTheory

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/LabTheory.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The theory of λ_lab is a subtheory of EEC† (notes §3.2)

Notes §3.2 say that the rules of λ_lab are instances of the rules of EEC†.  `LTm.toCmp` and
`Tm.toVal` (`SSA/Trans/Embed.lean`) are that statement for the typing rules.  This file is the
statement for the equations:

* `VEqv.toVEq`: if `v = v'` in the value theory of λ_lab then `v.toVal = v'.toVal` in EEC†, for
  every side condition `U`;
* `LEqv.toCEq`: if `u = u'` in λ_lab then `u.toCmp = u'.toCmp` in EEC†, for every side condition
  `U` whose `lab` component holds of the images of the pure label terms of λ_lab;
* `LEqv.toCEq_pure`: the same for the theory of the notes, `Side.pure`.

Every rule of λ_lab is sent to the rule of EEC† of the same name.  The side condition is needed
for one rule only, `fix_unif`, whose map `h` is a pure label term: its image must satisfy the
side condition of the fix-unif rule of EEC†.  For `Side.pure` this is

* `Tm.isPure_toVal`: the image of a pure term of λ_iter is a pure value of EEC†;
* `LTm.Pure.isPure_toCmp`: the image of a pure label term or region is a pure computation.

There is no such statement for `Side.none`, the theory without the uniformity rules: the image
of `fix_unif` is then not derivable by the rule of the same name.

The translation of a substituted term is computed by the lemmas of `SSA/Trans/EmbedSubst.lean`;
the two embeddings of substitutions that they leave out are `Subst.emb_wk₂` and
`Subst.emb_pair`.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open EEC (ofTy ofCtx ofLTy ofCTy VEq CEq Side)

/-! ## Embedding the substitutions of the rules -/

/-- Weakening by two variables is sent to weakening by two variables. -/
theorem Subst.emb_wk₂ {Γ : Ctx S} {A B : S.Ty} :
    (Subst.wk₂ : Subst Γ (B :: A :: Γ)).emb = fun _ x => .var (.s (.s x)) :=
  Subst.proof_emb_wk₂

/-- `[(x, y)/w]` is sent to `[(x, y)/w]`. -/
@[simp]
theorem Subst.emb_pair {Γ : Ctx S} {A B : S.Ty} :
    (Subst.pair : Subst (.prod A B :: Γ) (B :: A :: Γ)).emb = EEC.Subst.pair :=
  Subst.proof_emb_pair

/-! ## Purity -/

namespace Tm

theorem isPure_toValAux {ε : Eff} {Γ : Ctx S} {A : S.Ty} (v : Tm S ε Γ A) (h : ε = .pure) :
    (v.toValAux h).isPure = true :=
  proof_isPure_toValAux v h

/-- The image of a pure term of λ_iter is a pure value of EEC†. -/
@[simp]
theorem isPure_toVal {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) : v.toVal.isPure = true :=
  proof_isPure_toVal v

end Tm

/-- The image of a pure label term or region of λ_lab is a pure computation of EEC†. -/
theorem LTm.Pure.isPure_toCmp {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u : LTm S Γ L P}
    (h : u.Pure) : u.toCmp.isPure = true :=
  LTm.Pure.proof_isPure_toCmp h

/-! ## The value theory -/

/-- The value theory of λ_lab is a subtheory of the value theory of EEC† (notes §3.2): each
rule is sent to the rule of the same name.  This holds for every side condition. -/
theorem VEqv.toVEq (U : Side S) {Γ : Ctx S} {A : S.Ty} {v v' : Tm S .pure Γ A}
    (h : VEqv v v') : VEq U v.toVal v'.toVal :=
  VEqv.proof_toVEq U h

/-! ## Label terms and regions -/

/-- The theory of λ_lab is a subtheory of EEC† (notes §3.2): each rule is sent to the rule of
the same name.

The hypothesis is that the side condition of the fix-unif rule of EEC† holds of the image of
every pure label term of λ_lab; it is used for the rule `fix_unif` only. -/
theorem LEqv.toCEq {U : Side S}
    (hU : ∀ {Γ : Ctx S} {M' M : S.LTy} (h : Lbl S Γ M' M), h.Pure →
      U.lab (M' := ofLTy M') (M := ofLTy M) h.toCmp)
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P} (h : LEqv u u') :
    CEq U u.toCmp u'.toCmp :=
  LEqv.proof_toCEq hU h

/-- The theory of λ_lab is a subtheory of EEC† with the side condition of the notes: the
uniformity rule of λ_lab is for a pure `h`, whose image is pure. -/
theorem LEqv.toCEq_pure {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P}
    (h : LEqv u u') : CEq Side.pure u.toCmp u'.toCmp :=
  LEqv.toCEq (U := Side.pure) (fun _ hp => hp.isPure_toCmp) h

end SSA
