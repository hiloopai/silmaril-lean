module

public import Silmaril.SSA.Krishnaswami.Complete.Attr.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Derived.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/Inst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# λ_iter: terms in one variable (support for the term model; completeness of λ_iter)

The term model of λ_iter has the types as its objects, so its contexts are single types and its
maps and computations are terms in one variable.  This file collects what is needed to calculate
with such terms.

* `Tm.inst a v`: the term `a` in one variable, with the pure term `v` for its variable.
  Composition in the syntactic category and reindexing in the term model are both `inst`.
* `Tm.pr₁`, `Tm.pr₂`: the projections, as the terms `let (x, y) = a; x` and `let (x, y) = a; y`.
* `PEqv v w`: provable equality of pure terms, `v.up ≈ w.up`, with its congruence rules, and the
  β- and η-rules for the projections of a pure pair.
* The simp set `tmnorm`, which computes substitutions, and the tactic `tm_beta`, which
  contracts the projections of pairs in both sides of a goal `a ≈ a'`.
* `Tm.IsPure a` (the term `a` at effect `⊤` is the image of a pure term) and the β-rules
  `Eqv.pr₁_pair`, `Eqv.pr₂_pair` for the projections of a pair of such terms.

Nothing here is an item of proofs.md; the rules used are those of `SSA/Iter/Eqv.lean` and the
derived rules of `SSA/Iter/Derived.lean`.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open Tm

/-! ## Substitutions out of a one-variable context -/

/-- The substitution out of a one-variable context that sends the variable to `v`. -/
def Subst.one {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) : Subst [A] Γ
  | _, .z => v

@[simp, tmnorm]
theorem Subst.one_z {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) : Subst.one v .z = v := rfl

@[tmnorm] theorem Subst.wk_apply {Γ : Ctx S} {A B : S.Ty} (x : Var Γ A) :
    (Subst.wk (A := B)) x = .var (.s x) := rfl

@[tmnorm] theorem Subst.id_apply {Γ : Ctx S} {A : S.Ty} (x : Var Γ A) :
    Subst.id Γ x = .var x := rfl

@[tmnorm] theorem Subst.wk₂_apply {Γ : Ctx S} {A B C : S.Ty} (x : Var Γ A) :
    (Subst.wk₂ (A := B) (B := C)) x = .var (.s (.s x)) := rfl

attribute [tmnorm] Ren.wk_apply Ren.id_apply Ren.comp_apply

attribute [tmnorm] Tm.subst Tm.ren Tm.up Subst.lift Subst.cons Ren.lift Tm.up_pure

namespace Tm

/-! ## Instantiating the variable of a term in one variable -/

/-- `a.inst v`: the term `a` in one variable, with the pure term `v` for its variable. -/
def inst {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (a : Tm S ε [A] B) (v : Tm S .pure Γ A) :
    Tm S ε Γ B :=
  a.subst (Subst.one v)

/-! ## Projections -/

/-- The first projection, `let (x, y) = a; x`. -/
def pr₁ {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (a : Tm S ε Γ (.prod A B)) : Tm S ε Γ A :=
  .letpair a (.var (.s .z))

/-- The second projection, `let (x, y) = a; y`. -/
def pr₂ {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (a : Tm S ε Γ (.prod A B)) : Tm S ε Γ B :=
  .letpair a (.var .z)

end Tm

/-! ## Provable equality of pure terms -/

/-- Provable equality of pure terms: provable equality of their subsumptions. -/
abbrev PEqv {Γ : Ctx S} {A : S.Ty} (v w : Tm S .pure Γ A) : Prop :=
  Eqv (v.up : Tm S .imp Γ A) w.up

/-! ## Terms that are subsumptions of pure terms -/

/-- `a.IsPure`: the term `a` is the subsumption of a pure term. -/
def Tm.IsPure {Γ : Ctx S} {A : S.Ty} (a : Tm S .imp Γ A) : Prop :=
  ∃ v : Tm S .pure Γ A, v.up = a

end SSA
