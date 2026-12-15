module

public import Silmaril.SSA.Krishnaswami.Conc.MetaGen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaInv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (S6) Inversion, one former at a time (notes/concurrent/theorems.md 6.1)

Generation (`CDerOn.gen`, `Conc/MetaGen.lean`) gives, for a derivable judgement, a block of
structural rules whose leaves are instances of a rule that is not structural, at the term of the
judgement weakened.  Here is what such an instance is for each former, and, for the formers that
have one, the inversion of the rule.

* `CStep.stoup_inv`, `CStep.fst_inv`, `CStep.snd_inv`, `CStep.pair_inv`, `CStep.lam_inv`, `CStep.fix_inv`,
  `CStep.sletLab_inv`, `CStep.app_inv`, `CStep.let_inv`, `CStep.letpair_inv`, `CStep.case_inv`,
  `CStep.abort_inv`, `CStep.sletReg_inv`, `CStep.op_inv`, `CStep.inhale_inv`, `CStep.exhale_inv`,
  `CStep.observe_inv`, `CStep.new_inv`, `CStep.fork_inv`, `CStep.join_inv`, `CStep.detach_inv`,
  `CStep.newlock_inv`, `CStep.acquire_inv`, `CStep.release_inv`, `CStep.destroy_inv`: **the leaf, for each
  former**: a step whose rule is not structural, at a term with the former, has the premises of the
  rule of the former.  With `CDerOn.gen` this is the statement of (S6) for the former: `P` is
  covered, under `∨` and `∃`, by the preconditions of instances of its rule.
* `CDerOn.let_inv`, `CDerOn.letpair_inv`, `CDerOn.case_inv`: **the rule can be inverted**: the premise
  of the rule, at the type of the conclusion, is derivable.
* `CDerOn.app_inv`: for `jump`: `P ⊢ ⊥`, or the label term has one type that gives the conclusion.
* `CDerOn.slet_beta`: an instance of the cover: `stoup-β` preserves typing.
* `CDerOn.exReg_ren`, `CDerOn.exReg_under`, `CDerOn.exReg_under₂`: `∃` at a variable that is not the
  newest: the exchange that the inversion under `∃` needs.

**Which formers have an inversion and which have only the cover.**

```
let, let (x, y), case      inverted.  Under ∨ the premises are joined by ∨; under ∃y the premise
                           is in Γ, y, x and ∃ is taken at y, under x; the effect of a branch of
                           case is raised to that of the whole, by (F2)
jump                       inverted up to ⊥: under ∨ the two types of the label term are met; the
                           effect of the meet is the join, and the predicates of ε are among
                           those of both
op, the ghost formers,     cover only.  The frame and the ghost argument of each leaf are its
the thread formers         own, and the effect of the rest of a leaf under ∃y is over Γ, y
new, op with fresh names   cover only, also for the assertion: a leaf under ∃y has x # Γ, y, which
                           x # Γ does not give
stoup-let                  cover only: under ∨ the label term has the types M₁ and M₂, and the
                           region is typed in the stoup k' : M₁ and in k' : M₂.  M₁ ⊓ M₂ has the
                           join of the effects, so it is not below M₁, and the stoup cannot be
                           narrowed to it
⇒-intro                    cover only: the effect of the body of a leaf under ∃y is over Γ, y, x
```
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

/-! ### Renamings, composed -/

theorem Model.renEnv_comp {Γ Δ Θ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) (θ : I.env Θ) :
    I.renEnv ρ (I.renEnv ρ' θ) = I.renEnv (ρ.comp ρ') θ :=
  I.env_ext fun A x => by rw [I.var_renEnv, I.var_renEnv, I.var_renEnv]; rfl

theorem Assn.ren_ren {Γ Δ Θ : Ctx S} (P : Assn I Γ) (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    (P.ren ρ).ren ρ' = P.ren (ρ.comp ρ') :=
  Assn.ext fun θ => by
    show P.sat (I.renEnv ρ (I.renEnv ρ' θ)) = P.sat (I.renEnv (ρ.comp ρ') θ)
    rw [I.renEnv_comp]

variable {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

/-- The newest variable goes under the one before it. -/
def _root_.SSA.Ren.swap₁ {Γ : Ctx S} {A Y : S.Ty} : Ren (A :: Y :: Γ) (Y :: A :: Γ)
  | _, .z => .s .z
  | _, .s .z => .z
  | _, .s (.s x) => .s (.s x)

/-- The third variable comes over the two newest. -/
def _root_.SSA.Ren.swap₂ {Γ : Ctx S} {A B Y : S.Ty} : Ren (B :: A :: Y :: Γ) (Y :: B :: A :: Γ)
  | _, .z => .s .z
  | _, .s .z => .s (.s .z)
  | _, .s (.s .z) => .z
  | _, .s (.s (.s x)) => .s (.s (.s x))

/-- `∃y. Q`, for the variable `y` under the newest one. -/
def Assn.exUnder {A Y : S.Ty} (Q : Assn I (A :: Y :: Γ)) : Assn I (A :: Γ) :=
  (Q.map (fun γ : I.env (Y :: A :: Γ) => ((γ.1.1, γ.2), γ.1.2)) fun _ _ => rfl).ex

/-- `∃y. Q`, for the variable `y` under the two newest. -/
def Assn.exUnder₂ {A B Y : S.Ty} (Q : Assn I (B :: A :: Y :: Γ)) : Assn I (B :: A :: Γ) :=
  (Q.map (fun γ : I.env (Y :: B :: A :: Γ) => (((γ.1.1.1, γ.2), γ.1.1.2), γ.1.2))
    fun _ _ => rfl).ex

end Ref

end SSA
