module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Erase.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaCong.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolHolesT3.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Local.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EraseEq.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# Erasure, for a term with no thread former: a typed term is equal to its erasure
(notes/concurrent/theorems.md (S12), notes/concurrent/ghost.md)

A term with no thread former has an erasure in λ_lab (`CTm.erase`, `Conc/Embed.lean`).  That
erasure is again a term of the calculus, at the marking of the term.  Here: **a typed term is
equal to its erasure, in the calculus**, by the law `observe-discard` used at each `observe`, the
innermost first.  So the semantic part of erasure is an instance of the soundness of equations:
in every program with holes, the term and its erasure have the same runs.

* `LTm.embTo`: the embedding of a term of λ_lab at any marking, along a renaming of its variables
  to the computational variables.  `LTm.embAt`: at the identity: the term of the calculus with
  the text of a term of λ_lab over the computational variables.  `CTm.erase_embTo`: its erasure
  is the term.  `LTm.embTo_ren`, `LTm.embAt_wkG`: it does not have a ghost variable.
* `CTm.ObsDiscard`: the relation of the law `observe-discard`, `let ‖y‖ = observe(y. P); r ↦ r`
  for `r` without `y`.  It is closed under substitution, and the equation follows every typing
  for it (`CTm.ObsDiscard.follows`), by (S7).
* `CTm.erase_steps`: **the erasure is reached by steps of `observe-discard`**, each at a subterm:
  the body of an innermost `observe` has no ghost code, so it does not have the variable.
* `CDerOn.erase_reg`, `CDerOn.erase_lab`: **a typed term is equal to its erasure**: from a typing
  of `r` at `P`, the equation `r = ⌊r⌋ : P` is derivable, and `⌊r⌋` is typed at `P` with the same
  rules, at an effect with every predicate of that of `r`.  For derivations with the rules of the
  block of (S6) and without `ro-inv` and `eq-effect`, as in (S8) for several steps.
* `CDerOn.erase_ctxEq`: **(S12) for a term with no thread former**: a typed region and its
  erasure are equal by programs with holes on the machine of threads: in every program the two
  have the same runs.
* `LTm.den_embTo_real`: **the erasure has no ghost step**: every action of the tree of an embedded
  term of λ_lab is an action of the signature (`ThrModel.RealNode`), not a ghost step and not a
  step of threads.

**Not here.**  A term with a thread former: its erasure (`CTm.er`, `Conc/Erase.lean`) has no
annotation and is not a term of the calculus, so the statement asks a machine of pools without
parts and tokens.
-/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W}

open Ref

/-- The embedding of a term of λ_lab at a marking, along a renaming of its variables to the
computational variables of the marking. -/
def LTm.embTo (T : ThrModelD16 I) : {Δ : Ctx S} → {L : S.LTy} → {P : S.CTy} → LTm S Δ L P →
    {Γ : Ctx S} → (ξ : Comp Γ) → Ren Δ ξ.ctx → CTm9BA T Γ ξ L P
  | _, _, _, .stoup, _, _, _ => .stoup
  | _, _, _, .fst t, _, ξ, ρ => .fst (t.embTo T ξ ρ)
  | _, _, _, .snd t, _, ξ, ρ => .snd (t.embTo T ξ ρ)
  | _, _, _, .pair t s, _, ξ, ρ => .pair (t.embTo T ξ ρ) (s.embTo T ξ ρ)
  | _, _, _, .top, _, _, _ => .top
  | _, _, _, .lam r, _, ξ, ρ => .lam (r.embTo T ξ.c ρ.lift)
  | _, _, _, .fix s t, _, ξ, ρ => .fix (s.embTo T ξ ρ) (t.embTo T ξ ρ)
  | _, _, _, .app t v, _, ξ, ρ => .app (t.embTo T ξ ρ) (v.ren ρ)
  | _, _, _, .let_ v r, _, ξ, ρ => .let_ (v.ren ρ) (r.embTo T ξ.c ρ.lift)
  | _, _, _, .op f v r, _, ξ, ρ => .op f (v.ren ρ) (r.embTo T ξ.c ρ.lift)
  | _, _, _, .letpair v r, _, ξ, ρ => .letpair (v.ren ρ) (r.embTo T ξ.c.c ρ.lift.lift)
  | _, _, _, .case v r₁ r₂, _, ξ, ρ =>
    .case (v.ren ρ) (r₁.embTo T ξ.c ρ.lift) (r₂.embTo T ξ.c ρ.lift)
  | _, _, _, .abort v, _, _, ρ => .abort (v.ren ρ)
  | _, _, _, .slet t u, _, ξ, ρ => .slet (t.embTo T ξ ρ) (u.embTo T ξ ρ)

/-- **A term of λ_lab over the computational variables of a marking, as a term of the calculus**
at that marking. -/
abbrev LTm.embAt (T : ThrModelD16 I) {Γ : Ctx S} (ξ : Comp Γ) {L : S.LTy} {P : S.CTy}
    (u : LTm S ξ.ctx L P) : CTm9BA T Γ ξ L P :=
  u.embTo T ξ (Ren.id ξ.ctx)

namespace Ref

variable {T : ThrModelD16 I}

/-- The relation of the law `observe-discard`: `let ‖y‖ = observe(y. P); r ↦ r`, for `r` without
the ghost variable `y`. -/
inductive CTm9BA.ObsDiscard : CTmRel9BA T
  | mk {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (A : S.Ty) (Q : AssnD16 I (A :: Γ))
      (r : CTm9BA T Γ ξ l .reg) : ObsDiscard Γ ξ l .reg (.observe A Q r.wkG) r

/-- An action of the signature of the model, among the actions of the trees of threads: not a
ghost step and not a step of threads. -/
def ThrModelD16.RealNode (T : ThrModelD16 I) (a : (thrSigF 𝔸 T.Fml I.sig).Act) : Prop :=
  ∃ (f : S.EOp) (v : I.ty (S.esrc f)), a = ⟨.inl (.inl f), v⟩

/-- Every action of the denotation is an action of the signature of the model. -/
@[reducible]
def CSemReal (T : ThrModelD16 I) (l : S.LTy) : (P : S.CTy) → CSemD16 T l P → Prop
  | .lab _, f => ∀ e, Machine.Acts T.RealNode (f e)
  | .reg, c => Machine.Acts T.RealNode c

end Ref

end SSA
