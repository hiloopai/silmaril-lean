module

public import Silmaril.SSA.Krishnaswami.Conc.TermSim.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRewrite.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Typing is kept when a value is replaced by one equal to it in every environment

(notes/concurrent/theorems.md (S7), for the rule `rewrite` and the η laws of values.)

The statement with the equality at the precondition only, "if `Γ ; P ⊢ v = w` and `r[v/z] : P ! ε`
then `r[w/z] : P ! ε`", is not true of the rules:

* the effect algebra has (F4) for `⟨f(v)⟩` only, and nothing relates a thread generator at `v` to
  the one at `w`.  This is the condition `CEffAlg.ThreadCongr` below;
* `exhale`, `observe`, `fork` and `newlock` ask their side condition of the annotation at every
  environment, and not only where the precondition holds.  For a formula `R(z)` that is precise
  when `z = x` and is not otherwise, `newlock[R(x)]` is typed at `⌜x = y⌝ ∗ …` and `newlock[R(y)]`
  is typed only at an assertion that entails `⊥`.

What is true is the statement for two values equal in **every** environment: then the two
instances of each annotation are one annotation.

* `CEffAlg.ThreadCongr`: (F4) for the six thread generators that have an argument.
* `CDerOn.sim`: a typing of `r` is a typing of every `r' ∼ r` (`CTm.Sim`), with the same type,
  assertion and effect, for rules that have `sub-effect` and no rule `eq-effect`.
* `CDerOn.rewrite_typing`: **`r[v/z] : P ! ε` gives `r[w/z] : P ! ε`** when `v` and `w` are equal
  in every environment.  `CDerOn.rewrite_typing_lab`: for a label term.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

variable {T : ThrModel I}

/-- **(F4) for the thread generators**: a generator at `v` is below the generator at a `w` equal
to `v` at the assertion.  `CEffAlg` has it for `⟨f(v)⟩` (`act_congr`); it is a condition here. -/
structure CEffAlg.ThreadCongr (𝓔 : CEffAlg T) : Prop where
  joinT : ∀ {Γ : Ctx S} (P : CAssn T Γ) (v w : Tm S .pure Γ (.base T.tid)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) → 𝓔.le P (𝓔.joinT v) (𝓔.joinT w)
  detach : ∀ {Γ : Ctx S} (P : CAssn T Γ) (v w : Tm S .pure Γ (.base T.tid)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) →
      𝓔.le P (𝓔.detach v) (𝓔.detach w)
  acquire : ∀ {Γ : Ctx S} (P : CAssn T Γ) (v w : Tm S .pure Γ (.base T.lck)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) →
      𝓔.le P (𝓔.acquire v) (𝓔.acquire w)
  acquire1 : ∀ {Γ : Ctx S} (P : CAssn T Γ) (v w : Tm S .pure Γ (.base T.lck)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) →
      𝓔.le P (𝓔.acquire1 v) (𝓔.acquire1 w)
  release : ∀ {Γ : Ctx S} (P : CAssn T Γ) (v w : Tm S .pure Γ (.base T.lck)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) →
      𝓔.le P (𝓔.release v) (𝓔.release w)
  destroy : ∀ {Γ : Ctx S} (P : CAssn T Γ) (v w : Tm S .pure Γ (.base T.lck)),
    (∀ γ : I.env Γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) →
      𝓔.le P (𝓔.destroy v) (𝓔.destroy w)

variable {𝓔 : CEffAlg T}

/-- What the theorem says of a judgement: a typing of a term is a typing of every term related
to it.  Nothing is said of an equation. -/
def CJudg.SimOK (Sg : Specs I) (Ax : CAx T) (R : CRule → Prop) : CJudg T 𝓔 → Prop
  | .reg μ L r P ε => ∀ r', r.Sim r' → CDerOn Sg 𝓔 Ax R (.reg μ L r' P ε)
  | .lab μ L t M => ∀ t', t.Sim t' → CDerOn Sg 𝓔 Ax R (.lab μ L t' M)
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA
