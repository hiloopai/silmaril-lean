module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload

/-! # One declared-pure sum query with arbitrary payloads

Under `PureSum pe` a declared-pure primitive may return `A + B` for any
sum-generated `A` and `B`.

- Choice models (`choice_pure`): a choice answering every declared-pure call
  outside the product fragment makes every declared-pure primitive a function
  of its argument. Such a model is admissible, so valid equations hold in it
  (`mrun_of_validAt`). A pure call is answered at once and never logged.
- Branch reflection (`branch_reflect`): product-calling terms that agree,
  at every environment, in some choice model are natively equal at `pe`.
  Such a term runs in a choice model as in the restricted code model, and the
  mixed reflection at arbitrary bound contexts applies there.
- One query (`letQuery_iff`, `sumCase_iff`): a let-bound or case-analysed
  call of a declared-pure primitive with a non-product result, at a fixed
  symbolic argument, followed by product-calling continuations, is valid-equal
  exactly when natively equal.
  - A choice pinning that query to any value of its result type, here
    either summand with any payload, is admissible. Validity therefore fixes
    the continuation at every answer and every environment.
  - No freshness or distinctness of payloads is assumed: the payload ranges
    over all values of its type, including input atoms.

Not covered:
- continuations that call another declared-pure primitive with a
  non-product result (nested or sequenced sum queries);
- query arguments other than fixed symbolic values;
- queries depending on effectful replies.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

/-- A choice answering every declared-pure call outside the product fragment
makes every declared-pure primitive a function of its argument. -/
theorem choice_pure {ch : Choice α Φ}
    (htot : ∀ f, IsPure pe f → ¬ ProdTy (instrTrg (τ := Ty α) f) → ∀ c, ∃ V, ch f c = some V)
    (f : Φ) (hf : IsPure pe f) : ∃ g : CVal α Φ (instrSrc (τ := Ty α) f) →
      CVal α Φ (instrTrg (τ := Ty α) f), ∀ x, (choiceModel pe ch).eval f x = pure (g x) :=
  SumPayloadProofs.choice_pure htot f hf

/-- Valid equations hold in every code-valued model whose declared-pure
primitives are functions. -/
theorem mrun_of_validAt {M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ)}
    (hpure : ∀ f, IsPure pe f → ∃ g : CVal α Φ (instrSrc (τ := Ty α) f) →
      CVal α Φ (instrTrg (τ := Ty α) f), ∀ x, M.eval f x = pure (g x))
    {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    {d : Derivation Φ Γ₀ β t A} {e : Derivation Φ Γ₀ β u A}
    (h : ValidAt pe d e) (ρ : BoundEnv (CVal α Φ) β) : mrun M d ρ = mrun M e ρ :=
  SumPayloadProofs.mrun_of_validAt hpure h ρ

/-- Product-calling terms agreeing in some choice model at every environment
are natively equal. -/
theorem branch_reflect {m : Nat} {Γ : BoundCtx (Ty α) m} {t u : Tm Empty Φ m} {D : Ty α}
    (d : Derivation Φ Γ₀ Γ t D) (e : Derivation Φ Γ₀ Γ u D)
    (ht : ProdCalls (α := α) pe t) (hu : ProdCalls (α := α) pe u)
    (h : ∀ ρ : BoundEnv (CVal α Φ) Γ, ∃ ch : Choice α Φ,
      mrun (choiceModel pe ch) d ρ = mrun (choiceModel pe ch) e ρ) :
    AbortEquiv pe Γ₀ Γ t u D :=
  SumPayloadProofs.branch_reflect d e ht hu h

variable {n : Nat} {Δ : BoundCtx (Ty α) n} {f : Φ}

/-- A let-bound declared-pure query with a non-product result, followed by
product-calling continuations. -/
theorem letQuery_iff {T D : Ty α} {k k' : Tm Empty Φ (n + 1)}
    (hps : PureSum (α := α) (Φ := Φ) pe) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = T) (hT : ¬ ProdTy T)
    (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    (dk : Derivation Φ Γ₀ (Δ.snoc T) k D) (dk' : Derivation Φ Γ₀ (Δ.snoc T) k' D)
    (hk : ProdCalls (α := α) pe k) (hk' : ProdCalls (α := α) pe k') :
    AbortEquiv pe Γ₀ Δ (.let₁ (.op f arg.term) k) (.let₁ (.op f arg.term) k') D ↔
      ValidAt pe (.let₁ (opDerivation htrg arg.derivation) dk)
        (.let₁ (opDerivation htrg arg.derivation) dk') :=
  SumPayloadProofs.letQuery_iff hps hf htrg hT arg dk dk' hk hk'

/-- A case on a declared-pure sum query, with product-calling branches over
arbitrary payload types. -/
theorem sumCase_iff {A B C : Ty α} {l l' r r' : Tm Empty Φ (n + 1)}
    (hps : PureSum (α := α) (Φ := Φ) pe) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    (dl : Derivation Φ Γ₀ (Δ.snoc A) l C) (dl' : Derivation Φ Γ₀ (Δ.snoc A) l' C)
    (dr : Derivation Φ Γ₀ (Δ.snoc B) r C) (dr' : Derivation Φ Γ₀ (Δ.snoc B) r' C)
    (hl : ProdCalls (α := α) pe l) (hl' : ProdCalls (α := α) pe l')
    (hr : ProdCalls (α := α) pe r) (hr' : ProdCalls (α := α) pe r') :
    AbortEquiv pe Γ₀ Δ (.case (.op f arg.term) l r) (.case (.op f arg.term) l' r') C ↔
      ValidAt pe (.case (opDerivation htrg arg.derivation) dl dr)
        (.case (opDerivation htrg arg.derivation) dl' dr') :=
  SumPayloadProofs.sumCase_iff hps hf htrg arg dl dl' dr dr' hl hl' hr hr'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload
