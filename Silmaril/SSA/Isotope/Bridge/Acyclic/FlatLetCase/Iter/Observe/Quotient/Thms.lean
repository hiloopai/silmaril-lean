module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Invert.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reflect.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient

/-! # Observed quotients constructed from whole-run equality

**Fragment.** All of the following assumptions are explicit:
- the signature is fully visible: no declared-pure primitives at `pe`, so
  every primitive call is a visible request;
- programs are closed (no captured variables);
- loop states range over enumeration types (`IsEnum`: `unit`, sums,
  `empty`);
- each loop body is loop-free LetCase code that makes exactly one visible
  request per step, then continues purely. This is stated semantically:
  its run is `oneStep req K` in every choice model;
- start terms denote fixed state values.

Exit values may be of any type.

**Theorem** (`iter_abortEquiv_of_obsRuns_oneStep`). Two such loops with
equal raw observations (`ObsRuns`) are LetIter `AbortEquiv`. The state maps
and the common dispatcher are constructed, not supplied:
- the two loops are combined into one loop on `S + S'` (`reqC`, `contC`).
  Each loop is that combined loop started in its own summand
  (`LawfulElgotMonad.uniformity`);
- states with equal combined outcomes form classes, and `repC` picks a
  canonical representative of each class;
- the state maps are `s ↦ repC (inl s)` and `s ↦ repC (inr s)`, realized
  as pure case trees (`realize`);
- the dispatcher runs the matching body on the combined state, then
  replaces the next state by its representative (`dispQ`);
- the uniformity squares hold observationally because a step followed by
  representatives does not depend on the representative chosen. This
  follows from `oneStep_inversion`. The squares then reflect through the
  certified fragment, and `iter_abortEquiv_of_obsQuotient` derives the loop
  equation;
- the start premise is exactly the whole-run hypothesis.

`abortEquiv_iff_obsRuns_oneStep`: with soundness (#7708), in this
fragment, `AbortEquiv` holds exactly when `ObsRuns` does.

Out of scope:
- regrouped steps (more than one request per step, or silent steps);
- pure tests and other declared-pure primitives;
- captured variables;
- non-enumeration states;
- broader reflection.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CCall CEvent Choice choiceModel mrun)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open Silmaril.Isotope.Semantics (BoundEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

/-- The realized case tree computes its function. -/
theorem mrun_realize (M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ)) {n : Nat}
    {β : BoundCtx (Ty α) n} (X : Ty α) (hX : IsEnum X) (A : Ty α) (h : IsEnum A) (f : CVal α Φ A → CVal α Φ X)
    (ρ : BoundEnv (CVal α Φ) β) (v : CVal α Φ A) :
    mrun M (realizeD X hX A h f) (ρ.snoc v) = pure (f v) :=
  mrun_realizeD M X hX A h f ρ v

omit [HasTy Φ (Ty α)] in
theorem realize_isPure {n : Nat} (X A : Ty α) (f : CVal α Φ A → CVal α Φ X) :
    LetCase.LocallyNameless.Pure pe (realize (n := n) X A f) :=
  realize_pure X A f

/-- A one-request loop runs as the Elgot iteration of its step. -/
theorem irun_iter_oneStep' {B T : Ty α} {a : LTm 0} {bT : LTm 1} (da : LDer BoundCtx.nil a T)
    (dbT : LDer (BoundCtx.nil.snoc T) bT (.coprod B T)) {reqT : CVal α Φ T → CCall α Φ}
    {KT : CVal α Φ T → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ T} {ch : Choice α Φ} {t₀ : CVal α Φ T}
    (ha : mrun (choiceModel pe ch) da env₀ = pure t₀)
    (hb : ∀ s, mrun (choiceModel pe ch) dbT (env₀.snoc s) = oneStep reqT KT s) :
    irun (choiceModel pe ch) (IDer.iter (Morphism.CaseIter.derivation da) (Morphism.CaseIter.derivation dbT)) env₀ =
      Silmaril.Elgot.iter (oneStep reqT KT) t₀ :=
  irun_iter_oneStep da dbT ha hb

variable [DecidableEq α] {S S' B : Ty α} {b b' : LetCase.LocallyNameless.Tm Empty Φ 1}
  {req : CVal α Φ S → CCall α Φ} {K : CVal α Φ S → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ S}
  {req' : CVal α Φ S' → CCall α Φ} {K' : CVal α Φ S' → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ S'}

/-- **Reflection by a constructed quotient.** -/
theorem iter_abortEquiv_of_obsRuns_oneStep (hvis : ∀ f : Φ, ¬ IsPure pe f) (hS : IsEnum S) (hS' : IsEnum S')
    {a a' : LTm 0} (da : LDer BoundCtx.nil a S) (da' : LDer BoundCtx.nil a' S')
    (db : LDer (BoundCtx.nil.snoc S) b (.coprod B S)) (db' : LDer (BoundCtx.nil.snoc S') b' (.coprod B S'))
    {s₀ : CVal α Φ S} {s₀' : CVal α Φ S'}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure s₀) (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure s₀')
    (hb : ∀ ch s, mrun (choiceModel pe ch) db (env₀.snoc s) = oneStep req K s)
    (hb' : ∀ ch s, mrun (choiceModel pe ch) db' (env₀.snoc s) = oneStep req' K' s)
    (h : ObsRuns pe BoundCtx.nil (.iter (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed b))
      (.iter (Morphism.CaseIter.embed a') (Morphism.CaseIter.embed b')) B) :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (.iter (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed b))
      (.iter (Morphism.CaseIter.embed a') (Morphism.CaseIter.embed b')) B :=
  iter_abortEquiv_of_obsRuns_oneStep_proof hvis hS hS' da da' db db' ha ha' hb hb' h

/-- In the fragment, `AbortEquiv` is exactly equality of raw observations. -/
theorem abortEquiv_iff_obsRuns_oneStep (hvis : ∀ f : Φ, ¬ IsPure pe f) (hS : IsEnum S) (hS' : IsEnum S')
    {a a' : LTm 0} (da : LDer BoundCtx.nil a S) (da' : LDer BoundCtx.nil a' S')
    (db : LDer (BoundCtx.nil.snoc S) b (.coprod B S)) (db' : LDer (BoundCtx.nil.snoc S') b' (.coprod B S'))
    {s₀ : CVal α Φ S} {s₀' : CVal α Φ S'}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure s₀) (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure s₀')
    (hb : ∀ ch s, mrun (choiceModel pe ch) db (env₀.snoc s) = oneStep req K s)
    (hb' : ∀ ch s, mrun (choiceModel pe ch) db' (env₀.snoc s) = oneStep req' K' s) :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (.iter (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed b))
      (.iter (Morphism.CaseIter.embed a') (Morphism.CaseIter.embed b')) B ↔
    ObsRuns pe BoundCtx.nil (.iter (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed b))
      (.iter (Morphism.CaseIter.embed a') (Morphism.CaseIter.embed b')) B :=
  ⟨obsRuns_of_abortEquiv (IDer.iter (Morphism.CaseIter.derivation da) (Morphism.CaseIter.derivation db))
      (IDer.iter (Morphism.CaseIter.derivation da') (Morphism.CaseIter.derivation db')),
    iter_abortEquiv_of_obsRuns_oneStep hvis hS hS' da da' db db' ha ha' hb hb'⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
