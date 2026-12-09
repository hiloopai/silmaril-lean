module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Graph

/-! # The observational converse with a canonical spin

**Audit.** #7930's inversion separates an exit from a continuation by the
pending first request that every one-request iteration exhibits. A spin
state has no such request, so that argument does not cover it as stated. In
the finite-history monad `CObs` the three behaviors are still distinct:
- a pending request `c` with no reply is the outcome `(error c, 1)`, with its
  generator and operand;
- an immediate return `b` is `(ok b, 1)`;
- silent divergence has no outcome at all (`iter_silent'`, from the least
  fixed point).

So divergence is never identified with a pending request, with a different
operand, or with an exit. The raw observations record exactly these
outcomes (#7735's `obsRuns_iff_irun`).

**Loops** (`oneStepS`). A state either makes one visible request then
continues purely, or is silent and moves to `stay x`. Silent states must
form a closed set (`SilentClosed`).
- `iter_silent'`: silent states have no outcome.
- `pending_mem_iff'`: `(error c, 1)` is an outcome exactly when the state
  requests `c`.
- `oneStepS_inversion'`: equal outcomes give equal request options. For a
  request, every typed reply gives the same exit, or continuation states
  with equal outcomes. A silent continuation is matched only by a silent
  one.
- `iter_abortEquiv_of_obsRuns_oneStepS`: #7930's constructed quotient
  extended to silent states. Representatives are chosen per observation
  class, and the silent states form one class, mapped to silent states. The
  uniformity squares are checked observationally and reflected through
  #7744's `iter_abortEquiv_of_obsQuotient`. The loop equation is derived by
  contextual uniformity, not by rewriting with equal runs.
- `abortEquiv_iff_obsRuns_oneStepS`: with soundness, `AbortEquiv` holds
  exactly when the raw observations agree.

**Graphs** (`SpinRows`). These are closed flat graphs with:
- enumeration row parameters;
- a direct entry;
- a fully visible signature;
- rows split by `silent`:
  - visible rows make one request per run;
  - silent rows are one jump, with an operation-free payload, to a silent
    row.

A classified graph with its dead rows dropped, such as #8156's `cycFinal`,
has this form, with one canonical spin `br spin ()`.
- `graphBody_oneStepS'`: the compiled loop body runs as `oneStepS` with a
  closed silent set. The silent states are the packed states of silent
  rows.
- `Witness.regionValidity_iff_obs_spin` (and `_syntactic`): native region
  validity holds iff the typed weak observations agree under every total
  choice.
- `Witness.region_pending_iff`: the region records the pending first
  request `c` exactly when the entry block's single run does.
  `Witness.not_regionValidity_of_pending` rejects a pair whose entry
  requests differ.
- `Witness.region_obs_silent`: a region entering a silent row observes
  nothing.
- `Witness.region_exit_one_iff`: the region records one exchange followed
  by an exit exactly when the entry block's run does. A branch to a silent
  row records no exit.

Not covered:
- silent transients (silent rows that leave the silent set);
- dead rows;
- non-enumeration states;
- captures;
- mixed signatures with declared-pure primitives;
- extracting the row classification from arbitrary source syntax;
- RTL.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CCall CEvent Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

section Loop

variable {α Φ : Type} [HasTy Φ (Ty α)] {B S : Type} {req : S → Option (CCall α Φ)}
  {K : S → CEvent α Φ → B ⊕ S} {stay : S → S}

/-- **Silent states diverge**: no return and no pending request. -/
theorem iter_silent' (hcl : SilentClosed req stay) {x : S} (hx : req x = none) :
    (Silmaril.Elgot.iter (oneStepS req K stay) x).outcomes = ∅ :=
  iter_silent hcl hx

/-- **The pending first request, with its operand.** -/
theorem pending_mem_iff' (hcl : SilentClosed req stay) (x : S) (c : CCall α Φ) :
    ((Except.error c, 1) : Except (CCall α Φ) B × FreeMonoid (CEvent α Φ)) ∈
        (Silmaril.Elgot.iter (oneStepS req K stay) x).outcomes ↔ req x = some c :=
  pending_mem_iff hcl x c

/-- **Inversion with silent states.** -/
theorem oneStepS_inversion' (hcl : SilentClosed req stay) {x x' : S}
    (h : (Silmaril.Elgot.iter (oneStepS req K stay) x).outcomes =
      (Silmaril.Elgot.iter (oneStepS req K stay) x').outcomes) :
    req x = req x' ∧ ∀ c, req x = some c → ∀ y : CVal α Φ (instrTrg (τ := Ty α) c.generator),
      (∃ b, K x ⟨_, c.argument, y⟩ = .inl b ∧ K x' ⟨_, c.argument, y⟩ = .inl b) ∨
        ∃ t t', K x ⟨_, c.argument, y⟩ = .inr t ∧ K x' ⟨_, c.argument, y⟩ = .inr t' ∧
          (Silmaril.Elgot.iter (oneStepS req K stay) t).outcomes =
            (Silmaril.Elgot.iter (oneStepS req K stay) t').outcomes :=
  oneStepS_inversion hcl h

/-- Outcomes of a request bound to a continuation. -/
theorem mem_pending_bind' {X : Type} (c : CCall α Φ)
    (k : CVal α Φ (instrTrg (τ := Ty α) c.generator) → CObs α Φ X)
    (r : Except (CCall α Φ) X) (w : FreeMonoid (CEvent α Φ)) :
    (r, w) ∈ (LetCase.Structural.Finite.Stop.PureAtom.pending c.generator c.argument >>= k).outcomes ↔
      (r = .error c ∧ w = 1) ∨
        ∃ y v, (r, v) ∈ (k y).outcomes ∧ w = FreeMonoid.of ⟨c.generator, c.argument, y⟩ * v :=
  mem_pending_bind c k r w

theorem of_eq_of_mul_iff' {E : Type} (e e' : E) (v : FreeMonoid E) :
    FreeMonoid.of e = FreeMonoid.of e' * v ↔ e = e' ∧ v = 1 :=
  of_eq_of_mul_iff e e' v

/-- **One exchange, then an exit**, observed exactly when one step makes it. -/
theorem exit_one_iff' (hcl : SilentClosed req stay) (x : S) (b : B) (e : CEvent α Φ) :
    ((Except.ok b, FreeMonoid.of e) : Except (CCall α Φ) B × FreeMonoid (CEvent α Φ)) ∈
        (Silmaril.Elgot.iter (oneStepS req K stay) x).outcomes ↔
      ((Except.ok (Sum.inl b), FreeMonoid.of e) : Except (CCall α Φ) (B ⊕ S) × FreeMonoid (CEvent α Φ)) ∈
        (oneStepS req K stay x).outcomes :=
  exit_one_iff hcl x b e

end Loop

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

/-- In a fully visible signature every primitive is a visible request. -/
theorem eval_visible' (hvis : ∀ f : Φ, ¬ IsPure pe f) (ch : Choice α Φ) (f : Φ)
    (x : CVal α Φ (instrSrc (τ := Ty α) f)) :
    (choiceModel pe ch).eval f x = LetCase.Structural.Finite.Stop.PureAtom.pending f x :=
  eval_visible hvis ch f x

local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

section Quotient

variable [DecidableEq α] {S S' B : Ty α} {b b' : LetCase.LocallyNameless.Tm Empty Φ 1}
  {req : CVal α Φ S → Option (CCall α Φ)} {K : CVal α Φ S → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ S}
  {stay : CVal α Φ S → CVal α Φ S}
  {req' : CVal α Φ S' → Option (CCall α Φ)} {K' : CVal α Φ S' → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ S'}
  {stay' : CVal α Φ S' → CVal α Φ S'}

/-- **Reflection by a constructed quotient, with silent states.** -/
theorem iter_abortEquiv_of_obsRuns_oneStepS (hvis : ∀ f : Φ, ¬ IsPure pe f) (hS : IsEnum S) (hS' : IsEnum S')
    {a a' : LTm 0} (da : LDer BoundCtx.nil a S) (da' : LDer BoundCtx.nil a' S')
    (db : LDer (BoundCtx.nil.snoc S) b (.coprod B S)) (db' : LDer (BoundCtx.nil.snoc S') b' (.coprod B S'))
    {s₀ : CVal α Φ S} {s₀' : CVal α Φ S'}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure s₀) (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure s₀')
    (hb : ∀ ch s, mrun (choiceModel pe ch) db (env₀.snoc s) = oneStepS req K stay s)
    (hb' : ∀ ch s, mrun (choiceModel pe ch) db' (env₀.snoc s) = oneStepS req' K' stay' s)
    (hcl : SilentClosed req stay) (hcl' : SilentClosed req' stay')
    (h : ObsRuns pe BoundCtx.nil (.iter (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed b))
      (.iter (Morphism.CaseIter.embed a') (Morphism.CaseIter.embed b')) B) :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (.iter (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed b))
      (.iter (Morphism.CaseIter.embed a') (Morphism.CaseIter.embed b')) B :=
  iter_abortEquiv_of_obsRuns_oneStepS_proof hvis hS hS' da da' db db' ha ha' hb hb' hcl hcl' h

/-- In the fragment with silent states, `AbortEquiv` is exactly equality of
raw observations. -/
theorem abortEquiv_iff_obsRuns_oneStepS (hvis : ∀ f : Φ, ¬ IsPure pe f) (hS : IsEnum S) (hS' : IsEnum S')
    {a a' : LTm 0} (da : LDer BoundCtx.nil a S) (da' : LDer BoundCtx.nil a' S')
    (db : LDer (BoundCtx.nil.snoc S) b (.coprod B S)) (db' : LDer (BoundCtx.nil.snoc S') b' (.coprod B S'))
    {s₀ : CVal α Φ S} {s₀' : CVal α Φ S'}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure s₀) (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure s₀')
    (hb : ∀ ch s, mrun (choiceModel pe ch) db (env₀.snoc s) = oneStepS req K stay s)
    (hb' : ∀ ch s, mrun (choiceModel pe ch) db' (env₀.snoc s) = oneStepS req' K' stay' s)
    (hcl : SilentClosed req stay) (hcl' : SilentClosed req' stay') :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (.iter (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed b))
      (.iter (Morphism.CaseIter.embed a') (Morphism.CaseIter.embed b')) B ↔
    ObsRuns pe BoundCtx.nil (.iter (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed b))
      (.iter (Morphism.CaseIter.embed a') (Morphism.CaseIter.embed b')) B :=
  ⟨obsRuns_of_abortEquiv
      (LetIter.LocallyNameless.Derivation.iter (Morphism.CaseIter.derivation da) (Morphism.CaseIter.derivation db))
      (LetIter.LocallyNameless.Derivation.iter (Morphism.CaseIter.derivation da') (Morphism.CaseIter.derivation db')),
    iter_abortEquiv_of_obsRuns_oneStepS hvis hS hS' da da' db db' ha ha' hb hb' hcl hcl'⟩

end Quotient

variable {blocks exits : Nat} {R : Fin blocks → Ty α} {D : Fin exits → Ty α} {g : FiniteCFG Φ blocks exits 0}

/-- **The compiled loop body with a closed silent set.** -/
theorem graphBody_oneStepS' (w : Witness g BoundCtx.nil R D) {silent : Fin blocks → Bool}
    (hS : SpinRows pe w silent) :
    ∃ (req : CVal α Φ (packedExitType (List.ofFn R)) → Option (CCall α Φ))
      (K : CVal α Φ (packedExitType (List.ofFn R)) → CEvent α Φ →
        CVal α Φ (packedExitType (List.ofFn D)) ⊕ CVal α Φ (packedExitType (List.ofFn R)))
      (stay : CVal α Φ (packedExitType (List.ofFn R)) → CVal α Φ (packedExitType (List.ofFn R))),
      SilentClosed req stay ∧
      ∀ ch s, mrun (choiceModel pe ch) (graphBodyD w) (env₀.snoc s) = oneStepS req K stay s :=
  graphBody_oneStepS w silent hS.visible hS.forward

theorem SpinRowsSyn.spinRows' (hvis : ∀ f : Φ, ¬ IsPure pe f) (w : Witness g BoundCtx.nil R D)
    {silent : Fin blocks → Bool} (h : SpinRowsSyn g silent) : SpinRows pe w silent :=
  h.spinRows hvis w

variable [DecidableEq α]

/-- **The pending first request, with its operand**, at the graph level. -/
theorem Witness.region_pending_iff {ch : Choice α Φ} (htot : ChoiceTotal pe ch)
    (w : Witness g BoundCtx.nil R D) {silent : Fin blocks → Bool} (hS : SpinRows pe w silent)
    {i : Fin (blocks + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < blocks)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v) (c : CCall α Φ) :
    ((Except.error c, 1) : Except (CCall α Φ) (CVal α Φ (packedExitType (List.ofFn D))) × FreeMonoid (CEvent α Φ)) ∈
        obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) ↔
      ((Except.error c, 1) : Except (CCall α Φ) (CVal α Φ (flatTy R D)) × FreeMonoid (CEvent α Φ)) ∈
        (mrun (choiceModel pe ch) (w.block ⟨i.val, hi⟩).letD (env₀.snoc v)).outcomes :=
  Witness.region_pending_iff_proof htot w hS hentry hi da ha c

/-- **One exchange, then an exit**, at the graph level: a branch to a silent
row records no exit. -/
theorem Witness.region_exit_one_iff {ch : Choice α Φ} (htot : ChoiceTotal pe ch)
    (w : Witness g BoundCtx.nil R D) {silent : Fin blocks → Bool} (hS : SpinRows pe w silent)
    {i : Fin (blocks + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < blocks)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v) (b : CVal α Φ (packedExitType (List.ofFn D)))
    (e : CEvent α Φ) :
    ((Except.ok b, FreeMonoid.of e) : Except (CCall α Φ) (CVal α Φ (packedExitType (List.ofFn D))) ×
        FreeMonoid (CEvent α Φ)) ∈
        obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) ↔
      ((Except.ok (Sum.inl b : CVal α Φ (flatTy R D)), FreeMonoid.of e) :
          Except (CCall α Φ) (CVal α Φ (flatTy R D)) × FreeMonoid (CEvent α Φ)) ∈
        (mrun (choiceModel pe ch) (w.block ⟨i.val, hi⟩).letD (env₀.snoc v)).outcomes :=
  Witness.region_exit_one_iff_proof htot w hS hentry hi da ha b e

/-- **Entering a silent row observes nothing.** -/
theorem Witness.region_obs_silent {ch : Choice α Φ} (htot : ChoiceTotal pe ch)
    (w : Witness g BoundCtx.nil R D) {silent : Fin blocks → Bool} (hS : SpinRows pe w silent)
    {i : Fin (blocks + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < blocks)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v) (hsil : silent ⟨i.val, hi⟩ = true) :
    obs (packedExitType (List.ofFn D))
        ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) = ∅ :=
  Witness.region_obs_silent_proof htot w hS hentry hi da ha hsil

variable {blocks' : Nat} {R' : Fin blocks' → Ty α} {g' : FiniteCFG Φ blocks' exits 0}

/-- **Native observational converse with a closed silent set.** -/
theorem Witness.regionValidity_iff_obs_spin (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g BoundCtx.nil R D) (w' : Witness g' BoundCtx.nil R' D)
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g'.erase (List.ofFn D))
    (hR : ∀ j, IsEnum (R j)) (hR' : ∀ j, IsEnum (R' j))
    {silent : Fin blocks → Bool} {silent' : Fin blocks' → Bool} (hS : SpinRows pe w silent)
    (hS' : SpinRows pe w' silent')
    {i : Fin (blocks + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < blocks)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    {i' : Fin (blocks' + exits)} {a' : LTm 0} (hentry' : g'.entry = .br i' a') (hi' : i'.val < blocks')
    (da' : LDer BoundCtx.nil a' (R' ⟨i'.val, hi'⟩)) {v' : CVal α Φ (R' ⟨i'.val, hi'⟩)}
    (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure v') :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) =
        obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g'.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) :=
  Witness.regionValidity_iff_obs_spin_proof hvis w w' hg hg' hR hR' hS hS' hentry hi da ha hentry' hi' da' ha'

/-- The converse for the syntactic form. -/
theorem Witness.regionValidity_iff_obs_spin_syntactic (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g BoundCtx.nil R D) (w' : Witness g' BoundCtx.nil R' D)
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g'.erase (List.ofFn D))
    (hR : ∀ j, IsEnum (R j)) (hR' : ∀ j, IsEnum (R' j))
    {silent : Fin blocks → Bool} {silent' : Fin blocks' → Bool} (hS : SpinRowsSyn g silent)
    (hS' : SpinRowsSyn g' silent')
    {i : Fin (blocks + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < blocks)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    {i' : Fin (blocks' + exits)} {a' : LTm 0} (hentry' : g'.entry = .br i' a') (hi' : i'.val < blocks')
    (da' : LDer BoundCtx.nil a' (R' ⟨i'.val, hi'⟩)) {v' : CVal α Φ (R' ⟨i'.val, hi'⟩)}
    (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure v') :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) =
        obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g'.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) :=
  Witness.regionValidity_iff_obs_spin_proof hvis w w' hg hg' hR hR' (hS.spinRows hvis w) (hS'.spinRows hvis w')
    hentry hi da ha hentry' hi' da' ha'

/-- **Rejection by the pending first request**: a pair whose entry blocks
differ on a pending request (generator and operand) is not valid. -/
theorem Witness.not_regionValidity_of_pending (w : Witness g BoundCtx.nil R D)
    (w' : Witness g' BoundCtx.nil R' D)
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g'.erase (List.ofFn D))
    {silent : Fin blocks → Bool} {silent' : Fin blocks' → Bool} (hS : SpinRows pe w silent)
    (hS' : SpinRows pe w' silent')
    {i : Fin (blocks + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < blocks)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    {i' : Fin (blocks' + exits)} {a' : LTm 0} (hentry' : g'.entry = .br i' a') (hi' : i'.val < blocks')
    (da' : LDer BoundCtx.nil a' (R' ⟨i'.val, hi'⟩)) {v' : CVal α Φ (R' ⟨i'.val, hi'⟩)}
    (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure v')
    {ch : Choice α Φ} (htot : ChoiceTotal pe ch) (c : CCall α Φ)
    (h₁ : ((Except.error c, 1) : Except (CCall α Φ) (CVal α Φ (flatTy R D)) × FreeMonoid (CEvent α Φ)) ∈
      (mrun (choiceModel pe ch) (w.block ⟨i.val, hi⟩).letD (env₀.snoc v)).outcomes)
    (h₂ : ((Except.error c, 1) : Except (CCall α Φ) (CVal α Φ (flatTy R' D)) × FreeMonoid (CEvent α Φ)) ∉
      (mrun (choiceModel pe ch) (w'.block ⟨i'.val, hi'⟩).letD (env₀.snoc v')).outcomes) :
    ¬ RepairedRegionValidity pe hg hg' :=
  Witness.not_regionValidity_of_pending_proof w w' hg hg' hS hS' hentry hi da ha hentry' hi' da' ha' htot c h₁ h₂

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
