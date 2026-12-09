module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Chain.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest

/-! # Native observational converse for one-request-block flat graphs

**Fragment.** The original typed flat graphs satisfy these conditions, all
stated explicitly:
- *Closed*: no captured variables (`FiniteCFG Φ blocks exits 0`, empty
  bound context).
- *Direct entry*: the entry jumps to a block, `g.entry = .br i a`, with
  `i < blocks`. Its argument has a typing `da` and runs to a fixed value in
  every choice model (`ha`).
- *Enumeration blocks*: every block parameter type is an enumeration type
  (`hR`). Exits may have any type.
- *One-request blocks* (the phase witness of #7913, per block): each
  block's compiled code `(w.block j).letD` makes, from every parameter
  value and in every choice model, one visible request. Then a pure
  continuation exits or jumps to a block (`PhaseOneStep`). Branching
  between blocks after the reply is arbitrary. Each block runs as a single
  exchange; silent blocks (no request) and blocks with two or more
  requests are excluded.
- *Visible signature*: no declared-pure primitives (`hvis`).

**Theorems.**
- `dispatchG_graph_succ` (any graph, any captures): the compiled dispatch
  loop under the entry case is the closed body under one binder. This is
  the `hbody` premise of `graphTm_equiv_iter`, which had previously been
  checked by computation for each concrete graph.
- `graphTm_equiv_loop`: the compiled graph is natively (LetIter `Equiv`)
  the loop `iter (injL i a) (graphBodyL g R)`. The loop is the embedding of
  explicit LetCase code with a derivation built from the graph's own typing
  witness (`graphBodyD w`).
- `Witness.regionValidity_iff_obs_oneRequest`: two such graphs have
  repaired-valid `.cfg` regions (`RepairedRegionValidity`, native region
  validity #7686) iff their original flat runs have equal typed weak
  observations (`RawChoice.obs` of `Interaction.region`) under every total
  choice. No state maps or dispatcher are supplied. Graphs of different
  sizes may be compared.
  - `→` is soundness (#7708).
  - `←`: the observations move to the compiled loops. The loop body's run
    is assembled from the per-block witnesses through the pure dispatch on
    the packed state's tag, and #7831's constructed quotient equates the
    loops.
- `graph_batched_abortEquiv_iff_obs`: such a graph is `AbortEquiv` to a
  batched phase-chain program (#7913) iff their typed weak observations
  agree.

**Relation to #7913.** The compiled loop of a flat graph already makes one
request per step, so no batched normalization of the graph is needed. #7913
normalizes the *batched program* side.

**Excluded.**
- Captured variables.
- Entries that branch or exit directly.
- Non-enumeration block parameters.
- Silent blocks or cycles, and multi-request blocks.
- Declared-pure primitives.
- RTL.

The per-block witness is semantic. A syntactic sufficient condition (a
block of the form `let₁ (op f x) k` with op-free `x` and `k`) is not proved
here.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

section Syntax

universe u

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ] {blocks exits c : Nat}

omit [TypeFormers τ] [HasTy Φ τ] in
/-- The compiled dispatch loop does not read the entry slot. -/
theorem dispatchG_graph_succ' (g : FiniteCFG Φ blocks exits c) (R : Fin blocks → τ) :
    dispatchG (List.ofFn R) (graphCode g R) 1 =
      LetIter.LocallyNameless.Tm.underBinder (dispatchG (List.ofFn R) (graphCode g R) 0) :=
  dispatchG_graph_succ g R

omit [TypeFormers τ] [HasTy Φ τ] in
/-- The compiled loop body is the embedding of its LetCase form. -/
theorem embed_graphBodyL' (g : FiniteCFG Φ blocks exits c) (R : Fin blocks → τ) :
    Morphism.CaseIter.embed (graphBodyL g R) = dispatchG (List.ofFn R) (graphCode g R) 0 :=
  embed_graphBodyL g R

end Syntax

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {blocks exits c : Nat}

local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

/-- **The compiled graph is its LetCase loop**, natively. -/
theorem graphTm_equiv_loop' {β : BoundCtx (Ty α) c} {g : FiniteCFG Φ blocks exits c} {R : Fin blocks → Ty α}
    {D : Fin exits → Ty α} (w : Witness g β R D) {i : Fin (blocks + exits)} {a : LTm c}
    (hentry : g.entry = .br i a) (hi : i.val < blocks) {A : Ty α} (hA : At (List.ofFn R) i.val A)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a A) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) β (graphTm g R)
      (.iter (Morphism.CaseIter.embed (injL i.val a)) (Morphism.CaseIter.embed (graphBodyL g R)))
      (packedExitType (List.ofFn D)) :=
  graphTm_equiv_loop w hentry hi hA da

variable [DecidableEq α] {blocks' : Nat} {R : Fin blocks → Ty α} {R' : Fin blocks' → Ty α} {D : Fin exits → Ty α}
  {g : FiniteCFG Φ blocks exits 0} {g' : FiniteCFG Φ blocks' exits 0}

/-- **Native observational converse for one-request-block flat graphs.** -/
theorem Witness.regionValidity_iff_obs_oneRequest (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g BoundCtx.nil R D) (w' : Witness g' BoundCtx.nil R' D)
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g'.erase (List.ofFn D))
    (hR : ∀ j, IsEnum (R j)) (hR' : ∀ j, IsEnum (R' j))
    {i : Fin (blocks + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < blocks)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    {i' : Fin (blocks' + exits)} {a' : LTm 0} (hentry' : g'.entry = .br i' a') (hi' : i'.val < blocks')
    (da' : LDer BoundCtx.nil a' (R' ⟨i'.val, hi'⟩)) {v' : CVal α Φ (R' ⟨i'.val, hi'⟩)}
    (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure v')
    (hblk : ∀ j, PhaseOneStep pe (w.block j).letD) (hblk' : ∀ j, PhaseOneStep pe (w'.block j).letD) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) =
        obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g'.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) :=
  Witness.regionValidity_iff_obs_oneRequest_proof hvis w w' hg hg' hR hR' hentry hi da ha hentry' hi' da' ha'
    hblk hblk'

/-- **A one-request-block graph against a batched phase-chain program.** -/
theorem graph_batched_abortEquiv_iff_obs (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g BoundCtx.nil R D) (hR : ∀ j, IsEnum (R j))
    {i : Fin (blocks + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < blocks)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    (hblk : ∀ j, PhaseOneStep pe (w.block j).letD)
    {S L : Ty α} (hS : IsEnum S) (pc : PChain α Φ (packedExitType (List.ofFn D)) S L) (hE : pc.Enum) {q : LTm 1}
    (dq : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc L) q (.coprod (packedExitType (List.ofFn D)) S))
    (hs : pc.Steps pe) (hq : PhaseOneStep pe dq)
    {b : LTm 0} (db : LDer BoundCtx.nil b S) {u : CVal α Φ S} (hb : ∀ ch, mrun (choiceModel pe ch) db env₀ = pure u) :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
        (.iter (Morphism.CaseIter.embed b) ((pc.toChain q).batch (.bv 0))) (packedExitType (List.ofFn D)) ↔
      ∀ ch, ChoiceTotal pe ch →
        obs (packedExitType (List.ofFn D))
            ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase >>= fun out =>
              pure (packedExitValue out.1 out.2) : RT)) =
          obs (packedExitType (List.ofFn D)) (runTm (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil))
            (.iter (Morphism.CaseIter.embed b) ((pc.toChain q).batch (.bv 0)))) :=
  graph_batched_abortEquiv_iff_obs_proof hvis w hR hentry hi da ha hblk hS pc hE dq hs hq db hb

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
