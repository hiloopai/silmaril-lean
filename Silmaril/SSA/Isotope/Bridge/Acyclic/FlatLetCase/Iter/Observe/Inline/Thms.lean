module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reflect.Defs
public import Silmaril.SSA.Isotope.LetIter.Regroup.Chain.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline.Converse

/-! # Single-block flat graphs with a bounded chain of requests

**Fragment.** A closed one-block flat graph `chainGraph c a` whose block
inlines a typed chain of `k` segments (`SegChain`, `Defs`):
- each segment is a syntactic one-request block (`let₁ (op f x) k` with
  operation-free `x` and `k`, #7939);
- label `0` continues to the next segment, and the last segment continues
  to the loop head;
- the block runs up to `k` requests in straight line, and may exit after
  any of them.

Intermediate values pass between segments through one typed variable, the
continuation's argument. The block parameter, the intermediate types and
the exits are typed explicitly. For `k ≥ 2` the inlined block is not a
one-request block, so #7926/#7939 do not apply to it directly.

**Normalization (derivable).**
- `inline_equiv`: inlining at label `0` is natively (LetIter `Equiv`) a
  case on the segment's own result. The proof uses only commuting
  conversions (case of let, case of case, β for sums) and the
  empty-initial law.
- `chain_equiv`: the compiled packed dispatch over the inlined block is
  natively the batch of the segment phases. This is the #7913 batched
  phase chain (`SegChain.pchain`, `SegChain.q`), by induction on the
  chain.
- `chainGraph_equiv_batch`: the compiled graph is natively that batched
  loop. #7888's `Chain.regroup_equiv` then splits it into one request per
  step.

**Which hypotheses survive the transform.**
- *Typing*: `Body.inline0` and `SegChain.codeW` build the inlined block's
  witness, so `chainGraphW` types the graph.
- *One-request witnesses*: each segment's phase satisfies #7913's
  `PhaseOneStep`, and so does the last phase (`SegChain.steps'`). This
  needs a fully visible signature and an inhabited packed exit type, which
  supplies a fallback result for off-generator events.
- *Enumeration*: enumeration intermediates give enumeration phase states
  (`SegChain.pchain_enum'`).
- *Not preserved*: the inlined block is not a one-request block. The
  regression checks this by evaluation (`two_not_oneRequest`).

**Simulation vs derivable equivalence.** Observational converses transfer
only along *derivable* equivalence. Equal observations of a graph and a
normal form (a semantic simulation) give no `AbortEquiv` between them.
That would need completeness for the graph itself, which is the goal.
Here `chainGraph_equiv_batch` is a LetIter derivation, so `AbortEquiv`
moves across it in both directions. Observations move by soundness.

**Converses.**
- `chainGraph_regionValidity_iff_obs`: compare two such graphs, with
  enumeration head parameters and intermediates, entries running to fixed
  values, a fully visible signature and an inhabited exit packet. Their
  compiled `.cfg` regions are repaired-valid iff their flat runs have
  equal typed weak observations under every total choice. No maps are
  supplied, and the chains may differ in length.
- `oneRequest_chainGraph_regionValidity_iff_obs`: the same iff between a
  syntactic one-request-block graph (#7939), with any number of blocks,
  and a single-block chain.

**Excluded.**
- Multi-block graphs whose blocks issue several requests.
- Phases that hand over more than one variable.
- Silent or divergent blocks, and silent-block elimination.
- Mixed pure signatures.
- Non-enumeration states.
- Captures.
- Native RTL validity or refinement.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless.Regroup (pl)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {exits : Nat} {D : Fin exits → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

/-- **Inlining is a case on the segment's result**, natively. -/
theorem inline_equiv' {M Y : Ty α} {Kf : Flat Φ (1 + exits) 1}
    (hK : LetIter.LocallyNameless.HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc M)
      (flatTm (blocks := 1) Kf) (Silmaril.coprod PB Y))
    {m : Nat} {γ : BoundCtx (Ty α) m} {f : Flat Φ (1 + exits) m} (w : Body Φ (append ![M] D) γ f) :
    LetIter.LocallyNameless.Equiv pe Γ₀ γ (flatTm (blocks := 1) (Flat.inline0 Kf f))
      (.case (flatTm (blocks := 1) f) (.inl (.bv 0)) (pl (.bv 0) (phaseTm (flatTm (blocks := 1) Kf))))
      (Silmaril.coprod PB Y) :=
  inline_equiv hK w

variable {S S' : Ty α}

/-- **The inlined chain is its batched phase chain**, natively. -/
theorem chain_equiv' {A : Ty α} (c : SegChain Φ D S A) :
    LetIter.LocallyNameless.Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (packedExitType [A]))
      (phaseTm (flatTm (blocks := 1) c.code)) ((c.pchain.toChain c.q).batch (.bv 0)) (flatTy ![S] D) :=
  chain_equiv c

/-- **The compiled one-block graph is the batched phase chain**, natively. -/
theorem chainGraph_equiv_batch' (c : SegChain Φ D S S) {a : LTm 0} (da : LDer BoundCtx.nil a S) :
    LetIter.LocallyNameless.Equiv pe Γ₀ BoundCtx.nil (graphTm (chainGraph c a) ![S])
      (.iter (Morphism.CaseIter.embed (injL 0 a)) ((c.pchain.toChain c.q).batch (.bv 0))) PB :=
  chainGraph_equiv_batch c da

/-- **The one-request witnesses survive the split.** -/
theorem SegChain.steps' (hvis : ∀ f : Φ, ¬ IsPure pe f) (hD : Nonempty (CVal α Φ PB)) {A : Ty α}
    (c : SegChain Φ D S A) (h : c.OneRequest) : c.pchain.Steps pe ∧ PhaseOneStep pe c.qD :=
  SegChain.steps hvis hD c h

omit [HasEff Φ ε] in
/-- **Enumeration survives the split.** -/
theorem SegChain.pchain_enum' {A : Ty α} (c : SegChain Φ D S A) (h : c.Enum) : c.pchain.Enum :=
  SegChain.pchain_enum c h

variable [DecidableEq α]

/-- **Observational converse for single-block request chains.** -/
theorem chainGraph_regionValidity_iff_obs (hvis : ∀ f : Φ, ¬ IsPure pe f) (hD : Nonempty (CVal α Φ PB))
    (c : SegChain Φ D S S) (c' : SegChain Φ D S' S') (hS : IsEnum S) (hS' : IsEnum S')
    (hE : c.Enum) (hE' : c'.Enum) (hone : c.OneRequest) (hone' : c'.OneRequest)
    {a a' : LTm 0} (da : LDer BoundCtx.nil a S) (da' : LDer BoundCtx.nil a' S')
    {v : CVal α Φ S} {v' : CVal α Φ S'}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v) (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure v')
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList (chainGraph c a).erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList (chainGraph c' a').erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) (chainGraph c a).erase
          >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil))
          (chainGraph c' a').erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  chainGraph_regionValidity_iff_obs_proof hvis hD c c' hS hS' hE hE' hone hone' da da' ha ha' hg hg'

/-- **A one-request-block graph against a single-block request chain.** -/
theorem oneRequest_chainGraph_regionValidity_iff_obs (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (hD : Nonempty (CVal α Φ PB)) {blocks : Nat} {R : Fin blocks → Ty α} {g : FiniteCFG Φ blocks exits 0}
    (w : Witness g BoundCtx.nil R D) (hR : ∀ j, IsEnum (R j)) (hblk : ∀ j, oneRequestBlock (g.block j) = true)
    {i : Fin (blocks + exits)} {b : LTm 0} (hentry : g.entry = .br i b) (hi : i.val < blocks)
    (db : LDer BoundCtx.nil b (R ⟨i.val, hi⟩)) {u : CVal α Φ (R ⟨i.val, hi⟩)}
    (hb : ∀ ch, mrun (choiceModel pe ch) db env₀ = pure u)
    (c : SegChain Φ D S S) (hS : IsEnum S) (hE : c.Enum) (hone : c.OneRequest)
    {a : LTm 0} (da : LDer BoundCtx.nil a S) {v : CVal α Φ S} (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList (chainGraph c a).erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase
          >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil))
          (chainGraph c a).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  oneRequest_chainGraph_regionValidity_iff_obs_proof hvis hD w hR hblk hentry hi db hb c hS hE hone da ha hg hg'

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
