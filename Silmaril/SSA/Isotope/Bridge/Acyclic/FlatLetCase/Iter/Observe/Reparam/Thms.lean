module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Prefix.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Instances.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Open
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Packet

/-! # Finite parameter normalization: rows reparameterized along retractions

**Reparameterization** (`reparam_equiv'`). Take operation-free terms with:
- `enc k : R k ⊢ R₂ k` and `dec k : R₂ k ⊢ R k`;
- a derivable retraction, `let x := enc k p; dec k x ≡ p`.

Then the graph is LetIter `Equiv` to `g.reparam enc dec`. There, row `k`
takes an `R₂ k` parameter and decodes it, and every jump into row `k` encodes
its operand once. Exits keep their ordinals and payloads. Only the retraction
direction is needed; `enc ∘ dec` is never compared.

The proof is uniformity along the pure state map that encodes each row's
payload. Its plumbing is #8186's state expansion with the state map
abstracted row by row (`graph_uniform`, in the proof module): every row
square follows from the post-composition lemma, the retraction and
`letBeta`.

**The one-register packet** (`packRet'`). The packet type
`unit × (T × unit)` (a `unit` argument with one register in the packet)
retracts onto `T`, by
- `enc p = let (u, q) := p; let (t, w) := q; t`;
- `dec t = ((), (t, ()))`.

The derivation uses `pairEta`, `unitEta`, commuting conversions and `letBeta`.
No product is read as a sum: a register of enumeration type `T` becomes an
enumeration parameter through this typed retraction.

**Prefixed one-request blocks.**
- `prefixOneRequest f`: operation-free `let₁`/`let₂` bindings, then
  `let₁ (op g x) k` with operation-free `x` and `k`.
- `Witness.block_phaseOneStep_prefix'`: such a block runs as one visible
  exchange (`PhaseOneStep`), so #7926's semantic converse applies.
- The property survives operation-free substitution
  (`prefixOneRequest_bsubst'`) and reparameterization
  (`prefixOneRequest_reparam_block'`). In particular, a decoded row is still
  prefixed one-request.

**The open converse** (`Witness.regionValidity_iff_obs_reparam`). Take two
typed flat graphs with:
- enumeration captures;
- prefixed one-request blocks;
- entries that jump to a block with an operation-free argument;
- row retractions onto enumeration types.

Then repaired region validity holds iff, under every total choice and every
capture valuation, the typed weak observations of their region runs are
equal. For each valuation, the specialized graph is reparameterized, its entry
argument is encoded directly, and the converse is applied with prefixed
blocks.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

section Syntax

variable {Φ : Type}

theorem prefixOneRequest_bsubst' {labels n m : Nat} {σ : Fin n → LetCase.LocallyNameless.Tm Empty Φ m}
    (hσ : ∀ i, opFree (σ i) = true) (f : Flat Φ labels n) (h : prefixOneRequest f = true) :
    prefixOneRequest (f.bsubst σ) = true :=
  prefixOneRequest_bsubst hσ f h

theorem prefixOneRequest_reparam' {n exits m : Nat} (enc : Fin n → LetCase.LocallyNameless.Tm Empty Φ 1)
    (henc : ∀ k, opFree (enc k) = true) (f : Flat Φ (n + exits) m) (h : prefixOneRequest f = true) :
    prefixOneRequest (f.reparam enc) = true :=
  prefixOneRequest_reparam enc henc f h

/-- **Every reparameterized row is a prefixed one-request block.** -/
theorem prefixOneRequest_reparam_block' {n exits : Nat} (g : FiniteCFG Φ n exits 0)
    (enc dec : Fin n → LetCase.LocallyNameless.Tm Empty Φ 1) (henc : ∀ k, opFree (enc k) = true)
    (hdec : ∀ k, opFree (dec k) = true) (hpre : ∀ k, prefixOneRequest (g.block k) = true) (k : Fin n) :
    prefixOneRequest ((g.reparam enc dec).block k) = true :=
  prefixOneRequest_reparam_block g enc dec henc hdec hpre k

end Syntax

/-- **A prefixed one-request block satisfies the per-block witness.** -/
theorem Witness.block_phaseOneStep_prefix' (hvis : ∀ f : Φ, ¬ IsPure pe f) {blocks exits : Nat}
    {R : Fin blocks → Ty α} {D : Fin exits → Ty α} {g : FiniteCFG Φ blocks exits 0}
    (w : Witness g BoundCtx.nil R D) (j : Fin blocks) (h : prefixOneRequest (g.block j) = true) :
    PhaseOneStep pe (w.block j).letD :=
  w.block_phaseOneStep_prefix hvis j h

section Reparam

variable {n exits : Nat} {D : Fin exits → Ty α} {R R₂ : Fin n → Ty α} {g : FiniteCFG Φ n exits 0}

/-- **Reparameterizing every row along a retraction is a derivable
equivalence.** -/
theorem reparam_equiv' (enc dec : Fin n → LTm 1)
    (encD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (enc k) (R₂ k))
    (decD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R₂ k)) (dec k) (R k))
    (hret : ∀ k, Equiv pe (Ctx.nil : Ctx Empty (Ty α)) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (Morphism.CaseIter.embed (.let₁ (enc k) (atTop (dec k)))) (.bv 0) (R k))
    (w : Witness g BoundCtx.nil R D) (henc : ∀ k, opFree (enc k) = true) :
    Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R) (graphTm (g.reparam enc dec) R₂)
      (packedExitType (List.ofFn D)) :=
  reparam_equiv enc dec encD decD hret w henc

/-- **The one-register packet retracts onto its register.** -/
theorem packRet' (T : Ty α) :
    Equiv pe (Ctx.nil : Ctx Empty (Ty α)) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (packTy T))
      (Morphism.CaseIter.embed (.let₁ (packEnc : LTm 1) (atTop packDec))) (.bv 0) (packTy T) :=
  packRet T

end Reparam

section Open

variable [DecidableEq α] {n n' exits c : Nat} {D : Fin exits → Ty α} {β : BoundCtx (Ty α) c}
  {R R₂ : Fin n → Ty α} {R' R₂' : Fin n' → Ty α} {g : FiniteCFG Φ n exits c} {g' : FiniteCFG Φ n' exits c}

/-- **The open converse after reparameterization.** -/
theorem Witness.regionValidity_iff_obs_reparam (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    (hβ : ∀ i, IsEnum (β.get i)) (hR₂ : ∀ j, IsEnum (R₂ j)) (hR₂' : ∀ j, IsEnum (R₂' j))
    (enc dec : Fin n → LTm 1)
    (encD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (enc k) (R₂ k))
    (decD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R₂ k)) (dec k) (R k))
    (hret : ∀ k, Equiv pe (Ctx.nil : Ctx Empty (Ty α)) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (Morphism.CaseIter.embed (.let₁ (enc k) (atTop (dec k)))) (.bv 0) (R k))
    (henc : ∀ k, opFree (enc k) = true) (hdec : ∀ k, opFree (dec k) = true)
    (enc' dec' : Fin n' → LTm 1)
    (encD' : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R' k)) (enc' k) (R₂' k))
    (decD' : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R₂' k)) (dec' k) (R' k))
    (hret' : ∀ k, Equiv pe (Ctx.nil : Ctx Empty (Ty α)) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R' k))
      (Morphism.CaseIter.embed (.let₁ (enc' k) (atTop (dec' k)))) (.bv 0) (R' k))
    (henc' : ∀ k, opFree (enc' k) = true) (hdec' : ∀ k, opFree (dec' k) = true)
    (hpre : ∀ j, prefixOneRequest (g.block j) = true) (hpre' : ∀ j, prefixOneRequest (g'.block j) = true)
    {i : Fin (n + exits)} {a : LTm c} (hentry : g.entry = .br i a) (hi : i.val < n) (hfa : opFree a = true)
    (da : LDer β a (R ⟨i.val, hi⟩))
    {i' : Fin (n' + exits)} {a' : LTm c} (hentry' : g'.entry = .br i' a') (hi' : i'.val < n')
    (hfa' : opFree a' = true) (da' : LDer β a' (R' ⟨i'.val, hi'⟩)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      obs (packedExitType (List.ofFn D)) ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) =
        obs (packedExitType (List.ofFn D)) ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) :=
  Witness.regionValidity_iff_obs_reparam_proof enc dec encD decD hvis w w' hg hg' hβ hR₂ hR₂' hret henc hdec
    enc' dec' encD' decD' hret' henc' hdec' hpre hpre' hentry hi hfa da hentry' hi' hfa' da'

end Open

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
