module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Instances.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Open

/-! # Specializing captures commutes with compilation; the open converse

**Compiler commutation** (exact, syntactic). For any substitution `σ` of a
graph's captured variables, `graphTm_bsubst'` says that compiling the
specialized graph is the same as substituting the compiled graph. It is
built from three modular lemmas:
- emitters: `flatTm_bsubst'`, substitution through compiled flat code and
  its label routing;
- block weakening and dispatch: `bsubst_dispatchG` and `bsubst_underIter`
  in the proof module, the substitution lifted under every dispatch slot;
- the outer loop: the entry case and `iter`.

**Per-valuation bridge** (`obs_specialize'`). For an enumeration valuation
`ρ` of the captures (constructor terms `valσ β ρ`), the specialized closed
graph's original flat runs have exactly the typed weak observations of the
original open graph's runs at `encEnv ρ`. The proof uses compiler
commutation, `irun_obs`, and LetIter `Derivation.denote_bsubst`.

**Open converse** (`Witness.regionValidity_iff_obs_open`). Let the graphs
have captures of enumeration types. Then their `.cfg` regions are
repair-valid (#7686) iff, for every total choice and every valuation of the
captures, their original flat runs have equal typed weak observations. The
following hypotheses survive specialization:
- **one-request blocks**: `oneRequestBlock` is preserved by
  operation-free substitution (`oneRequestBlock_bsubst`);
- **entry shape**: a jump to a block stays a jump to the same block;
- **fixed-value entry**: the argument is required to be operation-free in
  the open graph, so each closed instance runs to one value;
- **enumeration block parameters**: unchanged.

Each valuation is discharged by #7939's closed syntactic converse on the
specialized graph. #7965's `regionValidity_of_valuations` then concludes.

**Not claimed.**
- Non-enumeration captures.
- RTL tables with captures. #7950's lift uses `run_tree` with no captures;
  matched register stores (`run_tree`'s `inputs`) are not yet shown to give
  this valuation premise.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetIter.LocallyNameless renaming Tm → ITm
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

section Compile

universe u

variable {τ Φ : Type u} [TypeFormers τ] {blocks exits c c' : Nat}

/-- **Emitters**: compiled flat code commutes with substitution. -/
theorem flatTm_bsubst' {n m : Nat} (σ : Fin n → LetCase.LocallyNameless.Tm Empty Φ m) (f : Flat Φ (blocks + exits) n) :
    ITm.bsubst (fun i => Morphism.CaseIter.embed (σ i)) (flatTm f) = flatTm (f.bsubst σ) :=
  flatTm_bsubst σ f

omit [TypeFormers τ] in
/-- **Compiling a specialized graph is substituting the compiled graph.** -/
theorem graphTm_bsubst' (σ : Fin c → LetCase.LocallyNameless.Tm Empty Φ c') (g : FiniteCFG Φ blocks exits c)
    (R : Fin blocks → τ) :
    ITm.bsubst (fun i => Morphism.CaseIter.embed (σ i)) (graphTm g R) = graphTm (g.bsubst σ) R :=
  graphTm_bsubst σ g R

end Compile

section Syntax

variable {Φ : Type}

/-- Substituting operation-free terms keeps a term operation-free. -/
theorem opFree_bsubst' {n m : Nat} {σ : Fin n → LetCase.LocallyNameless.Tm Empty Φ m}
    (hσ : ∀ i, opFree (σ i) = true) (t : LetCase.LocallyNameless.Tm Empty Φ n) (h : opFree t = true) :
    opFree (t.bsubst σ) = true :=
  opFree_bsubst hσ t h

theorem opFree_upSub' {n m : Nat} {σ : Fin n → LetCase.LocallyNameless.Tm Empty Φ m}
    (hσ : ∀ i, opFree (σ i) = true) (i : Fin (n + 1)) : opFree (LetCase.LocallyNameless.Tm.upSub σ i) = true :=
  opFree_upSub hσ i

/-- Substituting operation-free terms keeps flat code operation-free. -/
theorem flat_opFree_bsubst' {labels n m : Nat} {σ : Fin n → LetCase.LocallyNameless.Tm Empty Φ m}
    (hσ : ∀ i, opFree (σ i) = true) (f : Flat Φ labels n) (h : Flat.opFree f = true) :
    Flat.opFree (f.bsubst σ) = true :=
  flat_opFree_bsubst hσ f h

/-- Specialization by operation-free terms keeps a one-request block one-request. -/
theorem oneRequestBlock_bsubst' {labels n m : Nat} {σ : Fin n → LetCase.LocallyNameless.Tm Empty Φ m}
    (hσ : ∀ i, opFree (σ i) = true) (f : Flat Φ labels n) (h : oneRequestBlock f = true) :
    oneRequestBlock (f.bsubst σ) = true :=
  oneRequestBlock_bsubst hσ f h

variable {α : Type} [HasTy Φ (Ty α)]

omit [HasTy Φ (Ty α)] in
/-- A valuation's constructor terms are operation-free. -/
theorem opFree_valσ {c : Nat} (β : BoundCtx (Ty α) c) (ρ : BoundEnv (CVal α Φ) β) (i : Fin c) :
    opFree (valσ β ρ i) = true :=
  opFree_valTm _ _

end Syntax

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} [DecidableEq α]
  {blocks blocks' exits c : Nat} {g : FiniteCFG Φ blocks exits c} {g' : FiniteCFG Φ blocks' exits c}
  {β : BoundCtx (Ty α) c} {R : Fin blocks → Ty α} {R' : Fin blocks' → Ty α} {D : Fin exits → Ty α}

local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

/-- **Per-valuation bridge.** -/
theorem obs_specialize' {ch : Choice α Φ} (htot : ChoiceTotal pe ch) (w : Witness g β R D)
    (hβ : ∀ i, IsEnum (β.get i)) (ρ : BoundEnv (CVal α Φ) β) :
    obs (packedExitType (List.ofFn D))
        ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil))
          (g.bsubst (valσ β ρ)).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
      obs (packedExitType (List.ofFn D))
        ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  obs_specialize htot w hβ ρ

/-- **Open one-request converse for finite enumeration captures.** -/
theorem Witness.regionValidity_iff_obs_open (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    (hβ : ∀ i, IsEnum (β.get i)) (hR : ∀ j, IsEnum (R j)) (hR' : ∀ j, IsEnum (R' j))
    {i : Fin (blocks + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ c} (hentry : g.entry = .br i a)
    (hi : i.val < blocks) (hfa : opFree a = true)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a (R ⟨i.val, hi⟩))
    {i' : Fin (blocks' + exits)} {a' : LetCase.LocallyNameless.Tm Empty Φ c} (hentry' : g'.entry = .br i' a')
    (hi' : i'.val < blocks') (hfa' : opFree a' = true)
    (da' : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a' (R' ⟨i'.val, hi'⟩))
    (hblk : ∀ j, oneRequestBlock (g.block j) = true) (hblk' : ∀ j, oneRequestBlock (g'.block j) = true) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
        obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  Witness.regionValidity_iff_obs_open_proof hvis w w' hg hg' hβ hR hR' hentry hi hfa da hentry' hi' hfa' da'
    hblk hblk'

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
