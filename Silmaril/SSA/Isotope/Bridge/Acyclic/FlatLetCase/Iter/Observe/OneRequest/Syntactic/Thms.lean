module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic

/-! # The one-request converse for a syntactic class of flat graphs

#7926 assumed, for each block, the semantic witness `PhaseOneStep`: its
compiled code runs as one visible request, then a pure exit or jump. Here
that witness is discharged from the written syntax.

- `mrun_opFree`: an operation-free LetCase term runs purely, to one value
  that is the same in every instruction model.
- `Witness.block_phaseOneStep`: in a fully visible signature, a block
  `let₁ (op f x) k` with operation-free argument `x` and operation-free
  flat continuation `k` (`oneRequestBlock`, a boolean check) satisfies
  `PhaseOneStep`. Its request is `f` at the value of `x`, and its result is
  the pure value of `k` at the reply. The continuation is keyed by the
  completed event; events of other generators never occur in the run and
  map to a fixed fallback.
- `Witness.regionValidity_iff_obs_syntactic`: #7926's converse whose block
  hypothesis is the decidable `oneRequestBlock (g.block j) = true`.

The syntactic class consists of closed flat graphs that satisfy:
- the entry jumps to a block, with an argument that evaluates to a fixed
  value;
- every block parameter is an enumeration type;
- every block has the form `let₁ (op f x) k`, with no other primitive call
  in `x` or `k`; branching on the reply inside `k` is unrestricted;
- the signature has no declared-pure primitives.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

omit [HasEff Φ ε] in
/-- An operation-free term runs purely, to one value in every model. -/
theorem mrun_opFree' {n : Nat} {β : BoundCtx (Ty α) n} {t : LTm n} {A : Ty α} (d : LDer β t A)
    (h : opFree t = true) (ρ : BoundEnv (CVal α Φ) β) :
    ∃ v : CVal α Φ A, ∀ M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ), mrun M d ρ = pure v :=
  mrun_opFree d h ρ

variable {blocks exits : Nat} {R : Fin blocks → Ty α} {D : Fin exits → Ty α}

/-- **A syntactic one-request block satisfies the per-block witness.** -/
theorem Witness.block_phaseOneStep' (hvis : ∀ f : Φ, ¬ IsPure pe f) {g : FiniteCFG Φ blocks exits 0}
    (w : Witness g BoundCtx.nil R D) (j : Fin blocks) (h : oneRequestBlock (g.block j) = true) :
    PhaseOneStep pe (w.block j).letD :=
  w.block_phaseOneStep hvis j h

variable [DecidableEq α] {blocks' : Nat} {R' : Fin blocks' → Ty α}
  {g : FiniteCFG Φ blocks exits 0} {g' : FiniteCFG Φ blocks' exits 0}

/-- **Native observational converse for syntactic one-request-block graphs.** -/
theorem Witness.regionValidity_iff_obs_syntactic (hvis : ∀ f : Φ, ¬ IsPure pe f)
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
    (hblk : ∀ j, oneRequestBlock (g.block j) = true) (hblk' : ∀ j, oneRequestBlock (g'.block j) = true) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) =
        obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g'.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) :=
  Witness.regionValidity_iff_obs_oneRequest hvis w w' hg hg' hR hR' hentry hi da ha hentry' hi' da' ha'
    (fun j => w.block_phaseOneStep hvis j (hblk j)) (fun j => w'.block_phaseOneStep hvis j (hblk' j))

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
