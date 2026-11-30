module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Defs

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll

open Silmaril.Isotope.LambdaSSA
open _root_.Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Interaction.Typed (AtomValues typeModel EncodesEnv)
open Paper.WithCaseBind.BitQuery (signature Trace model)
open Paper.WithAdministrativeReturns.BitFragment.Recursive (Code Normal)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer bit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics (InstructionModel)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical (typeJ)

theorem entry_typed_proof : ValueBranches [Bit] entry (List.ofFn registers ++ Exits) :=
  .br (ℓ := 0) rfl (.var (i := 0) rfl)

theorem row_typed_proof {a : Poll} (p : Spelling a) :
    ValueBranches [Bit, Bit] (p.body.region id) (List.ofFn registers ++ Exits) :=
  p.body.region_typed id

theorem written_typed_proof {a : Poll} (p : Spelling a) : ValueBranches [Bit] p.written Exits :=
  .cfg registers entry_typed_proof (fun _ => row_typed_proof p)

theorem canonical_replay_proof {a : Poll} (p : Spelling a) :
    Eqv false [Bit] p.written a.canonical Exits := by
  refine .cfg registers (.refl entry_typed_proof.hasType) (fun _ => ?_)
  have h := p.body.normalize_eqv id
  rw [p.normalizes] at h
  exact ofAdministrativeReturns false h

local instance atomValues : AtomValues Empty := ⟨Atoms⟩

local instance : LetIter.ProofRelevant.Semantics.TypeModel.{0, 0} (Ty Empty) :=
  typeModel (κ := Empty)

noncomputable local instance : InstructionModel signature.Instr (Ty Empty) Bool Trace where
  denote := model.eval
  denotePure f h := False.elim (by cases f; cases h)
  denote_pure f h _ := False.elim (by cases f; cases h)

local notation "J" => typeJ (m := Trace)
local notation "T" => Semantics.Categorical.ofMonadicTypeModel (τ := Ty Empty)

private theorem compatible (f : signature.Instr) (x : value (instrSrc f)) :
    raw f (Isotope.Semantics.encodeValue Atoms _ x) =
      (model.eval f x >>= fun y => pure (Isotope.Semantics.encodeValue Atoms _ y)) := by
  cases f
  rcases x with x | x <;> cases x <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem observe_eq_of_valid_proof {r s : Region signature.Instr}
    {hr : HasType [Bit] r Exits} {hs : HasType [Bit] s Exits} (h : Valid hr hs) (g : Bool) :
    observe r g = observe s g := by
  let typed := Semantics.Categorical.ofMonadicInstructionModel
    (τ := Ty Empty) (Φ := signature.Instr) (ε := Bool) (m := Trace)
  let coherent := Semantics.Erasure.regionTypingCoherent (m := Trace) raw failure failure compatible
  let env : Env (Sigma Atoms) := extend (fun _ => .unit) (encodeBit (bit g))
  let input : Semantics.Monadic.Env [Bit] := (PUnit.unit, bit g)
  have encodes : EncodesEnv input env := by
    intro i A hi
    cases i with
    | zero => cases Option.some.inj hi; rfl
    | succ i => simp [At] at hi
  have den := h J T (fun _ _ => ⟨rfl, rfl⟩)
  rw [observe, observe, ← Semantics.Erasure.denoteRegion_encoded raw failure failure compatible
    hr input env encodes, ← Semantics.Erasure.denoteRegion_encoded raw failure failure compatible
    hs input env encodes, den]

theorem observe_eq_of_eqv_proof {r s : Region signature.Instr}
    (h : Eqv false [Bit] r s Exits) (g : Bool) :
    observe r g = observe s g :=
  observe_eq_of_valid_proof (valid_of_eqv false h h.typed.1 h.typed.2) g

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll
