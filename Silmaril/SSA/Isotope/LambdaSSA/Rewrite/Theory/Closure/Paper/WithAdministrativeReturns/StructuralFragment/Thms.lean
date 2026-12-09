module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.StructuralFragment.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Roundtrip.CfgEta.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.StructuralFragment.Reflection
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.StructuralFragment.Normalization

/-! # Reflection through a checked structural normal form -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.StructuralFragment

open Acyclic (Code)
open LetCase.Structural.Finite (Types StructuralContext)
open LetCase.Structural.Reply (run)
open scoped LetCase.Structural.Finite LetSeq.StraightLine.Structural

section Syntax

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ] {Γ : VCtx τ} {L : LCtx τ}

theorem BlockFree.typed (p : BlockFree (Φ := Φ) L Γ) (normalize : Bool) :
    ValueBranches Γ (p.region normalize) L :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.StructuralFragment.blockFree_typed p normalize

/-- Remove unused Unit prefixes under exact unary lets, product lets and
both case arms, preserving the original captures and ordered exits. -/
theorem BlockFree.replay [HasEff Φ Bool] (p : BlockFree (Φ := Φ) L Γ) :
    Eqv false Γ (p.region false) (p.region true) L :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.StructuralFragment.blockFree_replay p

theorem BlockFree.packed_outward (p : BlockFree (Φ := Φ) L Γ) (normalize : Bool) :
    Acyclic.Native.Outward 0 (p.region normalize).packExits :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.StructuralFragment.blockFree_packed_outward
    p normalize

end Syntax

@[expose] def BlockFree.packed {Φ : Type} [LetCase.Structural.Finite.Signature Φ] {X : Types}
    {L : LCtx Types} (p : BlockFree (Φ := Φ) L [X]) (normalize : Bool) : Packed Φ X (packedExitType L) :=
  ⟨(p.region normalize).packExits, (p.typed normalize).packExits, p.packed_outward normalize⟩

@[expose] def BlockFree.normalization {Φ : Type} [LetCase.Structural.Finite.Signature Φ] {X : Types}
    {L : LCtx Types} (p : BlockFree (Φ := Φ) L [X]) : Normalization (p.packed false) where
  emitted := p.packed true
  replay := .lsubstPost p.replay (p.typed false) (p.typed true)
    (fun _ _ hi => (packExits_valueFamily [X] L hi).hasType)

variable {Φ : Type} [LetCase.Structural.Finite.Signature Φ] {X A : Types} {p q : Packed Φ X A}

theorem Packed.valid_of_arrow (h : p.arrow = q.arrow) : p.endpoint.Valid q.endpoint :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.StructuralFragment.valid_of_arrow h

/-- Separate the common compiler and quotient argument from a grammar's
proof that its chosen model recovers the needed native equations. -/
theorem Packed.arrow_eq_iff_compiled (input : StructuralContext (.snoc .nil X)) (p q : Packed Φ X A)
    (reflect : p.endpoint.Valid q.endpoint → p.arrow = q.arrow) :
    p.arrow = q.arrow ↔ p.CompiledEq q :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.StructuralFragment.arrow_eq_iff_compiled
    input p q reflect

/-- Observe exact compiler witnesses, without referring to a particular
choice made by the compiler's outward-region recognizer. -/
theorem Packed.run_of_valid_at_code (valid : p.endpoint.Valid q.endpoint)
    (c d : Code Φ (.snoc .nil X) A) (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region) :
    ∀ ρ, run c.toLetCase.2 ρ = run d.toLetCase.2 ρ :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.StructuralFragment.run_of_valid_at_code
    valid c d hc hd

theorem Packed.trace_eq_of_arrow (h : p.arrow = q.arrow) : ∀ ρ, p.trace ρ = q.trace ρ :=
  Packed.run_of_valid_at_code (Packed.valid_of_arrow h) _ _ p.endpoint.code_exact q.endpoint.code_exact

theorem Normalization.arrow_eq (n : Normalization p) : p.arrow = n.emitted.arrow :=
  (Extension.Singleton.ofRegion_eq_iff (Step false) p.typed n.emitted.typed).2 n.replay

/-- Observe a written source through the exact code of its emitted form.
The transport is the soundness of its typed normalization certificate. -/
theorem Normalization.trace_at_code (n : Normalization p) (c : Code Φ (.snoc .nil X) A)
    (hc : c.toSSA 0 = n.emitted.region) :
    ∀ ρ, p.trace ρ = run c.toLetCase.2 ρ :=
  Packed.run_of_valid_at_code (Packed.valid_of_arrow n.arrow_eq) p.endpoint.code c p.endpoint.code_exact hc

/-- Given checked native normalization of the two written representatives,
only the emitted fragment needs a trace readback theorem. It is enough
that equal runs determine a common executable key and that equal keys
give a native equation at the emitted arrows. -/
theorem Normalization.arrow_eq_iff_compiled {Key : Type}
    (input : StructuralContext (.snoc .nil X)) (np : Normalization p) (nq : Normalization q)
    (c d : Code Φ (.snoc .nil X) A) (hc : c.toSSA 0 = np.emitted.region)
    (hd : d.toSSA 0 = nq.emitted.region) (leftKey rightKey : Key)
    (readback : (∀ ρ, run c.toLetCase.2 ρ = run d.toLetCase.2 ρ) → leftKey = rightKey)
    (replayKey : leftKey = rightKey → np.emitted.arrow = nq.emitted.arrow) :
    p.arrow = q.arrow ↔ p.CompiledEq q :=
  p.arrow_eq_iff_compiled input q
    (Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.StructuralFragment.reflect_normalized
      np nq c d hc hd (fun h => replayKey (readback h)))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.StructuralFragment
