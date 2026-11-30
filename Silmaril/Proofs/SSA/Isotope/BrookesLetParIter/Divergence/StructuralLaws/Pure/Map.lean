module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Defs
public import Silmaril.SSA.Isotope.LetParIter.Equations.Defs
import Silmaril.Semantics.Brookes.Divergence.Composition.StructuralLaws.Pure.Thms
import Silmaril.Semantics.Brookes.Divergence.Composition.StructuralLaws.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.Composition

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Lowered.MutuallySimulates (refl)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

private def mapReturn {R S : Type} (p : Lowered R) (f : R → S) : Lowered S :=
  ⟨p.Control, p.entry, p.machine.mapReturnForStructuralLaws f⟩

private theorem map_at_return {R S : Type} (p : Lowered R) (f : R → S) :
    (p.bind fun a => .returning (f a)).MutuallySimulates (mapReturn p f) :=
  Machine.compare_return_extension (Machine.map_return_iso p.machine f)
    (fun a => Machine.SilentReturn.returning (f a)) p.entry

/-- The mapped branches and the mapped joint return match the same scheduler.
Only the dispatches after a return need to be erased. -/
private theorem map_schedule {R S T V : Type} (p : Lowered R) (q : Lowered S)
    (f : R → T) (g : S → V) :
    ((p.bind fun a => .returning (f a)).parallel (q.bind fun b => .returning (g b))).MutuallySimulates
      ((p.parallel q).bind fun ab => .returning (f ab.1, g ab.2)) := by
  have joined : ((p.parallel q).bind fun ab => .returning (f ab.1, g ab.2)).MutuallySimulates
      ((mapReturn p f).parallel (mapReturn q g)) :=
    Machine.compare_return_extension (Machine.parallel_map_return_iso p.machine q.machine f g)
      (fun ab => Machine.SilentReturn.returning (f ab.1, g ab.2)) (p.entry, q.entry)
  exact ((map_at_return p f).parallel (map_at_return q g)).trans joined.symm

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {A B C D : SCType}

private theorem lower_leftResult {f : LetParIter.Tm ν Instr (n + 1)}
    (df : Parallel.Derivation Instr Γ (.snoc β A) f C)
    (γ : CtxDen Γ) (ρ : BoundDen β) (a : value A) (b : value B) :
    lower (LetParIter.Typing.leftResult (B := B) df) γ ((ρ, a), b) = lower df γ (ρ, a) := by
  have ren : LetParIter.Typing.leftResultRenaming β A B = BoundCtx.Renaming.succ (.snoc β A) B := by
    unfold LetParIter.Typing.leftResultRenaming BoundCtx.Renaming.succ
    congr
    funext i
    exact Fin.cases rfl (fun j => rfl) i
  have env : LetParIter.pullBound (LetParIter.Typing.leftResultRenaming β A B) ((ρ, a), b) =
      (ρ, a) := by
    rw [ren]
    exact LetParIter.pullBound_succ (β := .snoc β A) (ρ, a) B b
  exact (lower_rename df (LetParIter.Typing.leftResultRenaming β A B) γ ((ρ, a), b)).trans
    (congrArg (lower df γ) env)

set_option backward.isDefEq.respectTransparency false in
theorem lower_map_of {a b : LetParIter.Tm ν Instr n} {f g : LetParIter.Tm ν Instr (n + 1)}
    (da : Parallel.Derivation Instr Γ β a A) (db : Parallel.Derivation Instr Γ β b B)
    (df : Parallel.Derivation Instr Γ (.snoc β A) f C)
    (dg : Parallel.Derivation Instr Γ (.snoc β B) g D) (γ : CtxDen Γ) (ρ : BoundDen β)
    (hf : ∀ x : value A, ∃ y, (lower df γ (ρ, x)).MutuallySimulates (.returning y))
    (hg : ∀ x : value B, ∃ y, (lower dg γ (ρ, x)).MutuallySimulates (.returning y)) :
    (lower (.par (.let₁ da df) (.let₁ db dg)) γ ρ).MutuallySimulates
      (lower (.let₂ (.par da db) (.pair (LetParIter.Typing.leftResult df)
        (LetParIter.Typing.underBinder dg))) γ ρ) := by
  let p := lower da γ ρ
  let q := lower db γ ρ
  let f' (a : value A) : value C := Classical.choose (hf a)
  let g' (b : value B) : value D := Classical.choose (hg b)
  let left (a : value A) := lower df γ (ρ, a)
  let right (b : value B) := lower dg γ (ρ, b)
  let joined (ab : value A × value B) :=
    (lower (LetParIter.Typing.leftResult (B := B) df) γ ((ρ, ab.1), ab.2)).bind fun c =>
      (lower (LetParIter.Typing.underBinder (X := A) dg) γ ((ρ, ab.1), ab.2)).bind fun d => .returning (c, d)
  change ((p.bind left).parallel (q.bind right)).MutuallySimulates ((p.parallel q).bind joined)
  have leftReturns (a) : (left a).MutuallySimulates (.returning (f' a)) :=
    Classical.choose_spec (hf a)
  have rightReturns (b) : (right b).MutuallySimulates (.returning (g' b)) :=
    Classical.choose_spec (hg b)
  have joinedReturns (ab : value A × value B) :
      (joined ab).MutuallySimulates (.returning (f' ab.1, g' ab.2)) := by
    simp only [joined, lower_leftResult, lower_underBinder]
    exact (bind_after_return (leftReturns ab.1) _).trans (bind_after_return (rightReturns ab.2) _)
  exact (((refl p).bind leftReturns).parallel ((refl q).bind rightReturns)).trans
    ((map_schedule p q f' g').trans ((refl (p.parallel q)).bind joinedReturns).symm)

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure
