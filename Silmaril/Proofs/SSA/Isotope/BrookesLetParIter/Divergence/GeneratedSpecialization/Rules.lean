module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSpecialization.Defs
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Simulation.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.Transport.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.Transport.Proof

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSpecialization

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.GeneratedSpecialization
open Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence
open Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity
  (iterUniformity_mutuallySimulates)

set_option backward.isDefEq.respectTransparency false in
theorem rules {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} (remaining : Remainder Γ) :
    GeneratedSoundness.Rules Lowered.MutuallySimulates Γ where
  equivalence _ :=
    ⟨Lowered.MutuallySimulates.refl, Lowered.MutuallySimulates.symm, Lowered.MutuallySimulates.trans⟩
  native := remaining.native
  rename := by
    intro _ _ _ _ _ _ _ γ r da db ρ ih
    have left := Lowered.MutuallySimulates.of_eq (lower_rename da r γ ρ)
    have right := Lowered.MutuallySimulates.of_eq (lower_rename db r γ ρ).symm
    exact left.trans ((ih (LetParIter.pullBound r ρ)).trans right)
  bsubst := by
    intro n _ β _ _ _ _ γ _ s hp da db η ih
    choose values steps returns using fun i : Fin n => lower_pure (s i) (hp i) γ η
    have images (i : Fin n) := (returns i).mutuallySimulates_returning
    have left := lower_bsubst_pullValue da s γ η values images
    have right := lower_bsubst_pullValue db s γ η values images
    exact left.trans ((ih (pullValue (β := β) values)).trans right.symm)
  op := by
    intro _ _ _ _ _ _ instr _ _ ih
    exact Lowered.MutuallySimulates.bind ih fun a =>
      Lowered.MutuallySimulates.refl ⟨_, none, Machine.once (instruction instr a)⟩
  let₁ := fun operand body => Lowered.MutuallySimulates.bind operand body
  pair := fun left right => Lowered.MutuallySimulates.bind left fun a =>
    Lowered.MutuallySimulates.bind right fun b =>
      Lowered.MutuallySimulates.refl (.returning (a, b))
  let₂ := fun operand body => Lowered.MutuallySimulates.bind operand fun ab => body ab.1 ab.2
  inl := fun operand => Lowered.MutuallySimulates.bind operand fun a =>
    Lowered.MutuallySimulates.refl (.returning (Sum.inl a))
  inr := fun operand => Lowered.MutuallySimulates.bind operand fun b =>
    Lowered.MutuallySimulates.refl (.returning (Sum.inr b))
  case := fun scrutinee left right => Lowered.MutuallySimulates.bind scrutinee fun
    | .inl a => left a
    | .inr b => right b
  abort := fun operand => Lowered.MutuallySimulates.bind operand fun impossible =>
    nomatch (impossible : Empty)
  iter := fun seed body => Lowered.MutuallySimulates.iterateMachines seed body
  par := fun left right => Lowered.MutuallySimulates.parallel left right
  swap := fun da db => lower_swap da db _ _
  assoc := fun da db dc => lower_assoc da db dc _ _
  purePair := fun ha hb da db => lower_purePair da db ha hb _ _
  unitLeft := fun da => lower_unitLeft da _ _
  unitRight := fun da => lower_unitRight da _ _
  map := fun da db df dg hf hg => lower_map da db df dg hf hg _ _
  parCaseLeft := fun de he dl dr dp => lower_parCaseLeft de he dl dr dp _ _
  parCaseRight := fun de he dl dr dp => lower_parCaseRight de he dl dr dp _ _
  letBeta := fun da df ha => lower_letBeta_pure da df ha _ _
  letEta := fun da => lower_letEta da _ _
  iterFixpoint := fun seed body => (iterFixpoint_comparison seed body _ _).mutuallySimulates
  iterUniformity := fun da dh hp df df' square =>
    iterUniformity_mutuallySimulates da dh hp df df' _ _ square
  iterBind := fun seed body => (iterBind_comparison seed body _ _).mutuallySimulates

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.GeneratedSpecialization
