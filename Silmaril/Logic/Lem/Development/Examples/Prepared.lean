module

public import Silmaril.Logic.Lem.Development.Continuation.Standard
public import Silmaril.Logic.Lem.Development.Elimination.Thms
public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Shallow.StandardExamples
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Model coverage for two actual continuations of a polymorphic list library -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development.Examples.Prepared

open Shallow Shallow.StandardExamples

theorem list_link : Standard.linkAfter base _ = .ok d :=
  client.resume_ok base (by decide +kernel)

theorem list_only : installs d.development.files.extension = false := by decide +kernel

def original := lem_export% base.development ["Sequence", "first"]
  ⟨1, .arr (.param 0) (.arr (.list (.param 0)) (.param 0))⟩

private theorem same_key : original.key = ref.key := by lem_rfl

attribute [local irreducible] base

theorem first_retained (δ : Core.TyEnv 1) : original.apply δ = ref.apply δ :=
  standard_value_eq list_link original ref same_key δ

abbrev start := Elaboration.World.start d.prepared.rules d.prepared.types

/-- The primitive slots actually used by Client.nonempty after the whole
history of ordinary definitions is substituted. -/
def residual : Core.Sentence start.frag :=
  eliminate d.development.files.extension list_only (assertion yes.claim)

def uses := ToHOL.refs residual.body

theorem param_count : residual.params = 0 := by lem_rfl
theorem uses_count : uses.length = 20 := by lem_rfl
theorem polymorphic_slots : uses.all (·.scheme.arity != 0) = true := by lem_rfl

attribute [local irreducible] d

theorem all_imports (P : InstallPolicy) (C : Contract start.frag) :
    Function.Bijective (inclusion P d.development.files.extension C).reduct :=
  no_install_bijective _ _ _ list_only

/-- Assign the distinguished points to all monomorphic imports.
This is an alternative interpretation of the lowered terms. -/
def changed : @Core.Model start.types start.frag :=
  letI := start.types
  fun s c δ => if s.arity = 0 then (s.body.denote δ).point else start.runtime s c δ

theorem changed_ne : Core.Interpretation.mk start.types changed ≠ runtime start := by
  intro h
  have eq := congrArg (fun M : Core.Interpretation start.frag =>
    (show Nat from M.terms _ (start.data _ (.numeral 1)) Fin.elim0)) h
  exact Nat.zero_ne_one eq

/-- On the prepared carriers require agreement only at the recorded
instances. Different occurrences can use the same primitive. -/
def contract : Contract start.frag :=
  ⟨{N | ∃ M : @Core.Model start.types start.frag, N = ⟨start.types, M⟩ ∧
      letI := start.types
      ∀ δ r, r ∈ uses → r.eval start.runtime δ = r.eval M δ}, ∅⟩

theorem admitted : runtime start ∈ contract.admitted :=
  ⟨⟨_, rfl, fun _ _ _ => rfl⟩, fun _ h => h.elim⟩

theorem changed_admitted : Core.Interpretation.mk start.types changed ∈ contract.admitted := by
  refine ⟨⟨changed, rfl, fun δ r hr => ?_⟩, fun _ h => h.elim⟩
  have pos := bne_iff_ne.mp (List.all_eq_true.mp polymorphic_slots r hr)
  simp only [Core.Ref.eval, changed, ite_eq_right pos]

theorem open_yes : (plain.room (linked d.development pinned contract)).Entails ∅ (assertion yes.claim) :=
  (native_open_iff yes contract list_only admitted (by
    rintro _ ⟨⟨M, rfl, check⟩, _⟩
    exact CoversInstances.of_slots residual start.runtime M check)).mp yes_proved

/-! The second client declares a new datatype and installs a primitive batch. -/

theorem flags_link : Standard.linkAfter initial _ = .ok continued :=
  later.resume_ok initial (by decide +kernel)

theorem flags_install : installs continued.development.files.extension = true := by decide +kernel

def ready := lem_claim% continued.development ["Flags", "ready"]
theorem ready_proved : ready.Holds := by lem_rfl

attribute [local irreducible] continued

theorem flags_models (C : Contract (Elaboration.World.start continued.prepared.rules continued.prepared.types).frag)
    (N : Core.Interpretation continued.development.world.frag) :
    N ∈ (linked continued.development pinned C).contract.admitted ↔
      runtime (Elaboration.World.start continued.prepared.rules continued.prepared.types) ∈ C.admitted ∧
      N = runtime continued.development.world :=
  installed_models _ _ flags_install N

theorem flags_continue : Continues initial.development continued.development :=
  Standard.linkAfter_continues flags_link

theorem flags_valid : (hol.I.obj continued.signature).Entails ∅
    (ToHOL.sentence (assertion ready.claim)) :=
  (native_target_iff ready (toHOL.ρ.app _) (hol_expansive _)).mp ready_proved

end Silmaril.Logic.Lem.Development.Examples.Prepared
