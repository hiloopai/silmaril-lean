module

public import Silmaril.X86.CPUID.Specs
public import Silmaril.X86.CPUID.Wire

/-! Relate the bundle and typed-observation APIs to actual execution. -/

@[expose] public section
namespace Silmaril.X86.CPUID

open Machine.ArchFragment (Bijection TotalParse)

instance : Bijection Specs.TypedQuery (Registers Sets.input) :=
  Bijection.via (show Specs.TypedQuery ≃ CPUIDQuery from
    ⟨Specs.TypedQuery.raw, Specs.TypedQuery.mk, fun _ => rfl, fun _ => rfl⟩)

instance (q : Specs.TypedQuery) : Bijection (Specs.TypedResult q) (Registers Sets.output) :=
  outputCodec ⟨Specs.TypedResult.words, Specs.TypedResult.mk, fun _ => rfl, fun _ => rfl⟩

theorem post_typed (c : CPUIDImplementation) (s : State) :
    TotalParse.parse (Registers.selected Sets.output_core (post c s)) =
      Specs.observe c ⟨inputQuery s⟩ :=
  congrArg (Specs.TypedResult.mk (q := ⟨inputQuery s⟩)) (post_output c s)

theorem post_project {B : Specs.BundleSpec} {c : CPUIDImplementation} (h : B.models c) (s : State) :
    Specs.project B (inputQuery s) (outputWords (post c s)) :=
  ⟨c.result, h, (post_output c s).symm⟩

end Silmaril.X86.CPUID
