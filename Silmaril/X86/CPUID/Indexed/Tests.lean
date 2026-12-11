module

public import Silmaril.X86.CPUID
public import Silmaril.X86.CPUID.Indexed.EnumerationTests
public import Silmaril.X86.CPUID.Fragment.Thms
public import Silmaril.X86.CPUID.Specs.Examples.Thms

/-! End-to-end checks on synthetic bundles and selected poststate registers. -/
namespace Silmaril.X86.CPUID

open Machine.ArchFragment (Bijection TotalParse TotalRepr PartialParse)
open Pages Specs Specs.Examples

example (q : CPUIDQuery) : Bijection (Data q) (Registers Sets.output) := inferInstance
example : Bijection Leaf0Page (Registers Sets.output) := inferInstance
example : Bijection Leaf1Page (Registers Sets.output) := inferInstance

example (r : Registers Sets.vendor) :
    TotalRepr.repr (TotalParse.parse r : Payload12) = r :=
  Machine.ArchFragment.repr_parse r

example (x : Leaf0Page) :
    (TotalParse.parse (Machine.ArchFragment.Registers.restrict Sets.vendor_output
      (TotalRepr.repr x : Registers Sets.output)) : Payload12) = x.vendor := by
  rw [payload_projection, Machine.ArchFragment.parse_repr]

example (f : (q : CPUIDQuery) → Data q) (s : Features.State) :
    TotalParse.parse (Registers.selected Sets.output_core
      (s.setCore (post (.ofPages f) s.core))) = f (inputQuery s) :=
  post_page (.ofPages f) s.core

example (s : State) (h : inputQuery s = ⟨0, 37⟩) :
    (TotalParse.parse (Registers.selected Sets.output_core (post (cpu true) s)) :
      Leaf0Page).vendor = cpuid_string! "GenuineIntel" := by
  rw [post_leaf0 _ _ h]
  decide

example (s : State) (h : inputQuery s = ⟨1, 0⟩) :
    (TotalParse.parse (Registers.selected Sets.output_core (post (cpu true) s)) :
      Leaf1Page).edx.sse = true := by
  rw [post_leaf1 _ _ h]
  rfl

example (s : State) :
    project (haswellV2.satisfies policy) (inputQuery s) (Pages.encode
      (TotalParse.parse (Registers.selected Sets.output_core (post (cpu true) s)) :
        Data (inputQuery s))) :=
  post_page_project _ v2_admitted s

-- A reserved bit survives the total codec. A consumer can opt to reject it.
private def oddReply : Leaf1Page := .ofWords ⟨0, 0, 0x10000, 0⟩

example :
    (TotalParse.parse (TotalRepr.repr oddReply : Registers Sets.output) :
      Leaf1Page).ecx.reserved = 0x10000 := by
  rw [Machine.ArchFragment.parse_repr]
  decide

example :
    (PartialParse.parse? (TotalRepr.repr oddReply : Registers Sets.output) :
      Option {x : Leaf1Page // x.ecx.reserved = 0}) = none := by decide

example : ((cpu true).page? policy ⟨7, 0⟩).map Data.avx2 = some true := by decide
example : ((cpu true).page ⟨7, 0⟩).flag? .intel "rtm" = some false :=
  (tsx_page _ policy (haswellV2_tsxEffect (msrs 2) v2_admitted) rfl rfl).2
example : ((cpu false).page ⟨7, 0⟩).flag? .intel "rtm" = some true := by decide
example : ((cpu false).page ⟨7, 0⟩).flag? .amd "rtm" = none := by decide

-- Each bit value needs its own supported witness.
example (v : Bool) : possibleBit (haswellEither.satisfies policy) policy FeatureWord.leaf7Ebx.coord 11 v := by
  cases v
  · exact ⟨(cpu true).result, haswellEither_iff.mpr (.inr v2_admitted), rfl, rfl⟩
  · exact ⟨(cpu false).result, haswellEither_iff.mpr (.inl v1_admitted), rfl, rfl⟩

private def cleared := constrain (fun st => tsxEffect st policy) (msrs 2) (haswellEither.satisfies policy)

example : possibleBit cleared policy FeatureWord.leaf7Ebx.coord 11 false :=
  ⟨(cpu true).result, ⟨haswellEither_iff.mpr (.inr v2_admitted), haswellV2_tsxEffect _ v2_admitted⟩,
    rfl, rfl⟩

example : ¬ possibleBit cleared policy FeatureWord.leaf7Ebx.coord 11 true :=
  fun ⟨_, h, hs, hv⟩ => Bool.noConfusion (hv.symm.trans (tsxEffect_bits h.2 rfl hs).2)

-- The same fallback would look like a cache record if blindly interpreted.
private def capped : CPUIDImplementation := ⟨Maxval.capped⟩
example : (capped.page ⟨4, 0⟩).field? .intel "cacheType" = some 1 := by decide
example (i : UInt32) : capped.page? Maxval.enumeration ⟨4, i⟩ = none :=
  congrArg (Option.map (Pages.decode ⟨4, i⟩)) (Maxval.cache_hidden i).1

example (v : Bool) :
    ¬ possibleBit (fun d => d = Maxval.capped) Maxval.enumeration ⟨⟨4, 0⟩, .eax⟩ 0 v :=
  possibleBit_unsupported (by intro d h; subst d; rfl)

end Silmaril.X86.CPUID
