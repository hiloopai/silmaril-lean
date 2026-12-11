module

public import Silmaril.X86.CPUID.Specs
public import Silmaril.X86.CPUID.Specs.Examples.Thms

/-! Regression checks for the public CPUID specification API. -/

namespace Silmaril.X86.CPUID.Specs.Tests

open Examples

example : classify 0x3fffffff = .basic := rfl
example : classify 0x40000000 = .hypervisor := rfl
example : classify 0x40000100 = .customLow := rfl
example : classify 0x7fffffff = .customLow := rfl
example : classify 0x80000000 = .extended := rfl
example : classify 0xbfffffff = .extended := rfl
example : classify 0xc0000000 = .customHigh := rfl
example : classify 0xffffffff = .customHigh := rfl

private def c := (cpu true).result

example : policy.inRange maxima 5 := rfl
example : policy.read? c ⟨5, 0⟩ = none := rfl
example : policy.observe? (cpu true) ⟨⟨4, 4⟩⟩ = none := rfl
example : policy.read? c ⟨4, 3⟩ = some zeroWords := rfl
example : policy.read? c ⟨0xd, 2⟩ = none := rfl
example : policy.supports c ⟨0xd, 3⟩ := rfl
example : policy.read? c ⟨0x80000009, 0⟩ = none := rfl
example (i : UInt32) : c ⟨1, i⟩ = c ⟨1, 0⟩ := (lawful true).ignores 1 i rfl rfl

private def unindexed : QueryPolicy := { subleaves := fun _ => .ignored }

example : unindexed.read? c ⟨0x40000000, 0⟩ = none := rfl
example : unindexed.read? c ⟨0xc0000000, 0⟩ = none := rfl
example : ({ unindexed with custom := (· == 0xc0000000) }).supports c ⟨0xc0000000, 0⟩ := rfl
example : ({ unindexed with probeExtended := false }).read? c ⟨0x80000001, 0⟩ = none := rfl

/-- Alias replies look like SSE advertisements even though leaf 1 and the
extended space are unavailable. The raw leaf-0 vendor bytes are arbitrary. -/
private def aliases : Oracle := fun _ => ⟨0, 0, 0, 0x02000000⟩

example : Lawful unindexed ⟨0, none⟩ (fun _ => .alias ⟨0, 0⟩) aliases :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
example : FeatureNeed.sse.advertised (aliases ⟨1, 0⟩) := rfl
example : FeatureNeed.sse.present unindexed aliases = false := rfl
example : unindexed.read? aliases ⟨0x80000000, 0⟩ = none := rfl

/-- A client-defined view can hide an entire query independently of bit gates. -/
example (v : MSRState → CPUIDQuery → Bool) (s : MSRState) (h : v s ⟨7, 0⟩ = false) :
    visibleRead? v s policy c ⟨7, 0⟩ = none := by
  simp [visibleRead?, h]

example : tsxCpuidClear (msrs 1) = false := rfl
example : tsxCpuidClear (msrs 2) := rfl
example : tsxCpuidClear (fun _ => none) = false := rfl
example : ¬ tsxEffect (msrs 2) policy (cpu false).result :=
  haswellV1_incompatible_clear rfl v1_admitted
example : tsxEffect (msrs 2) policy c := haswellV2_tsxEffect _ v2_admitted
example : (ProvidesSpec.spec haswellEither policy).models (cpu true) :=
  MonotoneProvidesSpec.mono haswellV2_refines policy _ v2_admitted

example : (ProvidesSpec.spec (Requirements.mk [.sse, .avx2]) policy).implies
    (ProvidesSpec.spec (Requirements.mk [.sse]) policy) :=
  MonotoneProvidesSpec.mono (show Requirements.mk [.sse, .avx2] ≤ ⟨[.sse]⟩ from
    fun _ h => List.mem_cons.mpr (.inl (List.mem_singleton.mp h))) policy

/-- Mutate one observation at a time. -/
private def replaceAt (q : CPUIDQuery) (w : CPUIDWords) : Oracle :=
  fun input => if input = q then w else c input

example : haswellEither.accepts policy (replaceAt ⟨7, 0⟩ ⟨0, 0x30, 0, 0⟩) = false := rfl
example : haswellV2.accepts policy (replaceAt ⟨7, 0⟩ zeroWords) = false := rfl
example : haswellV2.accepts policy (replaceAt ⟨0, 0⟩ (Leaf0.toWords ⟨0xd, .authenticAMD⟩))
    = false := rfl
example : haswellV2.accepts policy (replaceAt ⟨1, 0⟩ { c ⟨1, 0⟩ with eax := 0 }) = false := rfl
example : FeatureWord.leaf7Sub1Eax.coord.supported unindexed c = false := rfl
example : FeatureWord.leaf7Sub1Eax.coord.supported unindexed (replaceAt ⟨7, 0⟩ ⟨1, 0, 0, 0⟩) :=
  rfl

example : Decode.ascii? [0xff] = none := rfl
example : Decode.brand? policy (replaceAt ⟨0x80000000, 0⟩ ⟨0x80000003, 0, 0, 0⟩) = none := rfl
example : Decode.topology? policy (replaceAt ⟨0xb, 1⟩ ⟨3, 7, 0x201, 0⟩) = none := rfl
example : Decode.scanCaches policy c 0 3 = none := rfl
example : Decode.scanCaches policy (replaceAt ⟨4, 2⟩ (cacheTable 0)) 0 4 = none := rfl
example : Decode.cacheKiB? ⟨0x43, 0xffffffff, 0xffffffff, 0⟩ = none := rfl
example : Decode.cacheSize none .l2 = none := rfl
example : extraction.matching (fun x => x.num_cores = 4 ∧ x.l2_cache = some 256) c :=
  ⟨info, indicated, rfl, rfl⟩
example : ¬ (CpuInfo.compatible { info with l2_cache := some 0 } extraction) c := by
  rintro ⟨x, hx, h⟩
  have : x = info := CpuInfo.indicated_unique hx indicated
  subst x; exact (by decide : info.l2_cache ≠ some 0) (h.2 .l2 (by decide))

section WholeLeaves
open Examples.Maxval GoldmontMaxval

example : enumeration.read? unrestricted ⟨4, 2⟩ = some (cacheTable 2) := rfl
example : enumeration.read? capped ⟨2, 0⟩ = some descriptors := rfl
example : capped ⟨4, 2⟩ = capped ⟨2, 0⟩ := rfl
example : enumeration.read? capped ⟨3, 0⟩ = none := rfl
example : FeatureNeed.nx.present enumeration capped := rfl
example : ¬ Matches enumeration unrestricted (state false) capped :=
  fun h => (by decide : (2 : UInt32) ≠ 7) h.maximum
example : ¬ Matches enumeration unrestricted (fun _ => none) capped :=
  fun h => Bool.noConfusion h.known
example : profile policy c = false := rfl

/-- An advertised subleaf 7.1 must be readable, with the removal bit clear. -/
private def withSubleaf (removed : Bool) : Oracle := fun q =>
  if q = ⟨7, 0⟩ then ⟨1, 0, 0, 0⟩
  else if q = ⟨7, 1⟩ then ⟨0, if removed then 8 else 0, 0, 0⟩
  else unrestricted q

private def withPolicy : QueryPolicy :=
  { enumeration with subleaves := fun l => if l == 7 then .upTo 1 else enumeration.subleaves l }

example : profile withPolicy (withSubleaf false) := rfl
example : profile enumeration (withSubleaf false) = false := rfl
example : ¬ Matches withPolicy (withSubleaf true) (state true) capped :=
  fun h => Bool.noConfusion h.baseline

/-- Synthetic positive gate on multiple leaves. The address is a parameter. -/
private def positive (addr : UInt32) := LeafGate.requiresBit (fun l => l == 4 || l == 7) addr 1

example (addr : UInt32) :
    ((positive addr).restrict (fun _ => some 2) enumeration).read? unrestricted ⟨4, 2⟩ =
      some (cacheTable 2) := rfl
example (addr : UInt32) :
    ((positive addr).restrict (fun _ => some 2) enumeration).read? unrestricted ⟨4, 4⟩ =
      none := rfl
example (addr : UInt32) :
    ((positive addr).restrict (fun _ => some 0) enumeration).read? unrestricted ⟨4, 2⟩ =
      none := rfl
example (addr : UInt32) :
    ((positive addr).restrict (fun _ => none) enumeration).read? unrestricted ⟨7, 0⟩ =
      none := rfl
example (addr : UInt32) :
    ((positive addr).restrict (fun _ => none) enumeration).read? unrestricted ⟨2, 0⟩ =
      some descriptors := rfl

end WholeLeaves
end Silmaril.X86.CPUID.Specs.Tests
