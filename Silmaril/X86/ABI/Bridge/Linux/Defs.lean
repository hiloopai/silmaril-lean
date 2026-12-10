module

public import Silmaril.X86.ABI.Bridge.Defs
public import Silmaril.X86.ABI.Linux.Contract
public import Silmaril.X86.Registers.ABI.Defs
public import Silmaril.X86.EntryState

/-! Linux entry and result observations on typed register selections. -/

@[expose] public section
namespace Silmaril.X86.ABI.Linux.Bridge

open Registers (RegisterSet selected)
open Silmaril.Machine.ArchFragment (PartialParse)

def cells (e : Entry) : List Reg := .rax :: (List.finRange 6).map e.reg

def packetSet (e : Entry) : RegisterSet := .fullGprs (cells e)

theorem packet_core (e : Entry) : (packetSet e).subset RegisterSet.core :=
  Registers.fullGprs_core (cells e)

def resultSet : RegisterSet := .names [.rax]

theorem result_core : resultSet.subset RegisterSet.core :=
  fun _ h => (List.mem_singleton.mp (of_decide_eq_true h)).symm ▸ rfl

abbrev Packet (e : Entry) := X86.Registers (packetSet e)
abbrev Result := X86.Registers resultSet

def unpack (e : Entry) (rs : Packet e) : RawEntry where
  rax := rs ⟨.rax, by simp [packetSet, RegisterSet.fullGprs, cells]⟩
  slots i := rs ⟨.gpr (.q (e.reg i)), by
    exact decide_eq_true (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))⟩

def pack (e : Entry) (raw : RawEntry) : Packet e :=
  selected (packet_core e) (install e raw (EntryState.blankCore 0))

def resultWord (rs : Result) : Word := rs ⟨.rax, by decide⟩

/-- Keep arbitrary upper bits and unused slots in the observation. -/
def parseArgs (s : Signature) (rs : Packet s.mode.entry) : Option (Arguments s) :=
  let raw := unpack s.mode.entry rs
  if select s.mode.entry raw.eax = some s then some (decode s raw) else none

instance (s : Signature) : Arguments s -|> Packet s.mode.entry :=
  ⟨fun x rs => parseArgs s rs = some x⟩

instance (s : Signature) : PartialParse (Arguments s) (Packet s.mode.entry) :=
  ⟨parseArgs s, fun _ _ h => h, fun _ _ h => h⟩

instance (s : Signature) : ReturnValue s -|> Result :=
  ⟨fun y rs => decodeReturn s (resultWord rs) = some y⟩

instance (s : Signature) : PartialParse (ReturnValue s) Result :=
  ⟨fun rs => decodeReturn s (resultWord rs), fun _ _ h => h, fun _ _ h => h⟩

/-- Boundary semantics on full-width packets. No state beyond the observed
cells is needed to check the selector, arguments or ordinary return. -/
def packets (e : Entry) : ABI.Contract Signature RawEntry Word Contract.width where
  Arguments := Arguments
  ReturnValue := ReturnValue
  Context := Contract.bare.Context
  Field := Contract.bare.Field
  pre s raw _ x := s.mode.entry = e ∧ select e raw.eax = some s ∧ decode s raw = x
  post s _ _ _ r y := decodeReturn s r = some y
  inputs := Contract.bare.inputs
  outputs := Contract.bare.outputs

end Silmaril.X86.ABI.Linux.Bridge
