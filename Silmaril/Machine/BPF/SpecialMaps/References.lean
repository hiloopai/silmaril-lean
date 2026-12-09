module

public import Silmaril.Machine.BPF.SpecialMaps.Config

/-! Resolved object identities and redirect decisions. No execution of referenced programs. -/

@[expose] public section

namespace Silmaril.Machine.BPF.SpecialMaps

open Maps (Bytes Spec MapType Table u32 u64 read32 unsigned)


/-- A single map and namespace. Resolve eligible FDs to program IDs, socket
cookies, or stable logical object identities. Errors are supplied by the adapter. -/
structure Objects where
  resolve : MapType → UInt32 → Result UInt64
  device : UInt32 → Bool

namespace Refs

inductive Target where
  | object (identity : UInt64)
  | redirect (indexOrQueue progId : UInt32)
  deriving DecidableEq, Repr

def hashed (t : MapType) : Bool := t == .sockhash || t == .devmapHash

def deviceMap (t : MapType) : Bool := t == .devmap || t == .devmapHash

def program (xs : Table Target) (slot : UInt32) : Option UInt32 := do
  let .object id ← Table.get xs (u32 slot) | none
  return id.toUInt32

def lookup (s : Spec) (xs : Table Target) (k : Bytes) : Result Bytes := do
  if s.kind == .perfEventArray || s.kind == .cgroupArray then throw (.common .notSupp)
  if s.kind == .xskmap then throw .opNotSupp
  if (s.kind == .sockmap || s.kind == .sockhash || s.kind == .reuseportSockarray) &&
      s.valueSize != 8 then throw .noSpace
  let some target := Table.get xs k | throw (.common .noent)
  match target with
  | .object id => return (u64 id).take s.valueSize.toNat
  | .redirect index prog => return (u32 index ++ u32 prog).take s.valueSize.toNat

def update (s : Spec) (cpus : Nat) (env : Objects) (xs : Table Target)
    (k v : Bytes) (flags : UInt64) : Result (Table Target) := do
  let t := s.kind
  if family t != some .refs || k.length != s.keySize.toNat || v.length != s.valueSize.toNat
    then throw (.common .outside)
  if flags > 2 || (fdArray t && flags != 0) then throw (.common .invalid)
  if !hashed t && unsigned k ≥ s.maxEntries.toNat then throw (.common .tooBig)
  let old := Table.get xs k
  let x := read32 v 0
  if deviceMap t || t == .cpumap then
    if t == .devmapHash && x == 0 then throw (.common .invalid)
    if flags == 1 && (t != .devmapHash || old.isSome) then throw (.common .exists)
    if t == .cpumap then
      if x > 16384 then throw .overflow
      if unsigned k ≥ cpus then throw .noDevice
    let fd := read32 v 4
    let hasProg := fd != 0 && fd < 0x80000000
    if x == 0 then
      if hasProg && t == .devmap then throw (.common .invalid)
      return Table.remove xs k
    if deviceMap t && !env.device x then throw (.common .invalid)
    let prog ← if hasProg then env.resolve t fd else pure 0
    -- v6.18 DEVMAP_HASH permits EXIST on a missing key.
    if hashed t && old.isNone && xs.length ≥ s.maxEntries.toNat then throw (.common .tooBig)
    return Table.put xs k (.redirect x prog.toUInt32)
  if (t == .sockmap || t == .sockhash || (t == .reuseportSockarray && s.valueSize == 8))
      && unsigned v ≥ 2^31 then throw (.common .invalid)
  let identity ← env.resolve t x
  let target := Target.object identity
  if t == .xskmap && old == some target then return xs
  fromMaps (Maps.hashCheck old.isSome xs.length s.maxEntries.toNat flags)
  if t == .reuseportSockarray && xs.any (·.2 == target) then throw .busy
  return Table.put xs k target

def delete (s : Spec) (xs : Table Target) (k : Bytes) : Result (Table Target) := do
  let t := s.kind
  if !hashed t && unsigned k ≥ s.maxEntries.toNat then
    throw (.common (if fdArray t || t == .reuseportSockarray then .tooBig else .invalid))
  if (Table.get xs k).isNone && t != .devmap && t != .cpumap && t != .xskmap then
    throw (.common (if t == .sockmap then .invalid else .noent))
  return Table.remove xs k

inductive Decision where
  | fallback (action : UInt32)
  | single (key : UInt32) (target : Target)
  | broadcast (excludeIngress : Bool)
  deriving DecidableEq, Repr

def Decision.action : Decision → UInt32
  | .fallback a => a
  | _ => 4

/-- XDP redirect_map selection only. A broadcast does not require a key hit. -/
def redirect (t : MapType) (xs : Table Target) (key flags : UInt64) : Result Decision :=
  if !(deviceMap t || t == .cpumap || t == .xskmap) then .error (.common .outside)
  else if flags &&& (if deviceMap t then 27 else 3) != flags then .ok (.fallback 0)
  else if flags &&& 8 != 0 then .ok (.broadcast (flags &&& 16 != 0))
  else match Table.get xs (u32 key.toUInt32) with
    | none => .ok (.fallback (flags.toUInt32 &&& 3))
    | some target => .ok (.single key.toUInt32 target)

end Refs

end Silmaril.Machine.BPF.SpecialMaps
