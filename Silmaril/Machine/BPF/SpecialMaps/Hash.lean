module

public import Silmaril.Machine.BPF.SpecialMaps.Config

/-! Little-endian Jenkins hashing for Bloom bits and supplied stack traces. -/

@[expose] public section

namespace Silmaril.Machine.BPF.SpecialMaps

open Maps (Bytes Spec Table u32 u64 read32)


namespace Jenkins

structure Words where
  x : UInt32
  y : UInt32
  z : UInt32

def rotate (x n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- Each step cycles the registers. -/
def mix (w : Words) (n : UInt32) : Words :=
  ⟨w.y, w.z + w.y, (w.x - w.z) ^^^ rotate w.z n⟩

def finish (w : Words) (n : UInt32) : Words :=
  ⟨w.y, w.z, (w.x ^^^ w.z) - rotate w.z n⟩

def add (w : Words) (bs : Bytes) : Words :=
  ⟨w.x + read32 bs 0, w.y + read32 bs 4, w.z + read32 bs 8⟩

/-- Leave 1 through 12 bytes for the final avalanche on nonempty inputs. -/
def blocks : Nat → Words → Bytes → UInt32
  | 0, w, bs =>
    if bs.isEmpty then w.z else
      let t := add w bs
      (([14,11,25,16,4,14,24] : List UInt32).foldl finish ⟨t.z,t.x,t.y⟩).z
  | n+1, w, bs =>
    blocks n (([4,6,8,16,19,4] : List UInt32).foldl mix (add w bs)) (bs.drop 12)

/-- On LE, groups of four bytes have the same interpretation in jhash2. -/
def hash (bs : Bytes) (seed : UInt32) : UInt32 :=
  let init := 0xdeadbeef + bs.length.toUInt32 + seed
  blocks ((bs.length - 1) / 12) ⟨init,init,init⟩ bs

end Jenkins

namespace Bloom

structure Filter where
  seed : UInt32
  count : Nat
  bits : Nat
  marked : List Nat := []
  deriving DecidableEq, Repr

def empty (s : Spec) (extra : UInt64) (seed : UInt32) : Filter :=
  let count := if extra == 0 then 5 else extra.toNat
  let estimate := (s.maxEntries.toNat * count / 5) * 7
  { seed := if s.flags == 64 then 0 else seed, count,
    bits := min (2^32) (pow2Ceil (max 64 estimate)) }

def positions (b : Filter) (v : Bytes) : List Nat :=
  (List.range b.count).map fun i => (Jenkins.hash v (b.seed + i.toUInt32)).toNat % b.bits

/-- Sparse bitset observed only through membership. Repetitions are harmless. -/
def insert (b : Filter) (v : Bytes) : Filter :=
  { b with marked := positions b v ++ b.marked }

def contains (b : Filter) (v : Bytes) : Bool :=
  (positions b v).all fun i => b.marked.contains i

def push (s : Spec) (b : Filter) (v : Bytes) (flags : UInt64) : Result Filter :=
  if v.length != s.valueSize.toNat then .error (.common .outside)
  else if flags != 0 then .error (.common .invalid)
  else .ok (insert b v)

def peek (s : Spec) (b : Filter) (v : Bytes) : Result Unit :=
  if v.length != s.valueSize.toNat then .error (.common .outside)
  else if contains b v then .ok () else .error (.common .noent)

end Bloom

namespace Trace

structure Bucket where
  hash : UInt32
  data : Bytes
  deriving DecidableEq, Repr

/-- A successful build-ID resolution supplies exactly 20 bytes and a file offset. -/
abbrev Resolve := UInt64 → Option (Vector UInt8 20 × UInt64)

def frame (resolve : Resolve) (ip : UInt64) : Bytes :=
  match resolve ip with
  | some (id, off) => u32 1 ++ id.toList ++ u64 off
  | none => u32 2 ++ List.replicate 20 0 ++ u64 ip

def bucketId (s : Spec) (hash : UInt32) : UInt32 :=
  (hash.toNat % pow2Ceil s.maxEntries.toNat).toUInt32

/-- A build-ID comparison needs a spare bucket even for an exact hit. -/
def record (s : Spec) (xs : Table Bucket) (h : UInt32) (data : Bytes)
    (flags : UInt64) : Result (Table Bucket × UInt32) :=
  let id := bucketId s h
  let old := Table.get xs (u32 id)
  let full := xs.length ≥ s.maxEntries.toNat
  let bucket : Bucket := ⟨h,data⟩
  if old.map Bucket.hash == some h && flags &&& 512 != 0 then .ok (xs,id)
  else if s.flags == 32 && full then .error .noMem
  else if old == some bucket then .ok (xs,id)
  else if old.isSome && flags &&& 1024 == 0 then .error (.common .exists)
  else if full then .error .noMem
  else .ok (Table.put xs (u32 id) bucket,id)

/-- GET_STACKID on externally collected chains (already sysctl-bounded).
Shared pool capacity is distinct from the rounded bucket count. -/
def getId (s : Spec) (xs : Table Bucket) (kernel user : List UInt64)
    (resolve : Resolve) (flags : UInt64) : Result (Table Bucket × UInt32) := do
  if flags > 2047 then throw (.common .invalid)
  let isUser := flags &&& 256 != 0
  let build := s.flags == 32
  let chain := if isUser then user else kernel
  let ips := (chain.drop (flags.toNat % 256)).take (s.valueSize.toNat / (if build then 32 else 8))
  if ips.isEmpty then throw (.common .fault)
  let raw := ips.flatMap u64
  let h := Jenkins.hash raw 0
  let data := if build then ips.flatMap (frame (if isUser then resolve else fun _ => none))
    else raw
  record s xs h data flags

def extract (s : Spec) (xs : Table Bucket) (k : Bytes) : Option Bytes := do
  let b ← Table.get xs k
  return b.data ++ List.replicate (s.valueSize.toNat - b.data.length) 0

end Trace

end Silmaril.Machine.BPF.SpecialMaps
