module

public import Silmaril.Servers.Redis.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Cluster

/-- CRC-16/XMODEM as specified in Redis OSS 8.12.0's `src/crc16.c`.
The register starts at zero, uses polynomial 0x1021 and shifts most-significant bit first. -/
def crc16 (bytes : Bytes) : UInt16 :=
  bytes.foldl (fun (crc : UInt16) byte =>
    Nat.repeat (fun bits : UInt16 =>
      if bits &&& 0x8000 = 0 then bits <<< 1 else (bits <<< 1) ^^^ 0x1021)
      8 (crc ^^^ (byte.toUInt16 <<< (8 : UInt16)))) 0

/-- Find the first opening brace and then the first closing brace to its right.
A tag must be nonempty. In particular, a first pair of empty braces ends the search. -/
def hashTag? (key : Key) : Option Bytes :=
  match key.dropWhile (· != 0x7b) with
  | [] => none
  | _ :: rest =>
    match rest.span (· != 0x7d) with
    | (byte :: tag, _ :: _) => some (byte :: tag)
    | _ => none

/-- On a failed tag split, hash all the original bytes. -/
def hashInput (key : Key) : Bytes :=
  (hashTag? key).getD key

abbrev Slot := Fin 16384

/-- Take the low 14 bits of the CRC by reducing modulo 16384. -/
def keySlot (key : Key) : Slot :=
  ⟨(crc16 (hashInput key)).toNat % 16384, Nat.mod_lt _ (by decide)⟩

/-- All core commands have a first key. Only DEL can have additional keys.
Value arguments are excluded and repeated keys are kept. -/
def commandKeys : Command → Key × List Key
  | .get key | .set key _ | .lpush key _ _ | .lpop key => (key, [])
  | .del key more => (key, more)

/-- Return the first key's slot exactly when every additional key has that slot. -/
def commonSlot (command : Command) : Option Slot :=
  let (key, more) := commandKeys command
  let slot := keySlot key
  if more.all (fun k => decide (keySlot k = slot)) then some slot else none

/-- A fixed owner of every slot, shared by all addressed nodes. -/
abbrev Owners (Node : Type) := Slot → Node

/-- Each primary has its own core store for DB 0. -/
abbrev Stores (Node : Type) := Node → Store

inductive RoutingError (Node : Type) where
  | crossSlot
  | moved (slot : Slot) (owner : Node)
  deriving DecidableEq, Repr

/-- Observe either a routing rejection or the ordinary core reply, including WRONGTYPE. -/
inductive DispatchReply (Node : Type) where
  | rejected (reason : RoutingError Node)
  | executed (reply : Reply)
  deriving DecidableEq, Repr

/-- For an already decoded command in a healthy, stable cluster, check slot agreement
before inspecting ownership. Return the slot on a local route. -/
def route {Node : Type} [DecidableEq Node] (owners : Owners Node) (addressed : Node)
    (command : Command) : Except (RoutingError Node) Slot :=
  match commonSlot command with
  | none => .error .crossSlot
  | some slot =>
    if addressed = owners slot then .ok slot else .error (.moved slot (owners slot))

/-- Run the standalone handler only on a local route. Routing has no store effects. -/
def dispatch {Node : Type} [DecidableEq Node] (owners : Owners Node) (addressed : Node)
    (stores : Stores Node) (command : Command) : DispatchReply Node × Stores Node :=
  match route owners addressed command with
  | .error reason => (.rejected reason, stores)
  | .ok _ =>
    let (reply, next) := Redis.step (stores addressed) command
    (.executed reply, fun node => if node = addressed then next else stores node)

end Silmaril.Servers.Redis.Cluster

end
