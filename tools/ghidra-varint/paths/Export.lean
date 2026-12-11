module

public meta import Lean.Data.Json
public meta import Silmaril.Machine.Ghidra.Varint.Codec.Trials

/-! Export both typed SQLite lifts and concrete runs for the path checker.
All widths are in bytes. Word and event values are unsigned JSON integers. -/

meta section

open Lean (Json ToJson toJson)
open Silmaril.Machine.Ghidra.Varint

deriving instance ToJson for Unary, Binary, Varnode, Codec.Unary, Codec.Binary,
  Codec.Varnode, Codec.Kind, Codec.Tag

private def node : Varnode → Json
  | .u i n => .arr #[.str "u", toJson n, toJson i]
  | .k n x => .arr #[.str "k", toJson n, toJson x]
  | reg => toJson reg

private def codecNode : Codec.Varnode → Json
  | .u i n => .arr #[.str "u", toJson n, toJson i]
  | .k n x => .arr #[.str "k", toJson n, toJson x]
  | reg => toJson reg

private def op : Op → Json
  | .unary f dst a => .arr #[toJson f, node dst, node a]
  | .binary f dst a b => .arr #[toJson f, node dst, node a, node b]
  | .CBRANCH pc cond => .arr #[.str "CBRANCH", toJson pc, node cond]
  | .LOAD_RAM dst addr => .arr #[.str "LOAD_RAM", node dst, node addr]
  | .RETURN addr => .arr #[.str "RETURN", node addr]

private def codecOp : Codec.Op → Json
  | .unary f dst a => .arr #[toJson f, codecNode dst, codecNode a]
  | .binary f dst a b => .arr #[toJson f, codecNode dst, codecNode a, codecNode b]
  | .CBRANCH pc cond => .arr #[.str "CBRANCH", toJson pc, codecNode cond]
  | .BRANCH pc => .arr #[.str "BRANCH", toJson pc]
  | .LOAD_RAM dst addr => .arr #[.str "LOAD_RAM", codecNode dst, codecNode addr]
  | .STORE_RAM addr src => .arr #[.str "STORE_RAM", codecNode addr, codecNode src]
  | .RETURN addr => .arr #[.str "RETURN", codecNode addr]

private def packet (pc size : Nat) (ops : List Json) : Json :=
  .arr #[toJson pc, toJson size, toJson ops]

private def event (e : Codec.Event) : Json :=
  .arr #[toJson e.kind, toJson e.tag, toJson e.addr, toJson e.size, toJson e.value]

private def state (s : Codec.State) : Json :=
  Json.mkObj [
    ("base", toJson s.base),
    ("bytes", toJson (s.bytes.map (·.map UInt8.toNat))),
    ("events", .arr (s.events.map event))]

private def checked {ε α : Type} [Repr ε] (label : String) : Except ε α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError s!"{label} failed with {repr e}")

private def sample (l : Codec.Layout) (s : Codec.State) (helper : Bool) (word : Nat)
    (edit : Option (List Codec.Instr) := none) : IO Json := do
  let x := word.toUInt64
  unless x.toNat == word do throw (IO.userError s!"{word} exceeds UInt64")
  let label := s!"{if helper then "helper" else "put"}({word})"
  let put ← checked label (if helper then Codec.runHelper x s l else Codec.runPut x s l)
  let wantPut ← checked s!"expected {label}" (Codec.Expected.put helper l x s)
  unless put == wantPut do throw (IO.userError s!"unexpected result from {label}")
  let put ← match edit with
    | none => pure put
    | some raw => do
      let altered ← checked label (Codec.invoke raw (if helper then .helper else .put) l x s)
      if altered == put || (Codec.projectPut? helper l x s altered).isSome then
        throw (IO.userError s!"undetected change at {label}")
      pure altered
  let get ← checked s!"get after {label}" (Codec.runGet put.2 l)
  let wantGet ← checked s!"expected get after {label}" (Codec.Expected.get l put.2)
  unless get == wantGet do throw (IO.userError s!"unexpected get result after {label}")
  let len ← checked s!"length after {label}" (runLength x get.2)
  unless len == (measured x, get.2) do throw (IO.userError s!"unexpected length result after {label}")
  return Json.mkObj [
    ("helper", toJson helper),
    ("word", toJson word),
    ("returns", toJson [put.1.toNat, get.1.toNat, len.1.toNat]),
    ("put", state put.2),
    ("final", state len.2)]

private def bands : List (Nat × Nat) :=
  (List.range 10).map fun i =>
    (if i == 0 then 0 else 128^i, min (2^64) (128^(i+1)) - 1)

/-- Three single-packet edits for the lower-level interpreter only. Use fresh
unique-space cells for the predicates and the adjusted address. -/
private def edit (pc word : Nat) (ops : List Codec.Op) : List Codec.Op :=
  let pred := Codec.Varnode.u 0 1
  let wide := Codec.Varnode.u 8 8
  let hit := Codec.Op.binary .INT_EQUAL pred .RSI (.k 8 word)
  match pc, ops with
  | 205, [test, .CBRANCH dst cond] =>
    [test, hit, .binary .INT_XOR cond cond pred, .CBRANCH dst cond]
  | 128, [addr, copy, .STORE_RAM dst src] =>
    [addr, copy, hit, .binary .INT_XOR src src pred, .STORE_RAM dst src]
  | 59, _ =>
    -- Redirect only the first post-store flag read when the cleared digit is 9.
    match ops.drop 6 with
    | .LOAD_RAM dst addr :: rest => ops.take 6 ++ [
        .binary .INT_EQUAL pred dst (.k 1 9), .unary .INT_ZEXT wide pred,
        .binary .INT_ADD wide addr wide, .LOAD_RAM dst wide] ++ rest
    | _ => ops
  | _, _ => ops

private def exportEdit (l : Codec.Layout) (s : Codec.State)
    (pc word : Nat) (helper : Bool) : IO Json := do
  let raw := Codec.code.map fun i =>
    if i.pc == pc then { i with ops := edit pc word i.ops } else i
  -- profileMismatch occurs only after structural validation succeeds.
  let .error .profileMismatch := Codec.decode raw
    | throw (IO.userError s!"unexpected profile check for edit at {pc}")
  let some i := raw.find? (·.pc == pc) | throw (IO.userError "missing edited packet")
  return Json.mkObj [
    ("packet", packet i.pc i.size (i.ops.map codecOp)),
    ("original", ← sample l s helper word),
    ("changed", ← sample l s helper word (some raw))]

public def main : IO Unit := do
  let decoded ← checked "codec decode" (Codec.decode Codec.code)
  let l : Codec.Layout := {}
  let s : Codec.State := {}
  unless l.valid do throw (IO.userError "invalid layout")
  unless s.base == 0 && s.bytes == Array.replicate 80 none && s.events.isEmpty do
    throw (IO.userError "unexpected initial state")
  let mut samples := #[]
  for (lo, hi) in bands do
    for helper in [false, true] do
      for word in [lo, (lo + hi) / 2, hi] do
        samples := samples.push (← sample l s helper word)
  let output := Json.mkObj [
    ("length", toJson (code.map fun i => packet i.pc i.size (i.ops.map op))),
    ("codec", toJson (decoded.map fun i => packet i.pc i.size (i.ops.map codecOp))),
    ("entries", toJson [Codec.Entry.put.pc, Codec.Entry.helper.pc, Codec.Entry.get.pc]),
    ("budgets", toJson [budget, Codec.budget]),
    ("layout", toJson [l.buffer, l.result, l.rsp]),
    ("initial", state s),
    ("bands", toJson bands),
    ("samples", .arr samples),
    ("controls", .arr #[
      ← exportEdit l s 205 137 false,
      ← exportEdit l s 59 137 true,
      ← exportEdit l s 128 (2^56 + 37) true])]
  IO.println output.compress
