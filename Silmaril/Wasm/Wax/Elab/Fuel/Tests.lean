module

import Silmaril.Wasm.Wax.Elab.Fuel.Thms
meta import Silmaril.Wasm.Wax.Elab.Defs

/-! # Regression tests for Wax Core Fragment dispatch budgets -/

namespace Silmaril.Wasm.Wax.Elab.Tests

open Full.Fragment

def locals : ScalarLocals := fun x => if x = "x" then some (0, .i32) else none

def ctx : FCtx := { vars := [("x", 0, VT.i32)] }

def readX : Wasm.Instr := .localGet ⟨⟨0, by decide⟩⟩

theorem reads_agree : VarsAgree locals ctx := by
  intro x i k h
  simp [locals] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

theorem reads_scalar (n : Nat) :
    List.Forall₂ (fun e ck => scalarCode locals e = some ck)
      (List.replicate n (.get "x")) (List.replicate n ([readX], .i32)) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ]
    exact .cons (by simp [scalarCode, locals, readX]) ih

/-- A concrete family of bodies longer than the old budget, without reducing a long list. -/
theorem long_body (n : Nat) :
    let es := List.replicate (10001 + n) (.get "x")
    let ts := List.replicate (10001 + n) VT.i32
    ((stmts (bodyFuel es) ctx es (some ts)).run {}).run {} =
      .ok ((List.replicate (10001 + n) readX, ts, false), {}) := by
  simpa only [List.map_replicate, List.flatten_replicate_singleton, Scalar.core, VT.i32] using
    stmts_bodyFuel_scalar {} reads_agree (reads_scalar (10001 + n))
      (some (List.replicate (10001 + n) VT.i32)) {}

meta section

def wrapped (n : Nat) (e : Instr) : Instr :=
  (List.range n).foldl (fun a _ => .unop .pos a) e

def runGlobal (n : Nat) : Bool :=
  match lowerCore [.global "g" false (some .i64) (wrapped n (.int "7")) []] with
  | .ok { globals := [⟨_, [.intConst .i64 k]⟩], .. } => k.toNat == 7
  | _ => false

def runBody (n : Nat) : Bool :=
  let es := List.replicate n .nop ++ [.int "7"]
  match lowerCore [.func "f" none (some ⟨[], [.i32]⟩) none es []] with
  | .ok { funcs := [⟨_, [], code⟩], .. } =>
    code.length == n + 1 && (code.take n).all (· matches .nop) &&
      (match code.getLast? with | some (.intConst .i32 k) => k.toNat == 7 | _ => false)
  | _ => false

#guard runGlobal 10001
#guard runBody 10001

-- Raw sugar reaches the dispatchers directly through `lowerCore`.
def rawLoop : Instr :=
  .while_ (some "again") (.get "x") (some (.set "x" (some .sub) (.int "1"))) [.nop]

#guard match lowerCore [.func "f" none (some ⟨[(some "x", .i32)], []⟩) none [rawLoop] []] with
  | .ok { funcs := [⟨_, [], [.loop _ [.localGet _, .if_ _ body []]]⟩], .. } =>
    (body matches [.block _ [.nop], .localGet _, .intConst .i32 _, .intBinOp .i32 .sub,
      .localSet _, .br _])
  | _ => false

def initError (e : Instr) : Option String :=
  match lowerCore [.global "g" false none e []] with
  | .error msg => some msg
  | .ok _ => none

#guard initError (wrapped 64 (.get "missing")) == some "unknown variable 'missing'"
#guard initError (.call (.call (.get "f") []) []) ==
  some "unsupported: calls through references (call_ref) are outside the fragment"
#guard initError (.let_ [] none) == some "a let binding must occur in a statement list"

end

end Silmaril.Wasm.Wax.Elab.Tests
