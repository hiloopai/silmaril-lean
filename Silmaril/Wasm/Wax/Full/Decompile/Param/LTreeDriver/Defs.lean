module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeBody.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DDeclLower.Defs

@[expose] public section

/-! # The parametric declared-local body with `LTree` operands, and its lowered code

This is the driver seam's parametric interface, not a profile. A profile, defined in the source
lane, matches it by showing its AST is `boundModuleAst t (dlBody t nl ws e)`.

* `dlBody t nl ws e`: the body in three segments. First the declarations
  `(DStmt.decl k).wax t` for `k ∈ dDeclIdx nl`; then the writes `x_k = a`, as
  `Convert.mk (.set (Convert.ident (Convert.localName k)) none a.wax)` for `(k, a) ∈ ws`; then the
  value `e.wax`.
* `dlTcode t ws e`: each write's `a.tcode t` and `local.set $x_k`, then `e.tcode t`.
* `dlLocals t nl`: the declared locals `x_2, …, x_{nl+1}` at `tval t`, in declaration order. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The body: declarations, writes, then the value. -/
def dlBody (t : Silmaril.Wasm.IntType) (nl : Nat) (ws : List (Nat × LTree (2 + nl)))
    (e : LTree (2 + nl)) : List (Instr Loc) :=
  (dDeclIdx nl).map (fun k => (DStmt.decl k).wax t) ++
    (ws.map (fun w => Convert.mk (.set (Convert.ident (Convert.localName w.1)) none w.2.wax)) ++
      [e.wax])

/-- The lowered code: each write's code and `local.set $x_k`, then the value's code. -/
def dlTcode {m : Nat} (t : Silmaril.Wasm.IntType) (ws : List (Nat × LTree m)) (e : LTree m) :
    List Target.TInstr :=
  ws.flatMap (fun w => w.2.tcode t ++ [.localSet (.id (Convert.localName w.1))]) ++ e.tcode t

/-- The declared locals `x_2, …, x_{nl+1}` at `tval t`, in declaration order. -/
def dlLocals (t : Silmaril.Wasm.IntType) (nl : Nat) : List (Option String × Target.TValType) :=
  (List.range nl).map fun j => (some (Convert.localName (2 + j)), tval t)

end Silmaril.Wasm.Wax.Full.Decompile.Param
