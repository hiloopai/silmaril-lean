module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Lane.Defs

@[expose] public section

/-! # Declared locals: the typed declaration and the lowering state it leaves

`DeclShaped t k j`: `j` is the declaration `let x_k: T;` (no initializer) at the integer type
`t`, with any locations and no hints. This is what relocating the decompiler's declaration
`(DStmt.decl k).wax t` leaves.

`typedDeclAt j` is the typed declaration the elaborator builds: the same bindings, no cells.

`declStep st w ty` is the lowering state after production lowering allocates and binds a fresh
local `w : ty`:
* `w` is registered in the namespace;
* `(some w, ty)` is prepended to the allocated locals;
* `w` is bound to itself.

`declsFrom st ty ks` repeats this for the names `x_k`, `k ∈ ks`, in order. `dDeclIdx nl` is the
list of declared indices `2, …, nl + 1`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- `j` is `let x_k: T;` with no hints. -/
def DeclShaped (t : Silmaril.Wasm.IntType) (k : Nat) (j : Instr Loc) : Prop :=
  ∃ x info hints, j = .mk (.let_ [(some x, some (Convert.numType (.int t)))] none) info hints ∧
    x.desc = Convert.localName k ∧ Lower.Hints.isEmpty hints = true

/-- The typed declaration the elaborator builds: the same bindings, no cells. -/
def typedDeclAt : Instr Loc → TypedInstr
  | .mk (.let_ pats none) info hints => .mk (.let_ pats none) (annot #[] info) hints
  | _ => .mk .nop (annot #[] Loc.dummy) {}

/-- The lowering state after allocating and binding the fresh local `w : ty`. -/
def declStep (st : Lower.LState) (w : String) (ty : Target.TValType) : Lower.LState :=
  { st with ns := ⟨(w, 1) :: st.ns.existing⟩, allocated := (some w, ty) :: st.allocated,
            locals := (w, w) :: st.locals }

/-- `declStep` for each name `x_k`, `k ∈ ks`, in order. -/
def declsFrom (st : Lower.LState) (ty : Target.TValType) : List Nat → Lower.LState
  | [] => st
  | k :: ks => declsFrom (declStep st (Convert.localName k) ty) ty ks

/-- The declared locals' indices `2, …, nl + 1`, in declaration order. -/
def dDeclIdx (nl : Nat) : List Nat := (List.range nl).map (2 + ·)

end Silmaril.Wasm.Wax.Full.Decompile.Param
