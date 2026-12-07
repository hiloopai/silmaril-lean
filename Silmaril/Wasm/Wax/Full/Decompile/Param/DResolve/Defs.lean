module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwResolve.Defs

@[expose] public section

/-! # The lowered target of the declared-local subprofile

`dLowered f` is an explicit lowered text module (`Target.Text.Module`) for `dMod f` (`DFn.Defs`).
Its shape is that of the parameter-write target `pwLowered`:
* the type `t_0 = (t, t) → t` and the function `f_0` of that type, with parameters `x_0` and
  `x_1`, exported as `run`;
* the **declared locals** `dLocals f`: `x_2, …, x_{nl+1}`, all of type `t`, in declaration order;
* the body `dTcode f`: each write's tree code then `local.set $x_k`, then `local.get $x_r`.

`dSpace n` is the local name space `x_0, …, x_{n-1}`. Production resolution names a function's
locals by its parameter names followed by its declared locals' names. For `dLowered f` that is
`dSpace (2 + nl)` (`DResolve.Thms`).

`Task.lowerD f` is the **lowering premise**. Production `Lower.lowerModule` must lower every
module equal to the decompiled AST up to locations to exactly `dLowered f`. It is stated here, not
proved. It is the declared-local counterpart of `Task.lowerPw`, and with no declared locals it is
`Task.lowerPw` itself (`lowerD_ofPw_iff`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The local name space `x_0, …, x_{n-1}`, in index order. -/
def dSpace (n : Nat) : List (Option String) :=
  (List.range n).map fun j => some (Convert.localName j)

/-- The declared locals `x_2, …, x_{nl+1}`, all at the profile's type, in declaration order. -/
def dLocals (f : DFn) : List (Option String × Target.TValType) :=
  (List.range f.nl).map fun j => (some (Convert.localName (2 + j)), tval f.t)

/-- The text code of the body: each write's tree code and `local.set $x_k`, then
`local.get $x_r`. -/
def dTcode (f : DFn) : List Target.TInstr :=
  f.ws.flatMap (fun w => w.2.tcode f.t ++ [.localSet (.id (Convert.localName w.1.val))]) ++
    [.localGet (.id (Convert.localName f.r.val))]

/-- The explicit lowered module: `pwLowered`'s type and function, with locals `dLocals f` and body
`dTcode f`. -/
def dLowered (f : DFn) : Target.Text.Module :=
  { name := none
    fields :=
      [ .types #[(some "t_0",
          { typ := .func { params := #[(none, tval f.t), (none, tval f.t)],
                           results := #[tval f.t] },
            supertype := none, final := true, descriptor := none, describes := none })],
        .func (some "f_0")
          (some (.id "t_0"), some { params := #[(some (Convert.localName 0), tval f.t),
            (some (Convert.localName 1), tval f.t)], results := #[tval f.t] })
          (dLocals f)
          (dTcode f)
          ["run"]
          none ] }

/-- **The lowering premise** of the declared-local subprofile (not proved here). -/
def Task.lowerD (f : DFn) : Prop :=
  ∀ p, SameUpToLoc p (xtreesAstL [("run", f.toX)]) → Lower.lowerModule p = .ok (dLowered f)

/-- The resolved (binary-spelling) value type of an integer type. -/
def bval : Silmaril.Wasm.IntType → Target.BValType
  | .i32 => .i32
  | .i64 => .i64

/-- The zero-local function with parameter writes `ws` and result read `x_r`. -/
def DFn.ofPw (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (r : Fin 2) : DFn where
  t := t
  nl := 0
  ws := ws
  r := r
  bounded := by decide
  readAfterWrite := Or.inl r.isLt

end Silmaril.Wasm.Wax.Full.Decompile.Param
