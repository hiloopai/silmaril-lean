module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DResolve.Defs

@[expose] public section

/-! # Resolution of structured bodies with declared locals, at any integer type

This generalizes the structured one-function resolver (`STreeResolve`, #9772) beyond the
two-local `i32` shell. A function `run : (t, t) → t` with parameters `x_0`, `x_1` and `nl`
declared locals `x_2, …, x_{nl+1}` of type `t` (`DResolve`'s shell) has its body left open.
`t` is either integer type.

* `locShell t nl body`: the lowered module, with the body left open. `dLowered f` is
  `locShell f.t f.nl (dTcode f)`.
* `locPayload t nl bb`: the resolved payload. It has one function type `(t, t) → t`, one
  function, the export `"run"`, and one body `bb` whose declared locals are `nl` copies of `t`.
* `locMod t nl code`: the Core module, with `treeMod`'s type and export and one function with
  `nl` locals of type `t`.
* `PlainNodeL i`: the instruction is one of `local.get`, `local.set`, `local.tee`, a binary
  operator, or an **unlabelled** `block` or `if`.
* `ResolvesBodyL n body bb`: what production resolution reads of a lowered body in a local space
  of `n` names `x_0, …, x_{n-1}`. This is `ResolvesBody` (#9772) with the local space generalized:
  * the body is a fixed point of sugar expansion and passes its check;
  * `Resolve.instrs` turns it into `bb` under any label stack, without touching the type-use
    state;
  * `bb` carries no hints;
  * every pre-order node is plain.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The declared locals `x_2, …, x_{nl+1}`, all of type `t`, in declaration order. -/
def locLocals (t : Silmaril.Wasm.IntType) (nl : Nat) : List (Option String × Target.TValType) :=
  (List.range nl).map fun j => (some (Convert.localName (2 + j)), tval t)

/-- The lowered module of `run : (t, t) → t` with `nl` declared locals, the body left open. -/
def locShell (t : Silmaril.Wasm.IntType) (nl : Nat) (body : List Target.TInstr) :
    Target.Text.Module :=
  { name := none
    fields :=
      [ .types #[(some "t_0",
          { typ := .func { params := #[(none, tval t), (none, tval t)], results := #[tval t] },
            supertype := none, final := true, descriptor := none, describes := none })],
        .func (some "f_0")
          (some (.id "t_0"), some { params := #[(some (Convert.localName 0), tval t),
            (some (Convert.localName 1), tval t)], results := #[tval t] })
          (locLocals t nl)
          body
          ["run"]
          none ] }

/-- The resolved payload. -/
def locPayload (t : Silmaril.Wasm.IntType) (nl : Nat) (bb : List Target.BInstr) :
    Target.Module where
  types := [#[(none, { typ := (.func { params := #[(none, bval t), (none, bval t)],
                                       results := #[bval t] }),
                       supertype := none, final := true, descriptor := none, describes := none })]]
  functions := [0]
  exports := [{ name := "run", kind := .func, index := 0 }]
  code := [{ locals := List.replicate nl (bval t), body := bb }]

/-- The Core module: `treeMod`'s type and export, one function with `nl` locals of type `t`. -/
def locMod (t : Silmaril.Wasm.IntType) (nl : Nat) (code : List Silmaril.Wasm.Instr) :
    Silmaril.Wasm.Module :=
  { treeMod t code with
    funcs := [Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ (List.replicate nl (.num (.int t))) code] }

/-- `local.get`, `local.set`, `local.tee`, a binary operator, or an unlabelled `block` or `if`. -/
def PlainNodeL : Target.TInstr → Prop
  | .localGet _ | .localSet _ | .localTee _ | .binOp _ | .block none _ _ | .if none _ _ _ => True
  | _ => False

/-- **The body invariant** in a local space of `n` names `x_0, …, x_{n-1}`. -/
structure ResolvesBodyL (n : Nat) (body : List Target.TInstr) (bb : List Target.BInstr) :
    Prop where
  sugar : SugarExpand.instrs body = body
  check : SugarExpand.checkInstrs body = .ok ()
  resolve : ∀ (env : Resolve.Env) (ls : Resolve.Labels) (st : Resolve.TypeUses),
    env.locals = (dSpace n).toArray → (Resolve.instrs env ls body).run st = .ok (bb, st)
  detach : ∀ k, ∃ k', Target.detachList bb k = (bb, k', [])
  plain : ∀ i ∈ Target.preorderList body, PlainNodeL i

end Silmaril.Wasm.Wax.Full.Decompile.Param
