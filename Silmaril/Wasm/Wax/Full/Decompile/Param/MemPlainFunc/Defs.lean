module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs

@[expose] public section

/-! # One zero-parameter integer function after ordered plain memories

The generated modules have one type and one function, with no imports, exports,
locals or segments. The integer result width does not constrain the memory widths. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFunc

open Silmaril.Wasm.Wax.Full

def core (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (code : Wasm.Expr) : Wasm.Module :=
  { types := [⟨[⟨true, [], .func ⟨[], [.num (.int a.intType)]⟩⟩]⟩]
    memories := ms
    funcs := [⟨⟨⟨0, by decide⟩⟩, [], code⟩] }

def signature (a : Wasm.AddrType) : FuncType :=
  ⟨[], [Convert.numType (.int a.intType)]⟩

def typeDecl (a : Wasm.AddrType) : Located (ModuleField Loc) :=
  Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
    ⟨.func (signature a), none, true, none, none⟩)])

def fnDecl (a : Wasm.AddrType) (body : Instr Loc) : Located (ModuleField Loc) :=
  Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some (signature a)) (none, [body]) [])

def ast (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (body : Instr Loc) : Module Loc :=
  [typeDecl a] ++ (ms.zipIdx.map fun (mt, i) => Convert.memField {} i mt) ++ [fnDecl a body]

/-- Memory names and widths in declaration order, as read by the memory elaborator. -/
def bindings (ms : List Wasm.MemoryType) : List (String × AddrType) :=
  ms.zipIdx.map fun (mt, i) => (Convert.memName i, MemPlain.waxAddr mt.address)

def space (ms : List Wasm.MemoryType) : Resolve.Space :=
  ((bindings ms).map fun b => some b.1).toArray

def payload (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (body : List Target.BInstr) :
    Target.Module :=
  let result : Target.BValType := match a with | .i32 => .i32 | .i64 => .i64
  { types := [#[(none, { typ := .func { params := #[], results := #[result] },
                          supertype := none, final := true, descriptor := none, describes := none })]]
    functions := [0]
    memories := ms.map Bridge.toTargetMem
    code := [{ locals := [], body }] }

/-- The body elaborates at the original locations and emits code without allocating locals. -/
def Lowers (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (body : Instr Loc)
    (code : List Target.TInstr) : Prop :=
  ∀ i, relocInstr Loc.dummy i = body →
    ∀ (refs : List (String × String × Bool)) (env : Elab.ModuleEnv),
      (Elab.Memory.Env.ofModule env).memories = bindings ms → ∀ loc,
      ∃ y store, Elab.run env (Elab.elabFuncWith (Elab.configWith refs false) []
        (signature a).results [i] loc) = .ok ([y], store) ∧
        ∀ L info st,
          ((Lower.lowerWith (Lower.lanesWith L) y).run ⟨store, info⟩).run st = .ok (code, st)

/-- Facts about the body's interaction with the module-level passes. -/
structure Resolves (ms : List Wasm.MemoryType) (code : List Target.TInstr)
    (body : List Target.BInstr) : Prop where
  preorder : Target.preorderList code = code
  typeRefs : code.flatMap Lower.typeRefs = []
  lowerRefFuncs : Lower.refFuncs code = []
  sugar : SugarExpand.instrs code = code
  checkSugar : SugarExpand.checkInstrs code = .ok ()
  refFuncs : Resolve.refFuncs code = []
  labels : Resolve.labelNames code = []
  resolve : ∀ env : Resolve.Env, env.memories = space ms → ∀ labels : Resolve.Labels,
    Resolve.instrs env labels code = pure body
  detach : Target.detachHints body = (body, [])

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFunc
