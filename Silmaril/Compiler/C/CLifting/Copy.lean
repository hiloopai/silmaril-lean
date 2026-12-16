module

public import Silmaril.Compiler.C.CLifting.Defs
public import Silmaril.Compiler.C.Sem.C1LirScalarStore.Defs

/-! A nested struct member copied to an out-parameter. The source and
destination use the same memory. In particular the value is a snapshot. -/

@[expose] public section
namespace Silmaril.Compiler.C.CLifting

open Cerberus Cerberus.Ail Compile.C Compile.C.Sem Silmaril.SSA.SimpleProfiles

/-- C2 formals and immutable pointer local in a journal size reader. -/
structure CopyFrame (fd : C1.FunDef) (x y z : Sym) (src dst journal : Ctype) : Prop where
  params : fd.params = [(x.number, .ptr src), (y.number, .ptr dst)]
  locals : fd.memLocals = []
  xReg : fd.locals.contains x.number && !fd.inMem.contains x.number
  yReg : fd.locals.contains y.number && !fd.inMem.contains y.number
  zReg : fd.locals.contains z.number && !fd.inMem.contains z.number
  zType : fd.locals[z.number]? = some (.ptr journal)
  xy : x.number ≠ y.number
  yz : y.number ≠ z.number
  xz : x.number ≠ z.number

/-- Check the cast, both member offsets, and the destination dereference. -/
structure Copy (P : C2.Prog) (g : Sym) where
  fd : C1.FunDef
  x : Sym
  y : Sym
  z : Sym
  src : Ctype
  dst : Ctype
  journal : Ctype
  init : TypedExpression
  rhs : TypedExpression
  lhs : TypedExpression
  lookup : P.funcs[g.number]? = some fd
  frame : CopyFrame fd x y z src dst journal
  ret : fd.ret = .int 4 true
  cast : ∃ qual t p u, init.node = .cast qual t p ∧ PointerRead x src p ∧ typeOf init = .ptr u
  read : ∃ qual t r inner outer point name leaf,
    rhs.node = .cast qual t r ∧ typeOf rhs = .int 8 true ∧
    r.node = .rvalue inner ∧ typeOf r = .int 8 true ∧ typeOf inner = .int 8 true ∧
    inner.node = .memberof outer name ∧ Member P z journal outer 24 point ∧
    C2.lvType outer = point ∧ P.member point name = .ok (0, leaf) ∧ ofCtype leaf = .int 8 true
  write : ∃ p, lhs.node = .unary .indirection p ∧ PointerRead y dst p ∧ typeOf lhs = .int 8 true
  block : ∃ bindings a b c assign zero, fd.body.node = .block bindings [a, b, c] ∧
    a.node = .declaration [(z, some init)] ∧ b.node = .expr assign ∧
    assign.node = .assign lhs rhs ∧ typeOf assign = .int 8 true ∧
    c.node = .return_ zero ∧ Literal zero 0

/-- The source bytes agree before the store. The destination is allocated
and backed, and need not be initialized. No interval separation is required. -/
structure CopyReady (m : C1.Memory) (G : Grants) (h : Heap) (p out : BitVec 64) : Prop where
  read : Allowed G.reads .i64 p 24
  write : Allowed G.writes .i64 out 0
  bytes : m.readBytes (p.toNat + 24) 8 = .ok (bytes h (window .i64 p 24)).toArray
  valid : m.valid out.toNat 8 = true
  writable : m.roTop ≤ out.toNat
  dataBound : m.sp ≤ C1.base + m.bytes.size
  initBound : m.sp ≤ C1.base + m.init.size

/-- The C1 memory gets the same eight little-endian bytes as the SSA
store, with initialization flags set. The enclosing frame is unchanged. -/
def copyResult (env : C1.Env) (out v : BitVec 64) : C1.Env :=
  { env with mem := C1LirScalarStore.written env.mem out.toNat (KBytes.unpack 8 v.toNat).toArray }

end Silmaril.Compiler.C.CLifting
