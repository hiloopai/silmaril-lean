module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Payload

/-! Sorted interpretation of the scalar, loaded-value, Event and PNVI fragment of the
printed queue. Reification uses only the declared signature and lexical
scope. Truth is checked separately, after elaboration. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue
open Silmaril.Logic.Smt SameLoc PostPopVC.Body1

inductive Ty where
  | bool | int | event | kind | order | addr | ptr
  | ib | ity | basic | ctype | lint | lptr | base | cells | larray | payload
  deriving DecidableEq

inductive Action where
  | load | store | rmw | fence | kill | memop
  deriving DecidableEq

abbrev Ty.Val : Ty → Type
  | .bool => Bool
  | .int => Int
  | .event => Event
  | .kind => Action
  | .order => Fin 16
  | .addr => Address
  | .ptr => Pointer Address
  | .ib => IntBase
  | .ity => IntType
  | .basic => Basic
  | .ctype => CType
  | .lint => Loaded Int
  | .lptr => Loaded (Pointer Address)
  | .base => Base
  | .cells => Cells
  | .larray => Loaded Cells
  | .payload => Payload

def Ty.equal : (t : Ty) → t.Val → t.Val → Bool
  | .bool, x, y => x == y
  | .int, x, y => x == y
  | .event, x, y => x == y
  | .kind, x, y => x == y
  | .order, x, y => x == y
  | .addr, x, y => x == y
  | .ptr, .allocated p x, .allocated q y => p == q && x == y
  | .ptr, .null, .null | .ptr, .fn, .fn => true
  | .ptr, _, _ => false
  | .ib, a, b => decide (a = b)
  | .ity, a, b => decide (a = b)
  | .basic, a, b => decide (a = b)
  | .ctype, a, b => decide (a = b)
  | .lint, a, b => decide (a = b)
  | .lptr, a, b => decide (Base.pointer a = Base.pointer b)
  | .base, a, b => decide (a = b)
  | .cells, a, b => a.equal b
  | .larray, a, b => arrayEqual a b
  | .payload, a, b => a.equal b

/-- Closed operator set. No unary operator can inspect the representation
of an array or distinguish extensionally equal arrays. -/
inductive Unary : Ty → Ty → Type where
  | signed : Unary .ib .ity
  | integer : Unary .ity .basic
  | basic : Unary .basic .ctype
  | specified : Unary .int .lint
  | unspecified : Unary .ctype .lint
  | baseInt : Unary .lint .base
  | base : Unary .base .payload
  | toBase : Unary .payload .base
  | toArray : Unary .payload .larray
  | toInt : Unary .base .lint
  | toPtr : Unary .base .lptr
  | specifiedInt : Unary .lint .bool
  | unspecifiedInt : Unary .lint .bool
  | specifiedPtr : Unary .lptr .bool
  | unspecifiedPtr : Unary .lptr .bool
  | specifiedArray : Unary .larray .bool
  | unspecifiedArray : Unary .larray .bool
  | isBase : Unary .payload .bool
  | isInt : Unary .base .bool
  | isPtr : Unary .base .bool
  | intValue : Unary .lint .int
  | intType : Unary .lint .ctype
  | arrayValue : Unary .larray .cells
  | arrayType : Unary .larray .ctype

def Unary.act : {s t : Ty} → Unary s t → s.Val → t.Val
  | _, _, .signed => IntType.signed
  | _, _, .integer => Basic.integer
  | _, _, .basic => CType.basic
  | _, _, .specified => Loaded.specified
  | _, _, .unspecified => Loaded.unspecified
  | _, _, .baseInt => Base.integer
  | _, _, .base => Payload.base
  | _, _, .toBase => Payload.getBase
  | _, _, .toArray => Payload.getArray
  | _, _, .toInt => Base.getInt
  | _, _, .toPtr => Base.getPtr
  | _, _, .specifiedInt => Loaded.spec
  | _, _, .unspecifiedInt => (fun x => !x.spec)
  | _, _, .specifiedPtr => Loaded.spec
  | _, _, .unspecifiedPtr => (fun x => !x.spec)
  | _, _, .specifiedArray => Loaded.spec
  | _, _, .unspecifiedArray => (fun x => !x.spec)
  | _, _, .isBase => Payload.isBase
  | _, _, .isInt => Base.isInt
  | _, _, .isPtr => (fun x => !x.isInt)
  | _, _, .intValue => (Loaded.payload 0)
  | _, _, .intType => Loaded.ctype
  | _, _, .arrayValue => (Loaded.payload zeroArray)
  | _, _, .arrayType => Loaded.ctype

/-- Scalar components of a fresh call frame. Unused fields are inaccessible
to a decoded body because only its declared formals are in scope. -/
structure Scalars where
  i : Int := 0
  j : Int := 0
  a : Address := ⟨0⟩

structure Extension where
  pnvi : Completion
  sc : Event → Int

def chosen : Extension := ⟨satisfying,fun _ => 0⟩

/-- Calls close over the resolved definition, never an assumed application
result. Formal arguments have a fresh frame. Lets are substituted while
checking, with their original syntax retained in the occurrence table. -/
inductive Term : Ty → Type where
  | lit {s : Ty} (v : s.Val) : Term s
  | first : Term .event
  | second : Term .event
  | sc : Term .int
  | int₀ : Term .int
  | int₁ : Term .int
  | address : Term .addr
  | callInt {s} (body : Term s) (a : Term .int) : Term s
  | callInts {s} (body : Term s) (a b : Term .int) : Term s
  | callAddr {s} (body : Term s) (a : Term .addr) : Term s
  | unary {s t : Ty} (op : Unary s t) (a : Term s) : Term t
  | mod (a b : Term .int) : Term .int
  | select (a : Term .cells) (i : Term .int) : Term .base
  | store (a : Term .cells) (i : Term .int) (v : Term .base) : Term .cells
  | call₀ {s} (body : Term s) : Term s
  | call₁ {s} (body : Term s) (x : Term .event) : Term s
  | call₂ {s} (body : Term s) (x y : Term .event) : Term s
  | eq {s} (a b : Term s) : Term .bool
  | ite {s} (p : Term .bool) (a b : Term s) : Term s
  | conj (p q : Term .bool) : Term .bool
  | disj (p q : Term .bool) : Term .bool
  | neg (p : Term .bool) : Term .bool
  | lt (x y : Term .int) : Term .bool
  | le (x y : Term .int) : Term .bool
  | minus (x : Term .int) : Term .int
  | add (x y : Term .int) : Term .int
  | mul (x y : Term .int) : Term .int
  | addr (i : Term .int) : Term .addr
  | ptr (p : Term .int) (a : Term .addr) : Term .ptr
  | index (a : Term .addr) : Term .int
  | get (p : Term .ptr) : Term .addr

def Term.run (c : Extension) (x y : Event) (frame : Scalars) : {s : Ty} → Term s → s.Val
  | _, .lit v => v
  | _, .first => x
  | _, .second => y
  | _, .sc => c.sc x
  | _, .call₀ f => f.run c .e0 .e0 {}
  | _, .call₁ f a => f.run c (a.run c x y frame) .e0 {}
  | _, .call₂ f a b => f.run c (a.run c x y frame) (b.run c x y frame) {}
  | _, .eq (s := s) a b => s.equal (a.run c x y frame) (b.run c x y frame)
  | _, .ite p a b => if p.run c x y frame then a.run c x y frame else b.run c x y frame
  | _, .conj p q => p.run c x y frame && q.run c x y frame
  | _, .disj p q => p.run c x y frame || q.run c x y frame
  | _, .neg p => !(p.run c x y frame)
  | _, .lt a b => decide (a.run c x y frame < b.run c x y frame)
  | _, .le a b => decide (a.run c x y frame ≤ b.run c x y frame)
  | _, .minus a => -(a.run c x y frame)
  | _, .add a b => a.run c x y frame + b.run c x y frame
  | _, .mul a b => a.run c x y frame * b.run c x y frame
  | _, .addr i => ⟨i.run c x y frame⟩
  | _, .ptr p a => .allocated (p.run c x y frame) (a.run c x y frame)
  | _, .index a => (a.run c x y frame).index
  | _, .get p => c.pnvi.getAddr (p.run c x y frame)
  | _, .int₀ => frame.i
  | _, .int₁ => frame.j
  | _, .address => frame.a
  | _, .callInt f a => f.run c .e0 .e0 {i := a.run c x y frame}
  | _, .callInts f a b => f.run c .e0 .e0 {i := a.run c x y frame, j := b.run c x y frame}
  | _, .callAddr f a => f.run c .e0 .e0 {a := a.run c x y frame}
  | _, .unary op a => op.act (a.run c x y frame)
  | _, .mod a b => intMod (a.run c x y frame) (b.run c x y frame)
  | _, .select a i => (a.run c x y frame).select (i.run c x y frame)
  | _, .store a i v => (a.run c x y frame).store (i.run c x y frame) (v.run c x y frame)

def Term.eval (c : Extension) (x y : Event) {s : Ty} (t : Term s) := t.run c x y {}

abbrev Packed := (s : Ty) × Term s

def expect (s : Ty) (a : Packed) : Option (Term s) :=
  if h : a.1 = s then some (h ▸ a.2) else none

inductive Arity where
  | zero | one | two | int | ints | addr
  deriving DecidableEq

structure Binding where
  arity : Arity
  body : Packed

abbrev Table := List (String × Binding)
abbrev Locals := List (String × Packed)

def Binding.call (f : Binding) (args : List Packed) : Option Packed := do
  let ⟨s,b⟩ := f.body
  match f.arity, args with
  | .zero, [] => return ⟨s,.call₀ b⟩
  | .one, [x] => return ⟨s,.call₁ b (← expect .event x)⟩
  | .two, [x,y] => return ⟨s,.call₂ b (← expect .event x) (← expect .event y)⟩
  | .int, [x] => return ⟨s,.callInt b (← expect .int x)⟩
  | .ints, [x,y] => return ⟨s,.callInts b (← expect .int x) (← expect .int y)⟩
  | .addr, [x] => return ⟨s,.callAddr b (← expect .addr x)⟩
  | _, _ => none

/-- Typed unary smart constructor. Only the explicit printer operators
below and in Complete are reachable from input syntax. -/
def unary (s t : Ty) (op : Unary s t) (a : Packed) : Option Packed := do
  return ⟨t,.unary op (← expect s a)⟩

def builtinOp (name : String) (args : List Packed) : Option Packed := do
  match name, args with
  | "=", [⟨s,a⟩,b] => return ⟨.bool,.eq a (← expect s b)⟩
  | "ite", [p,⟨s,a⟩,b] => return ⟨s,.ite (← expect .bool p) a (← expect s b)⟩
  | "not", [p] => return ⟨.bool,.neg (← expect .bool p)⟩
  | "=>", [p,q] => return ⟨.bool,.disj (.neg (← expect .bool p)) (← expect .bool q)⟩
  | "and", a :: b :: rest | "or", a :: b :: rest =>
    let xs ← (b :: rest).mapM (expect .bool)
    return ⟨.bool,xs.foldl (if name == "and" then Term.conj else Term.disj) (← expect .bool a)⟩
  | "<", [a,b] => return ⟨.bool,.lt (← expect .int a) (← expect .int b)⟩
  | ">", [a,b] => return ⟨.bool,.lt (← expect .int b) (← expect .int a)⟩
  | "<=", [a,b] => return ⟨.bool,.le (← expect .int a) (← expect .int b)⟩
  | "-", [a] => return ⟨.int,.minus (← expect .int a)⟩
  | "+", [a,b] => return ⟨.int,.add (← expect .int a) (← expect .int b)⟩
  | "*", [a,b] => return ⟨.int,.mul (← expect .int a) (← expect .int b)⟩
  | "addr_pnvi", [i] => return ⟨.addr,.addr (← expect .int i)⟩
  | "ptr_pnvi", [p,a] => return ⟨.ptr,.ptr (← expect .int p) (← expect .addr a)⟩
  | "get_addr", [p] => return ⟨.addr,.get (← expect .ptr p)⟩
  | "get_index_pnvi", [a] => return ⟨.int,.index (← expect .addr a)⟩
  | ">=", [a,b] => return ⟨.bool,.le (← expect .int b) (← expect .int a)⟩
  | "-", [a,b] => return ⟨.int,.add (← expect .int a) (.minus (← expect .int b))⟩
  | "+", [a,b,c] => return ⟨.int,.add (.add (← expect .int a) (← expect .int b)) (← expect .int c)⟩
  | "mod", [a,b] => return ⟨.int,.mod (← expect .int a) (← expect .int b)⟩
  | "signed_ity", [a] => unary .ib .ity .signed a
  | "integer_bty", [a] => unary .ity .basic .integer a
  | "basic_ty", [a] => unary .basic .ctype .basic a
  | "specified_Int", [a] => unary .int .lint .specified a
  | "unspecified_Int", [a] => unary .ctype .lint .unspecified a
  | "base_loaded_int", [a] => unary .lint .base .baseInt a
  | "loaded_ty_base", [a] => unary .base .payload .base a
  | "_loaded_ty_base", [a] => unary .payload .base .toBase a
  | "_loaded_ty_array", [a] => unary .payload .larray .toArray a
  | "_base_loaded_int", [a] => unary .base .lint .toInt a
  | "_base_loaded_ptr", [a] => unary .base .lptr .toPtr a
  | "select", [a,i] => return ⟨.base,.select (← expect .cells a) (← expect .int i)⟩
  | "store", [a,i,v] =>
    return ⟨.cells,.store (← expect .cells a) (← expect .int i) (← expect .base v)⟩
  | _, _ => none

def applyOp (fs : Table) (name : String) (args : List Packed) : Option Packed :=
  match builtinOp name args with
  | some v => some v
  | none => if args.isEmpty then none else (fs.lookup name).bind (·.call args)

def atom (fs : Table) (env : Locals) (n : String) : Option Packed := do
  if let some x := env.lookup n then return x
  match n with
  | "true" => return ⟨.bool,.lit true⟩
  | "false" => return ⟨.bool,.lit false⟩
  | "Load" => return ⟨.kind,.lit .load⟩
  | "Store" => return ⟨.kind,.lit .store⟩
  | "RMW" => return ⟨.kind,.lit .rmw⟩
  | "int_ibty" => return ⟨.ib,.lit .int⟩
  | "NA" => return ⟨.order,.lit 0⟩
  | "null_pnvi" => return ⟨.ptr,.lit .null⟩
  | "fn_pnvi" => return ⟨.ptr,.lit .fn⟩
  | _ =>
    if let some e := event (.atom n) then return ⟨.event,.lit e⟩
    if let some f := fs.lookup n then return ← f.call []
    return ⟨.int,.lit (← numeral (.atom n))⟩

/-- Every simultaneous RHS sees the old scope. Only the printer's a!N
binder family is admitted. Ill-typed unused terms are rejected too. -/
def reify (fs : Table) (env : Locals) : Nat → SE → Option Packed
  | 0, _ => none
  | _+1, .atom n => atom fs env n
  | k+1, .list [.atom "let",.list (b :: bs),body] => do
    let locals ← (b :: bs).mapM fun binding => do
      let .list [.atom n,rhs] := binding | none
      let 'a' :: '!' :: ds := n.toList | none
      guard ((digits 10 decVal ds).isSome)
      return (n,← reify fs env k rhs)
    guard (decide (locals.map Prod.fst).Nodup)
    reify fs (locals ++ env) k body
  | k+1, .list (.atom n :: args) => do
    applyOp fs n (← args.mapM (reify fs env k))
  | _, _ => none

def formula (fs : Table) (r : SE) : Option (Term .bool) := do
  expect .bool (← reify fs [] 24 r)

def checkRoot (fs : Table) (c : Extension) (r : SE) : Bool :=
  (formula fs r).any fun e => e.eval c .e0 .e0

def TrueAt (fs : Table) (c : Extension) (r : SE) : Prop :=
  ∃ e, formula fs r = some e ∧ e.eval c .e0 .e0 = true

def sort? : String → Option Ty
  | "Bool" => some .bool
  | "Int" => some .int
  | "Event" => some .event
  | "EventType" => some .kind
  | "MemordType" => some .order
  | "Addr_PNVI" => some .addr
  | "Ptr_PNVI" => some .ptr
  | "Loaded_Int" => some .lint
  | "Loaded_ty" => some .payload
  | _ => none

/-- Independent signature of the printed fragment. Keep the spelling of
the quoted multiplier. No constructor or local can shadow a declaration. -/
def signature : String → Option (Arity × Ty)
  | "base_addr_1!138" => some (.zero,.addr)
  | "_501_518!79" | "?_483!71" | "_502_546!107" | "_504_558!119"
  | "_509_511!72" | "_506_570!131" => some (.zero,.ptr)
  | "_488_545!106" => some (.zero,.bool)
  | "|align_multiplier: 1!186|" => some (.zero,.int)
  | "co_clk!153" | "aid!164" | "sb_rf!184" | "tid!163" => some (.one,.int)
  | "addr!159" | "addr_max!158" => some (.one,.addr)
  | "guard!162" => some (.one,.bool)
  | "rf_inv!155" => some (.one,.event)
  | "memord!160" => some (.one,.order)
  | "etype!161" => some (.one,.kind)
  | "asw!151" | "crit!146" | "ctrl_dep!147" | "data_dep!148" | "psc!167"
  | "addr_dep!149" | "sb!183" | "same_loc!154" | "po!152" => some (.two,.bool)
  | "conflict!166" | "hbf!172" | "psc_f!168" | "fr!175" | "rs_prime!181"
  | "eco!174" | "sw_prime!179" | "hb!177" | "sw!178" | "fhb!173" | "rfstar!182"
  | "hb!145" | "race!165" | "scb!170" | "rs!180" | "mo!176" | "sb_neq_loc!171"
  | "psc_base!169" => some (.two,.bool)
  | "n_457_572!133" | "|ivmax(\"(basic_ty (integer_bty (unsigned_ity intptr_t_ibty)))\")!33|"
  | "|ivmin(\"(basic_ty (integer_bty (signed_ity long_long_ibty)))\")!10|"
  | "|sizeof(\"(basic_ty (integer_bty (unsigned_ity long_long_ibty)))\")!48|"
  | "|ivmin(\"(basic_ty (integer_bty (unsigned_ity ichar_ibty)))\")!12|"
  | "|sizeof(\"(basic_ty (integer_bty bool_ity))\")!51|"
  | "|ivmax(\"(basic_ty (integer_bty (signed_ity int_ibty)))\")!24|"
  | "|sizeof(\"(basic_ty (integer_bty (signed_ity ichar_ibty)))\")!38|" | "n_457_565!126"
  | "|ivmax(\"(basic_ty (integer_bty (signed_ity intptr_t_ibty)))\")!27|"
  | "|ivmin(\"(basic_ty (integer_bty size_t_ity))\")!20|"
  | "|sizeof(\"(basic_ty (integer_bty ptrdiff_t_ity))\")!53|"
  | "|ivmax(\"(basic_ty (integer_bty (signed_ity short_ibty)))\")!23|"
  | "|ivmin(\"(basic_ty (integer_bty (unsigned_ity long_long_ibty)))\")!16|"
  | "|ivmax(\"(basic_ty (integer_bty (unsigned_ity int_ibty)))\")!30|"
  | "|sizeof(\"(basic_ty (integer_bty (unsigned_ity int_ibty)))\")!46|" | "_499_522!83"
  | "|ivmin(\"(basic_ty (integer_bty (signed_ity short_ibty)))\")!7|"
  | "|ivmax(\"(basic_ty (integer_bty char_ity))\")!34|"
  | "|ivmax(\"(basic_ty (integer_bty bool_ity))\")!35|" | "r_396_552!113"
  | "|ivmin(\"(basic_ty (integer_bty (signed_ity intptr_t_ibty)))\")!11|"
  | "|sizeof(\"(basic_ty (integer_bty (unsigned_ity intptr_t_ibty)))\")!49|"
  | "|ivmax(\"(basic_ty (integer_bty size_t_ity))\")!36|"
  | "|sizeof(\"(basic_ty (integer_bty (signed_ity int_ibty)))\")!40|"
  | "|ivmin(\"(basic_ty (integer_bty (signed_ity ichar_ibty)))\")!6|"
  | "|ivmax(\"(basic_ty (integer_bty (signed_ity ichar_ibty)))\")!22|"
  | "|sizeof(\"(basic_ty (integer_bty (unsigned_ity ichar_ibty)))\")!44|" | "_490_544!105"
  | "|sizeof(\"(basic_ty (integer_bty (unsigned_ity short_ibty)))\")!45|"
  | "|sizeof(\"(basic_ty (integer_bty (signed_ity long_long_ibty)))\")!42|"
  | "|ivmin(\"(basic_ty (integer_bty char_ity))\")!18|" | "n_457_513!74"
  | "|ivmax(\"(basic_ty (integer_bty (unsigned_ity long_ibty)))\")!31|"
  | "|sizeof(\"(basic_ty (integer_bty (signed_ity short_ibty)))\")!39|"
  | "|ivmin(\"(basic_ty (integer_bty (unsigned_ity short_ibty)))\")!13|"
  | "|ivmin(\"(basic_ty (integer_bty ptrdiff_t_ity))\")!21|"
  | "|ivmax(\"(basic_ty (integer_bty (unsigned_ity ichar_ibty)))\")!28|"
  | "|ivmax(\"(basic_ty (integer_bty ptrdiff_t_ity))\")!37|"
  | "|ivmax(\"(basic_ty (integer_bty (unsigned_ity long_long_ibty)))\")!32|"
  | "|ivmin(\"(basic_ty (integer_bty (unsigned_ity long_ibty)))\")!15|"
  | "|ivmax(\"(basic_ty (integer_bty (unsigned_ity short_ibty)))\")!29|"
  | "|ivmin(\"(basic_ty (integer_bty (unsigned_ity int_ibty)))\")!14|"
  | "|sizeof(\"(basic_ty (integer_bty (signed_ity intptr_t_ibty)))\")!43|"
  | "|ivmin(\"(basic_ty (integer_bty (unsigned_ity intptr_t_ibty)))\")!17|" | "n_457_560!121"
  | "|ivmin(\"(basic_ty (integer_bty (signed_ity int_ibty)))\")!8|"
  | "|ivmin(\"(basic_ty (integer_bty bool_ity))\")!19|" | "_494_534!95"
  | "|ivmin(\"(basic_ty (integer_bty (signed_ity long_ibty)))\")!9|"
  | "|ivmax(\"(basic_ty (integer_bty (signed_ity long_ibty)))\")!25|"
  | "|sizeof(\"(basic_ty (integer_bty char_ity))\")!50|" | "_498_521!82"
  | "|ivmax(\"(basic_ty (integer_bty (signed_ity long_long_ibty)))\")!26|"
  | "|sizeof(\"(basic_ty (integer_bty (unsigned_ity long_ibty)))\")!47|" | "_493_533!94"
  | "|sizeof(\"(basic_ty (integer_bty size_t_ity))\")!52|"
  | "|sizeof(\"(basic_ty (integer_bty (signed_ity long_ibty)))\")!41|" | "n_457_553!114"
  | "n_457_548!109" => some (.zero,.int)
  | "load__506_570!142" | "_489_543!104" | "_491_531!92" | "_507_571!132" | "_496_519!80"
  | "_492_532!93" | "_505_559!120" | "_510_512!73" | "_497_520!81" | "_503_547!108"
  | "|ret_read_g_484{104}!144|" | "load__501_518!139" => some (.zero,.lint)
  | "|is_unsigned(\"(basic_ty (integer_bty (unsigned_ity long_ibty)))\")!63|"
  | "|is_unsigned(\"(basic_ty (integer_bty (unsigned_ity intptr_t_ibty)))\")!65|"
  | "|is_unsigned(\"(basic_ty (integer_bty (signed_ity ichar_ibty)))\")!54|"
  | "|is_unsigned(\"(basic_ty (integer_bty (unsigned_ity int_ibty)))\")!62|"
  | "|is_unsigned(\"(basic_ty (integer_bty (unsigned_ity long_long_ibty)))\")!64|"
  | "|is_unsigned(\"(basic_ty (integer_bty (signed_ity long_ibty)))\")!57|"
  | "|is_unsigned(\"(basic_ty (integer_bty (unsigned_ity short_ibty)))\")!61|"
  | "|is_unsigned(\"(basic_ty (integer_bty (signed_ity long_long_ibty)))\")!58|"
  | "|is_unsigned(\"(basic_ty (integer_bty (signed_ity intptr_t_ibty)))\")!59|"
  | "|is_unsigned(\"(basic_ty (integer_bty (unsigned_ity ichar_ibty)))\")!60|"
  | "|is_unsigned(\"(basic_ty (integer_bty (signed_ity int_ibty)))\")!56|"
  | "|is_unsigned(\"(basic_ty (integer_bty (signed_ity short_ibty)))\")!55|"
      => some (.zero,.bool)
  | "rval!157" | "wval!156" => some (.one,.payload)
  | "mod0" => some (.ints,.int)
  | "__bmc_builtin_bin_exp!0" | "__alloc_max!2" | "__alloc_min!1" => some (.int,.int)
  | "is_dynamic_alloc!5" => some (.int,.bool)
  | "is_atomic!3" => some (.addr,.bool)
  | _ => none

/-- The supported model bodies are independent. They see their own
formals, no other definition and no unprinted constant. -/
def definition (r : SE) : Option (String × Binding) := do
  let .list [.atom "define-fun",.atom n,.list args,.atom ty,b] := r | none
  let x : String × Packed := ("x!0",⟨.event,.first⟩)
  let y : String × Packed := ("x!1",⟨.event,.second⟩)
  let (arity,env) ← match args with
    | [] => some (Arity.zero,[])
    | [.list [.atom "x!0",.atom "Event"]] => some (.one,[x])
    | [.list [.atom "x!0",.atom "Event"],.list [.atom "x!1",.atom "Event"]] =>
      some (.two,[x,y])
    | [.list [.atom "x!0",.atom "Int"]] => some (.int,[("x!0",⟨.int,.int₀⟩)])
    | [.list [.atom "x!0",.atom "Int"],.list [.atom "x!1",.atom "Int"]] =>
      some (.ints,[("x!0",⟨.int,.int₀⟩),("x!1",⟨.int,.int₁⟩)])
    | [.list [.atom "x!0",.atom "Addr_PNVI"]] => some (.addr,[("x!0",⟨.addr,.address⟩)])
    | _ => none
  let s ← sort? ty
  guard (decide (signature n = some (arity,s)))
  let body ← reify [] env 40 b
  return (n,⟨arity,⟨s,← expect s body⟩⟩)

def scDecl : String × Binding := ("sc!185",⟨.one,⟨.int,.sc⟩⟩)

abbrev Rows := List (Nat × SE)

def interpret (ds : Rows) : Option Table := do
  let defs ← ds.mapM fun d => definition d.2
  let fs := scDecl :: defs
  if (fs.map Prod.fst).Nodup then some fs else none

/-- Pad unused arguments only after checking arity. Every tuple of
the declared domain occurs as the Event and scalar frames vary. -/
def Arity.inputs (x y : Event) (p : Scalars) : Arity → List Packed
  | .zero => []
  | .one => [⟨.event,.lit x⟩]
  | .two => [⟨.event,.lit x⟩,⟨.event,.lit y⟩]
  | .int => [⟨.int,.lit p.i⟩]
  | .ints => [⟨.int,.lit p.i⟩,⟨.int,.lit p.j⟩]
  | .addr => [⟨.addr,.lit p.a⟩]

abbrev Value := (s : Ty) × s.Val

def invoke (fs : Table) (c : Extension) (name : String) (args : List Packed) : Option Value := do
  let ⟨s,t⟩ ← (← fs.lookup name).call args
  return ⟨s,t.eval c .e0 .e0⟩

def Binding.denote (f : Binding) (c : Extension) (x y : Event) (p : Scalars) : Value :=
  let ⟨s,b⟩ := f.body
  match f.arity with
  | .zero => ⟨s,b.eval c .e0 .e0⟩
  | .one => ⟨s,b.eval c x .e0⟩
  | .two => ⟨s,b.eval c x y⟩
  | .int => ⟨s,b.run c .e0 .e0 {i := p.i}⟩
  | .ints => ⟨s,b.run c .e0 .e0 {i := p.i, j := p.j}⟩
  | .addr => ⟨s,b.run c .e0 .e0 {a := p.a}⟩

def Preserves (fs : Table) (ds : Rows) : Prop :=
  ∀ d ∈ ds, ∃ n f, definition d.2 = some (n,f) ∧ fs.lookup n = some f ∧
    ∀ c x y p, invoke fs c n (f.arity.inputs x y p) = some (f.denote c x y p)

def check (fs : Table) (c : Extension) (rs : Rows) :=
  rs.all fun r => checkRoot fs c r.2

def AllTrue (fs : Table) (c : Extension) (rs : Rows) : Prop :=
  ∀ r ∈ rs, TrueAt fs c r.2

/-- Equality of ordered occurrences, before let elimination. -/
def matchesRows (get : Nat → Option SE) (rs : Rows) : Bool :=
  rs.all fun (i,x) => decide (get i = some x)

def Attached (get : Nat → Option SE) (rs : Rows) : Prop :=
  ∀ r ∈ rs, get r.1 = some r.2

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue
