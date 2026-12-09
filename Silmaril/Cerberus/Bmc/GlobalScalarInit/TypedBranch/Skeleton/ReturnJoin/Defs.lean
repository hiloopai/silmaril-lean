module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.Check.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Semantics.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin

open Silmaril.Logic.Smt GuardBinding
open MemoryAssertions (AstSort)
open ExactRf (Tree ua ctor acc app eq ite andT orT vint)

structure Slot where
  role : String
  localIndex : Nat
  absolute : Nat
  constructed : Nat
  installed : Nat
  deriving BEq

structure Slice where
  iteration : Nat
  original : Nat
  primitive : Nat
  input : Nat
  rhs : Nat
  guard : Nat
  primitiveValue : Nat
  extracted : Nat
  slots : List Slot
  constants : List (Nat × Nat)
  ast : MemoryAssertions.Capture

structure Capture where
  functionKey : Nat
  slices : List Slice

def slotOf : SE → Option Slot
  | .list [.atom role,k,s,a,b] => do return ⟨role,← natural k,← natural s,← natural a,← natural b⟩
  | _ => none

def sliceOf (fn : Nat) : SE → Option Slice
  | .list [.atom "execution",i,.list [.atom "operands",r,p,x,y,g,pv,v],.list [.atom "slots",.list ss],
      .list [.atom "constants",.list cs],.list [.atom "sorts",.list sorts],.list [.atom "decls",.list ds],
      .list [.atom "terms",.list ts]] => do
    let ast ← MemoryAssertions.decodePayload (.atom (toString fn)) (List.replicate 4 (.atom "0")) [] [] sorts ds ts
    return ⟨← natural i,← natural r,← natural p,← natural x,← natural y,← natural g,← natural pv,← natural v,
      ← ss.mapM slotOf,← cs.mapM Projected.edgeOf,ast⟩
  | _ => none

def decode (input : String) : Option Capture := do
  if input.utf8ByteSize > 128*1024 then none else
    let some [.list (.atom "return-v1" :: .list [.atom "stage",.atom "generic-model-before-block"] ::
      .list [.atom "pin",.atom "b3e11ea334e95359907d4abf9194f0e7fedc6c6a"] :: .list [.atom "function-key",k] :: ss)] :=
      readForms input.toUTF8.data.toList | none
    let fn ← natural k
    if ss.isEmpty || ss.length > 32 then none else return ⟨fn,← ss.mapM (sliceOf fn)⟩

def Slice.slot (s : Slice) (role : String) (i : Nat) := s.slots.find? (fun q => q.role == role && q.localIndex == i)
def Slice.tree (s : Slice) := ExactRf.matchesTree s.ast 56

def inputName := "_507_571!132"
def nName := "n_457_572!133"
def retName := "ret_read_g_484{104}!144"
def inputTerm := ua vint inputName
def nTerm := ua .int nName
def retTerm := ua vint retName
def loTerm := ua .int Semantics.Decision.minName
def hiTerm := ua .int Semantics.Decision.maxName
def unsignedTerm := ua .bool Semantics.Decision.unsignedName
def primitiveTerm := ua vint (ExactRf.Semantics.readValueName 1)
def isSpecified := Tree.test vint "specified_Int" [.int] inputTerm
def field := acc .int "get_Int" "specified_Int" inputTerm
def bv (k : Bool) := CatSource.bool k
def neg (t : Tree) := ExactRf.b "not" "not" [t]
def le (a b : Tree) := ExactRf.b "le" "<=" [a,b]
def inRange := andT [le loTerm nTerm, le nTerm hiTerm]
def rName (signed : Bool) := if signed then "r_396_576!137" else "r_396_574!135"
def dName (signed : Bool) := if signed then "dlt_395_575!136" else "dlt_395_573!134"
def rTerm (signed : Bool) := ua .int (rName signed)
def dTerm (signed : Bool) := ua .int (dName signed)
def converted (minusOne : Nat) (signed : Bool) :=
  let r := rTerm signed
  ite .int (le r hiTerm) r (app .int "add" "+" [r,app .int "mul" "*" [.ref .int minusOne,dTerm signed]])

def signedType :=
  let dt := PointerSupport.datatype
  ctor ExactRf.ctype "basic_ty" [ctor (dt "BasicType") "integer_bty"
    [ctor (dt "IntegerType") "signed_ity" [ctor (dt "IntegerBaseType") "int_ibty"]]]

def rhsTree (minusOne : Nat) := ite vint isSpecified
  (ctor vint "specified_Int" [ite .int inRange nTerm
    (ite .int unsignedTerm (converted minusOne false) (converted minusOne true))])
  (ctor vint "unspecified_Int" [signedType])

def destructTree := orT [neg isSpecified, andT [isSpecified, eq nTerm field]]
def isUnspecified := Tree.test vint "unspecified_Int" [ExactRf.ctype] inputTerm

def converterTrees (one minusOne : Nat) : List Tree :=
  let side signed := if signed then unsignedTerm else neg unsignedTerm
  let modulus signed := eq (rTerm signed) (app .int "mod" "mod" [nTerm,dTerm signed])
  let width signed := eq (dTerm signed) (app .int "add" "+"
    [.ref .int one,hiTerm,app .int "mul" "*" [.ref .int minusOne,loTerm]])
  let checks signed := [orT [side signed,inRange,modulus signed,neg isSpecified],
    orT [side signed,inRange,neg isSpecified,width signed]]
  checks true ++ checks false ++ [orT [isUnspecified,neg (andT [neg isSpecified,isUnspecified])],
    destructTree,eq (ua ExactRf.ptr "_506_570!131") (ua ExactRf.ptr "?_483!71"),eq inputTerm primitiveTerm]

def Slice.intRef (s : Slice) (n : Int) : Option Nat := s.ast.terms.findIdx? (· == .int n)

def slotTree (s : Slice) (role : String) (i : Nat) (t : Tree) :=
  (s.slot role i).any (fun q => s.tree q.installed t)

def exact (s : Slice) : Bool :=
  let names := (s.ast.decls.filter (·.op == "uninterpreted")).toList.map (·.name)
  MemoryAssertions.tablesOk s.ast && names == names.eraseDups && ((do
    let m ← s.intRef (-1)
    let one ← s.intRef 1
    let lo ← s.intRef (-2147483648)
    let hi ← s.intRef 2147483647
    return s.tree s.original retTerm && s.tree s.primitive primitiveTerm && s.tree s.input inputTerm &&
      s.tree s.guard (ExactRf.guard (CatSource.ev 5)) && s.tree s.rhs (rhsTree m) &&
      slotTree s "impl" 2 (eq loTerm (.ref .int lo)) && slotTree s "impl" 18 (eq hiTerm (.ref .int hi)) &&
      ((converterTrees one m).zipIdx).all (fun (t,i) => slotTree s "bind-let" i t) &&
      slotTree s "return" 0 (bv true) &&
      slotTree s "return" 1 (eq (.ref vint s.original) (.ref vint s.rhs))) : Option Bool).getD false

/-- Small proof input: full trees at the required installed slots. Constructed
assertions and extra converter constraints are retained and checked separately. -/
structure Core (s : Slice) where
  minusOne : Nat
  binding : Slot
  destruct : Slot
  load : Slot
  numeral : s.ast.terms[minusOne]? = some (.int (-1))
  original : s.tree s.original retTerm = true
  primitive : s.tree s.primitive primitiveTerm = true
  ret : s.tree binding.installed (eq retTerm (rhsTree minusOne)) = true
  unpack : s.tree destruct.installed destructTree = true
  loadEq : s.tree load.installed (eq inputTerm primitiveTerm) = true
  slotsMem : binding ∈ s.slots ∧ destruct ∈ s.slots ∧ load ∈ s.slots

def Slice.slotWithMem (s : Slice) (r : String) (i : Nat) : Option {q // q ∈ s.slots} :=
  match h : s.slot r i with
  | none => none
  | some q => some ⟨q,List.mem_of_find?_eq_some h⟩

def core (s : Slice) : Option (Core s) := do
  let m ← s.intRef (-1)
  let ⟨binding,hb⟩ ← s.slotWithMem "return" 1
  let ⟨destruct,hdm⟩ ← s.slotWithMem "bind-let" 5
  let ⟨load,hlm⟩ ← s.slotWithMem "bind-let" 7
  match hn : s.ast.terms[m]? with
  | some (.int n) =>
    if hz : n = -1 then
      if h0 : s.tree s.original retTerm = true then
        if h1 : s.tree s.primitive primitiveTerm = true then
          if hr : s.tree binding.installed (eq retTerm (rhsTree m)) = true then
            if hd : s.tree destruct.installed destructTree = true then
              if hl : s.tree load.installed (eq inputTerm primitiveTerm) = true then
                some ⟨m,binding,destruct,load,hz ▸ hn,h0,h1,hr,hd,hl,hb,hdm,hlm⟩
              else none
            else none
          else none
        else none
      else none
    else none
  | _ => none

def slotKeys : List (String × Nat) := [("impl",2),("impl",18)] ++
  (List.range 8).map (fun i => ("bind-let",i)) ++ [("return",0),("return",1)]

def sameTerm (s : Slice) (a : MemoryAssertions.Capture) := Projected.Wire.termsSame s.ast a 64

def slotCheck (s : Slice) (e : Enumerator.Capture) (it : Enumerator.Iteration) (q : Slot) : Bool :=
  (e.slots[q.absolute]?).any (fun slot => slot.ordinal == q.absolute && slot.role == q.role &&
    slot.within == q.localIndex && it.beforeBlock[q.absolute]? == some slot.root &&
    Enumerator.termSort s.ast q.installed == some .bool && Enumerator.termSort s.ast q.constructed == some .bool &&
    (if q.role == "return" then
      (e.ret.constructed[q.localIndex]?).any (fun a => sameTerm s e.ast q.constructed a.term) &&
      (e.ret.simplified[q.localIndex]?).any (fun a => a.identity == slot.root && sameTerm s e.ast q.installed a.term)
    else true))

/-- The installed input and source linkage, without an extracted-value check. -/
def agreesInput (s : Slice) (e : Enumerator.Capture) (it : Enumerator.Iteration) (g : Projected.Execution) : Bool :=
  s.ast.functionKey == e.ast.functionKey && s.ast.functionKey == g.ast.functionKey &&
  s.iteration == it.ordinal && s.iteration == g.iteration &&
  (s.slots.map (fun q => (q.role,q.localIndex))).isPerm slotKeys && s.slots.all (slotCheck s e it) &&
  sameTerm s e.ast s.original it.source.term && sameTerm s g.ast s.original g.retExpr &&
  (g.source 5).any (fun r => sameTerm s g.ast s.primitive r.primitive && sameTerm s g.ast s.guard r.guardTerm)

def agrees (s : Slice) (e : Enumerator.Capture) (it : Enumerator.Iteration) (g : Projected.Execution) : Bool :=
  agreesInput s e it g && sameTerm s e.ast s.extracted it.extracted.term &&
  sameTerm s g.ast s.extracted g.retValue &&
  (g.readout 5 "primitive").any (fun r => sameTerm s g.ast s.primitiveValue r.value)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin
