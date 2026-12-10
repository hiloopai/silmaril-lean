module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Relations.Thms

/-! Resolution of indexed testers and the two overloaded projection
spellings in the installed roots. See bmc_sorts.ml:832–879 at the pin. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete
open Silmaril.Logic.Smt PostPopVC.Body1

/-- Equality of meanings. Array indices range over all integers. -/
def Equivalent : (s : Ty) → s.Val → s.Val → Prop
  | .cells, a, b => a.select = b.select
  | .larray, a, b => arrayMeaning a = arrayMeaning b
  | .payload, a, b => a.meaning = b.meaning
  | _, a, b => a = b

def tester (name : String) (a : Packed) : Option Packed :=
  match name with
  | "specified_Int" => unary .lint .bool .specifiedInt a
  | "unspecified_Int" => unary .lint .bool .unspecifiedInt a
  | "specified_Ptr_PNVI" => unary .lptr .bool .specifiedPtr a
  | "unspecified_Ptr_PNVI" => unary .lptr .bool .unspecifiedPtr a
  | "|specified_(Array Int _base_Loaded_ty)|" => unary .larray .bool .specifiedArray a
  | "|unspecified_(Array Int _base_Loaded_ty)|" => unary .larray .bool .unspecifiedArray a
  | "loaded_ty_base" => unary .payload .bool .isBase a
  | "base_loaded_int" => unary .base .bool .isInt a
  | "base_loaded_ptr" => unary .base .bool .isPtr a
  | _ => none

/-- The constructors of Loaded each have one field. Ordinal 0
projects the underlying object, ordinal 1 its C type. Neither test
of the input constructor nor evaluation can decide the overload. -/
def applications (fs : Table) (n : String) (args : List Packed) : List Packed :=
  match n,args with
  | "get_Int", [a] =>
    [unary .lint .int .intValue a, unary .lint .ctype .intType a].filterMap id
  | "|get_(Array Int _base_Loaded_ty)|", [a] =>
    [unary .larray .cells .arrayValue a,
     unary .larray .ctype .arrayType a].filterMap id
  | _, _ => (applyOp fs n args).toList

def products {α : Type} (xs : List (List α)) : List (List α) :=
  xs.foldr (fun vs acc => vs.flatMap fun v => acc.map (v :: ·)) [[]]

/-- List traversal takes the product of choices. Each RHS is resolved
once per alternative, in the outer scope. All uses of its binder then
share that choice, including uses inside unselected ite branches. -/
def alternatives (fs : Table) (env : Locals) : Nat → SE → List Packed
  | 0, _ => []
  | _+1, .atom n => (atom fs env n).toList
  | k+1, .list [.atom "let",.list (b :: bs),body] =>
    let rows := (b :: bs).map fun binding =>
      match binding with
      | .list [.atom n,rhs] =>
        match n.toList with
        | 'a' :: '!' :: ds =>
          if (digits 10 decVal ds).isSome then (alternatives fs env k rhs).map (n,·) else []
        | _ => []
      | _ => []
    (products rows).flatMap fun locals =>
      if (locals.map Prod.fst).Nodup then alternatives fs (locals ++ env) k body else []
  | k+1, .list [.list [.atom "_",.atom "is",.atom ctor],x] =>
    (alternatives fs env k x).filterMap (tester ctor)
  | k+1, .list (.atom n :: args) =>
    (products (args.map (alternatives fs env k))).flatMap (applications fs n)
  | _, _ => []

/-- The original deterministic grammar cannot consume an indexed
tester or either getter in the checked signature. Reuse it unchanged
on success. Otherwise require exactly one complete Boolean typing. -/
def resolve (fs : Table) (r : SE) : Option (Term .bool) :=
  match formula fs r with
  | some e => some e
  | none =>
    match (alternatives fs [] 24 r).filterMap (expect .bool) with
    | [e] => some e
    | _ => none

def Satisfied (fs : Table) (c : Extension) (rs : Rows) : Prop :=
  ∀ r ∈ rs, ∃ e, resolve fs r.2 = some e ∧ e.eval c .e0 .e0 = true

def verify (fs : Table) (c : Extension) (rs : Rows) :=
  rs.all fun r => (resolve fs r.2).any fun e => e.eval c .e0 .e0

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete
