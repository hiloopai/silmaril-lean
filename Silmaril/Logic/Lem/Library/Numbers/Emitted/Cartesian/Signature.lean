module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian.Defs

/-! # The HOL4 declarations used by Num's fixed-width assertions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian

open HOL4.FromLem.Word (ops wordTy indexTy cartTy)
variable {O : HOL4.TypeOps} (B : Scalars O)

def scalarHeads : HOL4.TypeOps := fun q =>
  if q = ⟨"num","num"⟩ ∨ q = ⟨"integer","int"⟩ then some 0 else none

theorem scalar : Scalars scalarHeads := ⟨rfl,rfl⟩

def standard : HOL4.Families scalarHeads where
  op q k h _ := match k with
    | 0 => if q = ⟨"num","num"⟩ then ⟨Nat,0⟩ else ⟨Int,0⟩
    | _ + 1 => False.elim (by unfold scalarHeads at h; split at h <;> cases h)

def carriers : Carriers scalar standard := ⟨Equiv.refl Nat,Equiv.refl Int⟩

/-- Polymorphic word operations take an index type, not the entire
word. The arguments of sw2sw are the input and output indices. -/
def scheme? (q : HOL4.QName) : Option (HOL4.Scheme (ops O)) :=
  let N := Shape.nat.ty B
  let I := Shape.int.ty B
  let W := cartTy (O := O) (.var 0 : HOL4.Ty (ops O) 1)
  let ground := fun a => some (HOL4.Scheme.ground a)
  match q.thy, q.name with
  | "num", "0" | "arithmetic", "ZERO" => ground N
  | "arithmetic", "BIT1" | "arithmetic", "BIT2" | "arithmetic", "NUMERAL" => ground (.arr N N)
  | "integer", "int_of_num" => ground (.arr N I)
  | "integer", "Num" => ground (.arr I N)
  | "integer", "ABS" | "integer", "int_neg" => ground (.arr I I)
  | "bool", "~" => ground (.arr .bool .bool)
  | "combin", "I" => some ⟨1, .arr (.var 0) (.var 0), by change ∀ i : Fin 1, i ∈ [0,0]; decide⟩
  | "lem", "w2int" =>
    some ⟨1, .arr W (.op _ _ B.int (by decide)), by change ∀ i : Fin 1, i ∈ [0]; decide⟩
  | "words", "n2w" =>
    some ⟨1, .arr (.op _ _ B.num (by decide)) W, by change ∀ i : Fin 1, i ∈ [0]; decide⟩
  | "words", "sw2sw" => some (HOL4.FromLem.Word.Signed.scheme O)
  | "words", "word_2comp" => some ⟨1, .arr W W, by change ∀ i : Fin 1, i ∈ [0,0]; decide⟩
  | "words", name =>
    if ["word_lt","word_le","word_gt","word_ge"].contains name then
      some ⟨1, .arr W (.arr W .bool), by change ∀ i : Fin 1, i ∈ [0,0]; decide⟩
    else if ["word_add","word_sub","word_mul","word_div","word_mod","word_smin","word_smax"].contains name then
      some ⟨1, .arr W (.arr W W), by change ∀ i : Fin 1, i ∈ [0,0,0]; decide⟩
    else none
  | "lem_num", name =>
    [("int32",5),("int64",6)].findSome? fun (pre,k) =>
      let w := wordTy O k
      if name == pre ++ "Abs" then ground (.arr w w)
      else if name == pre ++ "Pow" then ground (.arr w (.arr N w))
      else if name == pre ++ "FromInt" || name == pre ++ "FromInteger" then ground (.arr I w)
      else none
  | _, _ => none

def signature : HOL4.Signature (ops O) where
  lookup q := if q.external then scheme? B q else none
  external q _ h := by by_contra e; simp only [e, ↓reduceIte] at h; cases h

def Shape.levels : {a : Core.Ty 0} → Shape a → List Nat
  | _, .w32 => [5]
  | _, .w64 => [6]
  | _, .arr s t => s.levels ++ t.levels
  | _, _ => []

/-- Validate the proposed substitution by the entire instantiated type. -/
def declaration? (S : HOL4.Signature (ops O)) (r : Input) : Option (Declaration B S r) := do
  match h : (Arithmetic.table false).name r.1 with
  | [thy,name] =>
    let key := HOL4.QName.mk thy name
    match e : S.lookup key with
    | some s =>
      let indices := if key = ⟨"combin","I"⟩ then [Shape.int.ty B] else r.2.levels.map (indexTy O)
      if enough : s.params ≤ indices.length then
        let args := fun i : Fin s.params => indices[i.val]'(Nat.lt_of_lt_of_le i.isLt enough)
        let c := HOL4.Instance.mk key s args
        if eq : c.type = r.2.ty B then return ⟨c,e,h,eq⟩ else none
      else none
    | none => none
  | _ => none

open Standard.VerifiedTargets.Emitted (Fields)

structure Resolved (S : HOL4.Signature (ops O)) (xs : Fields) extends Decoded xs where
  imports : Imports B S code.inputs

def resolve? (S : HOL4.Signature (ops O)) (xs : Fields) : Option (Resolved B S xs) := do
  let r ← decode? xs
  if ok : r.code.inputs.all fun x => (declaration? B S x).isSome then
    return ⟨r,fun x hx => (declaration? B S x).get (List.all_eq_true.mp ok x hx)⟩
  else none

variable {B} {S : HOL4.Signature (ops O)} {H : HOL4.Families O} {xs : Fields}

def Resolved.agrees (x : Resolved B S xs) (A : Carriers B H) (m : Meaning H) : Prop :=
  ∀ r h, (x.imports r h).Law A m

def Resolved.compatible (x : Resolved B S xs) (A : Carriers B H) (m : Meaning H)
    (P : HOL4.Signature (ops O)) : Prop :=
  ∀ r h, (x.imports r h).const.visible P → (x.imports r h).Law A m

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian
