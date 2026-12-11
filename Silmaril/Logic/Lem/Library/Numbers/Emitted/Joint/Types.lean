module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Values

/-! # HOL4 numerical monotypes and the original principal declarations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Hol
open Core
open HOL4.FromLem.Word (ops wordTy families indexTy)

def heads : HOL4.TypeOps := fun q =>
  if q = ⟨"list","list"⟩ then some 1
  else if q = ⟨"string","char"⟩ ∨ q = ⟨"rat","rat"⟩ ∨ q = ⟨"realax","real"⟩ then some 0
  else Cartesian.scalarHeads q

abbrev O := ops heads

theorem scalars : Cartesian.Scalars heads := ⟨rfl,rfl⟩

def standard : HOL4.Families heads where
  op q k h _ := match k with
    | 0 =>
      if q = ⟨"num","num"⟩ then ⟨Nat,0⟩
      else if q = ⟨"integer","int"⟩ then ⟨Int,0⟩
      else if q = ⟨"rat","rat"⟩ then ⟨Rat,0⟩
      else if q = ⟨"realax","real"⟩ then ⟨ℝ,0⟩
      else ⟨UInt8,0⟩
    | 1 => listCarrier
    | _ + 2 => False.elim (by unfold heads Cartesian.scalarHeads at h; split_ifs at h <;> cases h)

abbrev H := families standard
abbrev Meaning := Cartesian.Meaning standard

def listTy {n} (a : HOL4.Ty O n) : HOL4.Ty O n := .arg (.op ⟨"list","list"⟩ 1 rfl (by decide)) a
def charTy : HOL4.Ty O 0 := .op ⟨"string","char"⟩ 0 rfl (by decide)

inductive Shape : Ty 0 → Type
  | bool : Shape .bool
  | nat : Shape .nat
  | int : Shape Z
  | rat : Shape Q
  | real : Shape Reals.R
  | char : Shape Scalar.char
  | bytes : Shape Arithmetic.bytes
  | w32 : Shape FixedTypes.int32
  | w64 : Shape FixedTypes.int64
  | arr {a b} : Shape a → Shape b → Shape (a.arr b)

def shape? : (a : Ty 0) → Option (Shape a)
  | .bool => some .bool
  | .nat => some .nat
  | .arr a b => do return .arr (← shape? a) (← shape? b)
  | a =>
    if h : a = Z then some (h.symm ▸ .int)
    else if h : a = Q then some (h.symm ▸ .rat)
    else if h : a = Reals.R then some (h.symm ▸ .real)
    else if h : a = Scalar.char then some (h.symm ▸ .char)
    else if h : a = Arithmetic.bytes then some (h.symm ▸ .bytes)
    else if h : a = FixedTypes.int32 then some (h.symm ▸ .w32)
    else if h : a = FixedTypes.int64 then some (h.symm ▸ .w64)
    else none

def Shape.ty : {a : Ty 0} → Shape a → HOL4.Ty O 0
  | _, .bool => .bool
  | _, .nat => Cartesian.Shape.nat.ty scalars
  | _, .int => Cartesian.Shape.int.ty scalars
  | _, .rat => .op ⟨"rat","rat"⟩ 0 rfl (by decide)
  | _, .real => .op ⟨"realax","real"⟩ 0 rfl (by decide)
  | _, .char => charTy
  | _, .bytes => listTy charTy
  | _, .w32 => wordTy heads 5
  | _, .w64 => wordTy heads 6
  | _, .arr x y => .arr x.ty y.ty

def Shape.encode : {a : Ty 0} → (s : Shape a) → V a ≃ HOL4.Value H s.ty
  | _, .bool => Equiv.refl Bool
  | _, .nat => Equiv.refl Nat
  | _, .int => Equiv.refl Int
  | _, .rat => Equiv.refl Rat
  | _, .real => Equiv.refl ℝ
  | _, .char => Equiv.refl UInt8
  | _, .bytes => Equiv.refl (List UInt8)
  | _, .w32 => HOL4.FromLem.Word.equiv standard 5
  | _, .w64 => HOL4.FromLem.Word.equiv standard 6
  | _, .arr s t => Equiv.arrowCongr s.encode t.encode

def Shape.indices : {a : Ty 0} → Shape a → List (HOL4.Ty O 0)
  | _, .w32 => [indexTy heads 5]
  | _, .w64 => [indexTy heads 6]
  | _, .arr s t => s.indices ++ t.indices
  | _, _ => []

/-- Propose a monomorphic declaration only for a unique monotype.
The replay independently checks the principal types against HOL4. -/
def ground? (k : Elaboration.Key) : Option (HOL4.Scheme O) := do
  let get := fun r : Reader => ((r.imports false).instances.filterMap
    fun x => if (r.imports false).name x == k then some x.type else none)
  let [a] := (get .discrete ++ get .real).eraseDups | none
  return .ground (← shape? a).ty

def scheme? (q : HOL4.QName) : Option (HOL4.Scheme O) :=
  let a : HOL4.Ty O 1 := .var 0
  let n : HOL4.Ty O 1 := .op _ 0 scalars.num (by decide)
  let x : HOL4.Ty O 2 := .var 0
  let y : HOL4.Ty O 2 := .var 1
  match q.thy, q.name with
  | "prim_rec","num_CASE" =>
    some ⟨1,.arr n (.arr a (.arr (.arr n a) a)),by change ∀ i : Fin 1, i ∈ [0,0,0]; decide⟩
  | "bool","COND" =>
    some ⟨1,.arr .bool (.arr a (.arr a a)),by change ∀ i : Fin 1, i ∈ [0,0,0]; decide⟩
  | "bool","LET" =>
    some ⟨2,.arr (.arr x y) (.arr x y),by change ∀ i : Fin 2, i ∈ [0,1,0,1]; decide⟩
  | "list","NIL" => some ⟨1,listTy a,by change ∀ i : Fin 1, i ∈ [0]; decide⟩
  | "list","CONS" =>
    some ⟨1,.arr a (.arr (listTy a) (listTy a)),by change ∀ i : Fin 1, i ∈ [0,0,0]; decide⟩
  | "lem_basic_classes","minByLessEqual" | "lem_basic_classes","maxByLessEqual" =>
    some ⟨1,.arr (.arr a (.arr a .bool)) (.arr a (.arr a a)),by change ∀ i : Fin 1, i ∈ [0,0,0,0,0]; decide⟩
  | _, _ => (Cartesian.scheme? scalars q).orElse fun _ => ground? [q.thy,q.name]

def signature : HOL4.Signature O where
  lookup q := if q.external then scheme? q else none
  external q _ h := by by_contra e; simp only [e, ↓reduceIte] at h; cases h

def principal? (q : HOL4.QName) :=
  if q = ⟨"min","="⟩ then Cartesian.principal? q
  else (signature.lookup q).map (fun s => HOL4.FromLem.Basic.Lowering.Domains.typeFields s.type)

def Shape.arguments {a} (s : Shape a) (q : HOL4.QName) : List (HOL4.Ty O 0) :=
  match q.thy,q.name,s.ty with
  | "bool","LET",.arr (.arr x y) _ => [x,y]
  | "bool","COND",.arr _ (.arr x _) => [x]
  | "list",_,_ => [charTy]
  | "prim_rec","num_CASE",_ => [.bool]
  | "lem_basic_classes",_,_ => [Shape.rat.ty]
  | "combin","I",_ => [Shape.int.ty]
  | _,_,_ => s.indices

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Hol
