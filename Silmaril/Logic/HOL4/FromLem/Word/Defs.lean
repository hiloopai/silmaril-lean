module

public import Silmaril.Logic.HOL4.FromLem.Thms
public import Silmaril.Logic.Lem.Standard.Thms
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! # HOL4 fixed-width word abbreviations in a Lem type model -/

namespace Silmaril.Logic.HOL4.FromLem.Word

open Lem Lem.Library.Numbers

def one : QName := ⟨"one", "one"⟩
def bit0 : QName := ⟨"fcp", "bit0"⟩
def cart : QName := ⟨"fcp", "cart"⟩

/-- Operator order gives the three arities. These names are imported. -/
def heads := [one, bit0, cart]

variable {O : TypeOps}

def ops (O : TypeOps) : TypeOps := fun q =>
  if q ∈ heads then some (heads.idxOf q) else O q

def indexTy (O : TypeOps) : Nat → Ty (ops O) 0
  | 0 => .op one 0 rfl (by decide)
  | k + 1 => .arg (.op bit0 1 rfl (by decide)) (indexTy O k)

def cartTy {n} (t : Ty (ops O) n) : Ty (ops O) n :=
  .arg (.arg (.op cart 2 rfl (by decide)) .bool) t

/-- A saturated Cartesian product of booleans indexed by a type of size `2^k`. -/
def wordTy (O : TypeOps) (k : Nat) : Ty (ops O) 0 :=
  cartTy (indexTy O k)

def free (O : TypeOps) : Prop := ∀ q ∈ heads, O q = none

theorem avoids (h : free O) {q k} (vis : O q = some k) : q ∉ heads :=
  fun mem => by rw [h q mem] at vis; cases vis

def library (L : FromLem.Library O) (h : free O) : FromLem.Library (ops O) where
  num := L.num
  list := L.list
  prod := L.prod
  name := L.name
  arity x := by rw [ops, ite_eq_right (avoids h (L.arity x))]; exact L.arity x
  external := L.external

/-- The Cartesian interpretation is used only at the finite index types. -/
def families (H : Families O) : Families (ops O) where
  op q k h e :=
    if mem : q ∈ heads then
      match k with
      | 0 => ⟨Unit, ()⟩
      | 1 => fun I => ⟨I.carrier × Bool, (I.point, false)⟩
      | 2 => fun A I => ⟨I.carrier → A.carrier, fun _ => A.point⟩
      | k + 3 => False.elim (by
          rw [ops, ite_eq_left mem, Option.some.injEq] at h
          have lt : heads.idxOf q < 3 := List.idxOf_lt_length_of_mem mem
          omega)
    else H.op q k (by rwa [ops, ite_eq_right mem] at h) e

variable (H : Families O)

theorem standard {L : FromLem.Library O} {T : Core.TypeModel} (h : free O)
    (std : @FromLem.Standard _ T L H) : @FromLem.Standard _ T (library L h) (families H) :=
  ⟨std.num, std.list, std.prod, fun x =>
    (dite_eq_right (avoids h (L.arity x))).trans (std.named x)⟩

abbrev Index (k : Nat) := (@HOL.DenoteFam _ (families H).toHOL _ (indexTy O k).lower).carrier

theorem index_succ (k : Nat) : Index H (k + 1) = (Index H k × Bool) := by
  let _ := (families H).toHOL
  unfold Index
  erw [HOL.DenoteFam.eq_4]; rfl

theorem word_carrier (k : Nat) : Value (families H) (wordTy O k) = (Index H k → Bool) := by
  let _ := (families H).toHOL
  unfold Value HOL.DenoteTy
  erw [HOL.DenoteExpr.eq_6, HOL.DenoteFam.eq_4]; rfl

/-- Choose a numbering of the finite coordinates. Equality is independent of this choice. -/
def ord : (k : Nat) → Index H k ≃ Fin (2 ^ k)
  | 0 => Equiv.ofUnique Unit (Fin 1)
  | k + 1 => (Equiv.cast (index_succ H k)).trans
    (((ord k).prodCongr finTwoEquiv.symm).trans finProdFinEquiv)

def bits (k : Nat) (x : BitVec (2 ^ k)) : Value (families H) (wordTy O k) :=
  (Equiv.cast (word_carrier H k).symm) (fun i => x.getLsbD (ord H k i).val)

def fromBits (k : Nat) (y : Value (families H) (wordTy O k)) : BitVec (2 ^ k) :=
  let g := (Equiv.cast (word_carrier H k).symm).symm y
  BitVec.cast List.length_ofFn (BitVec.ofBoolListLE (List.ofFn fun i => g ((ord H k).symm i)))

abbrev Vector (k : Nat) := Value (families H) (wordTy O k)

def get (k : Nat) (x : Vector H k) (i : Fin (2 ^ k)) : Bool :=
  (Equiv.cast (word_carrier H k)) x ((ord H k).symm i)

theorem get_bits (k : Nat) (x : BitVec (2 ^ k)) (i : Fin (2 ^ k)) :
    get H k (bits H k x) i = x.getLsbD i.val := by
  simp only [get, bits, Equiv.cast_apply, cast_cast, cast_eq, Equiv.apply_symm_apply]

theorem ext (k : Nat) {x y : Vector H k} (eq : ∀ i, get H k x i = get H k y i) : x = y := by
  apply (Equiv.cast (word_carrier H k)).injective
  funext i
  simpa only [get, Equiv.symm_apply_apply] using eq (ord H k i)

def msbIndex (k : Nat) : Fin (2 ^ k) := ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos _) (by decide)⟩

inductive Width
  | w32 | w64
  deriving DecidableEq

def Width.name : Width → String
  | .w32 => "int32"
  | .w64 => "int64"

def Width.ty (w : Width) := Printers.sourceType w.name

def Width.level : Width → Nat
  | .w32 => 5
  | .w64 => 6

def Width.alias : Width → String
  | .w32 => "word32"
  | .w64 => "word64"

theorem Width.token (w : Width) : Printers.typeToken .hol w.name = some (w.alias, none) := by
  cases w <;> rfl

/-- Require a recorded, target-specific Num directive with the exact token. -/
def printer (name : String) : Elaboration.Job → Bool
  | .install s ⟨_, .directive (.typeRep .hol ⟨x, []⟩ [] rhs)⟩ p =>
    decide (s.path = ["Num"] ∧ x.val = name ∧ p = Printers.typeSite name ∧
      (Printers.typeToken .hol name).isSome ∧ Printers.typeBody rhs.val = Printers.typeToken .hol name)
  | _ => false

def Width.printer (w : Width) := Word.printer w.name

end Silmaril.Logic.HOL4.FromLem.Word
