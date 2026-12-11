module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Discrete
public import Silmaril.Logic.HOL4.FromLem.Word.Signed.Thms

/-! # Read the ground Num applications at their HOL4 Cartesian types

A named Lem type operator of arity zero cannot itself express a saturated
application of HOL4's Cartesian product. Use the existing word equivalence
on these operands and the actual substituted instance at each other leaf.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian
open Core Arithmetic
open HOL4.FromLem.Word (ops wordTy families equiv)
open Standard.VerifiedTargets.Emitted (Fields read)

inductive Shape : Ty 0 → Type
  | bool : Shape .bool
  | nat : Shape .nat
  | int : Shape Z
  | w32 : Shape FixedTypes.int32
  | w64 : Shape FixedTypes.int64
  | arr {a b} : Shape a → Shape b → Shape (a.arr b)

def shape? : (a : Ty 0) → Option (Shape a)
  | .bool => some .bool
  | .nat => some .nat
  | .arr a b => do return .arr (← shape? a) (← shape? b)
  | a =>
    if h : a = Z then some (h.symm ▸ .int)
    else if h : a = FixedTypes.int32 then some (h.symm ▸ .w32)
    else if h : a = FixedTypes.int64 then some (h.symm ▸ .w64)
    else none

variable {a b : Ty 0}
abbrev Input := Σ r : Ref F 0, Shape r.type

/-- A typing derivation for the binder-free applications. Equality is a
logical operation. All other constants need a declaration with the
qualified name and ground type preserved by the reader. -/
inductive Code : {a : Ty 0} → Closed F a → Shape a → Type
  | eq (k : Kind) (s : Shape k.ty) : Code (equal k) (.arr s (.arr s .bool))
  | input (r : Ref F 0) (s : Shape r.type) : Code (.global r) s
  | app {a b : Ty 0} {s : Shape a} {t : Shape b} {f : Closed F (a.arr b)} {x : Closed F a}
      (g : Code f (.arr s t)) (y : Code x s) : Code (.app f x) t

def eqAt? (k : Kind) (s : Shape k.ty) (u : Closed F (comparison k.ty)) :
    Option (Code u (.arr s (.arr s .bool))) := do
  let ⟨e⟩ ← same? u (equal k)
  return e.symm ▸ Code.eq k s

def equality? : {a : Ty 0} → (s : Shape a) → (u : Closed F a) → Option (Code u s)
  | _, .arr .nat (.arr .nat .bool), u => eqAt? (.num .naturals) .nat u
  | _, .arr .int (.arr .int .bool), u => eqAt? (.num .integers) .int u
  | _, .arr .w32 (.arr .w32 .bool), u => eqAt? (.num .int32) .w32 u
  | _, .arr .w64 (.arr .w64 .bool), u => eqAt? (.num .int64) .w64 u
  | _, _, _ => none

def inspect : Nat → {a : Ty 0} → (u : Closed F a) → (s : Shape a) → Option (Code u s)
  | n + 1, _, .app (a := b) f x, s => do
    let t ← shape? b
    return .app (← inspect n f (.arr t s)) (← inspect n x t)
  | _ + 1, _, .global r, s =>
    if (table false).name r == ["min","="] then equality? s (.global r)
    else some (.input r s)
  | _, _, _, _ => none

structure Decoded (xs : Fields) where
  term : Closed F .bool
  decoded : read (table false) (xs.take 4) .bool xs = some term
  code : Code term .bool

def decode? (xs : Fields) : Option (Decoded xs) := do
  let ⟨v,h⟩ ← (read (table false) (xs.take 4) .bool xs).attach
  return ⟨v,h,← inspect xs.length v .bool⟩

def Code.inputs : {a : Ty 0} → {s : Shape a} → {u : Closed F a} → Code u s → List Input
  | _, _, _, .eq .. => []
  | _, _, _, .input r s => [⟨r,s⟩]
  | _, _, _, .app f x => f.inputs ++ x.inputs

variable {O : HOL4.TypeOps}

structure Scalars (O : HOL4.TypeOps) where
  num : ops O ⟨"num","num"⟩ = some 0
  int : ops O ⟨"integer","int"⟩ = some 0

variable (B : Scalars O)

def Shape.ty (B : Scalars O) : {a : Ty 0} → Shape a → HOL4.Ty (ops O) 0
  | _, .bool => .bool
  | _, .nat => .op _ _ B.num (by decide)
  | _, .int => .op _ _ B.int (by decide)
  | _, .w32 => wordTy O 5
  | _, .w64 => wordTy O 6
  | _, .arr x y => .arr (x.ty B) (y.ty B)

variable (H : HOL4.Families O)
abbrev V := @Val 0 Native.D Fin.elim0

structure Carriers where
  num : Nat ≃ HOL4.Value (families H) (Shape.nat.ty B)
  int : Int ≃ HOL4.Value (families H) (Shape.int.ty B)

variable {B H}
def Shape.encode (A : Carriers B H) : {a : Ty 0} → (s : Shape a) → V a ≃ HOL4.Value (families H) (s.ty B)
  | _, .bool => Equiv.refl Bool
  | _, .nat => A.num
  | _, .int => A.int
  | _, .w32 => equiv H 5
  | _, .w64 => equiv H 6
  | _, .arr x y => Equiv.arrowCongr (x.encode A) (y.encode A)

/-- A ground instance of the visible declaration, including any
polymorphic substitution. The result type uses Cartesian products. -/
structure Declaration (B : Scalars O) (S : HOL4.Signature (ops O)) (r : Input) where
  const : HOL4.Instance (ops O) 0
  visible : const.visible S
  name : (table false).name r.1 = [const.key.thy, const.key.name]
  type : const.type = r.2.ty B

variable {S : HOL4.Signature (ops O)}

def Declaration.term {r} (x : Declaration B S r) : HOL4.Term S [] (r.2.ty B) :=
  x.type ▸ .const x.const x.visible

abbrev Imports (B : Scalars O) (S : HOL4.Signature (ops O)) (xs : List Input) :=
  (r : Input) → r ∈ xs → Declaration B S r

def Code.lower : {a : Ty 0} → {s : Shape a} → {u : Closed F a} →
    (c : Code u s) → Imports B S c.inputs → HOL4.Term S [] (s.ty B)
  | _, _, _, .eq _ w, _ => HOL4.FromLem.Basic.eqT (w.ty B)
  | _, _, _, .input r s, i => (i ⟨r,s⟩ (List.mem_singleton_self _)).term
  | _, _, _, .app f x, i =>
    .app (f.lower fun p h => i p (List.mem_append_left _ h))
      (x.lower fun p h => i p (List.mem_append_right _ h))

abbrev Meaning (H : HOL4.Families O) := @HOL.TermModel _ _ (families H).toHOL
def kernel (m : Meaning H) := HOL4.KernelModel.mk (families H) m

def valueOf (m : Meaning H) (c : HOL4.Instance (ops O) 0) : HOL4.Value (families H) c.type :=
  @HOL.TermModel.denote _ _ _ m (.const c) _ rfl

/-- Keep every principal declaration visible in P, at every substitution. -/
@[instance_reducible] noncomputable def keep (P : HOL4.Signature (ops O)) (m n : Meaning H) : Meaning H := by
  classical
  letI := (families H).toHOL
  exact { denote := fun
    | .const c, t, h =>
      @HOL.TermModel.denote _ _ _ (if c.visible P then m else n) (.const c) t h }

theorem closed_cast_eq {m n : Meaning H} {a b : HOL4.Ty (ops O) 0} (t : HOL4.Term S [] a) (h : a = b)
    (he : t.closed ((kernel m).restrict S) = t.closed ((kernel n).restrict S)) :
    (h ▸ t : HOL4.Term S [] b).closed ((kernel m).restrict S) =
      (h ▸ t : HOL4.Term S [] b).closed ((kernel n).restrict S) := by cases h; exact he

/-- The only equations needed concern named symbols in this
expression, at their observed instances. Logical equality is derived. -/
def Declaration.Law {r} (x : Declaration B S r) (A : Carriers B H) (m : Meaning H) : Prop :=
  x.term.closed ((kernel m).restrict S) = r.2.encode A (eval (.global r.1))

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian
