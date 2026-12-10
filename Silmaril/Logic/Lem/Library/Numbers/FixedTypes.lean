module

public import Silmaril.Logic.Lem.Library.Scalar.Thms

/-! # Lem Num.int32 and Num.int64 in the HOL4 and Isabelle profiles

[Num](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem)
maps these two opaque types to HOL4 `word32` and `word64`, and Isabelle
`32 word` and `64 word`. Signedness belongs to the operations. The layer
below supplies carriers, without publishing source types or values.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.FixedTypes
open Core

abbrev int32 {n} : Ty n := Scalar.atom ["Num"] "int32"
abbrev int64 {n} : Ty n := Scalar.atom ["Num"] "int64"

def heads : List TypeCtor := [Scalar.head ["Num"] "int32", Scalar.head ["Num"] "int64"]

@[instance_reducible] def extend (base : TypeModel) : TypeModel where
  interpret c := match c.modulePath, c.name, c.arity, c.numArity with
    | ["Num"], "int32", 0, 0 => fun _ _ => ⟨BitVec 32, 0⟩
    | ["Num"], "int64", 0, 0 => fun _ _ => ⟨BitVec 64, 0⟩
    | _, _, _, _ => base.interpret c

abbrev types (base : TypeModel) := Scalar.types (extend base)

theorem int32_carrier (base : TypeModel) {n} (δ : TyEnv n) :
    @Val n (types base) δ int32 = BitVec 32 := rfl

theorem int64_carrier (base : TypeModel) {n} (δ : TyEnv n) :
    @Val n (types base) δ int64 = BitVec 64 := rfl

theorem extend_other (base : TypeModel) (c : TypeCtor) (h : c ∉ heads) :
    (extend base).interpret c = base.interpret c := by
  cases c with | mk p n a b =>
    unfold extend; dsimp
    split <;> first | rfl | exact (h (by decide)).elim

def Realizes (D : TypeModel) : Prop :=
  ∀ c ∈ heads, D.interpret c = (extend .unit).interpret c

theorem realizes_extend (base : TypeModel) : Realizes (extend base) := by
  intro c hc
  simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

theorem realizes_types (base : TypeModel) : Realizes (types base) := by
  intro c hc
  simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

theorem Realizes.eq_extend {D : TypeModel} (h : Realizes D) : extend D = D := by
  refine congrArg TypeModel.mk (funext fun c => ?_)
  exact if hc : c ∈ heads then (realizes_extend D c hc).trans (h c hc).symm
    else extend_other D c hc

theorem Realizes.eq_types {D : TypeModel} (h : Realizes D) (hs : Scalar.Realizes D) : types D = D :=
  (congrArg Scalar.types h.eq_extend).trans hs.eq_types

end Silmaril.Logic.Lem.Library.Numbers.FixedTypes
