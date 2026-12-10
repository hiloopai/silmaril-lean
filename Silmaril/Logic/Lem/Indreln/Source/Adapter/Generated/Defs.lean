module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Result.Defs

/-! # The typed interface of generated Lem value symbols -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter

open Core Generation
open Elaboration (Scope World Key)

variable {E : Environment} {w : World} {s : Scope} {rs : List Surface.Relation}
  {rules : List Surface.Rule} (b : Linked E w s rs rules)

abbrev HasW (rs : List Surface.Relation) (i : Fin rs.length) := (rs.get i).witness.isSome = true

def witnessName (rs : List Surface.Relation) (i : Fin rs.length) : String :=
  ((rs.get i).witness.map (·.val)).getD ""

def witnessTy (i : Fin rs.length) : Ty b.ps.length :=
  named s.path (witnessName rs i)

def childTypes (k : Slot b.block) : Ctx b.ps.length (calls (clause b.block k).premise).length :=
  fun j => witnessTy b (child (clause b.block k) j).rel

/-- A realization concerns only the types. It supplies neither
predicate implementations nor checker or function equations. -/
structure Carriers (T : TypeModel) where
  results : Results T
  wit : ∀ δ i, HasW rs i → Witness T δ b.block i ≃ @Val _ T δ (witnessTy b i)

variable {T : TypeModel} {δ : TyEnv b.ps.length} (C : Carriers b T)

def payloadTy (i : Fin rs.length) (j : Functions rs i) : Ty b.ps.length :=
  let m := b.mode i j
  if m.witness then withTail (witnessTy b i) (Positions.types m false)
  else bundleTy (Positions.types m false)

def wrapTy {n : Nat} (a : Ty n) : Choice → Ty n
  | .list => .list a
  | .option | .unique => maybeTy a
  | .pure => a

inductive Item where
  | ctor (k : Slot b.block) (h : HasW rs (clause b.block k).head.rel)
  | checker (i : Fin rs.length) (h : (rs.get i).check.isSome)
  | fn (i : Fin rs.length) (j : Functions rs i)

namespace Item

variable {b}

def name : Item b → String
  | .ctor k _ => constructorName (clause b.block k)
  | .checker i h => ((rs.get i).check.get h).val
  | .fn i j => functionName rs i j

def type : Item b → Ty b.ps.length
  | .ctor k _ =>
    let r := clause b.block k
    Ty.arrows r.locals.types (Ty.arrows (childTypes b k) (witnessTy b r.head.rel))
  | .checker i _ => .arr (witnessTy b i) (maybeTy (bundleTy (b.sig i).types))
  | .fn i j => Ty.arrows (Positions.types (b.mode i j) true) (wrapTy (payloadTy b i j) (b.mode i j).choice)

end Item

def items : List (Item b) :=
  ((List.finRange rs.length).flatMap fun i =>
    (if h : (rs.get i).check.isSome then [Item.checker i h] else []) ++
      (List.finRange (rs.get i).functions.length).map (Item.fn i)) ++
  ((List.finRange b.block.rules.length).filterMap fun k =>
    if h : HasW rs (clause b.block k).head.rel then some (Item.ctor k h) else none)

def AllowedMode (i : Fin rs.length) (j : Functions rs i) : Prop :=
  (b.mode i j).witness = true → HasW rs i

/-- Intrinsic output payloads use an optional field. On rows returned by
search its presence agrees with the witness bit, by Mode.answers_iff. -/
def encodeRow (i : Fin rs.length) (j : Functions rs i) (hw : AllowedMode b i j)
    (row : (b.mode i j).Payload T δ b.block) : Val δ (payloadTy b i j) :=
  let m := b.mode i j
  let ts := Positions.types m false
  let xs := Positions.pack m false row.1
  if h : m.witness = true then
    have he : payloadTy b i j = withTail (witnessTy b i) ts := ite_eq_left h
    let enc := C.wit δ i (hw h)
    let v := (row.2.map enc).getD ((witnessTy b i).denote δ).point
    he.symm ▸ appendValue δ v ts xs
  else
    have he : payloadTy b i j = bundleTy ts := ite_eq_right h
    he.symm ▸ bundle C.results δ ts xs

def encodeResult {n : Nat} {δ : TyEnv n} (r : Results T) (a : Ty n)
    {α : Type} (f : α → Val δ a) : (c : Choice) → Mode.Result α c → Val δ (wrapTy a c)
  | .list, xs => xs.map f
  | .option, x | .unique, x => r.maybeAt δ a (x.map f)
  | .pure, x => f x

def subValues (k : Slot b.block) (hw : HasW rs (clause b.block k).head.rel)
    (sub : ∀ j, Witness T δ b.block (child (clause b.block k) j).rel) :
    Env δ (childTypes b k) :=
  fun j => C.wit δ _ ((b.deps.2 k j).1 hw) (sub j)

def ModesReady : Prop :=
  ∀ i j, AllowedMode b i j ∧ (b.mode i j).Covered b.block ∧
    ((b.mode i j).choice = .pure ∨ (b.mode i j).choice = .list ∨ (b.mode i j).choice = .option)

instance : Decidable (ModesReady b) := by
  unfold ModesReady AllowedMode Functions
  infer_instance

end Silmaril.Logic.Lem.Indreln.Source.Adapter
