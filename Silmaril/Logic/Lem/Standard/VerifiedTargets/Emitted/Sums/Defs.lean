module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Comparison.Defs

/-! # Recognizing the polymorphic, saved Either comparator in a final Standard world -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums
open Core Datatype Library.Structural.Either
open Comparison (ord comp V O Match match? cond)
open scoped Core

structure Inputs (w : Elaboration.World) where
  old : List TypeCtor
  exported : Standard.Variant.Exported w (schema old)
  ops : @Pattern.Includes w.types _ _ w.runtime exported.layout.model
  left : Ctor w (schema old) (0 : Fin 1) (0 : Fin 2) "Left"
  right : Ctor w (schema old) (0 : Fin 1) (1 : Fin 2) "Right"
  order : Order.Inputs w

def inputs? {t ss} (d : Linked t ss) : Option (Inputs d.development.world) := do
  let g ← Standard.Variant.exports? d schema
  let ops := Elaboration.includeThrough (datatypeInputs d).includes (Adapter.inclusion g.property.layout)
  let l ← ctor? d (schema g.val) (0 : Fin 1) (0 : Fin 2) "Left"
  let r ← ctor? d (schema g.val) (0 : Fin 1) (1 : Fin 2) "Right"
  return ⟨g.val, g.property, ops, l, r, ← Order.inputs? d⟩

abbrev args (i j : Fin 4) := args₂ (.param i) (.param j)
abbrev sum (i j : Fin 4) : Ty 4 := .named head Adapter.anchor (args i j)
abbrev sig : Scheme := ⟨4, .arr (comp (.param 0) (.param 1))
  (.arr (comp (.param 2) (.param 3)) (comp (sum 0 2) (sum 1 3)))⟩
def key : Elaboration.Key := ["Either", "either_setElemCompare"]

variable {w : Elaboration.World} (L : Inputs w) {d} {Γ : Ctx 4 d}

def tag (o : Ordering) : Term w.frag Γ ord :=
  .global ⟨_, (L.order.ctor o).val, fun _ => .bool⟩

def hit {i j} (c : Fin 2) (x : Term w.frag Γ (sum i j)) : Term w.frag Γ .bool :=
  let test := Group.useOp L.ops Adapter.anchor (0 : Fin 1) c (args i j) .test
  cond (.bool true) (cond (.app test x) (.bool true) (.bool false)) (.bool false)

def project {i j} (c : Fin 2) (x : Term w.frag Γ (sum i j)) : Term w.frag Γ (args i j c) :=
  .app (Group.useOp L.ops Adapter.anchor (0 : Fin 1) c (args i j) .select) x

/-- Keep the tuple projections, row order and first-row fallback. Only
the lambda applications binding the two payloads are beta contracted. -/
def rows (f : Term w.frag Γ (comp (.param 0) (.param 1))) (g : Term w.frag Γ (comp (.param 2) (.param 3)))
    (x : Term w.frag Γ (sum 0 2)) (y : Term w.frag Γ (sum 1 3)) : Term w.frag Γ ord :=
  let p := lem_app% ((Data.pair _ _).map w.data) [x, y]
  let u := Term.app ((Data.fst _ _).map w.data) p
  let v := Term.app ((Data.snd _ _).map w.data) p
  let both := fun a b => cond (hit L a u) (hit L b v) (.bool false)
  let ll := lem_app% f [project L 0 u, project L 0 v]
  let rr := lem_app% g [project L 1 u, project L 1 v]
  cond (both 0 0) ll (cond (both 1 1) rr (cond (both 0 1) (tag L .lt) (cond (both 1 0) (tag L .gt) ll)))

def body : Elaboration.Body w.frag sig :=
  .lam (.lam (.lam (.lam (rows L (.var 3) (.var 2) (.var 1) (.var 0)))))

abbrev Saved := Match key (body L)

def saved? : Option (Saved L) := match? key (body L)

abbrev X (δ : TyEnv 4) (i : Fin 4) := (δ i).carrier
abbrev params (D : TypeModel) (δ : TyEnv 4) (i j : Fin 4) : TyEnv 2 :=
  fun k => @Ty.denote _ D δ (args i j k)

/-- Use the published symbols, including the phantom parameter of each injection. -/
def encode (δ : TyEnv 4) (i j : Fin 4) : X δ i ⊕ X δ j → @Val _ w.types δ (sum i j) :=
  Sum.elim (w.runtime _ L.left.val (params w.types δ i j)) (w.runtime _ L.right.val (params w.types δ i j))

def token (δ : TyEnv 4) (o : Ordering) : @Val _ w.types δ ord :=
  @Term.value _ w.types _ _ w.runtime (tag L o) δ

/-- No relationship is required between the four payload types. -/
def compareSum {A B C D O : Type} (lt gt : O) (f : A → B → O) (g : C → D → O) :
    A ⊕ C → B ⊕ D → O
  | .inl a, .inl b => f a b
  | .inr c, .inr d => g c d
  | .inl _, .inr _ => lt
  | .inr _, .inl _ => gt

def Equations (δ : TyEnv 4) (op : @Val _ w.types δ sig.body) : Prop :=
  ∀ f g x y, op f g (encode L δ 0 2 x) (encode L δ 1 3 y) =
    compareSum (token L δ .lt) (token L δ .gt) f g x y

variable (z : Saved L)

def args₄ (a b c d : Ty 0) : Fin 4 → Ty 0 := Fin.cases a (Fin.cases b (args₂ c d))

def sumAt (a b c d : Ty 0) :
    (V w a → V w b → O w) → (V w c → V w d → O w) →
    V w (sumType a c) → V w (sumType b d) → O w :=
  @Ref.eval _ w.types _ w.runtime Fin.elim0 ⟨sig, z.sym, args₄ a b c d⟩

def packAt (a c : Ty 0) : V w a ⊕ V w c → V w (sumType a c) :=
  Sum.elim (@Ref.eval _ w.types _ w.runtime Fin.elim0 ⟨_, L.left.val, args₂ a c⟩)
    (@Ref.eval _ w.types _ w.runtime Fin.elim0 ⟨_, L.right.val, args₂ a c⟩)

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums
