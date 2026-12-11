module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Comparison.Defs

/-! # The heterogeneous Maybe comparator without an equality dictionary -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OptionCompare
open Core Datatype Library.Structural.Maybe
open Comparison (V O comp cond ord assign)
open scoped Core

structure Inputs (w : Elaboration.World) where
  old : List TypeCtor
  exported : Standard.Variant.Exported w (schema old)
  ops : @Pattern.Includes w.types _ _ w.runtime exported.layout.model
  no : Ctor w (schema old) (0 : Fin 1) (0 : Fin 2) "Nothing"
  yes : Ctor w (schema old) (0 : Fin 1) (1 : Fin 2) "Just"

def inputs? {t ss} (d : Linked t ss) : Option (Inputs d.development.world) := do
  let g ← Standard.Variant.exports? d schema
  let ops := Elaboration.includeThrough (datatypeInputs d).includes (Adapter.inclusion g.property.layout)
  let n ← ctor? d (schema g.val) (0 : Fin 1) (0 : Fin 2) "Nothing"
  let j ← ctor? d (schema g.val) (0 : Fin 1) (1 : Fin 2) "Just"
  return ⟨g.val, g.property, ops, n, j⟩

abbrev opt (i : Fin 2) : Ty 2 := .named head Adapter.anchor (fun _ => .param i)
abbrev sig : Scheme := ⟨2, .arr (comp (.param 0) (.param 1)) (comp (opt 0) (opt 1))⟩
variable {w : Elaboration.World} (L : Inputs w) (T : Order.Inputs w) {d} {Γ : Ctx 2 d}

def tag (o : Ordering) : Term w.frag Γ ord :=
  .global ⟨_, (T.ctor o).val, fun _ => .bool⟩

def hit {i} (c : Fin 2) (x : Term w.frag Γ (opt i)) : Term w.frag Γ .bool :=
  let test := Group.useOp L.ops Adapter.anchor (0 : Fin 1) c (fun _ => .param i) .test
  cond (.bool true) (cond (.app test x) (.bool true) (.bool false)) (.bool false)

def project {i} (x : Term w.frag Γ (opt i)) : Term w.frag Γ (.param i) :=
  .app (Group.useOp L.ops Adapter.anchor (0 : Fin 1) (1 : Fin 2) (fun _ => .param i) .select) x

def rows (f : Term w.frag Γ (comp (.param 0) (.param 1)))
    (x : Term w.frag Γ (opt 0)) (y : Term w.frag Γ (opt 1)) : Term w.frag Γ ord :=
  let p := lem_app% ((Data.pair _ _).map w.data) [x, y]
  let u := Term.app ((Data.fst _ _).map w.data) p
  let v := Term.app ((Data.snd _ _).map w.data) p
  let both := fun a b => cond (hit L a u) (hit L b v) (.bool false)
  let jj := lem_app% f [project L u, project L v]
  cond (both 0 0) (tag T .eq) (cond (both 0 1) (tag T .lt) (cond (both 1 0) (tag T .gt)
    (cond (both 1 1) jj (tag T .eq))))

def body : Elaboration.Body w.frag sig := .lam (.lam (.lam (rows L T (.var 2) (.var 1) (.var 0))))
def key : Elaboration.Key := ["Maybe", "maybeCompare"]
abbrev Saved := Comparison.Match key (body L T)
def saved? : Option (Saved L T) := Comparison.match? key (body L T)

def maybeAt (z : Saved L T) (a b : Ty 0) :
    (V w a → V w b → O w) → V w (optionType a) → V w (optionType b) → O w :=
  @Ref.eval _ w.types _ w.runtime Fin.elim0 ⟨sig, z.sym, args₂ a b⟩

def packAt (a : Ty 0) : Option (V w a) → V w (optionType a)
  | none => @Ref.eval _ w.types _ w.runtime Fin.elim0 ⟨_, L.no.val, fun _ => a⟩
  | some x => @Ref.eval _ w.types _ w.runtime Fin.elim0 ⟨_, L.yes.val, fun _ => a⟩ x

def token (o : Ordering) : O w := @Term.value _ w.types _ _ w.runtime (Order.tag T o) Fin.elim0

def compareOption {A B R : Type} (t : Ordering → R) (f : A → B → R) : Option A → Option B → R
  | none, none => t .eq
  | none, some _ => t .lt
  | some _, none => t .gt
  | some x, some y => f x y

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OptionCompare
