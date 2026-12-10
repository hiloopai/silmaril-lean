module

public import Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Library.Lists.Fold.Literal.Defs
import all Silmaril.Logic.Lem.Directives.Linker.Declaration
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The migration alias for List.foldr

Lem 3802cb0, library/list.lem lines 339–349 and transform.lem line 209.
The enclosing module includes List through a reduced Pervasives_extra.
See NOTICES/Lem/LICENSE. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Transform.Fold
open Core Shallow
set_option maxRecDepth 40000

def files := lem_files% [
  "list.lem" => "val foldr : forall 'a 'b. ('a -> 'b -> 'b) -> 'b -> list 'a -> 'b (* originally foldr with different argument order *)
let rec foldr f b l = match l with
  | []      -> b
  | x :: xs -> f x (foldr f b xs)
end
declare termination_argument foldr = automatic

declare hol      target_rep function foldr = `FOLDR`\x20
declare ocaml    target_rep function foldr f b l = `List.fold_right` f l b
declare isabelle target_rep function foldr f b l = `List.foldr` f l b
declare coq      target_rep function foldr = `List.fold_right`\x20",
  "pervasives_extra.lem" => "include import List",
  "transform.lem" => "include import Pervasives_extra

module List = struct
  include List

  let lem_transform fold_right f l e = foldr f e l
end"]

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

def linked := files.standard t (by rcases on with rfl | rfl <;> lem_rfl)

theorem linked_ok : Standard.linkSources t _ = .ok (linked t on) :=
  files.standard_ok (by rcases on with rfl | rfl <;> lem_rfl)

/-- The list comes before the initial accumulator in the migration interface. -/
abbrev scheme : Scheme :=
  ⟨2, .arr (Lists.Fold.right.op (.param 0) (.param 1))
    (.arr (.list (.param 0)) (.arr (.param 1) (.param 1)))⟩

def aliasRef := (value? (linked t on).development ["Transform", "List", "fold_right"] scheme).get
  (by rcases on with rfl | rfl <;> lem_rfl)

def original := (value? (linked t on).development ["List", "foldr"] ⟨2, Lists.Fold.Literal.schemeTy .right⟩).get
  (by rcases on with rfl | rfl <;> lem_rfl)

variable {n : Nat} (τ : Fin 2 → Ty n)

def legacy : Term (linked t on).development.world.frag Fin.elim0 (scheme.body.subst τ) :=
  .global ⟨scheme, (aliasRef t on).symbol, τ⟩

/-- The linked List operation applied to the arguments in Lem order. -/
def reordered : Term (linked t on).development.world.frag Fin.elim0 (scheme.body.subst τ) :=
  let r : Ref _ n := ⟨⟨2, Lists.Fold.Literal.schemeTy .right⟩, (original t on).symbol, τ⟩
  .lam (.lam (.lam (.app (.app (.app (.global r) (.var 2)) (.var 0)) (.var 1))))

def model : Interpretation (linked t on).development.world.frag :=
  ⟨(linked t on).prepared.types,
   (linked t on).development.world.runtimeAt (linked t on).development.files.extension.types_eq⟩

end Silmaril.Logic.Lem.Library.Transform.Fold
