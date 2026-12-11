module

public import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Thms
public import Silmaril.Logic.Lem.Recursion.Unfold.Examples
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Defs
import all Init.Data.Repr

/-! # A client of the guarded library symbol and rejection of a changed call -/

namespace Silmaril.Logic.Lem.Library.Lists.Unfoldr.Tests
open Core Elaboration Recursion
open scoped Shallow
set_option maxRecDepth 40000

def bad := lem_files% ["list_extra.lem" => "open import Maybe List
val unfoldr: forall 'a 'b. ('a -> maybe ('b * 'a)) -> 'a -> list 'b
let rec unfoldr f x =
  match f x with
    | Just (y, x') -> y :: unfoldr f x
    | Nothing -> []
  end"]

variable (isa : Bool) {other : Outside} (v : Supply other)

example : (linkFilesWith (policy isa) (Unfold.types isa) (hooks isa v)
    (Unfold.inputs.val.take 2 ++ bad.val)).isOk = false := by cases isa <;> lem_rfl

def client := lem_files% ["client.lem" => "open import Maybe List_extra
val visit : forall 'a 'b. ('a -> maybe ('b * 'a)) -> 'a -> list 'b
let visit f x = unfoldr f x"]

def linked := client.after (project isa v) (hooks isa v) (by cases isa <;> lem_rfl)
def visit := (Shallow.value? (linked isa v).development ["Client", "visit"] scheme).get (by cases isa <;> lem_rfl)

private def args? (w : World) : Option (Fin 2 → Ty 2) := do
  let g ← w.bodyAt ["Client", "visit"]
  if h : g.scheme.arity = 2 then
    let rs : List (Ref w.frag 2) := h ▸ ToHOL.refs g.term
    rs.findSome? fun r => if e : r.scheme.arity = 2 then
      some (cast (congrArg (fun n => Fin n → Ty 2) e) r.args) else none
  else none

private def args := (args? (linked isa v).development.world).get (by cases isa <;> lem_rfl)

private theorem args_eq : args isa v = Ty.param := by
  funext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> cases isa <;> lem_rfl

private def actual (δ : TyEnv 2) := fun i => @Ty.denote _ (Unfold.types isa) δ (args isa v i)
private theorem actual_eq (δ : TyEnv 2) : actual isa v δ = δ := by unfold actual; rw [args_eq]; rfl

private theorem at_arg (δ : TyEnv 2) : (visit isa v).apply δ =
    cast (congrArg (fun τ => @Val 2 (Unfold.types isa) τ Unfold.ty) (actual_eq isa v δ)) ((value isa v).apply (actual isa v δ)) :=
  by cases isa <;> lem_rfl

attribute [local irreducible] actual linked project visit value Unfold.imports Unfold.variant

theorem visit_eq : (visit isa v).apply = (value isa v).apply := by
  have h (τ δ : TyEnv 2) (e : τ = δ) : cast (congrArg (fun τ => @Val 2 (Unfold.types isa) τ Unfold.ty) e) ((value isa v).apply τ) =
      (value isa v).apply δ := by cases e; rfl
  exact funext fun δ => (at_arg isa v δ).trans (h _ _ (actual_eq isa v δ))


example {A : Type} (B : HOL.Pointed) (f : A → B.carrier) (xs : List A) :
    (visit isa v).apply (Unfold.Map.env A B) (Unfold.Map.produce isa B f) xs = xs.map f := by
  rw [visit_eq]
  exact Unfold.Map.target_value isa B f _ (targets isa v) xs

theorem outside (δ : TyEnv 2) (x : Unfold.State δ) :
    (visit isa v).apply δ (Unfold.repeatState isa δ) x =
      other (Unfold.types isa) δ (Unfold.repeatState isa δ) x := by
  rw [visit_eq, solution]
  exact Unfold.solution_outside isa δ _ _ (Unfold.repeat_outside isa δ x)

def empty : Outside := fun _ _ _ _ => []
def one : Outside := fun _ δ _ _ => [(δ 1).point]

example (a : Supply empty) (b : Supply one) (δ : TyEnv 2) (x : Unfold.State δ) :
    (visit isa a).apply δ (Unfold.repeatState isa δ) x ≠
      (visit isa b).apply δ (Unfold.repeatState isa δ) x := by
  rw [outside isa a, outside isa b]
  intro h; cases h

end Silmaril.Logic.Lem.Library.Lists.Unfoldr.Tests
