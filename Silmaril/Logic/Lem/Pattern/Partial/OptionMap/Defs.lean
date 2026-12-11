module

public import Silmaril.Logic.Lem.Pattern.Partial.Standard
public import Silmaril.Logic.Lem.Library.Structural.Maybe.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The original guarded optional projection

The data declaration (Maybe 15–17) and function (MachineDefUtils 37–39)
are from rems-project/lem at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
Pervasives_extra is a reduced re-export.
The PPC extracts are copyright 2010, 2011 Institut National de Recherche
en Informatique et en Automatique (INRIA), Susmit Sarkar, Peter Sewell and
Jade Alglave. All rights reserved. See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Partial.OptionMap
open Core Elaboration Library.Structural
open scoped Shallow
set_option maxRecDepth 32000
set_option Elab.async false
noncomputable section

def files := lem_files% ["maybe.lem" => "type maybe 'a =\x20
  | Nothing
  | Just of 'a
", "pervasives_extra.lem" => "include import Maybe", "machineDefUtils.lem" => "open import Pervasives_extra
let set_option_map f xs =
  { match f x with Just y -> y end | forall (x IN xs) | match f x with Just _ ->
true | Nothing -> false end }
"]

def signature : Scheme :=
  ⟨2, .arr (.arr (.param 1) (Maybe.Source.nominal 1)) (.arr (Sugar.Sets.ty (.param 1)) (Sugar.Sets.ty (.param 0)))⟩

/-- Local signature proposal for this unsigned comprehension. Both
matches still go through the ordinary expression and row checkers. -/
def guide {r D} : Hooks (some r) D where
  propose _ _ _ _ e :=
    match Annotation.formals e.val with
    | ([_, _], .comprehension false ⟨_, .cases ..⟩ _ ⟨_, .cases ..⟩) => some signature
    | _ => none

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)

def plan := (Shallow.success (Standard.prepare t files.val (some Standard.fullPredicates))
  (by rcases ok with rfl | rfl <;> lem_rfl)).val

def linked := files.link (plan t ok).pointRules (plan t ok).types (guide.orElse (plan t ok).pointHooks)
  (by rcases ok with rfl | rfl <;> lem_rfl)

def ref := (Shallow.value? (linked t ok).development ["MachineDefUtils", "set_option_map"] signature).get
  (by rcases ok with rfl | rfl <;> lem_rfl)

def family := (plan t ok).groups.families[0]'(by rcases ok with rfl | rfl <;> decide +kernel)
def prior := (family t ok).schema.header.old

theorem header_eq : (family t ok).schema.header = Maybe.header (prior t ok) := by
  rcases ok with rfl | rfl <;> lem_rfl

def checked : Source.Checked (plan t ok).groups (Maybe.header (prior t ok)) (Maybe.group (prior t ok)) :=
  ⟨family t ok, by rcases ok with rfl | rfl <;> lem_rfl, by rcases ok with rfl | rfl <;> lem_rfl,
    header_eq t ok, Source.shape_injective (by rcases ok with rfl | rfl <;> lem_rfl)⟩

variable (δ : TyEnv 2)

/-- Bijection onto the actual Maybe carrier in this batch. -/
def repr : Option (δ 0).carrier ≃ Maybe.Source.Input (plan t ok).types (k := 1) δ :=
  let ρ := Maybe.Source.params (plan t ok).types (k := 1) δ
  (Maybe.view (checked t ok).law ρ).symm

/-- Apply a function at this scheme using the prepared input and result carriers. -/
def observe (g : @Val 2 (plan t ok).types δ signature.body)
    (f : (δ 1).carrier → Option (δ 0).carrier) (xs : (δ 1).carrier → Bool) : (δ 0).carrier → Bool :=
  let p := plan t ok
  cast (Sugar.Sets.carrier p.sets δ (.param 0))
    (g (fun x => repr t ok δ (f x)) (cast (Sugar.Sets.carrier p.sets δ (.param 1)).symm xs))

/-- Use the named export of the complete comprehension. -/
def setOptionMap := observe t ok δ ((ref t ok).apply δ)

end
end Silmaril.Logic.Lem.Pattern.Partial.OptionMap
