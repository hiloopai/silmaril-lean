module

public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Classes2.Examples
public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Sum
public import Silmaril.Logic.Lem.Recursion.Nominal.Count.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Recovering the count dictionary and natural addition in the literal link -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary.Classes2
open scoped Shallow
set_option maxRecDepth 40000
attribute [local irreducible] prepared source linked
open Core Elaboration
variable (isa : Bool)

-- Recover the actual frames on either side of an installed primitive.
private def step? {u v : World} : Extension u v → Option (World × (Σ w, Extension w v))
  | .comp f g =>
    ((step? f).map fun x => (x.1, ⟨x.2.1, x.2.2.comp g⟩)) <|> step? g
  | .add w k .. => if k = plus.key then some (w, ⟨_, .id _⟩) else none
  | _ => none

private def step := (step? (dev isa).files.extension).get (by cases isa <;> lem_rfl)
attribute [local irreducible] step
private abbrev before := (step isa).1
private theorem hr : (before isa).rules = some (policy isa) := by cases isa <;> lem_rfl
private theorem hd : (before isa).types = (prepared isa).types := by cases isa <;> lem_rfl

private def definition :=
  let p := prepared isa
  let lib := p.scalarPart (p.expressionPart.trans (std isa))
  let basis := p.scalars.eq_types.symm ▸ lib.primitives
  Library.Adapter.symbolDefinition (includeThrough basis (Library.Adapter.ownBasis (target isa) p.types))
    (before isa) (hr isa) ((hd isa).trans p.scalars.eq_types.symm) plus
private theorem same :
    (step isa).2.1 = (before isa).extend plus.key plus.scheme (definition isa).val :=
  by cases isa <;> lem_rfl

theorem added : plus.Realized (prepared isa).types (world isa).frame :=
  Library.Adapter.Symbol.Realized.map (step isa).2.2 ((same isa).symm ▸ (definition isa).property)

def profile : Profile := ⟨"a", ⟨["Classes2", "Count"], [("to_num", Count.method)], false⟩, (0 : Fin 1), .nat⟩

theorem profile_eq : (ops isa).profile = profile := by cases isa <;> lem_rfl

abbrev binary (old : List TypeCtor) : Tree := ⟨["Classes2"], "bintree", "Leaf", "Node", old⟩

theorem layout_eq : tree isa = binary (tree isa).old := by cases isa <;> lem_rfl

private def verified (ok : plus.Realized (prepared isa).types (world isa).frame) :=
  (linked isa).sumOf? (p := prepared isa) ok

private theorem verifies (ok : plus.Realized (prepared isa).types (world isa).frame) :
    (verified isa ok).isSome = true := by cases isa <;> lem_rfl

def recovered : Sum (world isa) key (tree isa) (linked isa).h :=
  (verified isa (added isa)).get (verifies isa (added isa))

theorem realizes : (Count.family (tree isa).old).Realizes (world isa).types :=
  (congrArg (fun a : Tree => a.group.Realizes (world isa).types) (layout_eq isa)).mp (linked isa).h

private def atTree {w : World} {a b : Tree} {h : a.group.Realizes w.types}
    (s : Sum w key a h) (eq : a = b) (g : b.group.Realizes w.types) : Sum w key b g :=
  match b, eq with | _, rfl => s

def counted : Sum (world isa) key (binary (tree isa).old) (realizes isa) :=
  atTree (recovered isa) (layout_eq isa) (realizes isa)

/-- The publicly resolved symbol and the earlier well-founded Core program agree
on every realized tree, for every type parameter and supplied Count method. -/
theorem count_eq (δ : TyEnv 1) (d : @Val 1 (world isa).types δ weight) (t : @Val 1 (world isa).types δ Count.tree) :
    (counted isa).fn.value δ d t = Count.compute (realizes isa) δ t d.1 Nat.add :=
  (congrFun ((counted isa).value δ d) t).trans (Count.compute_eq (realizes isa) δ t d.1 Nat.add).symm

end Silmaril.Logic.Lem.Recursion.Nominal.Binary.Classes2
