module

public import Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Defs
public import Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Repeat
public import Silmaril.Logic.Lem.Library.Word.Configuration.Standard

/-! # The primitive dependencies of the selected word bodies -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Agreement.Selected
open Core CrossTarget Elaboration
variable {ss : Sources} {s : Scheme}

variable (hol : Standard.Linked .hol ss) (isa : Standard.Linked .isabelle ss)
  (types : (world hol).types = (world isa).types)

def pattern (x : Pattern.Primitives.Sym s) : Compound.Pair (world hol) (world isa) :=
  letI := (world hol).types
  let l := (Compound.literalTests hol).tests
  let a := l.hom s x
  have left := congrFun (congrFun l.agrees s) x
  letI := (world isa).types
  let r := (Compound.literalTests isa).tests
  have right := congrFun (congrFun r.agrees s) x
  have same : HEq (@Pattern.Primitives.model (world hol).types s x)
      (@Pattern.Primitives.model (world isa).types s x) := by cases x <;> rfl
  ⟨s, a, r.hom s x, (heq_of_eq left).trans (same.trans (heq_of_eq right.symm))⟩

theorem size_eq {a b f g r u} (l : Standard.linkSources .hol ss f r a = .ok hol)
    (i : Standard.linkSources .isabelle ss g u b = .ok isa) (words : a.words? = b.words?) :
    hol.prepared.size = isa.prepared.size := by
  rw [Configuration.prepare_selection (Standard.linkSources_prepared l),
    Configuration.prepare_selection (Standard.linkSources_prepared i),
    Except.ok.inj (hol.source.parsed.symm.trans isa.source.parsed), words]

/-- A key can suppress an expansion, but cannot authorize a symbol pair. -/
structure Table (l r : World) where
  keep : List Key
  pairs : List (Compound.Pair l r)

def basis (size : hol.prepared.size = isa.prepared.size)
    (on : hol.prepared.reals?.isSome = isa.prepared.reals?.isSome)
    (numerals : List Nat) : Table (world hol) (world isa) :=
  let prepared := hol.development.files.extension.types_eq.symm.trans
    (types.trans isa.development.files.extension.types_eq)
  let ints := Compound.intrinsic types (by rw [hol.development.files.extension.rules_eq]; rfl)
    (by rw [isa.development.files.extension.rules_eq]; rfl) numerals
  let pats := [pattern hol isa .empty, pattern hol isa .nonempty, pattern hol isa .uncons,
    pattern hol isa (.boolEq false), pattern hol isa (.boolEq true)]
  let basic := (Compound.structural? hol isa).toList.map fun p => (Basic.Op.structural.key, p.val)
  let nk := Scalar.externals.map (·.key) ++ hol.prepared.numbers.operations.map (·.key)
  let nums := nk.eraseDups.filterMap fun k => (Compound.number? hol isa prepared on k).map fun x => (k, x.val)
  let ws := catalogue.filterMap fun e => (word? hol isa types size e).map fun x => (e.key, x.val)
  let rep := (repeat? hol isa ["List","replicate"]).toList.map fun x => (["List","replicate"], x.val)
  let named := basic ++ rep ++ ws ++ nums
  let literals := numerals.map fun n => Compound.scalar hol isa prepared (.numeral n)
  let prim := Scalar.externals.map fun e => Compound.scalar hol isa prepared (.external e)
  ⟨named.map Prod.fst, ints ++ pats ++ Compound.variantsOf hol isa types ++ literals ++ prim ++ named.map Prod.snd⟩

end Silmaril.Logic.Lem.Library.Word.Agreement.Selected
