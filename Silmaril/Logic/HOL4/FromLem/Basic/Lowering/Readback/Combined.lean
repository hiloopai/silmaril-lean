module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Linked

@[expose] public section

/-! # Reading a single formula that uses all four generated comparisons -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback

open Lem

variable {ss : Elaboration.Sources} (d : Lem.Standard.Linked .hol ss)
  {O : TypeOps} (L : Library O)

abbrev PairComparison (name : String) (neg : Bool) :=
  Comparator.Checked d (.prod .bool .bool : Core.Ty 0) ["Observe", name] ⟨"observe", name⟩ neg

/-- The types and names of the four ordinary definitions in the client. -/
structure Comparisons where
  sameFunction : Wrapper d
  equal : PairComparison d "equal" false
  unequal : PairComparison d "unequal" true
  samePair : PairComparison d "samePair" false

def comparisons? : Option (Comparisons d) := do
  let pair := fun name neg dict =>
    Comparator.check d (.prod .bool .bool : Core.Ty 0) ["Observe", name] ⟨"observe", name⟩ neg dict
  return ⟨← wrapper? d, ← pair "equal" false true, ← pair "unequal" true true, ← pair "samePair" false false⟩

inductive Comparison where
  | sameFunction | equal | unequal | samePair
  deriving Inhabited

variable {d}

def Comparisons.exports (c : Comparisons d) : Comparison → Comparator.Export d L :=
  let f := Source.functionDecl L
  let pair := fun (q : FreshName (Product.sig L)) (neg : Bool)
    (v : Comparator.Checked d (.prod .bool .bool : Core.Ty 0) ["Observe", q.key.name] q.key neg) =>
    Comparator.Export.mk 0 (.prod .bool .bool) _ q neg (fun i => (show Fin 0 from i).elim0) v
  fun
  | .sameFunction => ⟨2, Source.functionType, Source.functionKey, f.name, false, f.scheme.covers, c.sameFunction⟩
  | .equal => pair ⟨⟨"observe", "equal"⟩, by decide, rfl⟩ false c.equal
  | .unequal => pair ⟨⟨"observe", "unequal"⟩, by decide, rfl⟩ true c.unequal
  | .samePair => pair ⟨⟨"observe", "samePair"⟩, by decide, rfl⟩ false c.samePair

theorem Comparisons.distinct (c : Comparisons d) :
    Function.Injective (fun i => (c.exports L i).name.key) := by
  intro i j eq
  cases i <;> cases j <;> first | rfl | simp [exports, Source.functionDecl, Definition.name] at eq

def plan : Mapping.Plan :=
  ⟨[Client.route, ⟨["Observe", "equal"], ⟨"observe", "equal"⟩, .generated⟩,
    ⟨["Observe", "unequal"], ⟨"observe", "unequal"⟩, .generated⟩,
    ⟨["Observe", "samePair"], ⟨"observe", "samePair"⟩, .generated⟩], by decide⟩

def Comparison.all := [Comparison.sameFunction, .equal, .unequal, .samePair]

theorem Comparisons.routes (c : Comparisons d) :
    ∀ r ∈ plan.val, ∃ i, r = (c.exports L i).route := by
  intro r h
  obtain ⟨i, _, eq⟩ := List.mem_map.mp (show r ∈ Comparison.all.map (fun i => (c.exports L i).route) from h)
  exact ⟨i, eq.symm⟩

/-- Install the checked schemes in one signature for terms with several
named calls. At each insertion the name must still be fresh. -/
def Comparisons.signature? (c : Comparisons d) : Option (Signature O) :=
  Comparison.all.foldlM (fun S i => do
    let x := c.exports L i
    let f ← FreshName.check S x.name.key
    return f.declare x.decl.scheme) (Product.sig L)

def Comparisons.refs (c : Comparisons d) :
    List (Core.Ref d.development.world.frag 0) :=
  [⟨_, c.equal.exported.symbol, Fin.elim0⟩, ⟨_, c.unequal.exported.symbol, Fin.elim0⟩,
    ⟨_, c.samePair.exported.symbol, Fin.elim0⟩] ++
    instances _ c.sameFunction.exported.symbol c.sameFunction.eq

namespace Comparisons

variable (c : Comparisons d)

/-- All four freshness checks reduce even with an abstract linked build. -/
def signature := (c.signature? L).get (by rfl)

def atBool (i : Comparison) : Fin (c.exports L i).params → Ty O 0 := fun _ => .bool

def call (i : Comparison) : Term (c.signature L) [] ((c.exports L i).decl.scheme.type.subst (c.atBool L i)) :=
  .const ⟨(c.exports L i).name.key, (c.exports L i).decl.scheme, c.atBool L i⟩ (by cases i <;> rfl)

def together : Sentence (c.signature L) :=
  let mk : Term (c.signature L) [] (.arr .bool (.arr .bool (Product.prod L .bool .bool))) :=
    Term.const (S := c.signature L) ⟨(Product.comma (O := O)).key, Product.mkScheme L, Client.bools⟩ rfl
  let tf := hol4%[[mk] [.bool true] [.bool false]]
  let ft := hol4%[[mk] [.bool false] [.bool true]]
  hol4%[[c.call L .equal] ([mk] ([c.call L .unequal] [tf] [ft]) ([c.call L .samePair] [tf] [tf]))
    ([mk] [.bool true] ([c.call L .sameFunction] (fun b => b) (fun b => b)))]

/-- One imported product instance and the four defining equations used here. -/
def combinedTheory : Set (kernelRoom O).Sen :=
  {(Product.equations L .bool .bool).lower} ∪ Set.range fun i =>
    ((c.exports L i).decl.equation (c.atBool L i)).lower

/-- Compare the decoded formula with both the linked expression and
the formula whose native consequence is proved below. -/
def readTogether? {k} (q : Shallow.NamedClaim d.development k)
    (xs : Lem.Standard.VerifiedTargets.Emitted.Fields) :
    Option {r : ReadClaim plan L (c.signature L) q c.refs xs // r.native = c.together L} := do
  let r ← readClaim plan L (c.signature L) q c.refs xs
  if h : r.native = c.together L then return ⟨r, h⟩ else none

end Comparisons
end Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback
