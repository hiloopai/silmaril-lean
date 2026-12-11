module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Thms
public import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Library

/-! # Publishing one fresh symbol per member of a simultaneous fold -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual
open Core Elaboration

namespace Family
variable (a : Family) (s : Scope)

def key (i : a.Id) := s.key (a.fn i)

abbrev fragment : Fragment := ⟨fun σ => {i : a.Id // a.scheme i = σ}⟩
abbrev symbol (i : a.Id) : Entry a.fragment := ⟨a.scheme i, i, rfl⟩

def index (k : Elaboration.Key) := (List.finRange _).find? fun i => a.key s i == k

def lookup (k : Elaboration.Key) : Option (Entry a.fragment) := (a.index s k).map a.symbol

theorem lookup_key (k z) (found : a.lookup s k = some z) : k = a.key s z.2.val := by
  obtain ⟨i, hit, rfl⟩ := Option.map_eq_some_iff.mp found
  have ok := List.find?_some (p := fun j => a.key s j == k) hit
  exact (eq_of_beq ok).symm

/-- Each canonical key has a distinct slot, with both channels fresh. -/
def Available (v : Elaboration.Frame) : Prop :=
  ∀ i, v.lookup (a.key s i) = none ∧ v.familyAt (a.key s i) = none ∧ a.index s (a.key s i) = some i

instance (v : Elaboration.Frame) : Decidable (a.Available s v) := by unfold Available; infer_instance

end Family

variable {a : Family} {w v z : World} {s : Scope}

def Code.runtime (b : Code w.frag a) (h : a.G.Realizes w.types) : @Model w.types a.fragment :=
  letI := w.types
  fun _ sym => sym.property ▸ fun δ =>
    Curried.curry δ a.pre.get _ (fun vs x => b.run δ w.runtime h sym.val x vs)

def Code.batch (b : Code w.frag a) (h : a.G.Realizes w.types) (free : a.Available s w.frame) : Primitives w where
  frag := a.fragment
  symbolEq := .ofDecidable fun σ => (inferInstance : DecidableEq {i : a.Id // a.scheme i = σ})
  names := a.lookup s
  fresh k c found := (a.lookup_key s k c found) ▸ (free c.2.val).1
  unique k l c left right := (a.lookup_key s k c left).trans (a.lookup_key s l c right).symm
  reference := b.runtime h
  implementation := b.runtime h
  correct := rfl
  abstractModel := fun [_] σ _ δ => (σ.body.denote δ).point

/-- Uncurry the actual public symbols, moving the structural argument
to the front so that all environments are available at each child. -/
def table {I : TypeModel} {F : Fragment} (δ : TyEnv 0) (M : @Model I F)
    (f : (i : a.Id) → F.Const (a.scheme i)) : a.Table (I := I) δ :=
  fun i x vs => Curried.uncurry δ a.pre.get _ (M _ (f i) δ) vs x

/-- Only map callbacks replace an imported operation. Append, concat
and all other ordinary applications remain in the residual term. -/
def Mapping (a : Family) (w : Elaboration.Frame) : Prop :=
  a.maps → ∃ sym : w.frag.Const ⟨2, Library.Lists.Mapping.mapTy⟩,
    w.lookup ["List","map"] = some ⟨_, sym⟩ ∧ ∀ δ, w.runtime _ sym δ = List.map

/-- At any carriers the map used at a recursive callback is the
polymorphic operation resolved in the body, including on labeled pairs. -/
theorem Mapping.instantiated {u : Elaboration.Frame} {a : Family} (check : Mapping a u) (on : a.maps) :
    ∃ sym : u.frag.Const ⟨2, Library.Lists.Mapping.mapTy⟩, u.lookup ["List","map"] = some ⟨_, sym⟩ ∧
      ∀ x y, u.runtime _ sym (Collect.env₂ x y) = Collect.standard.map x y := by
  obtain ⟨sym, hit, eq⟩ := check on
  exact ⟨sym, hit, fun x y => eq (Collect.env₂ x y)⟩

def mapping? (a : Family) (w : World) (on : w.rules.isSome) : Option (PLift (Mapping a w.frame)) := do
  if h : a.maps then
    let u ← Library.Lists.Mapping.map? w on
    return ⟨fun _ => ⟨u.val.sym, u.val.found, u.property⟩⟩
  else return ⟨fun bad => (h bad).elim⟩

structure Exports (w v : Elaboration.Frame) (s : Scope) (b : Code w.frag a)
    (h : a.G.Realizes w.types) where
  same : v.types = w.types
  symbol : (i : a.Id) → v.frag.Const (a.scheme i)
  found : ∀ i, v.lookup (a.key s i) = some ⟨_, symbol i⟩
  equations : ∀ δ, b.Equations δ w.runtime h Collect.standard (table δ (v.runtimeAt same) symbol)

variable (b : Code w.frag a) (h : a.G.Realizes w.types) (free : a.Available s w.frame)

theorem Code.published (i : a.Id) :
    (w.install (b.batch h free)).lookup (a.key s i) = some ((a.symbol i).map Hom.right) := by
  simp [World.install, World.batch, Code.batch, Family.lookup, (free i).2.2]

def Code.exports :
    Exports w.frame (w.install (b.batch h free)).frame s b h where
  same := rfl
  symbol i := .inr ⟨i, rfl⟩
  found := b.published h free
  equations δ := by
    let _ := w.types
    have eq : table (a := a) δ (b.runtime h) (fun i => ⟨i, rfl⟩) = b.run δ w.runtime h :=
      funext fun i => funext fun x => funext fun vs =>
        congrFun (Curried.uncurry_curry δ a.pre.get ((a.self i).arr (a.out i)) (fun ys y => b.run δ w.runtime h i y ys) vs) x
    exact (congrArg (b.Equations δ w.runtime h Collect.standard) eq).mpr (b.equations δ w.runtime h)

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual
