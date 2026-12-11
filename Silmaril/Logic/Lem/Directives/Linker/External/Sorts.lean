module

public import Silmaril.Logic.Lem.Directives.Linker.External.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion.Types

/-! # Positional backend sort obligations before type substitution -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.External
open Core Elaboration

/-- Resolve a quoted sort in the chosen target environment. Predicates
can inspect both the ground size or type argument and the valuation of
its parameters. Absence leaves a named constraint unsatisfied. -/
abbrev SortEnv :=
  Surface.Target → Key → TypeCtor → String → {n : Nat} → TyEnv n → Ty n ⊕ Nat → Option Prop

namespace Sorts

variable {t : Surface.Target} {s : Scope} {d : Surface.DeclNode} (a : Sorts t s d) {n : Nat}

def sizeIndex (i : Fin a.head.numArity) := (positions a.kinds .length).get (i.cast a.count.2.1.symm)

def typeIndex (i : Fin a.head.arity) := (positions a.kinds .ty).get (i.cast a.count.1.symm)

/-- Core separates the two kinds of parameter. Each slot keeps its
own optional sort annotation. -/
structure Annotated (head : TypeCtor) (n : Nat) where
  sizes : Fin head.numArity → Nat × Option String
  types : Fin head.arity → Ty n × Option String

def Annotated.erase {c} (u : Annotated c n) : Ty n :=
  .named c (fun i => (u.sizes i).1) (fun i => (u.types i).1)

variable (ν : Fin a.head.numArity → Nat) (σ : Fin a.head.arity → Ty n)

def annotate : Annotated a.head n :=
  ⟨fun i => (ν i, a.entries[a.sizeIndex i]?.join), fun i => (σ i, a.entries[a.typeIndex i]?.join)⟩

theorem erase : (a.annotate ν σ).erase = .named a.head ν σ := rfl

variable (env : SortEnv) (δ : TyEnv n)

def holds (label : String) (x : Ty n ⊕ Nat) : Prop :=
  (env t s.path a.head label δ x).getD False

def accepts (x : Ty n ⊕ Nat) : Option String → Prop
  | none => True
  | some name => a.holds env δ name x

def satisfied (u : Annotated a.head n) : Prop :=
  (∀ i, a.accepts env δ (.inr (u.sizes i).1) (u.sizes i).2) ∧
  (∀ i, a.accepts env δ (.inl (u.types i).1) (u.types i).2)

/-- Only positions with an explicit name in the source impose obligations. -/
def requires : Prop :=
  (∀ i name, a.entries[a.sizeIndex i]? = some (some name) → a.holds env δ name (.inr (ν i))) ∧
  (∀ i name, a.entries[a.typeIndex i]? = some (some name) → a.holds env δ name (.inl (σ i)))

/-- Interpret a saturated annotated application with the existing
carrier substitutions. Check constraints on the original positions,
even when a substitution duplicates, permutes or drops arguments. -/
def denotes (D : TypeModel) (r : Carriers.Expansion.Table) (u : Annotated a.head n)
    (v : HOL.Pointed) : Prop :=
  a.satisfied env δ u ∧ @Ty.denote _ D δ (Carriers.Expansion.type r u.erase) = v

end Sorts
end Silmaril.Logic.Lem.Directives.Linker.External
