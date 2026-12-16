module

public import Silmaril.Logic.Hoare.Typed.Thms
public import Mathlib.Order.Monotone.Basic

/-!
# Transport of typed Hoare judgments

Arrows go from specification to implementation. Code and assertions translate
in that direction. For predicates the latter maps can be inverse images along
projections from implementation states to specification states.
-/

@[expose] public section

namespace Silmaril.Logic.Hoare.Transport

open Typed

variable {P Q R : Program} (S : HoareLogic P) (T : HoareLogic Q)

/-- A typed change of language. Assertion maps preserve entailment. -/
structure Translation where
  input : P.Input → Q.Input
  output : P.Output → Q.Output
  code : ∀ {i o}, P.Code i o → Q.Code (input i) (output o)
  pre : ∀ {i}, S.Pre i → T.Pre (input i)
  post : ∀ {i o}, S.Post i o → T.Post (input i) (output o)
  pre_mono : ∀ {i}, Monotone (@pre i)
  post_mono : ∀ {i o}, Monotone (@post i o)

/-- Preservation of partial and total validity. A proof of safety alone
does not discharge the second field. -/
structure Refinement extends Translation S T where
  mapPartial : ∀ {i o p} {c : P.Code i o} {q}, PartialCorrectness S p c q →
    PartialCorrectness T (pre p) (code c) (post q)
  mapTotal : ∀ {i o p} {c : P.Code i o} {q}, TotalCorrectness S p c q →
    TotalCorrectness T (pre p) (code c) (post q)

variable {S T} {U : HoareLogic R}

/-- Exactness also reflects both judgments on translated triples.
It does not require a reverse translation on all target programs. -/
structure Exact (f : Refinement S T) : Prop where
  reflectPartial : ∀ {i o p} {c : P.Code i o} {q},
    PartialCorrectness T (f.pre p) (f.code c) (f.post q) → PartialCorrectness S p c q
  reflectTotal : ∀ {i o p} {c : P.Code i o} {q},
    TotalCorrectness T (f.pre p) (f.code c) (f.post q) → TotalCorrectness S p c q

def Translation.id (S : HoareLogic P) : Translation S S where
  input i := i
  output o := o
  code c := c
  pre p := p
  post q := q
  pre_mono := fun h => h
  post_mono := fun h => h

/-- Composition in execution order, first `f`, then `g`. -/
def Translation.comp (f : Translation S T) (g : Translation T U) : Translation S U where
  input i := g.input (f.input i)
  output o := g.output (f.output o)
  code c := g.code (f.code c)
  pre p := g.pre (f.pre p)
  post q := g.post (f.post q)
  pre_mono := fun h => g.pre_mono (f.pre_mono h)
  post_mono := fun h => g.post_mono (f.post_mono h)

def Refinement.id (S : HoareLogic P) : Refinement S S where
  toTranslation := .id S
  mapPartial h := h
  mapTotal h := h

def Refinement.comp (f : Refinement S T) (g : Refinement T U) : Refinement S U where
  toTranslation := f.toTranslation.comp g.toTranslation
  mapPartial h := g.mapPartial (f.mapPartial h)
  mapTotal h := g.mapTotal (f.mapTotal h)

/-- Build a refinement by checking safety and progress independently.
Progress is only required on inputs with a valid source total triple. -/
def Translation.refine (f : Translation S T)
    (safe : ∀ {i o p} {c : P.Code i o} {q}, PartialCorrectness S p c q →
      PartialCorrectness T (f.pre p) (f.code c) (f.post q))
    (progress : ∀ {i o p} {c : P.Code i o} {q}, TotalCorrectness S p c q →
      T.must (f.pre p) (f.code c)) : Refinement S T where
  toTranslation := f
  mapPartial := safe
  mapTotal h := ⟨safe h.1, progress h⟩

end Silmaril.Logic.Hoare.Transport
