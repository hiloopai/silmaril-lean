module

public import Silmaril.Logic.Isabelle.Logics.TypeTheorySyntax.Thms
public import Silmaril.Logic.TypeTheory.LambdaPi.Thms

@[expose] public section

/-! # Isabelle2026 `Cube/Cube.thy`

The λΠ API exposes the native cube syntax, β theory and eight corners.
Contexts here are telescopes of distinct variables, newest first. A binder
body is relative to the extended telescope. No object η rule is assumed.
-/

namespace Silmaril.Logic.Isabelle.Logics.Cube

open Silmaril.Calculi.LambdaCube

abbrev Term := Pseudo CubeSort

/-- The extra, untyped judgment represents the compatible closure of
`beta`. A typed equation records *both* typing derivations. -/
inductive Judgment where
  | typing (Γ : List Term) (t A : Term)
  | equation (Γ : List Term) (t u A : Term)
  | beta (t u : Term)
  deriving DecidableEq

def ofPTS : PTSJudgment → Judgment
  | .typing Γ t A => .typing Γ t A
  | .equation Γ t u A => .equation Γ t u A

def quoteTerm : Term → Quote
  | .sort .star => .atom 0
  | .sort .box => .atom 1
  | .var n => .fork (.atom 2) (.atom n)
  | .app t u => .fork (.atom 3) (.fork (quoteTerm t) (quoteTerm u))
  | .lam A t => .fork (.atom 4) (.fork (quoteTerm A) (quoteTerm t))
  | .pi A B => .fork (.atom 5) (.fork (quoteTerm A) (quoteTerm B))

/-- The first tag of a judgment distinguishes Cube from CTT. -/
def quote : Judgment → Quote
  | .typing Γ t A =>
    .fork (.atom 0) (.fork (Quote.list quoteTerm Γ) (.fork (quoteTerm t) (quoteTerm A)))
  | .equation Γ t u A =>
    .fork (.atom 1) (.fork (Quote.list quoteTerm Γ)
      (.fork (quoteTerm t) (.fork (quoteTerm u) (quoteTerm A))))
  | .beta t u => .fork (.atom 2) (.fork (quoteTerm t) (quoteTerm u))

/-- Pure equality rewrites anywhere in a typing. PTS conversion changes
only its type and requires the target type to have a sort. -/
inductive Profile where
  | source
  | typed
  deriving DecidableEq

inductive Rule where
  | start | var | weak | pi | lam | app | conv | rewriteTerm | rewriteType | rewriteCtx
  | beta | refl | symm | trans | appCongr | lamCongr | piCongr | equation
  deriving DecidableEq

open Judgment in
/-- `strip_s` and `strip_b` give variable and weakening at either sort.
The three abstraction premises follow `lam_ss/bs/bb/sb` literally. -/
inductive Step (c : Corner) (p : Profile) : Rule → List Judgment → Judgment → Prop where
  | start : Step c p .start [] (typing [] (.sort .star) (.sort .box))
  | var {Γ A s} : Step c p .var [typing Γ A (.sort s)]
      (typing (A :: Γ) (.var 0) (A.rename Nat.succ))
  | weak {Γ t A B s} : Step c p .weak [typing Γ t A, typing Γ B (.sort s)]
      (typing (B :: Γ) (t.rename Nat.succ) (A.rename Nat.succ))
  | pi {Γ A B s t} (h : c.specification.Rule s t t) :
      Step c p .pi [typing Γ A (.sort s), typing (A :: Γ) B (.sort t)]
        (typing Γ (.pi A B) (.sort t))
  | lam {Γ A B f s t} (h : c.specification.Rule s t t) :
      Step c p .lam [typing Γ A (.sort s), typing (A :: Γ) f B, typing (A :: Γ) B (.sort t)]
        (typing Γ (.lam A f) (.pi A B))
  | app {Γ f a A B} : Step c p .app [typing Γ f (.pi A B), typing Γ a A]
      (typing Γ (.app f a) (B.substOne a))
  | conv {Γ t A B s} : Step c p .conv [typing Γ t A, beta A B, typing Γ B (.sort s)] (typing Γ t B)
  | rewriteTerm {Γ t u A} (h : p = .source) :
      Step c p .rewriteTerm [typing Γ t A, beta t u] (typing Γ u A)
  | rewriteType {Γ t A B} (h : p = .source) :
      Step c p .rewriteType [typing Γ t A, beta A B] (typing Γ t B)
  | rewriteCtx {Γ Δ t A B C} (h : p = .source) :
      Step c p .rewriteCtx [typing (Γ ++ B :: Δ) t A, beta B C] (typing (Γ ++ C :: Δ) t A)
  | contract {A f a} : Step c p .beta [] (beta (.app (.lam A f) a) (f.substOne a))
  | refl {t} : Step c p .refl [] (beta t t)
  | symm {t u} : Step c p .symm [beta t u] (beta u t)
  | trans {t u v} : Step c p .trans [beta t u, beta u v] (beta t v)
  | appCongr {t u a b} : Step c p .appCongr [beta t u, beta a b] (beta (.app t a) (.app u b))
  | lamCongr {A B t u} : Step c p .lamCongr [beta A B, beta t u] (beta (.lam A t) (.lam B u))
  | piCongr {A B t u} : Step c p .piCongr [beta A B, beta t u] (beta (.pi A t) (.pi B u))
  | equation {Γ t u A} : Step c p .equation [typing Γ t A, typing Γ u A, beta t u]
      (Judgment.equation Γ t u A)

def system (c : Corner) (p : Profile) : Silmaril.Consequence.DerivationSystem Judgment :=
  ⟨Rule, Step c p⟩

/-- A nonempty semantics using native typing and independent β-conversion.
In the source profile the observation forgets typing, retaining conversion. -/
def sat (c : Corner) (p : Profile) (_ : Unit) : Judgment → Prop
  | .typing Γ t A => p = .typed → HasType c.specification Γ t A
  | .equation Γ t u A =>
    (p = .typed → HasType c.specification Γ t A ∧ HasType c.specification Γ u A) ∧ Pseudo.Conv t u
  | .beta t u => Pseudo.Conv t u

end Silmaril.Logic.Isabelle.Logics.Cube
