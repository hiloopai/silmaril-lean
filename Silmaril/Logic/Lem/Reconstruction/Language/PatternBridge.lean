module

public import Silmaril.Logic.Lem.Reconstruction.Language.PatternMeaning
public import Silmaril.Logic.Lem.Pattern.Source.Thms

/-! # Realizing primitive pattern observations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Patterns
open Core
open Pattern (Locals Pat)

variable {D : TypeModel} {O : @Pattern.Observations D} {F : Fragment} {M : Model F}
  {n : Nat} {a b : Ty n} {δ : TyEnv n}

/-- Only the introduction or field at a single projection needs a law.
`Pattern.View` separately certifies its test and inverse. -/
inductive Implements (ops : @Ops D n δ) : {a : Ty n} → Tree a → Pat M a → Prop
  | wild {a : Ty n} : Implements ops (.wild (a := a)) .wild
  | bind {a : Ty n} (x : String) : Implements ops (.bind (a := a) x) (.bind x)
  | via {a b : Ty n} {t : Part a b} {s : Pattern.Shape F a b} {v : Pattern.View M s}
      {p q} : (∀ x y, t.rel ops x y ↔ s.rel M δ x y) → Implements ops p q →
      Implements ops (.via t p) (.via v q)
  | both {a : Ty n} {u v : Tree a} {p q} : Implements ops u p → Implements ops v q →
      Implements ops (.both u v) (.both p q)

variable {ns : Elaboration.Namespace} {ps outer : List String} {sizes : List (String × Nat)}
  {values : List (Elaboration.Key × Scheme)} {notes : Notes} {a : Ty ps.length}
  {l : Locals ps.length} {rows : Pattern.Expression.Rows} {R : Pattern.Resolver M ps.length}

/-- The same raw rows, outer locals and argument type appear on both
sides, in order. No condition on branch bodies or coverage. -/
def Arms.Implements {δ : TyEnv ps.length} (A : Arms ns ps sizes l a rows values notes)
    (ops : @Ops D _ δ) (B : Pattern.Source.Arms R l a rows) : Prop :=
  ∀ i, Patterns.Implements ops (A.pat i).tree (B.pat i)

/-- Match the source rule with a resolved input or parameter rule,
including the decomposition of a local binding head. -/
inductive Aligned {δ : TyEnv ps.length} (ops : @Ops D _ δ) :
    {q : Expression.Site ps} → {m : Nat} → {qs us : Fin m → Expression.Site ps} →
    Form ns ps sizes values notes q qs → Pattern.Source.Form R q us → Prop
  | input {ls Γ e src rows l a r} (s : Pattern.Linker.SameScope l ls Γ)
      (h : Input ns e src rows) (k : Pattern.Linker.Input R e src rows)
      {A : Arms ns ps sizes l a rows values notes} {B : Pattern.Source.Arms R l a rows} :
      A.Implements ops B → Aligned ops (.input (r := r) s h A) (.input s k B)
  | function {ls Γ e k rows l r} (s : Pattern.Linker.SameScope l ls Γ) (ts : Ctx ps.length (k+1))
      (h : Pattern.Linker.Parameters e (k+1) rows) {A : Arms ns ps sizes l (Pattern.Expression.packed ts) rows values notes}
      {B : Pattern.Source.Arms R l (Pattern.Expression.packed ts) rows} :
      A.Implements ops B → Aligned ops (.function (r := r) s ts h A) (.function s ts h B)

end Silmaril.Logic.Lem.Reconstruction.Language.Patterns
