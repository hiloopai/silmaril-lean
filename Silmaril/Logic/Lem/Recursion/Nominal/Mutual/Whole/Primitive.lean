module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Defs
public import Silmaril.Logic.Lem.Datatype.Operators.Transport
public import Silmaril.Logic.Lem.Development.Primitives.Thms

/-! # Interpreting fresh primitive symbols by the original equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole
open Core Elaboration Reconstruction.Expression
variable {a : Family} {s : Scope} {bs : List (Surface.Binding Surface.Expr)}
    {u : Rows a s bs} {w : World} {X : Forms []} {ts : Written.Trees u w.lookup X}
    {I : TypeModel}

/-- All and only the symbols of the fresh family. -/
def slotSymbol (a : Family) (i : a.Id) : a.fragment.Const (a.scheme i) := ⟨i, rfl⟩

def assigns (b : Heads u ts) (M : @Model I w.frag) (H : ∀ δ, Handler X (@Site.Value [] I δ))
    (h : a.G.Realizes I) (N : @Model I a.fragment) : Prop :=
  ∀ δ, Satisfies b M δ (H δ) h (table δ N (slotSymbol a))

/-- Interpret the declared symbols by ordinary currying of a family
of candidate functions. No equations are assumed by this definition. -/
def assign (T : ∀ δ, a.Table (I := I) δ) : @Model I a.fragment :=
  fun _ sym => sym.property ▸ fun δ =>
    Curried.curry δ a.pre.get _ fun vs x => T δ sym.val x vs

theorem table_assign (T : ∀ δ, a.Table (I := I) δ) (δ : TyEnv 0) :
    table δ (assign T) (slotSymbol a) = T δ := by
  funext i x vs
  exact congrFun (Curried.uncurry_curry δ a.pre.get ((a.self i).arr (a.out i)) (fun ys y => T δ i y ys) vs) x

theorem assign_table (N : @Model I a.fragment) :
    assign (fun δ => table δ N (slotSymbol a)) = N := by
  funext σ c
  obtain ⟨i, rfl⟩ := c
  exact funext fun δ => Datatype.curry_uncurry δ a.pre.get ((a.self i).arr (a.out i)) (N _ (slotSymbol a i) δ)

/-- The relational specification ranges over old interpretations.
A missing realization excludes the model. -/
def relation (b : Heads u ts) (H : (M : Interpretation w.frag) →
    a.G.Realizes M.types → ∀ δ, Handler X (@Site.Value [] M.types δ)) :
    Development.PrimitiveRelation w.frag a.fragment :=
  fun M N => ∃ h : a.G.Realizes M.types, assigns b M.terms (H M h) h N

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole
