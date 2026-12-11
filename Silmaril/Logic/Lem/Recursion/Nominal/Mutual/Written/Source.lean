module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Defs
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Linked
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms

/-! # Simultaneous equations over the written Lem expressions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual
open Core Elaboration
variable {a : Family} {s : Scope} {bs : List (Surface.Binding Surface.Expr)}

/-- Recover the exact row, even when family order differs from source order.
For a split equation the trailing parameters bind in the original body. -/
def Rows.rhs (u : Rows a s bs) (i : a.Id) (c : a.G.Tag i) : Surface.Expr :=
  match u with
  | .matched m _ => ((m i).form.rows.get (c.cast (m i).count)).2
  | .split _ e .. => curry (e i c).after (e i c).row.2

/-- Identify a physical right side independently of the residual checker.
A split equation may have further arguments after the constructor. -/
inductive RHSAt : String → Surface.Binding Surface.Expr → Surface.Expr → Prop where
  | matched {name params ann loc e rows row} : row ∈ rows →
      RHSAt name.val ⟨.function name params, some ann, ⟨loc, .cases (some e) rows⟩⟩ row.2
  | split {name before pat after e} :
      RHSAt name.val ⟨.function name (before ++ pat :: after), none, e⟩ (curry after e)

namespace Written
open Reconstruction.Expression
variable {F : Fragment} {I : TypeModel} {X : Forms []} {w : World}
/-- Every binding occurrence of the group is represented. For an
annotated match this includes all rows, even ones with identical text. -/
def Covers (u : Rows a s bs) (j : Fin bs.length) : Prop :=
  (∃ (i : a.Id) (m : Member a i s bs), m.index = j ∧
    ∀ k : Fin m.form.rows.length, let c := k.cast m.count.symm
      u.env i c = m.env c ∧ u.rhs i c = (m.form.rows.get k).2) ∨
  ∃ post i c, ∃ e : Equation a i c s bs post,
    e.index = j ∧ u.env i c = e.env ∧ u.rhs i c = curry e.after e.row.2

variable (u : Rows a s bs)

/-- This judgment uses only canonical keys and schemes for globals. Every
constructor has a typed original RHS in its own scope. -/
def Typed (known : Elaboration.Key → Scheme → Prop) (X : Forms []) : Prop :=
  ∀ i c, Reconstruction.Expression.Typed known s.visible [] X
    (locals (u.env i c)) (ctx (u.env i c)) (u.rhs i c).val (a.out i)

abbrev Trees (get : Lookup F) (X : Forms []) :=
  (i : a.Id) → (c : a.G.Tag i) → Tree get s.visible [] X
    (locals (u.env i c)) (ctx (u.env i c)) (u.rhs i c).val (a.out i)

variable {u} {get : Lookup F}

theorem Trees.typed (b : Trees u get X) : Typed u (registered get) X :=
  fun i c => (b i c).typing

theorem typed_iff : Typed u (registered get) X ↔ Nonempty (Trees u get X) :=
  ⟨fun h => ⟨fun i c => Classical.choice ((h i c).intrinsic fun _ _ hit => hit)⟩,
   fun ⟨b⟩ => Trees.typed b⟩

/-- Evaluate by ordinary source application of a candidate family of
functions. Neither fold results nor substituted Core terms occur here. -/
def Trees.rhs (b : Trees u get X) (M : @Model I F) (δ : TyEnv 0)
    (meaning : Handler X (Site.Value δ)) (h : a.G.Realizes I)
    (f : a.Table (I := I) δ) (i : a.Id) (c : a.G.Tag i) (xs : Inputs (I := I) δ a i c)
    (vs : a.Args (I := I) δ) : Val δ (a.out i) :=
  (b i c).denote (ps := []) M δ meaning (env (u.env i c) δ f (h.make Fin.elim0 δ i c xs) xs vs)

def Equations (b : Trees u get X) (M : @Model I F) (δ : TyEnv 0)
    (meaning : Handler X (Site.Value δ)) (h : a.G.Realizes I) (f : a.Table (I := I) δ) : Prop :=
  ∀ i c xs vs, f i (h.make Fin.elim0 δ i c xs) vs = b.rhs M δ meaning h f i c xs vs

end Written
end Silmaril.Logic.Lem.Recursion.Nominal.Mutual
