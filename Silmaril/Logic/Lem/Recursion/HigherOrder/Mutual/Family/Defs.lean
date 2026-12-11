module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Defs

/-! # A shared local monotype per name and individually quantified exports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual
open Core

variable {k n : Nat}

/-- An ordinary member quantifies a subset of the group's rigid variables
in its declared order. Check both the names and the instantiated arrow. -/
structure Exports (ps : List String) (S : Signature ps.length k) where
  sig : Fin k → Elaboration.Signature
  index : (i : Fin k) → Fin (sig i).params.length → Fin ps.length
  injective : ∀ i, Function.Injective (index i)
  named : ∀ i j, (sig i).params.get j = ps.get (index i j)
  typed : ∀ i, (sig i).result.subst (fun j => .param (index i j)) = ctx S i

def Exports.shared (ps : List String) (S : Signature ps.length k) : Exports ps S :=
  ⟨fun i => ⟨ps, ctx S i⟩, fun _ j => j, fun _ _ _ h => h, fun _ _ => rfl, fun i => (ctx S i).subst_id⟩

namespace Family
variable {F G : Fragment} {S : Signature n k} {D : TypeModel}

/-- The equation interface also works with an externally indexed fragment.
The source rule below supplies a particular checked scheme instance per name. -/
abbrev Instances (G : Fragment) (S : Signature n k) := (i : Fin k) → Term G Fin.elim0 (ctx S i)

variable (a : Instances G S) (u : Bodies F S)

def table (v : Model G) (δ : TyEnv n) : Table S δ Id := fun x => (a x.1).value v δ x.2

/-- One model across the entire family. Equations do not assert existence. -/
def solutions : Development.PrimitiveRelation F G := fun old v =>
  letI := old.types
  ∀ δ, step u old.terms δ (table a v δ) = table a v δ

def sides (i : Fin k) :
    let T := Term (F.sum G) Fin.elim0 (ctx S i)
    T × T :=
  ((a i).map Hom.right, Directives.Inline.subst (fun j => (a j).map Hom.right) ((u i).map Hom.left))

/-- Evidence for publishing a total interpretation. No assertion of
operational termination follows from uniqueness of the equations. -/
structure Solution (M : Model F) where
  model : Model G
  solves_iff : ∀ v, solutions a u ⟨D, M⟩ v ↔ v = model

end Family

namespace Exports
variable {ps : List String} {S : Signature ps.length k} (e : Exports ps S)

abbrev fragment : Fragment := ⟨fun σ => {i : Fin k // (e.sig i).scheme = σ}⟩

def symbol (i : Fin k) : e.fragment.Const (e.sig i).scheme := ⟨i, rfl⟩

def ref (i : Fin k) : Ref e.fragment ps.length :=
  ⟨_, e.symbol i, fun j => .param (e.index i j)⟩

def instances : Family.Instances e.fragment S := fun i => (e.ref i).term (e.typed i)

def project (i : Fin k) (δ : TyEnv ps.length) : TyEnv (e.sig i).params.length :=
  fun j => δ (e.index i j)

theorem at_instance {D : TypeModel} (m : Model e.fragment) (i : Fin k) (δ : TyEnv ps.length) :
    HEq (env (Family.table e.instances m δ) i) (m _ (e.symbol i) (e.project i δ)) :=
  (e.ref i).eval_term (e.typed i) m δ (emptyEnv δ)

/-- Instances with the same public parameters must give the same entire function. -/
def Coherent {D : TypeModel} (t : ∀ δ, Table S δ Id) : Prop :=
  ∀ i δ η, e.project i δ = e.project i η → HEq (env (t δ) i) (env (t η) i)

end Exports
end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual
