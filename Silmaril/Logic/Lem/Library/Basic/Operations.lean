module

public import Silmaril.Logic.Lem.Library.Adapter.Source
public import Silmaril.Logic.Lem.Sugar.Operators.Thms

/-! # Structural and componentwise comparisons in Basic_classes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Basic
open Core Elaboration

def cmpTy {n} (a : Ty n) := Ty.arr a (.arr a .bool)

inductive Op where
  | structural | pairBy
  deriving DecidableEq

def Op.name : Op → String
  | .structural => "unsafe_structural_equality"
  | .pairBy => "pairEqualBy"

def Op.key (o : Op) : Key := ["Basic_classes", o.name]

def Op.scheme : Op → Scheme
  | .structural => ⟨1, cmpTy (.param 0)⟩
  | .pairBy => ⟨2, .arr (cmpTy (.param 0)) (.arr (cmpTy (.param 1)) (cmpTy (.prod (.param 0) (.param 1))))⟩

/-- The two rules are distinct even at product types. The second does
not require its comparator arguments to recognize equality. -/
def Op.Law {D : TypeModel} : (o : Op) → (δ : TyEnv o.scheme.arity) → @Val _ D δ o.scheme.body → Prop
  | .structural, _, eq => ∀ x y, eq x y = true ↔ x = y
  | .pairBy, _, cmp => ∀ f g x y, cmp f g x y = true ↔ f x.1 y.1 = true ∧ g x.2 y.2 = true

def pairBy : Body Data.fragment Op.pairBy.scheme :=
  let a := Ty.param (0 : Fin 2)
  let b := Ty.param (1 : Fin 2)
  .lam (.lam (.lam (.lam (lem_app% (Data.cond .bool) [
    lem_app% (Term.var 3) [.app (Data.fst a b) (.var 1), .app (Data.fst a b) (.var 0)],
    lem_app% (Term.var 2) [.app (Data.snd a b) (.var 1), .app (Data.snd a b) (.var 0)],
    .bool false]))))

theorem pairBy_law {D : TypeModel} (δ : TyEnv 2) :
    Op.pairBy.Law δ (@Term.value _ D _ _ (@Data.model D) pairBy δ) := by
  intro f g x y
  change (if (show Bool from f x.1 y.1) then (show Bool from g x.2 y.2) else false) = true ↔ _
  cases f x.1 y.1 <;> first | solve | simp | exact ⟨fun h => ⟨rfl, h⟩, And.right⟩

variable {D : TypeModel} {F : Fragment} {M : @Model D F}

/-- Leibniz equality over *all* Boolean predicates. Construction only
uses the quantifier's symbol map. It does not enumerate any carrier. -/
def structural (L : Sugar.Library M) (Q : Sugar.Full M) : Body F Op.structural.scheme :=
  .lam (L.singleton (.full Q) (.var 0))

theorem structural_law (L : Sugar.Library M) (Q : Sugar.Full M) (δ : TyEnv 1) :
    Op.structural.Law δ (@Term.value _ D _ _ M (structural L Q) δ) := by
  intro x y
  exact Sugar.eval_singleton L δ (Env.push (Γ := Fin.elim0) (fun i => i.elim0) x) (.full Q) (.var 0) y

/-- Check first. A client evaluates the body only in its chosen model. -/
def compile (L : Sugar.Library M) (Q : Option (Sugar.Full M)) :
    (o : Op) → Option {u : Body F o.scheme // ∀ δ, o.Law δ (@Term.value _ D _ _ M u δ)}
  | .structural => Q.map fun q => ⟨structural L q, structural_law L q⟩
  | .pairBy => some ⟨pairBy.map L.data.hom, fun δ => by
      simp only [Term.value, L.data.eval]; exact pairBy_law δ⟩

end Silmaril.Logic.Lem.Library.Basic
