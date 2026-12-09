module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse

open Cat

/-- The installed map is Load/RMW filtered. This cut uses only Load and Store,
so the source selector must give exactly the guarded forward RF grid. -/
structure SelectorAgreement {n : Nat} (η : Env n) (inverse : Fin n → Fin n) : Prop where
  loadStore : ∀ a, η.set .r a ≠ η.set .w a
  rf : ∀ a b, η.active a = true → η.active b = true →
    (η.set .r b && decide (inverse b = a)) = η.rel .rf a b

def checkSelector {n : Nat} (η : Env n) (inverse : Fin n → Fin n) : Bool :=
  (vertices n).all (fun a => η.set .r a != η.set .w a) &&
  (vertices n).all fun a => (vertices n).all fun b =>
    !(η.active a && η.active b) || (η.set .r b && decide (inverse b = a)) == η.rel .rf a b

/-- Operand shape, not root truth. The two fuel values are the depths at
which the shared DAG references are evaluated inside the sb/RF template. -/
def SbRfLeaves (c : CatSource.Capture) : Prop :=
  ∀ a b : V,
    ExactRf.matchesTree c.rf.ast 53
        ((CatSource.EcoRows.lhs c "sb" a.val b.val).getD c.rf.ast.terms.size)
        (CatSource.sb a.val b.val) = true ∧
    ExactRf.matchesTree c.rf.ast 53
        ((CatSource.EcoRows.lhs c "rf-map" a.val b.val).getD c.rf.ast.terms.size)
        (CatSource.rfMap a.val b.val) = true

def checkSbRfLeaves (c : CatSource.Capture) : Bool :=
  (vertices Branch.Rows).all fun a => (vertices Branch.Rows).all fun b =>
    ExactRf.matchesTree c.rf.ast 53
        ((CatSource.EcoRows.lhs c "sb" a.val b.val).getD c.rf.ast.terms.size)
        (CatSource.sb a.val b.val) &&
    ExactRf.matchesTree c.rf.ast 53
        ((CatSource.EcoRows.lhs c "rf-map" a.val b.val).getD c.rf.ast.terms.size)
        (CatSource.rfMap a.val b.val)

/-- A typed operand reference has the indicated syntax at the depth where
it occurs in a template. This is independent of its interpretation. -/
def wireCheck (c : CatSource.Capture) (fuel : Nat) (key : String) (a b : V) (body : ExactRf.Tree) : Bool :=
  ExactRf.matchesTree c.rf.ast fuel
    ((CatSource.EcoRows.lhs c key a.val b.val).getD c.rf.ast.terms.size) body

def Wire (c : CatSource.Capture) (fuel : Nat) (key : String) (a b : V) (body : ExactRf.Tree) : Prop :=
  wireCheck c fuel key a b body = true

structure RemainingLeaves (c : CatSource.Capture) : Prop where
  ecoDiag : ∀ a : V, Wire c 54 "eco" a a (CatSource.eco a.val a.val)
  eco : ∀ a b : V, Wire c 52 "eco" a b (CatSource.eco a.val b.val)
  hb : ∀ a b : V, Wire c 52 "hb" a b (CatSource.hb a.val b.val)
  fr : ∀ a b : V, Wire c 52 "fr" a b (CatSource.fr a.val b.val)
  mo : ∀ a b : V, Wire c 52 "mo" a b (CatSource.mo a.val b.val)
  psc : ∀ a b : V, Wire c 54 "psc" a b (OrdinaryVerdicts.psc a.val b.val)
  pscBase : ∀ a b : V, Wire c 53 "psc_base" a b (OrdinaryVerdicts.base a.val b.val)
  pscFence : ∀ a b : V, Wire c 53 "psc_f" a b (OrdinaryVerdicts.pscF a.val b.val)

def checkRemainingLeaves (c : CatSource.Capture) : Bool :=
  let diag := fun a : V => wireCheck c 54 "eco" a a (CatSource.eco a.val a.val)
  let grid := fun n k (body : Nat → Nat → ExactRf.Tree) =>
    (vertices Branch.Rows).all fun a => (vertices Branch.Rows).all fun b => wireCheck c n k a b (body a.val b.val)
  (vertices Branch.Rows).all diag && grid 52 "eco" CatSource.eco && grid 52 "hb" CatSource.hb &&
    grid 52 "fr" CatSource.fr && grid 52 "mo" CatSource.mo && grid 54 "psc" OrdinaryVerdicts.psc &&
    grid 53 "psc_base" OrdinaryVerdicts.base && grid 53 "psc_f" OrdinaryVerdicts.pscF

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse
