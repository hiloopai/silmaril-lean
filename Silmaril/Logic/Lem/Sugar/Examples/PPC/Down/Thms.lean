module

public import Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Defs
public import Silmaril.Logic.Lem.Sugar.Examples.PPC.Thms
import Silmaril.Proofs.Logic.Lem.Sugar.Examples.PPC.Down.Body
import Silmaril.Proofs.Logic.Lem.Sugar.Examples.PPC.Down.Reach

/-! # The linked PPC closure and its predecessor and recursion laws -/

public section
namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Down
open Core Elaboration Library.Collections
open Library.Collections.Sets.Iteration (bounded decoded least)

theorem finite_budget {α : Type} (R : Set (α × α)) (x : α) (fin : (endpoints R).Finite) :
    bounded (predecessors R) (endpoints R).ncard {x} = {y | reaches R y x} :=
  (Proofs.budget R x fin).trans (Proofs.least_eq R x)

variable {t : Surface.Target} {p : Standard.Prepared t} {r : Rules} {inc : Component p.rules r p.types}
  {fs : List Surface.File} {b : DevelopmentWith r p.types fs} (v : Dependencies p inc b)
  (c : Verified p inc b) (lib : Client.Schemas.Imports p b)

section
variable (δ : TyEnv 2) (ea : @Val _ p.types δ (cmpTy A)) (eb : @Val _ p.types δ (cmpTy B))
  (da db : Bool) (s : @Val _ p.types δ relTy) (y : (δ 0).carrier) (x : (δ 1).carrier)

theorem Dependencies.domain_eq :
    p.carriers.elts δ A (v.dom.ref.apply δ da db s) = Prod.fst '' p.carriers.elts δ pair s :=
  Proofs.domain_eq v δ da db s

theorem Dependencies.range_eq :
    p.carriers.elts δ B (v.ran.ref.apply δ da db s) = Prod.snd '' p.carriers.elts δ pair s :=
  Proofs.range_eq v δ da db s

include lib

/-- The signed callee takes both SetType dictionaries first. -/
theorem Dependencies.edge_iff :
    v.inRel.ref.apply δ da db ea eb y x s = true ↔ (y,x) ∈ p.carriers.elts δ pair s :=
  Proofs.edge_eq v lib δ ea eb da db s y x

/-- The unsigned caller takes both Eq dictionaries first. No finiteness or Eq law. -/
theorem Dependencies.pred_mem :
    y ∈ p.carriers.elts δ A (v.pred.ref.apply δ ea eb da db s x) ↔ (y,x) ∈ p.carriers.elts δ pair s :=
  Proofs.pred_mem v lib δ ea eb da db s y x

end

include lib
variable (δ : TyEnv 1) (e : @Val _ p.types δ (cmpTy elt)) (d : Bool) (s : @Val _ p.types δ (rel elt))
  (x y : (δ 0).carrier)

/-- The installed recursion at arbitrary budgets and transformers, including nonmonotone ones. -/
theorem Dependencies.fix_eq (n : Nat) (f : @Val _ p.types δ xsTy → @Val _ p.types δ xsTy)
    (u : @Val _ p.types δ xsTy) :
    p.carriers.elts δ elt (model p b _ v.fix.sym δ d n f u) =
      bounded (decoded p.carriers δ f) n (p.carriers.elts δ elt u) :=
  Proofs.fix_eq v lib δ d f n u

/-- The exact budgeted denotation also applies on infinite relations. -/
theorem Verified.exported :
    p.carriers.elts δ elt (c.code.ref.apply δ e d s x) =
      bounded (predecessors (edges p.carriers δ s)) (c.deps.budget δ d s) {x} :=
  Proofs.body_eq lib δ e d s x c

/-- The export always includes the seed and never introduces an unreachable vertex. -/
theorem Verified.bounds :
    let X := p.carriers.elts δ elt (c.code.ref.apply δ e d s x)
    {x} ⊆ X ∧ X ⊆ {y | reaches (edges p.carriers δ s) y x} := by
  erw [c.exported lib, ← Proofs.least_eq (edges p.carriers δ s) x]
  exact ⟨Library.Collections.Sets.Iteration.contains .., Library.Collections.Sets.Iteration.bounded_le ..⟩

/-- On any relation, checking closure under a *single* incoming edge
is necessary and sufficient for completeness, even after budget exhaustion. -/
theorem Verified.exact_iff :
    let R := edges p.carriers δ s
    let X := p.carriers.elts δ elt (c.code.ref.apply δ e d s x)
    X = {y | reaches R y x} ↔ predecessors R X ⊆ X := by
  dsimp only
  erw [c.exported lib, ← Proofs.least_eq (edges p.carriers δ s) x]
  exact Library.Collections.Sets.Iteration.exact_iff ..

/-- Only the configured size outside the finite domain can affect the budget. -/
theorem Dependencies.size_eq :
    ∃ off, p.collections?.bind (fun m => m.off p.types .size) = some off ∧
      ∀ δ d, v.size.ref.apply δ d = p.carriers.size off δ :=
  Proofs.size_eq v lib

variable (fin : (endpoints (edges p.carriers δ s)).Finite)
include fin

theorem Dependencies.budget_eq : v.budget δ d s = (endpoints (edges p.carriers δ s)).ncard :=
  Proofs.budget_eq v lib δ d s fin

/-- Minimality is relative to containing the seed and being closed under incoming edges. -/
theorem Verified.least_eq :
    p.carriers.elts δ elt (c.code.ref.apply δ e d s x) = least (predecessors (edges p.carriers δ s)) {x} := by
  rw [c.exported lib, c.deps.budget_eq lib δ d s fin]
  exact Proofs.budget _ _ fin

/-- Paths run from the returned element to the seed. The seed may lie outside the endpoints. -/
theorem Verified.mem :
    y ∈ p.carriers.elts δ elt (c.code.ref.apply δ e d s x) ↔ reaches (edges p.carriers δ s) y x := by
  erw [c.least_eq lib δ e d s x fin, Proofs.least_eq (edges p.carriers δ s) x]
  rfl

theorem Verified.nested :
    p.carriers.elts δ elt (c.code.ref.apply δ e d s y) ⊆ p.carriers.elts δ elt (c.code.ref.apply δ e d s x) ↔
      y ∈ p.carriers.elts δ elt (c.code.ref.apply δ e d s x) := by
  have mem := fun a z => c.mem lib δ e d s a z fin
  exact ⟨fun h => h ((mem y y).mpr .refl), fun hy z hz =>
    (mem x z).mpr (((mem y z).mp hz).trans ((mem x y).mp hy))⟩

theorem Verified.targets (V : HOL4.FromLem.Family.Vocabulary 1) (stem : String) :
    (y ∈ p.carriers.elts δ elt (c.code.ref.readHOL4 c.code.saved V stem δ e d s x) ↔
      reaches (edges p.carriers δ s) y x) ∧
    (y ∈ p.carriers.elts δ elt (c.code.ref.readIsabelle c.code.saved δ e d s x) ↔
      reaches (edges p.carriers δ s) y x) := by
  erw [Shallow.Value.readHOL4_eq, Shallow.Value.readIsabelle_eq]
  exact ⟨c.mem lib δ e d s x y fin, c.mem lib δ e d s x y fin⟩

omit fin

/-- No choice of the size fallback gives reachability on all relations. -/
theorem Verified.chain_miss (eqD : @Val _ p.types (fun _ => ⟨Nat,0⟩) (cmpTy elt)) :
    let δ : TyEnv 1 := fun _ => ⟨Nat,0⟩
    let s := p.carriers.encode δ (elt.prod elt) chain
    let n := c.deps.budget δ d s
    reaches chain (n+1) 0 ∧ n+1 ∉ p.carriers.elts δ elt (c.code.ref.apply δ eqD d s (0 : Nat)) := by
  dsimp only
  erw [c.exported lib, edges, Carriers.elts_encode]
  exact Proofs.chain_miss _

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Down
