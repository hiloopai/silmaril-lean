module

public import Silmaril.Logic.Lem.Directives.Family.Model

import Silmaril.Proofs.Logic.Lem.Directives.Family.Semantics

/-! # Exact conditions for deterministic constructor cases -/

public section
namespace Silmaril.Logic.Lem.Directives.Family.Layout
open Core
variable {n k : Nat} {D : TypeModel} (l : Layout n k) (δ : TyEnv n) {r : Ty n}
  (make : l.Payload (D := D) δ → Val δ l.carrier)

/-- A faithful family determines a unique result, also on a miss. -/
theorem unique_result (ok : l.Separates δ make) (x : Val δ l.carrier)
    (bs : l.Branches (D := D) δ r) (alt : Default l.exhaustive (Val δ r)) :
    ∃! y, l.Result δ make x bs alt y :=
  Proofs.unique_result l δ make ok x bs alt

/-- Boolean constructor equations already imply disjoint images and field injectivity. -/
theorem injective_of_hits (f : Val δ (l.caseType .bool)) (hits : l.OnConstructors δ make f) :
    Function.Injective make :=
  Proofs.injective_of_hits l δ make f hits

/-- All Boolean observations suffice to detect missing values, overlapping
constructors and distinct field tuples denoting the same value. -/
theorem separates_iff :
    l.Separates δ make ↔ ∀ x (bs : l.Branches (D := D) δ .bool) alt, ∃! y, l.Result δ make x bs alt y :=
  Proofs.separates_iff l δ make

/-- The constructor equations and guarded default equation are necessary
and sufficient for the case operation to realize the independent relation. -/
theorem computes_iff (ok : l.Separates δ make) (f : Val δ (l.caseType r)) :
    l.Computes δ make f ↔ ∀ x bs alt y, l.Result δ make x bs alt y ↔ l.run δ f x bs alt = y :=
  Proofs.computes_iff l δ make ok f

variable {F : Fragment} {d : Nat} {Γ : Ctx n d}

/-- The actual open call can include higher-order branches and arbitrary locals. -/
theorem eval_openCall (M : Model F) (ρ : Env δ Γ) (op : Term F Γ (l.caseType r))
    (x : Term F Γ l.carrier) (bs : ∀ i, Term F Γ (l.branch r i))
    (alt : Default l.exhaustive (Term F Γ r)) :
    (l.openCall op x bs alt).eval M δ ρ =
      l.run δ (op.eval M δ ρ) (x.eval M δ ρ) (fun i => (bs i).eval M δ ρ) (fun h => (alt h).eval M δ ρ) :=
  Proofs.eval_openCall l δ M ρ op x bs alt

theorem eval_call (M : Model F) (ρ : Env δ Γ) (op : Pattern.Closed F (l.caseType r))
    (x : Term F Γ l.carrier) (bs : ∀ i, Term F Γ (l.branch r i))
    (alt : Default l.exhaustive (Term F Γ r)) :
    (l.call op x bs alt).eval M δ ρ =
      l.run δ (op.value M δ) (x.eval M δ ρ) (fun i => (bs i).eval M δ ρ) (fun h => (alt h).eval M δ ρ) :=
  Proofs.eval_call l δ M ρ op x bs alt

end Silmaril.Logic.Lem.Directives.Family.Layout

namespace Silmaril.Logic.Lem.Directives.Family.Checked
open Core
open Reconstruction.Expression (Lookup)

variable {n d : Nat} {F G : Fragment} {get : Lookup F} {ns : Elaboration.Namespace}
    {p : Surface.Path} {src : Surface.DeclNode} {t : Surface.Target} {Γ : Ctx n d}
    (q : Checked t get ns src) (σ : Fin q.params.length → Ty n) (has : q.casePath = some p)
    (f : Hom F G) {r : Ty n} (x : Term G Γ (q.atTypes σ).carrier)
    (bs : ∀ i, Term G Γ ((q.atTypes σ).branch r i))
    (alt : Layout.Default q.exhaustive (Term G Γ r))

/-- At a single assignment, use only the laws at that assignment. New
globals in the branches or default need no counterpart in the lexical frame. -/
theorem case_iff {D : TypeModel} (M : Model G) (δ : TyEnv n) (ρ : Env δ Γ)
    (ok : q.Realizes σ (M.reduct f) δ r) (y : Val δ r) :
    ((q.atTypes σ).call ((q.elim σ has r).map f) x bs alt).eval M δ ρ = y ↔
      (q.atTypes σ).Result δ (q.make σ (M.reduct f) δ) (x.eval M δ ρ)
        (fun i => (bs i).eval M δ ρ) (fun h => (alt h).eval M δ ρ) y := by
  erw [Layout.eval_call, Term.value, Term.eval_map]
  exact (((q.atTypes σ).computes_iff δ _ ok.1 _).mp (ok.2 p has) ..).symm

end Silmaril.Logic.Lem.Directives.Family.Checked
