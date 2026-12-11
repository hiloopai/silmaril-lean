module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Source
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Meaning

/-! # Least dictionary prefix and unique lexical solutions at every public call -/

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual
open Core Indreln.Binders
variable {w s info ps xs S live pub e} (o : Origin w s info ps xs S live pub e)
    {T : TypeModel} (M : @Model T w.frag) (δ : TyEnv ps.length) (hd : M.reduct w.data = Data.model)

/-- All typed rows can insert evidence exactly at supersets of this prefix. -/
theorem Rows.minimal (z : Rows w s info ps xs S) (qs : Needs ps.length) :
    (∀ i, ∃ u, Classes.Translates w.data z.entries (outer (ctx S) (domains qs))
      (inside ps xs S qs) (z.original i) u) ↔ union z.uses ⊆ qs :=
  Proofs.minimal z qs

/-- Necessary and sufficient conditions to form the group from checked
rows. Neither bounded search nor a solution of the equations is required. -/
theorem Rows.admissible_iff (z : Rows w s info ps xs S) (e : Layout ps S pub) :
    (∃ a : Origin w s info ps xs S (union z.uses) pub e, a.toRows = z) ↔
      (∀ i, Header s info ps xs S (union z.uses) pub e i) ∧ (∀ i, union z.uses ⊆ (pub i).needs) :=
  Proofs.admissible z e

/-- The same result for implicit global arguments, at unambiguous rigid monotypes. -/
theorem Rows.inference_iff (z : Rows w s info ps xs S) (qs : Needs ps.length)
    (unique : ∀ i, Inference.Unambiguous (ctx S) (Inference.forget (z.original i).erase) (ctx S i)) :
    (∀ i, ∃ t : Term (Classes.source w.frag) (ctx S) (ctx S i), ∃ u,
      Inference.forget t.erase = Inference.forget (z.original i).erase ∧
      Classes.Translates w.data z.entries (outer (ctx S) (domains qs)) (inside ps xs S qs) t u) ↔
      union z.uses ⊆ qs :=
  Proofs.inferred z qs unique

include hd in
theorem Origin.denotes_iff (f : Table (worker S live) δ Id) (ds : Env δ (domains live)) (i : Fin xs.length)
    (v : Val δ (ctx S i)) :
    Classes.Denotes M o.entries δ ((places live).values ds) (o.original i) (localValues S live f ds) v ↔
      v = localValues S live (step o.bodies M δ f) ds i :=
  Proofs.denotes o M δ hd f ds i v

include hd in
theorem Origin.equations_iff (f : Table (worker S live) δ Id) :
    o.Equations M δ f ↔ step o.bodies M δ f = f :=
  Proofs.equations o M δ hd f

theorem Origin.projects_iff (W : @Model T (worker S live).fragment) (V : Model e.lowered.fragment) :
    o.Projects W V ↔ Family.table e.lowered.instances V = (exports S pub).table (publish S live pub o.cover W) :=
  Proofs.projects o W V

include hd in
/-- A local solution under a full caller prefix is unique even at just one
dictionary tuple. Altering the worker there would contradict its uniqueness. -/
theorem Origin.lexical_iff (q : Solution o.bodies M δ) (i : Fin xs.length) (ds : Env δ (pub i).domains)
    (ρ : Env δ (ctx S)) :
    o.Lexical M δ i ds ρ ↔ ρ = localValues S live q.eval ((projection (pub i) (o.cover i)).pull ds) :=
  Proofs.lexical o M δ hd q i ds ρ

include hd in
/-- The original lexical relation uniquely determines the published model. -/
theorem Origin.relation_iff (q : ∀ δ, Solution o.bodies M δ) (V : Model e.lowered.fragment) :
    o.relation ⟨T, M⟩ V ↔
      Family.table e.lowered.instances V = (exports S pub).table (publish S live pub o.cover (Solution.model q)) :=
  Proofs.relation o M hd q V

namespace Origin

/-- A key is outside the group residual exactly when absent from every row. -/
theorem absent (r : Classes.Requirement ps.length) : r ∉ live ↔ ∀ i, r ∉ o.uses i := by
  rw (occs := .pos [1]) [← o.inferred]
  rw [mem_union, not_exists]

include hd in
theorem independent (q : ∀ η, Solution o.bodies M η) (V : Model e.lowered.fragment)
    (h : o.relation ⟨T, M⟩ V) (i : Fin xs.length) (ds es : Env δ (pub i).domains)
    (same : ∀ j, (pub i).needs.get j ∈ live → ds j = es j) :
    Curried.uncurry δ (pub i).domains (ctx S i) (env (Family.table e.lowered.instances V δ) i) ds =
      Curried.uncurry δ (pub i).domains (ctx S i) (env (Family.table e.lowered.instances V δ) i) es :=
  Proofs.independent o δ ((o.projects_iff _ V).mpr ((o.relation_iff M hd q V).mp h)) i ds es same

include hd in
theorem calls (q : ∀ η, Solution o.bodies M η) (V : Model e.lowered.fragment)
    (h : o.relation ⟨T, M⟩ V) {i j : Fin xs.length} (ds : Env δ (pub i).domains)
    (es : Env δ (pub j).domains) (ρ : Env δ (ctx S)) (localEq : o.Lexical M δ i ds ρ)
    (same : (projection (pub i) (o.cover i)).pull ds = (projection (pub j) (o.cover j)).pull es) :
    ρ j = Curried.uncurry δ (pub j).domains (ctx S j) (env (Family.table e.lowered.instances V δ) j) es := by
  rw [(o.lexical_iff M δ hd (q δ) i ds ρ).mp localEq, same, (o.relation_iff M hd q V).mp h]
  exact (forward S live pub o.cover (Solution.model q) δ j es).symm

include hd in
theorem targets_source_iff (q : ∀ η, Solution o.bodies M η) (W : Model (worker S live).fragment)
    (V : Model e.lowered.fragment) :
    ClosedTargets (sides S live pub o.cover e.lowered.instances o.bodies) ((M.sum W).sum V) ↔
      W = Solution.model q ∧ o.relation ⟨T, M⟩ V := by
  rw [targets, Solution.model_iff q, o.relation_iff M hd q V]
  exact and_congr_right fun h => by rw [h]

include hd in
/-- With pointwise unique solutions, existence at the *written* schemes
is equivalent to coherence in the type parameters each member omits. -/
theorem exists_iff (q : ∀ η, Solution o.bodies M η) :
    (∃ V, o.relation ⟨T, M⟩ V) ↔ e.lowered.Coherent ((exports S pub).table (publish S live pub o.cover (Solution.model q))) :=
  (exists_congr fun V => o.relation_iff M hd q V).trans (Family.realizes_iff _ _)

include hd in
theorem unique (q : ∀ η, Solution o.bodies M η) {V U : Model e.lowered.fragment}
    (hv : o.relation ⟨T, M⟩ V) (hu : o.relation ⟨T, M⟩ U) : V = U :=
  Family.table_injective _ (((o.relation_iff M hd q V).mp hv).trans ((o.relation_iff M hd q U).mp hu).symm)

theorem unique_expansion (C : Development.Contract w.frag) (old : Interpretation w.frag) (ok : old ∈ C.admitted)
    (data : letI := old.types; old.terms.reduct w.data = Data.model)
    (all : letI := old.types; ∀ η, Solution o.bodies old.terms η)
    (coherent : letI := old.types; e.lowered.Coherent ((exports S pub).table (publish S live pub o.cover (Solution.model all)))) :
    ∃! N ∈ (C.extend Hom.left (Development.primitives o.relation)).admitted, N.reduct Hom.left = old := by
  let _ := old.types
  obtain ⟨v, hv⟩ := (o.exists_iff _ data all).mpr coherent
  exact Development.primitives_unique C _ old ok ⟨v, hv, fun _ h => o.unique _ data all h hv⟩

end Origin
end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual
