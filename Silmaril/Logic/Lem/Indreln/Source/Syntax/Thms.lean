module

public import Silmaril.Logic.Lem.Indreln.Source.Syntax.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Linear.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms
public import Silmaril.Logic.Lem.Indreln.Ground.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Syntax.Read
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Syntax.Sound
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Syntax.Installed

/-! # Exact reconstruction and finite derivations of indexed source clauses -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Syntax
open Core Reconstruction.Expression Silmaril.Semantics
variable {w : Elaboration.World} {ps ls : List String} {m : Nat} {σ : Signature ps.length m}
  {c : Context w ps σ} {Γ : Ctx ps.length ls.length} {T : TypeModel} {M : Model w.frag}

theorem Operand.typing {blocked e a} (u : Operand c ls Γ blocked e a) :
    Typed (registered w.lookup) c.visible ps (Installed w c.visible ps) ls Γ e a :=
  u.tree.typing

theorem operand_iff {blocked e a} {t : Term w.frag Γ a} :
    ExpressionLinks w c.visible blocked (List.ofFn c.names) ps ls c.noModes Γ e t ↔
      ∃ u : Operand c ls Γ blocked e a, u.tree.emit Installed.code = t :=
  Proofs.operand_iff

theorem atom_iff {name xs a} : AtomLinks c ls Γ name xs a ↔ ∃ v : Atom c ls Γ name xs, v.emit = a :=
  Proofs.atom_iff

theorem premise_iff {e p} : PremiseLinks c ls Γ e p ↔ ∃ v : Premise c ls Γ e, v.emit = p :=
  Proofs.premise_iff

/-- Exact emit image for an individual clause. This characterizes
the linking judgment independently of search and its fuel. -/
theorem links_iff {types r v} : RuleLinks c types r v ↔ ∃ u : Clause c types r, u.emit = v :=
  Proofs.links_iff

section
variable {δ : TyEnv ps.length} {h : Meaning c δ}

theorem Atom.fact_emit {name xs} (a : Atom c ls Γ name xs) (law : Laws M δ h) (ρ : Env δ Γ) :
    a.emit.fact M δ ρ = a.fact M δ h ρ :=
  Proofs.fact law ρ a

theorem Premise.supports_emit {e} (p : Premise c ls Γ e) (law : Laws M δ h)
    (ρ : Env δ Γ) (js : List (Fact T σ δ)) :
    p.emit.supports M δ ρ js ↔ p.enabled M δ h ρ = true ∧ p.children M δ h ρ = js :=
  Proofs.supports law ρ p js

/-- The exact ordered list records repeated calls separately. -/
theorem Premise.eval_emit {e} (p : Premise c ls Γ e) (law : Laws M δ h) (ρ : Env δ Γ) :
    Generation.guards M δ ρ p.emit = p.enabled M δ h ρ ∧
      (Generation.calls p.emit).map (fun a => a.fact M δ ρ) = p.children M δ h ρ :=
  Proofs.premise law ρ p
end

variable {E : Environment} {s : Elaboration.Scope} {rs : List Surface.Relation} {rules : List Surface.Rule}

/-- Choose witnesses of source typing. The theorems below hold for
every exact reading, regardless of how those witnesses were obtained. -/
noncomputable def read (b : Linked E w s rs rules) : Reading b :=
  ⟨fun k => (links_iff.mp (b.links k)).choose, fun k => (links_iff.mp (b.links k)).choose_spec⟩

namespace Reading
variable {b : Linked E w s rs rules} (v : Reading b) {δ : TyEnv b.ps.length}
  {h : Meaning (context E w s rs b.ps b.sig) δ} (law : Laws M δ h)
include law

theorem ground_iff (q : SOS.Rule (Fact T b.sig δ)) :
    q ∈ ground M δ h v.clauses ↔ b.Produces M δ q.premises q.conclusion :=
  Proofs.ground_iff v law q

/-- Every reading and lawful interpretation gives the same exact
ground rules for this model, including order and multiplicity. -/
theorem ground_eq : ground M δ h v.clauses = b.block.ground M δ :=
  Proofs.ground_eq v law

theorem derives_iff (i : Fin rs.length) (xs : Args T b.sig δ i) :
    SOS.Derives (ground M δ h v.clauses) ⟨i, xs⟩ ↔ xs ∈ b.block.denotes M δ i := by
  rw [v.ground_eq law]
  exact b.block.derives_iff M δ ⟨i, xs⟩

/-- In the induced sorted HOL model the expanded query has exactly
the truth value determined by finite derivations of the source. -/
theorem query_iff {ls Γ name xs} (a : Atom (context E w s rs b.ps b.sig) ls Γ name xs)
    (ρ : Env δ Γ) (Q : Model ⟨Compile.Quantifier⟩)
    (ν : @HOL.FreeEnv _ (Core.ToHOL.families (Compile.language w.frag) δ)) :
    @HOL.Eval _ _ (Core.ToHOL.families _ δ) (Core.ToHOL.primitives (Indreln.ToHOL.model M Q) δ)
      _ _ ν (Core.ToHOL.env _ δ ρ) (Indreln.ToHOL.query b.block a.emit).tm .boolTy true ↔
        SOS.Derives (ground M δ h v.clauses) (a.fact M δ h ρ) := by
  rw [Indreln.ToHOL.eval_query_iff, a.fact_emit law ρ, v.ground_eq law, b.block.derives_iff]

theorem witness_iff (i : Fin rs.length) (xs : Args T b.sig δ i) :
    SOS.Derives (ground M δ h v.clauses) ⟨i, xs⟩ ↔
      ∃ u : Generation.Witness T δ b.block i, Generation.Valid M u xs :=
  (v.derives_iff law i xs).trans (Generation.valid_iff M b.all_conjunctive xs).symm

end Reading

/-- An active occurrence in any checked file, including an import.
Retain the earlier frame and policy as well as the final symbols. -/
theorem source_relations {r : Elaboration.Rules} (own : Adapter.OwnsRelations r) {D inputs path ts}
    (d : Elaboration.DevelopmentWith r D inputs)
    (src : Elaboration.InSources inputs path (.relations ts rs rules)) (on : Elaboration.selected r.target ts) :
    Nonempty (Group r d.world path rs rules) :=
  Proofs.source_relations own d src on

namespace Group
variable {r : Elaboration.Rules} {v : Elaboration.World} {path : Elaboration.Key}
  (g : Group r v path rs rules) (δ : TyEnv g.linked.ps.length)

include g in
theorem realized : Adapter.Realized v path rs rules :=
  ⟨g.world, g.scope, g.linked, g.path_eq, g.advertised, g.types, g.hom, g.earlier, g.model, g.lookup⟩

theorem canonical (i : Fin rs.length) :
    v.lookup (path ++ [memberNames rs i]) = some (Elaboration.Entry.map (Hom.right.comp g.hom) ⟨_, .rel i⟩) := by
  have h := g.lookup ⟨_, .rel i⟩
  simpa only [Elaboration.Scope.key, g.path_eq, Adapter.spelling, Linked.block] using h

theorem laws :
    letI := g.world.types
    Laws (c := context (Adapter.environment g.scope) g.world g.scope rs g.linked.ps g.linked.sig)
      g.world.runtime δ (Installed.interpret g.world.runtime δ) :=
  Proofs.laws g δ

/-- Use the actual interpretation of the earlier global symbols and
of each installed expression extension at the declaration site. -/
noncomputable def instances : Set (SOS.Rule (Fact g.world.types g.linked.sig δ)) :=
  letI := g.world.types
  ground g.world.runtime δ (Installed.interpret g.world.runtime δ) (read g.linked).clauses

theorem accepts_iff (i : Fin rs.length) (xs : Args g.world.types g.linked.sig δ i) :
    g.accepts δ i xs = true ↔ SOS.Derives (g.instances δ) ⟨i, xs⟩ := by
  let _ := g.world.types
  dsimp only [accepts]; rw [g.model.1 i δ, ← Compile.value_eq, Compile.eval_declaration]
  exact ((read g.linked).derives_iff (g.laws δ) i xs).symm

theorem witness_iff (i : Fin rs.length) (xs : Args g.world.types g.linked.sig δ i) :
    SOS.Derives (g.instances δ) ⟨i, xs⟩ ↔
      ∃ u : Generation.Witness g.world.types δ g.linked.block i, Generation.Valid g.world.runtime u xs :=
  (read g.linked).witness_iff (g.laws δ) i xs

end Group
end Silmaril.Logic.Lem.Indreln.Source.Syntax
