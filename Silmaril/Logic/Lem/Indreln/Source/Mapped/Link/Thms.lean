module

public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Link.Defs

import Silmaril.Proofs.Logic.Lem.Indreln.Source.Mapped.Link

/-! # Recovery in the designated model of a successful file link -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped

open Core
open Elaboration (World Frame Key)

variable {w v z : World} {s : Elaboration.Scope} {rs : List Surface.Relation} {rules : List Surface.Rule}
  {g : Scoped w s rs rules} {Q : Adapter.Full w.types} {C : g.Codecs}

theorem Represents.after (h : Represents g Q C v.frame) (e : Elaboration.Extension v z) :
    Represents g Q C z.frame :=
  Proofs.after h e

theorem Represents.sentences {a : Frame} (h : Represents g Q C a) :
    ∃ f : Hom (w.frag.sum g.fragment) a.frag,
      (∀ c, a.lookup (s.key (g.spelling c)) = some (c.map (Hom.right.comp f))) ∧
      ∀ p : Sentence (w.frag.sum g.fragment),
        (p.map f).holds ⟨a.types, a.runtime⟩ ↔
          p.holds ⟨w.types, @Model.sum w.types _ _ w.runtime (g.model Q C)⟩ :=
  Proofs.sentences h

/-- The range theorem for the symbol found by its requested name in the final world. -/
theorem Represents.checker_exact {a : Frame} (h : Represents g Q C a) (i : Fin rs.length) (hc : (rs.get i).check.isSome) :
    ∃ (ht : a.types = w.types) (x : a.frag.Const ⟨0, g.checkerType i⟩),
      a.lookup (s.key ((rs.get i).check.get hc).val) = some ⟨_, x⟩ ∧
      ∀ xs : Args w.types g.sig Fin.elim0 i,
        (∃ v, (C.results.maybeAt Fin.elim0 _).symm (a.runtimeAt ht _ x Fin.elim0 v) =
          some (Adapter.bundle C.results Fin.elim0 (g.sig i).types xs)) ↔ xs ∈ g.denotes i :=
  Proofs.checker_exact h i hc

theorem no_direct (h : hasNested rs rules) {path} : ¬ Adapter.Realized w path rs rules :=
  Proofs.no_direct h

variable {r : Elaboration.Rules} {level : String → Nat} {D : TypeModel} {inputs : List Surface.File}

/-- The base policy may have taken the ordinary route. In either case
the source-indexed realization holds in the final world. -/
theorem source_relations (own : Adapter.OwnsRelations r)
    (a : Elaboration.DevelopmentWith ((policy r.target level).union r rfl) D inputs)
    {ts path} (src : Elaboration.InSources inputs path (.relations ts rs rules)) (on : Elaboration.selected r.target ts) :
    Realized level a.world.frame path rs rules ∨ Adapter.Realized a.world path rs rules :=
  Proofs.source_relations own a src on

/-- A detected nested occurrence rules out the ordinary implementation.
The returned group includes source typing, both traversal laws and order. -/
theorem source_nested (own : Adapter.OwnsRelations r)
    (a : Elaboration.DevelopmentWith ((policy r.target level).union r rfl) D inputs)
    {ts path} (src : Elaboration.InSources inputs path (.relations ts rs rules))
    (on : Elaboration.selected r.target ts) (hit : hasNested rs rules) :
    Realized level a.world.frame path rs rules :=
  (source_relations own a src on).resolve_right (no_direct hit)

/-- The batched clauses have the unique sequential least interpretation
at the original declaration ranks, including every mapped dependency. -/
theorem interval {f : Surface.File} (c : Chain.Run f) (own : Adapter.OwnsRelations r)
    (a : Elaboration.DevelopmentWith ((policy r.target (Chain.layer c.groups)).union r rfl) D inputs)
    {name} (mem : c.file ∈ inputs) (hn : Elaboration.moduleName f = some name)
    (on : Elaboration.selected r.target .all) (hit : hasNested c.relations c.clauses) :
    ∃ (u : World) (s : Elaboration.Scope) (b : Scoped u s c.relations c.clauses)
        (Q : Adapter.Full u.types) (C : b.Codecs),
      s.path = [name] ∧ b.Advertised ∧ Represents b Q C a.world.frame ∧
        ∀ X, b.Sequential c.rank X ↔ X = b.denotes := by
  obtain ⟨u, s, b, q, codecs, path, ha, ord, rep⟩ := source_nested own a (c.source mem hn) on hit
  exact ⟨u, s, b, q, codecs, path, ha, rep, b.sequential_iff c.rank ord⟩

end Silmaril.Logic.Lem.Indreln.Source.Mapped
