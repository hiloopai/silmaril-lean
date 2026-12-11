module

public import Silmaril.Logic.Lem.Reconstruction.Source.Thms
public import Silmaril.Logic.Lem.Standard.Thms
import Silmaril.Proofs.Logic.Lem.Reconstruction.Standard

/-! # Parsed imports and the semantics of the projected goals -/

public section
namespace Silmaril.Logic.Lem.Reconstruction
open Elaboration

/-- The scope, label, source and displayed matrix belong to the same
obligation. Closure after projection gives its actual sentence. -/
theorem Batch.goal_origin {t reg w fs} (b : Batch reg w) (h : b.Typed t fs)
    {g} (mem : g ∈ (b.link h).goals) :
    ∃ q ∈ (b.recover h).obligations, goal q = g ∧ g.2.sentence? = some q.sentence := by
  rw [b.link_recover h] at mem
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp mem
  exact ⟨q, hq, rfl, goal_sentence q⟩

/-- Under any final interpretation, truth of a projected goal is truth of
the original closed matrix under reduct. No runtime pinning is needed. -/
theorem goal_holds {v} (q : Obligation v) (M : Core.Interpretation v.frag) :
    (∃ p, (goal q).2.sentence? = some p ∧ p.holds M) ↔
      q.body.sentence.holds (M.reduct q.extension.hom) := by
  simp only [goal_sentence, Option.some.injEq, exists_eq_left', Obligation.sentence, Core.Sentence.holds_map]

/-- The pinned model still quantifies over all type arguments and local
values of a schema. Target entailment is in the two induced institutions. -/
theorem obligation_targets {r D fs} (a : DevelopmentWith r D fs) (q : Obligation a.world) :
    let S := Development.adapted a
    (∀ V, ((Development.hol4 V).I.obj S).Entails ∅ (HOL4.FromLem.Family.sentence V q.sentence) ↔
      q.body.sentence.holds (Development.runtime q.origin)) ∧
    ((Development.isabelle.I.obj S).Entails ∅ (ToIsabelle.translate q.sentence) ↔
      q.body.sentence.holds (Development.runtime q.origin)) := by
  have sat := (Development.adapted_sentence a q.sentence).trans (Development.obligation_origin q)
  exact ⟨fun V => Set.image_empty _ ▸ (Development.hol4_entails _ ∅ _ V).symm.trans sat,
    Set.image_empty _ ▸ (Development.isabelle_entails _ ∅ _).symm.trans sat⟩

/-- Erasure retains each concrete claim as a sentence. Its designated
Boolean result decides entailment in either induced institution. -/
theorem concrete_targets {r D fs} (a : DevelopmentWith r D fs) {c : Claim a.world}
    (mem : c ∈ a.claims) :
    let q := c.obligation
    let S := Development.adapted a
    goal q ∈ ((eraseBuild a).link (build_typed a)).goals ∧
    (goal q).2.sentence? = some q.sentence ∧
    (∀ V, ((Development.hol4 V).I.obj S).Entails ∅ (HOL4.FromLem.Family.sentence V q.sentence) ↔ c.run = true) ∧
    ((Development.isabelle.I.obj S).Entails ∅ (ToIsabelle.translate q.sentence) ↔ c.run = true) := by
  have sat := (Development.obligation_origin c.obligation).symm.trans (Development.concrete_iff c)
  rw [link_build]
  exact ⟨List.mem_map_of_mem (a.obligation_mem mem), goal_sentence _,
    fun V => ((obligation_targets a _).1 V).trans sat, (obligation_targets a _).2.trans sat⟩

/-- Every projected goal has an original obligation with these semantics. -/
theorem Batch.goal_targets {r D fs} (b : Batch [] (World.start r D)) (h : b.Typed r.target fs)
    {g} (mem : g ∈ (b.link h).goals) :
    let S := Development.adapted (b.recover h)
    ∃ q ∈ (b.recover h).obligations, goal q = g ∧ g.2.sentence? = some q.sentence ∧
      (∀ V, ((Development.hol4 V).I.obj S).Entails ∅ (HOL4.FromLem.Family.sentence V q.sentence) ↔
        q.body.sentence.holds (Development.runtime q.origin)) ∧
      ((Development.isabelle.I.obj S).Entails ∅ (ToIsabelle.translate q.sentence) ↔
        q.body.sentence.holds (Development.runtime q.origin)) := by
  obtain ⟨q, inList, eq, sent⟩ := b.goal_origin h mem
  exact ⟨q, inList, eq, sent, obligation_targets (b.recover h) q⟩

/-- For a checked adapter policy the linked institution with pinned imports
has a bijective reduct, preserving earlier named claims. -/
theorem Batch.continues {r D fs gs} (a : Batch [] (World.start r D)) (b : Batch a.exports a.world)
    (ha : a.Typed r.target fs) (hb : b.Typed r.target gs) :
    Development.Continues (a.recover ha) ((a.append b).recover (a.typed_append b ha hb)) := by
  rw [Batch.recover_append a b ha hb]
  exact Development.append_continues _ _

/-- Grammar in input order and per-file typing in dependency order. -/
theorem source_typed {t ss} (d : Standard.Linked t ss) :
    (eraseBuild d.development).FromSource d.prepared.rules.target ss :=
  ⟨_, parseSources_iff.mp d.source.parsed, build_typed d.development⟩

/-- Also applies to `Prepared.start` and to incremental results. -/
theorem parsed_link {t ss} (d : Standard.Linked t ss) :
    parseSources ss = .ok d.source.inputs ∧
    (eraseBuild d.development).link (build_typed d.development) =
      ⟨d.development.files.extension.hom, d.development.obligations.map goal⟩ :=
  ⟨d.source.parsed, link_files d.development.files⟩

/-- The real parsed continuation reconstructs from the original prefix
and an independently typed suffix over its exact exports and world. -/
theorem parsed_after {t ss more} {d : Standard.Linked t ss} {next : Standard.Linked t (ss ++ more)}
    (ok : Standard.linkAfter d more = .ok next) :
    ∃ fs, parseSources more = .ok fs ∧
      ∃ (b : Batch d.development.exports d.development.world) (hb : b.Typed d.prepared.rules.target fs)
        (parsed : parseSources (ss ++ more) = .ok (d.source.inputs ++ fs)),
        next = ⟨d.prepared, _, parsed, ((eraseBuild d.development).append b).recover
          (Batch.typed_append _ b (build_typed d.development) hb)⟩ := by
  obtain ⟨fs, hf, b, hb, parsed, _, eq⟩ := Proofs.after ok
  exact ⟨fs, hf, b, hb, parsed, eq⟩

end Silmaril.Logic.Lem.Reconstruction
