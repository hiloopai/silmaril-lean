module

public import Silmaril.Logic.Lem.CrossTarget.Alternatives.Defs
import Silmaril.Logic.Lem.Elaboration.Thms

namespace Silmaril.Logic.Lem.CrossTarget.Proofs
open Elaboration

private theorem code_sites {w v js} (c : Code w js v) {a : SpecSite} (mem : a ∈ codeSpecs c) :
    a.job ∈ js ∧ Nonempty (Extension w a.before) ∧ Nonempty (Extension a.before v) := by
  induction c with
  | done => cases mem
  | claim _ _ ih =>
    obtain ⟨m, e⟩ := ih mem
    exact ⟨.tail _ m, e⟩
  | defn sig body _ fresh _ ih =>
    obtain ⟨m, ⟨e⟩, endSite⟩ := ih mem
    exact ⟨.tail _ m, ⟨.comp (.add _ _ sig.scheme body.term fresh.1 _) e⟩, endSite⟩
  | install i _ rest ih =>
    simp only [codeSpecs] at mem
    split at mem
    · rename_i i _ rest
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨.head _, ⟨.id _⟩, ⟨i.extension.comp rest.extension⟩⟩
      · obtain ⟨m, ⟨e⟩, endSite⟩ := ih mem
        exact ⟨.tail _ m, ⟨i.extension.comp e⟩, endSite⟩
    · obtain ⟨m, ⟨e⟩, endSite⟩ := ih mem
      exact ⟨.tail _ m, ⟨i.extension.comp e⟩, endSite⟩

public theorem file_sites {t reg w fs out v} (c : Files t reg w fs out v) {a : SpecSite}
    (mem : a ∈ fileSpecs c) : a.job ∈ c.jobs ∧ Nonempty (Extension w a.before) ∧ Nonempty (Extension a.before v) := by
  induction c with
  | nil => cases mem
  | cons f rest ih =>
    rcases List.mem_append.mp mem with old | later
    · obtain ⟨m, e, ⟨tail⟩⟩ := code_sites f.code old
      exact ⟨List.mem_append_left _ m, e, ⟨tail.comp rest.extension⟩⟩
    · obtain ⟨m, ⟨e⟩, endSite⟩ := ih later
      exact ⟨List.mem_append_right _ m, ⟨f.code.extension.comp e⟩, endSite⟩

private theorem here {k d ds} (m : d ∈ ds) : (k, d) ∈ block k ds := by
  induction m with
  | head => rw [block.eq_def]; exact .head _
  | tail _ _ ih => rw [block.eq_def]; exact .tail _ (List.mem_append_right _ ih)

private theorem nested {k ds l x body} (m : (⟨l, .moduleDef x body⟩ : Surface.Decl) ∈ ds) :
    block (k ++ [x.val]) body ⊆ block k ds := by
  intro a ha
  induction m with
  | head => rw [block.eq_def]; exact .tail _ (List.mem_append_left _ ha)
  | tail _ _ ih => rw [block.eq_def]; exact .tail _ (List.mem_append_right _ ih)

private theorem in_block {k ds path bs} (h : BlockIn k ds path bs) : block path bs ⊆ block k ds := by
  induction h with
  | root => exact fun _ mem => mem
  | child _ mem ih => exact fun _ h => ih (nested mem h)

public theorem source_mem {inputs f n path bs x} (hf : f ∈ inputs) (hn : moduleName f = some n)
    (src : BlockIn [n] f.decls path bs) (m : x ∈ bs) : (path, x) ∈ declarations inputs :=
  List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨n, Option.mem_toList.mpr hn, in_block src (here m)⟩⟩

public theorem next {ss t k l rhs} {d : Spine t ss} (a : Spine.OtherBody d k l rhs)
    {path node} (mem : (path, ⟨l, node⟩) ∈ declarations d.source.inputs) :
    a.site.scope.path = path ∧ a.site.scope.remaining[1]? = some ⟨l, node⟩ := by
  obtain ⟨f, hf, n, hn, _, blockIn, before, rest, _, _, hb, hs, _⟩ :=
    d.development.install_site (file_sites _ a.origin).1
  have adj := a.adjacent
  rw [hs] at adj ⊢
  cases rest with
  | nil => cases adj
  | cons x xs =>
    have span : x.span = l := Option.some.inj adj
    have m : x ∈ a.site.scope.block := by rw [hb]; simp
    have src : (a.site.scope.path, x) ∈ declarations d.source.inputs :=
      source_mem hf hn blockIn m
    have p : (a.site.scope.path, x) ∈ atSpan d.source.inputs l := List.mem_filter.mpr ⟨src, by simp [span]⟩
    have q : (path, ⟨l, node⟩) ∈ atSpan d.source.inputs l := List.mem_filter.mpr ⟨mem, by simp⟩
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp a.unique
    rw [hy, List.mem_singleton] at p q
    obtain ⟨eq, rfl⟩ := Prod.mk.inj (p.trans q.symm)
    exact ⟨eq, rfl⟩

end Silmaril.Logic.Lem.CrossTarget.Proofs
