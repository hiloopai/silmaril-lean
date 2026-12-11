module

public import Silmaril.Logic.Lem.CrossTarget.Private.Defs
import Silmaril.Logic.Lem.Elaboration.Thms

namespace Silmaril.Logic.Lem.CrossTarget.Private.Proofs
open Elaboration
attribute [local instance] Elaboration.instDecidableEqSpan

private theorem code_sites {w v js} (c : Code w js v) {a : Anchor} (mem : a ∈ codeAnchors c) :
    a.job ∈ js ∧ Nonempty (Extension w a.world) ∧ Nonempty (Extension a.world v) := by
  induction c with
  | done => cases mem
  | claim _ _ ih =>
    obtain ⟨m, e⟩ := ih mem
    exact ⟨.tail _ m, e⟩
  | defn sig body _ fresh _ ih =>
    obtain ⟨m, ⟨e⟩, endSite⟩ := ih mem
    exact ⟨.tail _ m, ⟨.comp (.add _ _ sig.scheme body.term fresh.1 _) e⟩, endSite⟩
  | install i _ rest ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨.head _, ⟨i.extension⟩, ⟨rest.extension⟩⟩
    · obtain ⟨m, ⟨e⟩, endSite⟩ := ih mem
      exact ⟨.tail _ m, ⟨i.extension.comp e⟩, endSite⟩

public theorem file_sites {t reg w fs out v} (c : Files t reg w fs out v) {a : Anchor}
    (mem : a ∈ anchors c) : a.job ∈ c.jobs ∧ Nonempty (Extension w a.world) ∧ Nonempty (Extension a.world v) := by
  induction c with
  | nil => cases mem
  | cons f rest ih =>
    rcases List.mem_append.mp mem with old | later
    · obtain ⟨m, e, ⟨tail⟩⟩ := code_sites f.code old
      exact ⟨List.mem_append_left _ m, e, ⟨tail.comp rest.extension⟩⟩
    · obtain ⟨m, ⟨e⟩, endSite⟩ := ih later
      exact ⟨List.mem_append_right _ m, ⟨f.code.extension.comp e⟩, endSite⟩

private theorem inactive {t s node names v js} (off : active t node = false)
    (hs : reservations s node = some names) (act : Action t s node v js) :
    v = s.advance (names.foldl Scope.reserve s) ∧ js = [] := by
  cases act with
  | inactive _ h => cases Option.some.inj (hs.symm.trans h); exact ⟨rfl, rfl⟩
  | install _ h => cases h.symm.trans off
  | value h => cases h.symm.trans off
  | claim h => cases h.symm.trans off
  | inactiveClaim => cases hs
  | modules | «alias» | scopedSpec | spec => cases off

private theorem suffix {t s ds v l} (h : Reach t s ds v l) {pre out js}
    (remaining : s.remaining = ds) (src : s.block = pre ++ ds) (laid : Layout t s ds out js) :
    ∃ x xs, v.remaining = x :: xs ∧ x.span = l ∧ s.block = prior v ++ x :: xs ∧
      Layout t v (x :: xs) out js := by
  induction h generalizing pre js with
  | here =>
    refine ⟨_, _, remaining, rfl, ?_, laid⟩
    simp [prior, src, remaining]
  | @skip s x xs names v l off hs _ _ ih =>
    cases laid with
    | nest => cases off
    | step act rest =>
      obtain ⟨rfl, rfl⟩ := inactive off hs act
      exact ih (pre := pre ++ [x]) (by change s.remaining.tail = xs; rw [remaining]; rfl)
        (by change s.block = _; simp [src]) rest

private theorem unique {inputs k x path d} (m : (k, x) ∈ declarations inputs)
    (n : (path, d) ∈ declarations inputs) (same : x.span = d.span)
    (only : (atSpan inputs d.span).length = 1) : k = path ∧ x = d := by
  have p : (k, x) ∈ atSpan inputs d.span := List.mem_filter.mpr ⟨m, by simp [same]⟩
  have q : (path, d) ∈ atSpan inputs d.span := List.mem_filter.mpr ⟨n, by simp⟩
  obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp only
  rw [hy, List.mem_singleton] at p q
  exact Prod.mk.inj (p.trans q.symm)

variable {ss t k l rhs} {d : Spine t ss}

private theorem layout (a : Body d k l rhs) :
    ∃ x xs out js, a.scope.remaining = x :: xs ∧ x.span = l ∧
      (∀ y ∈ prior a.scope ++ x :: xs, (a.anchor.scope.path, y) ∈ declarations d.source.inputs) ∧
      Layout t a.scope (x :: xs) out js ∧ js ⊆ d.jobs := by
  obtain ⟨f, hf, n, hn, _, src, pre, ds, out, js, hb, hs, lay, sub⟩ :=
    d.development.install_site (file_sites _ a.origin).1
  have r : Reach t a.anchor.resume ds a.scope l := by simpa [hs] using a.reached
  have eq : a.anchor.resume.remaining = ds := by change a.anchor.scope.remaining.tail = ds; rw [hs]; rfl
  have blockEq : a.anchor.resume.block = (pre ++ [a.anchor.decl]) ++ ds := by
    change a.anchor.scope.block = _
    simp [hb]
  rw [d.target_eq] at lay
  obtain ⟨x, xs, es, span, block, rest⟩ := suffix r eq blockEq lay
  exact ⟨x, xs, out, js, es, span, fun _ mem => declarations_mem hf hn src (block.symm ▸ mem), rest, sub⟩

public theorem exactSite (a : Body d k l rhs) {path node}
    (mem : (path, ⟨l, node⟩) ∈ declarations d.source.inputs) :
    ∃ xs out js, a.scope.remaining = ⟨l, node⟩ :: xs ∧
      Layout t a.scope (⟨l, node⟩ :: xs) out js ∧ js ⊆ d.jobs := by
  obtain ⟨x, xs, out, js, rem, sp, src, rest, sub⟩ := layout a
  obtain ⟨_, rfl⟩ := unique (src x (by simp)) mem sp a.unique
  exact ⟨xs, out, js, rem, rest, sub⟩

private theorem before (a : Body d k l rhs) {path y}
    (src : (path, y) ∈ declarations d.source.inputs)
    (pre : preceding a.scope y.span) (only : (atSpan d.source.inputs y.span).length = 1) :
    y ∈ prior a.scope := by
  obtain ⟨_, _, _, _, _, _, hs, _⟩ := layout a
  obtain ⟨b, mem, eq⟩ := List.any_eq_true.mp pre
  have proved := unique (hs b (List.mem_append_left _ mem)) src (of_decide_eq_true eq) only
  exact proved.2 ▸ mem

private theorem spec_mem {b : SpecSite} (m : b ∈ fileSpecs d.development.files)
    {x} (inRest : x ∈ b.scope.remaining) : (b.scope.path, x) ∈ declarations d.source.inputs := by
  obtain ⟨f, hf, n, hn, _, src, pre, ds, _, _, hb, hs, _⟩ :=
    d.development.install_site (fileSpecs_mem _ m).1
  rw [hs] at inRest
  exact declarations_mem hf hn src (hb.symm ▸ List.mem_append_right _ inRest)

private theorem first {b : SpecSite} (m : b ∈ fileSpecs d.development.files) :
    (b.scope.path, ⟨b.span, .spec b.name b.alias? b.spec⟩) ∈ declarations d.source.inputs := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hs, _⟩ := d.development.install_site (fileSpecs_mem _ m).1
  exact spec_mem m (by rw [hs]; exact .head _)

public theorem beforeSpec (a : Body d k l rhs) :
    ⟨a.site.span, .spec a.site.name a.site.alias? a.site.spec⟩ ∈ prior a.scope :=
  before a (first a.specOrigin) a.earlier a.uniqueSpec

public theorem beforePrinter (a : Body d k l rhs) {x} (f : Foreign d a.scope x) :
    ⟨f.site.span, .spec f.site.name f.site.alias? f.site.spec⟩ ∈ prior a.scope ∧ f.rep ∈ prior a.scope :=
  ⟨before a (first f.origin) f.earlier f.unique,
   before a (spec_mem f.origin (List.mem_of_getElem? f.adjacent)) f.beforeBody f.uniqueRep⟩

public theorem fresh {w s fuel x e} (old : w.lookup x = none)
    (new : (view d w s k fuel).lookup x = some e) :
    ∃ f : Foreign d s x, e.1 = f.sig.scheme := by
  simp only [view, World.batch] at new
  cases h : foreignNames d w s k fuel x with
  | none => simp [h, hide, old] at new
  | some y =>
    rw [h] at new
    unfold foreignNames at h
    split at h
    · cases h
    · obtain ⟨f, _, rfl⟩ := Option.map_eq_some_iff.mp h
      cases new
      exact ⟨f, rfl⟩

end Silmaril.Logic.Lem.CrossTarget.Private.Proofs
