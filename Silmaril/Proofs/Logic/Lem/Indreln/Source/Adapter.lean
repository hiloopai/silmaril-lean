module

public import Silmaril.Logic.Lem.Elaboration.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Defs
import Silmaril.Logic.Lem.Elaboration.Shape.Thms
import Mathlib.Data.List.Nodup

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.Proofs

open Core
open Elaboration (Scope World Key Entry Frame Publication Rules Primitives)

variable {w : World} {s : Scope} {rs : List Surface.Relation} {rules : List Surface.Rule}
  (b : Linked (environment s) w s rs rules)

private theorem lookupSlots (xs : List String) (f : String → Option Elaboration.Shape.Binding)
    {x : String} (hx : x ∈ xs) :
    (xs.map (fun y => (s.key y, f y))).lookup (s.key x) = some (f x) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases h : x = a
    · simp [h]
    · have neq : s.key x ≠ s.key a := by simpa [Scope.key] using h
      have off : (s.key x == s.key a) = false := by simp [neq]
      simp [List.lookup, off, ih ((List.mem_cons.mp hx).resolve_left h)]

theorem publication_schemeKey {item} (h : item ∈ (publication s rs rules).schemeKeys) :
    (∃ r ∈ rs, ∃ k : CheckerKey s r, k.binding = item) ∨
    (∃ r ∈ rs, ∃ j, ∃ k : FunctionKey s r j, k.binding = item) := by
  rcases List.mem_append.mp h with hc | hf
  · obtain ⟨r, hr, hk⟩ := List.mem_filterMap.mp hc
    obtain ⟨k, _, eq⟩ := Option.map_eq_some_iff.mp hk
    exact .inl ⟨r, hr, k, eq⟩
  · obtain ⟨r, hr, hk⟩ := List.mem_flatMap.mp hf
    obtain ⟨j, _, hk⟩ := List.mem_filterMap.mp hk
    obtain ⟨k, _, eq⟩ := Option.map_eq_some_iff.mp hk
    exact .inr ⟨r, hr, j, k, eq⟩

theorem installed_slot {x : String} (d : Surface.DeclNode)
    (hx : x ∈ (publication s rs rules).values) :
    let p := publication s rs rules
    let out := s.install p d
    out.visible.schemeSlot (s.key x) = some (s.promisedKey x <|> p.schemeKeys.lookup x) ∧
      out.exports.schemeSlot (s.key x) = some (s.promisedKey x <|> p.schemeKeys.lookup x) := by
  have h := lookupSlots (s := s) _ (fun y => s.promisedKey y <|> (publication s rs rules).schemeKeys.lookup y) hx
  simp only [Scope.install, publication, Scope.advance, Scope.publish]
  constructor <;> apply Elaboration.Namespace.overlay_slot <;>
    simpa only [Elaboration.Namespace.symbols, Option.toList_none, List.nil_append, List.append_nil,
      List.map_nil, List.filterMap_nil, publication] using h

theorem sentences {v : Frame} (h : Represents b v) :
    ∃ (f : Hom (w.frag.sum (fragment b)) v.frag) (Y : @Model w.types (fragment b)),
      Interprets b Y ∧ (∀ c, v.lookup (s.key (spelling b c)) = some (c.map (Hom.right.comp f))) ∧
      ∀ p : Sentence (w.frag.sum (fragment b)),
        (p.map f).holds ⟨v.types, v.runtime⟩ ↔ p.holds ⟨w.types, @Model.sum w.types _ _ w.runtime Y⟩ := by
  obtain ⟨ht, f, old, hy, keys⟩ := h
  let _ := w.types
  let Y := (v.runtimeAt ht).reduct (Hom.right.comp f)
  have he : (v.runtimeAt ht).reduct f = w.runtime.sum Y := by
    funext t c
    cases c with
    | inl a => exact congrFun (congrFun old t) a
    | inr a => rfl
  have align : (⟨v.types, v.runtime⟩ : Interpretation v.frag) = ⟨w.types, v.runtimeAt ht⟩ := by
    cases v; cases ht; rfl
  exact ⟨f, Y, hy, keys, fun p => by rw [align, Sentence.holds_map, Interpretation.reduct, he]⟩

private theorem all_items (x : Item b) : x ∈ items b := by
  unfold items
  cases x with
  | ctor k h =>
    apply List.mem_append_right
    exact List.mem_filterMap.mpr ⟨k, List.mem_finRange k, by simp only [dite_eq_left h]⟩
  | checker i h =>
    apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_left _ ?_⟩
    simp only [dite_eq_left h, List.mem_singleton]
  | fn i j =>
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
      List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩)⟩

private theorem all_symbols (c : Entry (fragment b)) : c ∈ symbols b := by
  rcases c with ⟨_, x⟩
  unfold symbols
  cases x with
  | rel i => exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  | extra h x =>
    apply List.mem_append_right
    rw [dite_eq_left h]
    exact List.mem_map.mpr ⟨x, all_items b x, rfl⟩

theorem symbol_key {k c} (h : lookup b k = some c) : s.key (spelling b c) = k := by
  have he := List.find?_some h
  exact beq_iff_eq.mp he

theorem fresh (ha : Advertised b) (k c) (h : lookup b k = some c) : w.lookup k = none := by
  rw [← symbol_key b h]
  exact Option.isNone_iff_eq_none.mp (ha.2.2 _ (List.mem_map_of_mem (all_symbols b c)))

theorem lookup_exact (ha : Advertised b) (c : Entry (fragment b)) :
    lookup b (s.key (spelling b c)) = some c := by
  cases h : lookup b (s.key (spelling b c)) with
  | none => exact False.elim (List.find?_eq_none.mp h c (all_symbols b c) (by simp))
  | some x =>
    have he := List.singleton_inj.mp (List.append_cancel_left (symbol_key b h))
    rw [List.inj_on_of_nodup_map ha.2.1 (all_symbols b x) (all_symbols b c) he]

private theorem represents_frame (ha : Advertised b) (Y : @Model w.types (fragment b))
    (ok : Interprets b Y) : Represents b (frame b Y) := by
  refine ⟨rfl, Hom.id _, rfl, ok, fun c => ?_⟩
  simp only [frame, World.frame, World.batch, lookup_exact b ha c]
  rfl

private theorem represents_map {u v : World} (ext : Elaboration.Extension u v)
    (h : Represents b u.frame) : Represents b v.frame := by
  obtain ⟨ht, f, he, hi, hk⟩ := h
  have hr := ext.runtimeAt_reduct ht
  refine ⟨ext.types_eq.trans ht, f.comp ext.hom, ?_, ?_, fun c => ext.lookup (hk c)⟩
  · exact (congrArg (@Model.reduct w.types _ _ (Hom.left.comp f)) hr).trans he
  · exact (congrArg (fun M => Interprets b (@Model.reduct w.types _ _ (Hom.right.comp f) M)) hr).mpr hi

theorem represents_of_justified {t span ts pub v u}
    (h : Justified t w.frame s ⟨span, .relations ts rs rules⟩ pub v.frame)
    (ext : Elaboration.Extension v u) :
    ∃ (prev : World) (l : Linked (environment s) prev s rs rules),
      w.frame = prev.frame ∧ Advertised l ∧ Represents l u.frame := by
  obtain ⟨prev, ⟨_, _, _, he, _, l⟩, Y, hp, _, ha, hi, hf⟩ := h
  cases he
  exact ⟨prev, l, hp, ha, represents_map l ext (hf.symm ▸ represents_frame l ha Y hi)⟩

theorem owns_union {l r : Rules} (hl : OwnsRelations l) (hr : OwnsRelations r)
    (eq : l.target = r.target) : OwnsRelations (l.union r eq) := by
  intro u s span ts rs rules p v d h
  rcases h with ((g | g) | ⟨cs, g | g⟩)
  · exact hl u s span ts rs rules p v (.inl g)
  · exact eq.symm ▸ hr u s span ts rs rules p v (.inl g)
  · exact hl u s span ts rs rules p v (.inr ⟨cs, g⟩)
  · exact eq.symm ▸ hr u s span ts rs rules p v (.inr ⟨cs, g⟩)

theorem realized_of_justified {t span ts pub v u}
    (h : Justified t w.frame s ⟨span, .relations ts rs rules⟩ pub v.frame)
    (ext : Elaboration.Extension v u) : Realized u s.path rs rules := by
  obtain ⟨prev, ⟨_, _, _, he, _, l⟩, Y, _, _, ha, hi, hf⟩ := h
  cases he
  exact ⟨prev, s, l, rfl, ha, represents_map l ext (hf.symm ▸ represents_frame l ha Y hi)⟩

theorem source_relations {r : Rules} (own : OwnsRelations r) {D inputs path ts}
    (a : Elaboration.DevelopmentWith r D inputs)
    (src : Elaboration.InSources inputs path (.relations ts rs rules)) (on : Elaboration.selected r.target ts) :
    Realized a.world path rs rules := by
  obtain ⟨s, span, pub, pathEq, _, w, job, ext, _⟩ := a.adapted src on rfl
  obtain ⟨r', hr, hj⟩ := job.justified
  have hpol : some r = some r' :=
    a.files.extension.rules_eq.symm.trans (ext.rules_eq.trans (job.extension.rules_eq.trans hr))
  cases Option.some.inj hpol
  exact pathEq ▸ realized_of_justified
    (own _ _ _ _ _ _ _ _ (hj.imp_right fun ⟨cs, h, _⟩ => ⟨cs, h⟩)) ext

end Silmaril.Logic.Lem.Indreln.Source.Adapter.Proofs
