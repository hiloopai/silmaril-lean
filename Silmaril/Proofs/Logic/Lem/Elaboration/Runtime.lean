module

public import Silmaril.Logic.Lem.Elaboration.World.Defs
import Silmaril.Logic.Lem.Core.Thms

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs
open Core

variable {u v : World}

theorem initial_symbolEq (s) (x y : World.initial.frag.Const s) :
    (World.initial.symbolEq s x y).isSome ↔ x = y := by
  change (Data.symbolEq.sum Lists.symbolEq s x y).isSome ↔ x = y
  cases x <;> cases y <;>
    simp [Fragment.SymbolEq.sum, Data.symbolEq, Lists.symbolEq]
  · exact (Fragment.SymbolEq.ofDecidable_iff (F := Data.fragment) _ _ _ _).trans ⟨congrArg Sum.inl, Sum.inl.inj⟩
  · exact (Fragment.SymbolEq.ofDecidable_iff (F := Lists.fragment) _ _ _ _).trans ⟨congrArg Sum.inr, Sum.inr.inj⟩

theorem symbolEq (f : Extension u v) (s : Scheme) (x y : u.frag.Const s) :
    (v.symbolEq s (f.hom s x) (f.hom s y)).isSome = (u.symbolEq s x y).isSome := by
  induction f with
  | id | note | replace => rfl
  | add w _ t => exact Fragment.SymbolEq.sum_left w.symbolEq (Single.symbolEq t) s x y
  | install w p => exact Fragment.SymbolEq.sum_left w.symbolEq p.symbolEq s x y
  | comp e f ih ig => exact (ig (e.hom s x) (e.hom s y)).trans (ih x y)

theorem runtimeAt {D : TypeModel} (f : Extension u v) (h : u.types = D) :
    @Model.reduct D _ _ f.hom (v.runtimeAt (f.types_eq.trans h)) = u.runtimeAt h := by
  induction f with
  | id | note | replace => rfl
  | add | install => cases h; rfl
  | comp e f ih ig =>
    exact (congrArg (@Model.reduct D _ _ e.hom) (ig (e.types_eq.trans h))).trans (ih h)

theorem notes {r : Rules} (f : Extension u v) (hr : u.rules = some r) :
    ∃ ns, v.notesFor (f.rules_eq.trans hr) = ns ++ u.notesFor hr := by
  induction f with
  | id | replace | add | install => exact ⟨[], rfl⟩
  | note w n => exact ⟨[cast (congrArg NoteType hr) n], rfl⟩
  | comp f g ih ig =>
    obtain ⟨as, ha⟩ := ih hr
    obtain ⟨bs, hb⟩ := ig (f.rules_eq.trans hr)
    exact ⟨bs ++ as, by rw [hb, ha, List.append_assoc]⟩

theorem saves (w : World) (k : Key) (s : Scheme) (t : Body w.frag s) :
    ∃ c, (w.extend k s t).bodyAt k = some c ∧
      c.expansion = ⟨s, t.map Hom.left⟩ := by
  simp only [World.extend, World.extendAt]
  exact ⟨_, rfl, rfl⟩

private def saved (alt : Bool) (w : World) :=
  if alt then w.inlineAt else w.bodyAt

private theorem preserves {x : Key} (alt : Bool) (f : Extension u v)
    (b : SavedBody u.runtime u.lookup x) (h : saved alt u x = some b)
    (safe : alt → x ∉ f.replaced) :
    ∃ c, saved alt v x = some c ∧ c.expansion = b.expansion.map f.hom := by
  induction f with
  | id | note => exact ⟨b, h, congrArg (Sigma.mk b.scheme) (Term.map_id b.term).symm⟩
  | replace w k _ =>
    refine ⟨b, ?_, congrArg (Sigma.mk b.scheme) (Term.map_id b.term).symm⟩
    cases alt with
    | false => exact h
    | true =>
      have ne : k ≠ x := fun e => safe rfl (by simp [Extension.replaced, e])
      simp only [saved, ↓reduceIte, World.replace, dite_eq_right ne]
      exact h
  | add w k s t fresh group =>
    have ne : x ≠ k := by
      intro eq
      subst x
      have g := b.found
      rw [fresh] at g
      cases g
    have same : saved alt (w.extend k s t group) x = w.extendAt k s t (saved alt w) x := by
      cases alt <;> rfl
    simp only [same, World.extendAt, dite_eq_right ne, h, Option.map_some]
    exact ⟨_, rfl, rfl⟩
  | install w p _ =>
    have hn : p.names x = none := by
      cases hc : p.names x with
      | none => rfl
      | some c =>
        have g := b.found
        rw [p.fresh x c hc] at g
        cases g
    have same : saved alt (w.install p) x = w.batchAt p.names p.implementation (saved alt w) x := by
      cases alt <;> rfl
    simp only [same, World.batchAt, dite_eq_left hn, h, Option.map_some]
    exact ⟨_, rfl, rfl⟩
  | comp f g ih ig =>
    obtain ⟨c, hc, eq⟩ := ih b h (fun a e => safe a (List.mem_append_left _ e))
    obtain ⟨d, hd, deq⟩ := ig c hc (fun a e => safe a (List.mem_append_right _ e))
    refine ⟨d, hd, ?_⟩
    rw [deq, eq]
    simp only [Extension.hom, Expansion.map, Term.map_comp]

theorem body {x : Key} (f : Extension u v) (b : SavedBody u.runtime u.lookup x)
    (h : u.bodyAt x = some b) :
    ∃ c, v.bodyAt x = some c ∧ c.expansion = b.expansion.map f.hom :=
  preserves false f b h (by simp)

theorem alternate {x : Key} (f : Extension u v) (b : SavedBody u.runtime u.lookup x)
    (h : u.inlineAt x = some b) (safe : x ∉ f.replaced) :
    ∃ c, v.inlineAt x = some c ∧ c.expansion = b.expansion.map f.hom :=
  preserves true f b h (fun _ => safe)

theorem family_map {F G} (f : Hom F G) (xs : FamilyTable F) (k : Key) :
    (mapFamilies f xs).lookup k = (xs.lookup k).map (·.map f) := by
  induction xs with
  | nil => rfl
  | cons head xs ih =>
    obtain ⟨x, a⟩ := head
    cases eq : k == x <;> simp [List.lookup_cons, mapFamilies, eq] at ih ⊢
    exact ih

theorem family {k : Key} (f : Extension u v) (b : Numeric.Family u.frag)
    (h : u.familyAt k = some b) : v.familyAt k = some (b.map f.hom) := by
  induction f with
  | id | note | replace => exact h
  | add =>
    change (mapFamilies Hom.left _).lookup k = _
    unfold World.familyAt at h
    rw [family_map, h]
    rfl
  | install =>
    change (mapFamilies Hom.left _ ++ mapFamilies Hom.right _).lookup k = _
    unfold World.familyAt at h
    rw [List.lookup_append, family_map, h]
    rfl
  | comp e f ih ig => exact ig _ (ih _ h)

theorem extend_valid {w : World} {k : Key} (s : Scheme) (t : Body w.frag s)
    (ok : w.validFamilies) (fresh : w.familyAt k = none) :
    (w.extend k s t).validFamilies := by
  have same : (w.extend k s t).families.map Prod.fst = w.families.map Prod.fst := by
    simp only [World.extend, mapFamilies, List.map_map, Function.comp_def]
  simp only [World.validFamilies, Bool.and_eq_true, List.all_eq_true, same,
    Option.isNone_iff_eq_none] at ok ⊢
  refine ⟨ok.1, ?_⟩
  intro x hx
  obtain ⟨a, ha, eq⟩ := List.mem_map.mp hx
  have ne : x ≠ k := by
    intro e
    have absent := List.lookup_eq_none_iff.mp fresh a ha
    simp [eq, e] at absent
  obtain ⟨hk, hl⟩ := ok.2 x hx
  exact ⟨hk, by simp [World.extend, ne, hl]⟩

theorem family_key {w : World} (ok : w.validFamilies) {k f} (h : w.familyAt k = some f) :
    validKey k ∧ w.lookup k = none := by
  obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp h
  have mem : k ∈ w.families.map Prod.fst := by simp [eq]
  simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 k mem

theorem batch_valid {w : World} {F : Fragment} (names : Key → Option (Entry F))
    (M : @Model w.types F) (generic : [TypeModel] → Model F)
    (ok : w.compatibleNames names) : (w.batch names M generic).validFamilies := by
  have same : (w.batch names M generic).families.map Prod.fst = w.families.map Prod.fst := by
    simp only [World.batch, mapFamilies, List.map_nil, List.append_nil, List.map_map, Function.comp_def]
  simp only [World.compatibleNames, World.validFamilies, Bool.and_eq_true, List.all_eq_true, same,
    Option.isNone_iff_eq_none] at ok ⊢
  refine ⟨ok.1.1, ?_⟩
  intro x hx
  obtain ⟨hk, hl⟩ := ok.1.2 x hx
  exact ⟨hk, by simp [World.batch, ok.2 x hx, hl]⟩

end Silmaril.Logic.Lem.Elaboration.Proofs
