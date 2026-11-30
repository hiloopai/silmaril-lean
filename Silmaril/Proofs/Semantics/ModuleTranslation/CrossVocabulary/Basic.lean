module

public import Silmaril.Semantics.ModuleTranslation.CrossVocabulary.Defs

@[expose] public section

namespace Silmaril.Semantics.ModuleTranslation.CrossVocabulary.Proofs

open CategoryTheory

universe u

theorem profile_rel_graph {A B : Type u} (f : A → B) :
    Profile.rel f.graph = (Profile.map f).graph := by
  apply Set.ext
  rintro ⟨⟨ins, outs⟩, ⟨ins', outs'⟩⟩
  change (List.Forall₂ (fun a b => f a = b) ins ins' ∧
    List.Forall₂ (fun a b => f a = b) outs outs') ↔
    Profile.mk (ins.map f) (outs.map f) = Profile.mk ins' outs'
  rw [← List.forall₂_map_left_iff (R := Eq) (f := f),
      ← List.forall₂_map_left_iff (R := Eq) (f := f)]
  simp only [List.forall₂_eq_eq_eq, Profile.mk.injEq]

private theorem list_comp {A B C : Type u} {r : SetRel A B} {q : SetRel B C}
    {as : List A} {cs : List C} :
    List.Forall₂ (fun a c => (a, c) ∈ r.comp q) as cs ↔
      ∃ bs, List.Forall₂ (fun a b => (a, b) ∈ r) as bs ∧
        List.Forall₂ (fun b c => (b, c) ∈ q) bs cs := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], .nil, .nil⟩
    | cons head _ ih =>
      obtain ⟨b, left, right⟩ := head
      obtain ⟨bs, lefts, rights⟩ := ih
      exact ⟨b :: bs, .cons left lefts, .cons right rights⟩
  · rintro ⟨_, left, right⟩
    induction left generalizing cs with
    | nil => cases right; exact .nil
    | cons head _ ih =>
      cases right with
      | cons head' tail' => exact .cons ⟨_, head, head'⟩ (ih tail')

theorem profile_rel_comp {A B C : Type u} (r : SetRel A B) (q : SetRel B C) :
    Profile.rel (r.comp q) = (Profile.rel r).comp (Profile.rel q) := by
  apply Set.ext
  rintro ⟨s, t⟩
  change (_ ∧ _) ↔ ∃ m, (s, m) ∈ Profile.rel r ∧ (m, t) ∈ Profile.rel q
  constructor
  · rintro ⟨inputs, outputs⟩
    obtain ⟨ins, inLeft, inRight⟩ := list_comp.mp inputs
    obtain ⟨outs, outLeft, outRight⟩ := list_comp.mp outputs
    exact ⟨⟨ins, outs⟩, ⟨inLeft, outLeft⟩, ⟨inRight, outRight⟩⟩
  · rintro ⟨mid, ⟨inLeft, outLeft⟩, ⟨inRight, outRight⟩⟩
    exact ⟨list_comp.mpr ⟨mid.inputs, inLeft, inRight⟩,
      list_comp.mpr ⟨mid.outputs, outLeft, outRight⟩⟩

theorem fiber_along_graph {P Q : Type u} {B : BodyFamily.{u,u} P} {C : BodyFamily.{u,u} Q}
    (f : P → Q) (lower : ∀ s, B s → C (f s)) :
    Fiber.along f (Fiber.graph f lower) = BodyFamily.graph (C := (BodyFamily.reindex f).obj C) lower := by
  funext s
  apply Set.ext
  rintro ⟨b, c⟩
  change (⟨f s, lower s b⟩ : Sigma C.body) = ⟨f s, c⟩ ↔ lower s b = c
  exact ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.mp h).2, fun h => congrArg (Sigma.mk (f s)) h⟩

theorem fiber_iSup_atProfiles {P Q : Type u} {B : BodyFamily.{u,u} P} {C : BodyFamily.{u,u} Q}
    {support : SetRel P Q} {ι : Sort*} (r : ι → Fiber support B C) (s : P) (t : Q) :
    Fiber.atProfiles (⨆ i, r i) s t = ⨆ i, Fiber.atProfiles (r i) s t := by
  apply Set.ext
  intro pair
  change (⟨s, pair.1⟩, ⟨t, pair.2⟩) ∈ (⨆ i, r i).val ↔
    pair ∈ ⨆ i, Fiber.atProfiles (r i) s t
  rw [Set.Iic.coe_iSup]
  simp only [Set.iSup_eq_iUnion, Set.mem_iUnion]
  rfl

variable {A B C : Syntax.{u}}

theorem arrow_ext {r q : Arrow A B}
    (ht : r.types = q.types) (hd : r.declarations.val = q.declarations.val)
    (hb : r.bodies.val = q.bodies.val) : r = q := by
  cases r with
  | mk rt rd rb =>
    cases q with
    | mk qt qd qb =>
      change rt = qt at ht
      subst qt
      cases Subtype.ext hd
      cases Subtype.ext hb
      rfl

theorem definition_id {d e : Σ s, A.Decl s × A.Body s} :
    ((⟨d.1, d.2.1⟩, ⟨e.1, e.2.1⟩) ∈ (SetRel.id : SetRel (Sigma A.Decl.body) _) ∧
     (⟨d.1, d.2.2⟩, ⟨e.1, e.2.2⟩) ∈ (SetRel.id : SetRel (Sigma A.Body.body) _)) ↔ d = e := by
  constructor
  · rintro ⟨hd, hb⟩
    rcases d with ⟨s, decl, body⟩
    rcases e with ⟨t, decl', body'⟩
    have eq : s = t := congrArg Sigma.fst hd
    subst t
    have hd' : decl = decl' := by simpa using hd
    have hb' : body = body' := by simpa using hb
    subst decl' body'
    rfl
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem definition_comp_of_unique (r : Arrow A B) (q : Arrow B C) (p : Arrow A C)
    (hdecl : p.declarations.val = SetRel.comp r.declarations.val q.declarations.val)
    (hbody : p.bodies.val = SetRel.comp r.bodies.val q.bodies.val)
    (unique : ∀ {s t t'}, (s, t) ∈ Profile.rel r.types → (s, t') ∈ Profile.rel r.types → t = t') :
    p.definition ≤ r.definition.comp q.definition := by
  rintro ⟨⟨s, d, b⟩, ⟨t, d', b'⟩⟩
  change (⟨s, d⟩, ⟨t, d'⟩) ∈ p.declarations.val ∧
    (⟨s, b⟩, ⟨t, b'⟩) ∈ p.bodies.val → _
  rw [hdecl, hbody]
  rintro ⟨⟨⟨m, md⟩, rd, qd⟩, ⟨⟨n, nb⟩, rb, qb⟩⟩
  have eq : m = n := unique (r.declarations.property rd) (r.bodies.property rb)
  subst n
  exact ⟨⟨m, md, nb⟩, ⟨rd, rb⟩, ⟨qd, qb⟩⟩

variable {shape : BagShape}

theorem bag_rel_comp_of_row (r : Arrow A B) (q : Arrow B C) (p : Arrow A C)
    (ht : p.types = r.types.comp q.types)
    (hd : p.declarations.val = SetRel.comp r.declarations.val q.declarations.val)
    (hrow : p.definition = r.definition.comp q.definition) :
    Bag.rel (shape := shape) p = (Bag.rel r).comp (Bag.rel q) := by
  apply Set.ext
  rintro ⟨source, target⟩
  change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ ∃ middle, (source, middle) ∈ Bag.rel r ∧
    (middle, target) ∈ Bag.rel q
  simp only [ht, hd, hrow, SetRel.mem_comp]
  constructor
  · rintro ⟨types, state, imports, exports, definitions⟩
    choose mt lt rt using types
    choose ms ls rs using state
    choose mi li ri using imports
    choose me le re using exports
    choose md ld rd using definitions
    exact ⟨⟨mt, ms, mi, me, md⟩, ⟨lt, ls, li, le, ld⟩, ⟨rt, rs, ri, re, rd⟩⟩
  · rintro ⟨mid, ⟨lt, ls, li, le, ld⟩, ⟨rt, rs, ri, re, rd⟩⟩
    exact ⟨fun i => ⟨mid.types i, lt i, rt i⟩, fun i => ⟨mid.state i, ls i, rs i⟩,
      fun i => ⟨mid.imports i, li i, ri i⟩, fun i => ⟨mid.exports i, le i, re i⟩,
      fun i => ⟨mid.definitions i, ld i, rd i⟩⟩

theorem bag_rel_id (r : Arrow A A) (ht : r.types = SetRel.id)
    (hd : r.declarations.val = SetRel.id) (hf : r.definition = SetRel.id) :
    Bag.rel (shape := shape) r = SetRel.id := by
  apply Set.ext
  rintro ⟨source, target⟩
  change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ source = target
  simp only [ht, hd, hf, SetRel.mem_id, ← funext_iff]
  constructor
  · rintro ⟨ht, hs, hi, he, hf⟩
    cases source
    cases target
    congr
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Silmaril.Semantics.ModuleTranslation.CrossVocabulary.Proofs
