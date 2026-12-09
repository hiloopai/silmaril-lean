module

public import Silmaril.Formats.Parser.Tile.Defs
import Silmaril.Formats.Parser.Thms

public section

namespace Silmaril.Proofs.Formats.Parser.Tile

open Silmaril.Formats.Parser
open Silmaril.Formats.Parser.Tile
open Silmaril.Formats.Tokenization (Bytes)
open Silmaril.Semantics.WebTiles

/-! ## Adapters -/

theorem identityObj_functional : Functional identityObj.parse := identity_functional

theorem identityObj_total : Total identityObj.parse := identity_total

theorem ofPartial_parses {A : Type} (parse : Bytes → Option A) (bytes : Bytes) (ast : A) :
    (ParserObj.ofPartial parse).parse bytes ast ↔ parse bytes = some ast := Iff.rfl

theorem ofPartial_accepts_iff {A : Type} (parse : Bytes → Option A) (bytes : Bytes) :
    accepts (ParserObj.ofPartial parse).parse bytes ↔ (parse bytes).isSome := by
  cases h : parse bytes with
  | none =>
      refine iff_of_false ?_ (by simp)
      rintro ⟨a, ha⟩
      change parse bytes = some a at ha
      rw [h] at ha
      cases ha
  | some a => exact iff_of_true ⟨a, h⟩ rfl

/-! ## Entry relations -/

theorem rawRel_iff {A : Type} (bytes : Bytes) (r : SubresourceAst A) :
    rawRel bytes r ↔ r = .raw bytes := by
  constructor
  · rintro ⟨x, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨bytes, rfl, rfl⟩

theorem typedRel_accepts_iff (P : Profile) (k : P.Kind) (bytes : Bytes) :
    accepts (typedRel P k) bytes ↔ accepts (P.obj k).parse bytes :=
  accepts_map_iff _ _ bytes

theorem entryRel_none (P : Profile) (mode : Mode) (bytes : Bytes) :
    parses (entryRel P mode none) bytes = {.raw bytes} := by
  ext r
  cases mode <;> exact rawRel_iff bytes r

theorem entryRel_rawFallback_of_accepts (P : Profile) (k : P.Kind) (bytes : Bytes)
    (h : accepts (P.obj k).parse bytes) :
    parses (entryRel P .rawFallback (some k)) bytes = parses (entryRel P .strict (some k)) bytes :=
  fallback_eq_of_accepts _ _ bytes ((typedRel_accepts_iff P k bytes).mpr h)

theorem entryRel_rawFallback_of_reject (P : Profile) (k : P.Kind) (bytes : Bytes)
    (h : ¬ accepts (P.obj k).parse bytes) :
    parses (entryRel P .rawFallback (some k)) bytes = {.raw bytes} := by
  have h' : ¬ accepts (typedRel P k) bytes := fun ha => h ((typedRel_accepts_iff P k bytes).mp ha)
  ext r
  constructor
  · rintro (hr | ⟨_, hr⟩)
    · exact absurd ⟨r, hr⟩ h'
    · exact (rawRel_iff bytes r).mp hr
  · intro hr
    exact Or.inr ⟨h', (rawRel_iff bytes r).mpr hr⟩

theorem entryRel_strict_le_rawFallback (P : Profile) (c : Option P.Kind) :
    entryRel P .strict c ≤ entryRel P .rawFallback c := by
  cases c with
  | none => exact le_rfl
  | some k => exact le_fallback _ _

theorem entryRel_rawFallback_accepts (P : Profile) (c : Option P.Kind) (bytes : Bytes) :
    accepts (entryRel P .rawFallback c) bytes := by
  cases c with
  | none => exact ⟨.raw bytes, (rawRel_iff bytes _).mpr rfl⟩
  | some k =>
      by_cases h : accepts (typedRel P k) bytes
      · exact fallback_nonempty_preserved _ _ bytes h
      · exact ⟨.raw bytes, Or.inr ⟨h, (rawRel_iff bytes _).mpr rfl⟩⟩

theorem entryRel_bytesProfile (mode : Mode) (bytes : Bytes)
    (r : SubresourceAst (Typed bytesProfile)) :
    entryRel bytesProfile mode (some ()) bytes r ↔ r = .typed ⟨(), bytes⟩ := by
  have strict : ∀ r : SubresourceAst (Typed bytesProfile),
      entryRel bytesProfile .strict (some ()) bytes r ↔ r = .typed ⟨(), bytes⟩ := by
    intro r
    constructor
    · rintro ⟨x, hx, rfl⟩
      cases hx
      rfl
    · rintro rfl
      exact ⟨bytes, rfl, rfl⟩
  cases mode with
  | strict => exact strict r
  | rawFallback =>
      have ha : accepts (typedRel bytesProfile ()) bytes := ⟨_, (strict _).mpr rfl⟩
      exact Set.ext_iff.mp (fallback_eq_of_accepts _ _ bytes ha) r |>.trans (strict r)

/-! ## Relational assembly -/

theorem forall₂_imp {α β : Type} {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ S l₁ l₂
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (hRS _ _ h) (forall₂_imp hRS hs)

theorem forall₂_exists_of_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {a}, a ∈ l₁ → ∃ b ∈ l₂, R a b
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons hab hrest, a, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨b, hb, hr⟩ := forall₂_exists_of_mem hrest h
        exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem not_assembles_of_missing {Ref : Type} (P : Profile) (mode : Mode)
    (resolve : Resolver Ref) (input : TileInput Ref) (tile : Manifest P) {d : Declared Ref}
    (hd : d ∈ input.declared) (hmiss : resolve d.ref = none) :
    ¬ Assembles P mode resolve input tile := by
  rintro ⟨_, hall⟩
  obtain ⟨_, _, _, bytes, hb, _⟩ := forall₂_exists_of_mem hall hd
  rw [hmiss] at hb
  cases hb

theorem assembles_rawFallback_of_strict {Ref : Type} (P : Profile) (resolve : Resolver Ref)
    (input : TileInput Ref) (tile : Manifest P) (h : Assembles P .strict resolve input tile) :
    Assembles P .rawFallback resolve input tile :=
  ⟨h.1, forall₂_imp (fun _ _ ⟨hp, bytes, hb, hr⟩ =>
    ⟨hp, bytes, hb, entryRel_strict_le_rawFallback P _ bytes _ hr⟩) h.2⟩

theorem assembles_rawProfile_iff {Ref : Type} (mode : Mode) (resolve : Resolver Ref)
    (input : TileInput Ref) (tile : Manifest rawProfile) :
    Assembles rawProfile mode resolve input tile ↔
      tile.name = input.name ∧
        List.Forall₂ (fun d entry => entry.1 = d.path ∧ ∃ bytes, resolve d.ref = some bytes ∧
          entry.2 = .raw bytes) input.declared tile.resources := by
  have key : ∀ (d : Declared Ref) (entry : String × SubresourceAst (Typed rawProfile)),
      EntryAssembles rawProfile mode resolve d entry ↔
        (entry.1 = d.path ∧ ∃ bytes, resolve d.ref = some bytes ∧ entry.2 = .raw bytes) := by
    intro d entry
    unfold EntryAssembles
    have hc : rawProfile.classify d.mediaType d.path = none := rfl
    rw [hc]
    constructor
    · rintro ⟨hp, bytes, hb, hr⟩
      exact ⟨hp, bytes, hb, (Set.ext_iff.mp (entryRel_none _ mode bytes) entry.2).mp hr⟩
    · rintro ⟨hp, bytes, hb, hr⟩
      exact ⟨hp, bytes, hb, (Set.ext_iff.mp (entryRel_none _ mode bytes) entry.2).mpr hr⟩
  unfold Assembles
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨hn, forall₂_imp (fun d e => (key d e).mp) h⟩
  · rintro ⟨hn, h⟩
    exact ⟨hn, forall₂_imp (fun d e => (key d e).mpr) h⟩

/-! ## Executable assembly -/

section Exec

variable {Ref : Type} (E : ExecProfile) (mode : Mode) (resolve : Resolver Ref)

theorem entry?_sound {d : Declared Ref} {entry : String × SubresourceAst (Typed E.toProfile)}
    (h : entry? E mode resolve d = .ok entry) :
    EntryAssembles E.toProfile mode resolve d entry := by
  unfold entry? at h
  cases hr : resolve d.ref with
  | none => simp [hr] at h
  | some bytes =>
      rw [hr] at h
      cases hc : E.classify d.mediaType d.path with
      | none =>
          simp only [hc, Except.ok.injEq] at h
          subst h
          refine ⟨rfl, bytes, hr, ?_⟩
          show entryRel E.toProfile mode (E.classify d.mediaType d.path) bytes _
          rw [hc]
          exact (Set.ext_iff.mp (entryRel_none _ mode bytes) _).mpr rfl
      | some k =>
          simp only [hc] at h
          refine ⟨?_, bytes, hr, ?_⟩
          · cases hp : E.parse k bytes <;> cases mode <;> simp [hp] at h <;> rw [← h]
          · show entryRel E.toProfile mode (E.classify d.mediaType d.path) bytes _
            rw [hc]
            cases hp : E.parse k bytes with
            | some ast =>
                have he : entry = (d.path, .typed ⟨k, ast⟩) := by
                  cases mode <;> simpa [hp] using h.symm
                subst he
                have ht : typedRel E.toProfile k bytes (.typed ⟨k, ast⟩) := ⟨ast, hp, rfl⟩
                cases mode
                · exact ht
                · exact Or.inl ht
            | none =>
                cases mode with
                | strict => simp [hp] at h
                | rawFallback =>
                    have he : entry = (d.path, .raw bytes) := by simpa [hp] using h.symm
                    subst he
                    refine Or.inr ⟨?_, (rawRel_iff bytes _).mpr rfl⟩
                    rintro ⟨_, ast, hast, _⟩
                    have hast' : E.parse k bytes = some ast := hast
                    rw [hp] at hast'
                    cases hast'

theorem entry?_complete {d : Declared Ref} {entry : String × SubresourceAst (Typed E.toProfile)}
    (h : EntryAssembles E.toProfile mode resolve d entry) :
    entry? E mode resolve d = .ok entry := by
  obtain ⟨hp, bytes, hb, hr⟩ := h
  obtain ⟨path, r⟩ := entry
  simp only at hp
  subst hp
  unfold entry?
  rw [hb]
  simp only
  change entryRel E.toProfile mode (E.classify d.mediaType d.path) bytes r at hr
  cases hc : E.classify d.mediaType d.path with
  | none =>
      rw [hc] at hr
      cases mode <;> rw [(rawRel_iff bytes r).mp hr]
  | some k =>
      rw [hc] at hr
      dsimp only
      have typed : typedRel E.toProfile k bytes r →
          (match E.parse k bytes, mode with
            | some ast, _ => Except.ok (d.path, SubresourceAst.typed ⟨k, ast⟩)
            | none, .strict => Except.error (AssemblyError.parseFailed d.path)
            | none, .rawFallback => Except.ok (d.path, SubresourceAst.raw bytes)) =
            Except.ok (d.path, r) := by
        rintro ⟨ast, hast, rfl⟩
        have hast' : E.parse k bytes = some ast := hast
        rw [hast']
      cases mode with
      | strict => exact typed hr
      | rawFallback =>
          rcases hr with hr | ⟨hrej, hr⟩
          · exact typed hr
          · have hnone : E.parse k bytes = none := by
              cases hp : E.parse k bytes with
              | none => rfl
              | some ast => exact absurd ⟨_, ast, hp, rfl⟩ hrej
            simp only [hnone, (rawRel_iff bytes r).mp hr]

theorem entries?_sound : ∀ {ds : List (Declared Ref)}
    {entries : List (String × SubresourceAst (Typed E.toProfile))},
    entries? E mode resolve ds = .ok entries →
      List.Forall₂ (EntryAssembles E.toProfile mode resolve) ds entries
  | [], entries, h => by
      simp only [entries?, Except.ok.injEq] at h
      subst h
      exact .nil
  | d :: ds, entries, h => by
      unfold entries? at h
      cases he : entry? E mode resolve d with
      | error e => simp [he] at h
      | ok entry =>
          cases hr : entries? E mode resolve ds with
          | error e => simp [he, hr] at h
          | ok rest =>
              simp only [he, hr, Except.ok.injEq] at h
              subst h
              exact .cons (entry?_sound E mode resolve he) (entries?_sound hr)

theorem entries?_complete : ∀ {ds : List (Declared Ref)}
    {entries : List (String × SubresourceAst (Typed E.toProfile))},
    List.Forall₂ (EntryAssembles E.toProfile mode resolve) ds entries →
      entries? E mode resolve ds = .ok entries
  | _, _, .nil => rfl
  | _, _, .cons h hs => by
      unfold entries?
      rw [entry?_complete E mode resolve h, entries?_complete hs]

theorem assembleWith?_sound {input : TileInput Ref} {tile : Manifest E.toProfile}
    (h : assembleWith? E mode resolve input = .ok tile) :
    Assembles E.toProfile mode resolve input tile := by
  unfold assembleWith? at h
  cases he : entries? E mode resolve input.declared with
  | error e => simp [he] at h
  | ok entries =>
      simp only [he] at h
      split at h
      · simp only [Except.ok.injEq] at h
        subst h
        exact ⟨rfl, entries?_sound E mode resolve he⟩
      · cases h

theorem assembleWith?_complete {input : TileInput Ref} {tile : Manifest E.toProfile}
    (h : Assembles E.toProfile mode resolve input tile) :
    assembleWith? E mode resolve input = .ok tile := by
  obtain ⟨hn, hall⟩ := h
  obtain ⟨name, resources, hroot⟩ := tile
  simp only at hn
  subst hn
  unfold assembleWith?
  rw [entries?_complete E mode resolve hall]
  have hany : resources.any (fun entry => entry.1 == "/") = true := by
    obtain ⟨x, hx⟩ := hroot
    exact List.any_eq_true.mpr ⟨_, hx, by simp⟩
  simp [hany]

theorem assembleWith?_eq_ok_iff {input : TileInput Ref} {tile : Manifest E.toProfile} :
    assembleWith? E mode resolve input = .ok tile ↔ Assembles E.toProfile mode resolve input tile :=
  ⟨assembleWith?_sound E mode resolve, assembleWith?_complete E mode resolve⟩

theorem assembleWith?_rawFallback_of_strict {input : TileInput Ref} {tile : Manifest E.toProfile}
    (h : assembleWith? E .strict resolve input = .ok tile) :
    assembleWith? E .rawFallback resolve input = .ok tile :=
  assembleWith?_complete E .rawFallback resolve
    (assembles_rawFallback_of_strict _ resolve input tile (assembleWith?_sound E .strict resolve h))

theorem assembleWith?_missing {input : TileInput Ref} {d : Declared Ref}
    (hd : d ∈ input.declared) (hmiss : resolve d.ref = none) :
    (assembleWith? E mode resolve input).toOption = none := by
  cases h : assembleWith? E mode resolve input with
  | error _ => rfl
  | ok tile =>
      exact absurd (assembleWith?_sound E mode resolve h)
        (not_assembles_of_missing _ mode resolve input tile hd hmiss)

theorem entry?_rawFallback_path {d : Declared Ref} (bytes : Bytes) (hb : resolve d.ref = some bytes) :
    ∃ r, entry? E .rawFallback resolve d = .ok (d.path, r) := by
  unfold entry?
  rw [hb]
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · split <;> first | exact ⟨_, rfl⟩ | contradiction

theorem entries?_rawFallback_paths : ∀ {ds : List (Declared Ref)},
    (∀ d ∈ ds, (resolve d.ref).isSome) →
      ∃ entries, entries? E .rawFallback resolve ds = .ok entries ∧
        entries.map Prod.fst = ds.map Declared.path
  | [], _ => ⟨[], rfl, rfl⟩
  | d :: ds, h => by
      obtain ⟨bytes, hb⟩ := Option.isSome_iff_exists.mp (h d List.mem_cons_self)
      obtain ⟨r, hr⟩ := entry?_rawFallback_path E resolve bytes hb
      obtain ⟨rest, hrest, hpaths⟩ :=
        entries?_rawFallback_paths (fun d' hd' => h d' (List.mem_cons_of_mem _ hd'))
      refine ⟨(d.path, r) :: rest, ?_, ?_⟩
      · unfold entries?
        rw [hr, hrest]
      · simp [hpaths]

theorem assembleWith?_rawFallback_ok {input : TileInput Ref}
    (hres : ∀ d ∈ input.declared, (resolve d.ref).isSome)
    (hroot : ∃ d ∈ input.declared, d.path = "/") :
    ∃ tile, assembleWith? E .rawFallback resolve input = .ok tile := by
  obtain ⟨entries, he, hpaths⟩ := entries?_rawFallback_paths E resolve hres
  have hany : entries.any (fun entry => entry.1 == "/") = true := by
    obtain ⟨d, hd, hp⟩ := hroot
    have : "/" ∈ entries.map Prod.fst := by
      rw [hpaths]
      exact List.mem_map.mpr ⟨d, hd, hp⟩
    obtain ⟨entry, hentry, hfst⟩ := List.mem_map.mp this
    exact List.any_eq_true.mpr ⟨entry, hentry, by simp [hfst]⟩
  unfold assembleWith?
  rw [he]
  simp [hany]

/-! ## The resource contract -/

theorem entry?_unclassified {d : Declared Ref} {bytes : Bytes} (hb : resolve d.ref = some bytes)
    (hc : E.classify d.mediaType d.path = none) :
    entry? E mode resolve d = .ok (d.path, .raw bytes) := by
  unfold entry?
  rw [hb]
  dsimp only
  split
  · rfl
  · rename_i heq; rw [hc] at heq; cases heq

theorem entry?_strict_reject {d : Declared Ref} {bytes : Bytes} {k : E.Kind}
    (hb : resolve d.ref = some bytes) (hc : E.classify d.mediaType d.path = some k)
    (hp : E.parse k bytes = none) :
    entry? E .strict resolve d = .error (.parseFailed d.path) := by
  unfold entry?
  rw [hb]
  dsimp only
  split
  · rename_i heq; rw [hc] at heq; cases heq
  · rename_i k' heq
    rw [hc] at heq
    cases heq
    simp only [hp]

theorem entry?_rawFallback_reject {d : Declared Ref} {bytes : Bytes} {k : E.Kind}
    (hb : resolve d.ref = some bytes) (hc : E.classify d.mediaType d.path = some k)
    (hp : E.parse k bytes = none) :
    entry? E .rawFallback resolve d = .ok (d.path, .raw bytes) := by
  unfold entry?
  rw [hb]
  dsimp only
  split
  · rename_i heq; rw [hc] at heq
  · rename_i k' heq
    rw [hc] at heq
    cases heq
    simp only [hp]

theorem not_assembles_strict_of_reject {input : TileInput Ref} {tile : Manifest E.toProfile}
    {d : Declared Ref} {bytes : Bytes} {k : E.Kind}
    (hd : d ∈ input.declared) (hb : resolve d.ref = some bytes)
    (hc : E.classify d.mediaType d.path = some k) (hp : E.parse k bytes = none) :
    ¬ Assembles E.toProfile .strict resolve input tile := by
  rintro ⟨_, hall⟩
  obtain ⟨entry, _, _, bytes', hb', hr⟩ := forall₂_exists_of_mem hall hd
  rw [hb] at hb'
  cases hb'
  change entryRel E.toProfile .strict (E.classify d.mediaType d.path) bytes entry.2 at hr
  rw [hc] at hr
  obtain ⟨ast, hast, _⟩ := hr
  have hast' : E.parse k bytes = some ast := hast
  rw [hp] at hast'
  cases hast'

theorem assemble?_strict_reject {input : TileInput Ref} {d : Declared Ref} {bytes : Bytes}
    {k : E.Kind} (hd : d ∈ input.declared) (hb : resolve d.ref = some bytes)
    (hc : E.classify d.mediaType d.path = some k) (hp : E.parse k bytes = none) :
    (assemble? E resolve input).toOption = none := by
  cases h : assemble? E resolve input with
  | error _ => rfl
  | ok tile =>
      exact absurd (assembleWith?_sound E .strict resolve h)
        (not_assembles_strict_of_reject E resolve hd hb hc hp)

end Exec

/-! ## Annotation keeps every declaration -/

theorem forall₂_annotate {Ref : Type} {P : Profile} {mode : Mode} {resolve : Resolver Ref} :
    ∀ {ds : List (Declared Ref)} {es : List (String × SubresourceAst (Typed P))},
      List.Forall₂ (EntryAssembles P mode resolve) ds es →
        (ds.zip (es.map Prod.snd)).map Prod.fst = ds ∧
          ∀ x ∈ ds.zip (es.map Prod.snd), EntryAssembles P mode resolve x.1 (x.1.path, x.2)
  | _, _, .nil => ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | d :: _, e :: _, .cons h hs => by
      obtain ⟨hmap, hall⟩ := forall₂_annotate hs
      refine ⟨by simp only [List.map_cons, List.zip_cons_cons, hmap], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨hp, rest⟩ := h
        refine ⟨rfl, ?_⟩
        exact rest
      · exact hall x hx

theorem annotate_of_assembles {Ref : Type} {P : Profile} {mode : Mode} {resolve : Resolver Ref}
    {input : TileInput Ref} {tile : Manifest P} (h : Assembles P mode resolve input tile) :
    (annotate input tile).map Prod.fst = input.declared ∧
      ∀ x ∈ annotate input tile, EntryAssembles P mode resolve x.1 (x.1.path, x.2) :=
  forall₂_annotate h.2

end Silmaril.Proofs.Formats.Parser.Tile
