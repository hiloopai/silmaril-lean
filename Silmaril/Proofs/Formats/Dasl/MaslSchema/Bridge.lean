module

public import Silmaril.Proofs.Formats.Dasl.MaslSchema.Inst
public import Silmaril.Proofs.Formats.Dasl.MaslSchema.Schema

/-! The MASL processor's authoring checks, read on the DASL instance. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Dasl.MaslSchema

open Silmaril.Formats Silmaril.Formats.Cbor.Drisl Silmaril.Formats.JsonSchema
open Silmaril.Formats.JsonSchema.Dasl Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.MaslSchema (inst)

theorem httpHeaders_eq : MaslBundle.httpHeaders = Masl.supportedHeaders := rfl
theorem targetHeaders_eq : MaslBundle.targetHeaders = Masl.targetHeaders := rfl

/-- `member` is `lookup` on the instance, for unique names. -/
theorem member_some_iff {es : List (String × Masl.Value)}
    (hd : Masl.distinct (es.map Prod.fst) = true) {k : String} {y : MaslSchema.Inst} :
    Inst.lookup (es.map conv) k = some y ↔ ∃ x, Masl.member es k = some x ∧ inst x = y := by
  rw [lookup_member hd]
  cases Masl.member es k <;> simp

theorem headerTypes_iff {es : List (String × Masl.Value)}
    (hd : Masl.distinct (es.map Prod.fst) = true) :
    Masl.headerTypes es = true ↔ ∀ h ∈ MaslBundle.httpHeaders, ∀ z,
      Inst.lookup (es.map conv) h = some z → ∃ s, z = .string s := by
  unfold Masl.headerTypes
  rw [List.all_eq_true]
  constructor
  · intro hall h hh z hz
    obtain ⟨p, hp, hpz⟩ := List.mem_map.mp (lookup_mem hz)
    simp only [conv, Prod.mk.injEq] at hpz
    obtain ⟨rfl, rfl⟩ := hpz
    have := hall p hp
    rw [← httpHeaders_eq] at this
    simp only [List.contains_iff_mem.mpr hh, Bool.not_true, Bool.false_or] at this
    exact string?_isSome.mp this
  · intro hall p hp
    by_cases hs : MaslBundle.httpHeaders.contains p.1 = true
    · rw [← httpHeaders_eq, hs, Bool.not_true, Bool.false_or]
      exact string?_isSome.mpr (hall p.1 (List.contains_iff_mem.mp hs) _ (lookup_of_mem hd hp))
    · rw [← httpHeaders_eq]
      simp only [hs, Bool.not_false, Bool.true_or]

/-! ## Resource entries -/

theorem resourceEntry_some {e : String × Masl.Value} {r : Masl.Resource}
    (h : Masl.resourceEntryWith Masl.drisl e = some r) : r.path = e.1 ∧ r.metadata = e.2 := by
  unfold Masl.resourceEntryWith at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem resourceEntry_isSome_iff {e : String × Masl.Value} (wf : Masl.wellFormed? e.2 = true) :
    (Masl.resourceEntryWith Masl.drisl e).isSome = true ↔ ∃ fs, inst e.2 = .object fs ∧
      Inst.hasKey fs "src" = true ∧
      ∀ z, Inst.lookup fs "src" = some z → ∃ c, z = .leaf (.link c) := by
  unfold Masl.resourceEntryWith
  simp only [Masl.drisl, Option.bind_eq_bind, Option.pure_def]
  cases ho : Masl.objectEntries e.2 with
  | none =>
    simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff, not_exists,
      not_and]
    intro fs hfs
    exact absurd hfs (objectEntries_none ho fs)
  | some fields =>
    have hd := (wellFormed_entries wf ho).1
    simp only [Option.bind_some, objectEntries_some ho, Inst.object.injEq, exists_eq_left']
    rw [hasKey_conv]
    cases hm : Masl.member fields "src" with
    | none =>
      simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
      intro hk
      obtain ⟨p, hp, hpk⟩ := List.any_eq_true.mp hk
      have := lookup_of_mem hd hp
      rw [lookup_member hd, show p.1 = "src" by simpa using hpk, hm] at this
      cases this
    | some s =>
      have hl : Inst.lookup (fields.map conv) "src" = some (inst s) := by
        rw [lookup_member hd, hm]; rfl
      simp only [Option.bind_some]
      constructor
      · intro hs
        refine ⟨?_, fun z hz => ?_⟩
        · have := lookup_mem hl
          obtain ⟨p, hp, hpe⟩ := List.mem_map.mp this
          exact List.any_eq_true.mpr ⟨p, hp, by simp [conv] at hpe; simp [hpe.1]⟩
        · rw [hl] at hz; cases hz
          cases hc : Masl.link? s with
          | none => simp [hc] at hs
          | some c => exact ⟨c, link?_iff.mp hc⟩
      · rintro ⟨-, hz⟩
        obtain ⟨c, hc⟩ := hz _ hl
        rw [link?_iff.mpr hc]; rfl

/-! ## Resource maps -/

theorem mapM_all_iff {α β : Type} {f : α → Option β} {g : β → Bool} {g' : α → Bool}
    (hfg : ∀ a b, f a = some b → g b = g' a) (as : List α) :
    (∃ bs, as.mapM f = some bs ∧ bs.all g = true) ↔ ∀ a ∈ as, (f a).isSome ∧ g' a = true := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.mapM_cons]
    constructor
    · rintro ⟨bs, hbs, hall⟩
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hbs
      obtain ⟨b, hb, bs', hbs', rfl⟩ := hbs
      simp only [List.all_cons, Bool.and_eq_true] at hall
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨by simp [hb], (hfg _ _ hb) ▸ hall.1⟩
      · exact ih.mp ⟨bs', hbs', hall.2⟩ x hx
    · intro h
      obtain ⟨hs, hg⟩ := h a List.mem_cons_self
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨bs, hbs, hall⟩ := ih.mpr fun x hx => h x (List.mem_cons_of_mem _ hx)
      refine ⟨b :: bs, by simp [hb, hbs], ?_⟩
      simp [hall, hfg _ _ hb, hg]

theorem mapM_isSome {α β : Type} {f : α → Option β} {as : List α} {bs : List β}
    (h : as.mapM f = some bs) : ∀ a ∈ as, (f a).isSome = true := fun a ha =>
  ((mapM_all_iff (g := fun _ => true) (g' := fun _ => true) (fun _ _ _ => rfl) as).mp
    ⟨bs, h, by simp⟩ a ha).1

theorem resourceEntry_object {e : String × Masl.Value}
    (h : (Masl.resourceEntryWith Masl.drisl e).isSome = true) :
    ∃ fields, Masl.objectEntries e.2 = some fields := by
  unfold Masl.resourceEntryWith at h
  cases ho : Masl.objectEntries e.2 with
  | none => simp [ho] at h
  | some fields => exact ⟨fields, rfl⟩

theorem mapM_map {α β γ : Type} {f : α → Option β} {h : β → γ} {h' : α → γ}
    (hfh : ∀ a b, f a = some b → h b = h' a) :
    (as : List α) → {bs : List β} → as.mapM f = some bs → bs.map h = as.map h'
  | [], bs, hm => by simp at hm; subst hm; rfl
  | a :: as, bs, hm => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hm
    obtain ⟨b, hb, bs', hbs, rfl⟩ := hm
    simp [hfh a b hb, mapM_map hfh as hbs]

/-- The resources of a document are accepted, with string-typed headers, by the processor
exactly when the instance satisfies `resourcesSchema`. -/
theorem resources_iff {r : Masl.Value} (wf : Masl.wellFormed? r = true) :
    (∃ rs, Masl.resourceEntriesWith Masl.drisl r = some rs ∧
        rs.all (fun x => Masl.headerTypes ((Masl.objectEntries x.metadata).getD [])) = true) ↔
      ∃ ms, inst r = .object ms ∧ ResourcesOK ms := by
  unfold Masl.resourceEntriesWith
  cases ho : Masl.objectEntries r with
  | none =>
    simp only [Option.bind_eq_bind, Option.bind_none, reduceCtorEq, false_and, exists_false,
      false_iff, not_exists, not_and]
    exact fun ms hms => absurd hms (objectEntries_none ho ms)
  | some es =>
    obtain ⟨hd, hwf⟩ := wellFormed_entries wf ho
    simp only [Option.bind_eq_bind, Option.bind_some, objectEntries_some ho, Inst.object.injEq,
      exists_eq_left', ResourcesOK, List.mem_map, forall_exists_index, and_imp]
    have key := mapM_all_iff (f := Masl.resourceEntryWith Masl.drisl)
      (g := fun x => Masl.headerTypes ((Masl.objectEntries x.metadata).getD []))
      (g' := fun e => Masl.headerTypes ((Masl.objectEntries e.2).getD []))
      (fun a b hab => by rw [(resourceEntry_some hab).2]) es
    by_cases hp : es.all (fun entry => Masl.path entry.1) = true
    · simp only [hp, ↓reduceIte, key]
      rw [List.all_eq_true] at hp
      constructor
      · intro h
        refine ⟨fun m e he hm => hm ▸ hp e he, fun m e he hm => ?_⟩
        subst hm
        obtain ⟨hs, ht⟩ := h e he
        obtain ⟨fs, hfs, hkey, hsrc⟩ := (resourceEntry_isSome_iff (hwf e he)).mp hs
        refine ⟨fs, hfs, hkey, hsrc, ?_⟩
        obtain ⟨fields, hof, rfl⟩ := inst_object hfs
        rw [hof, Option.getD_some] at ht
        exact (headerTypes_iff (wellFormed_entries (hwf e he) hof).1).mp ht
      · rintro ⟨-, h⟩ e he
        obtain ⟨fs, hfs, hkey, hsrc, hhead⟩ := h _ e he rfl
        refine ⟨(resourceEntry_isSome_iff (hwf e he)).mpr ⟨fs, hfs, hkey, hsrc⟩, ?_⟩
        obtain ⟨fields, hof, rfl⟩ := inst_object hfs
        rw [hof, Option.getD_some]
        exact (headerTypes_iff (wellFormed_entries (hwf e he) hof).1).mpr hhead
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, exists_false,
        false_iff, not_and]
      intro hpaths
      exfalso
      apply hp
      rw [List.all_eq_true]
      exact fun e he => hpaths _ e he rfl

/-! ## Target headers -/

/-- The processor's per-resource target check, as written in `Masl.crossResourceHeaders`. -/
def maslCheck (paths : List String) (resource : Masl.Resource) (name : String) : Bool :=
  let fields := (Masl.objectEntries resource.metadata).getD []
  match Masl.member fields name with
  | none => true
  | some value =>
      match Masl.string? value with
      | some target => Masl.targetOK paths resource.path target
      | none => false

theorem crossResourceHeaders_eq (rs : List Masl.Resource) :
    Masl.crossResourceHeaders rs = rs.all fun r =>
      maslCheck (Masl.resourcePaths rs) r "sourcemap" &&
        maslCheck (Masl.resourcePaths rs) r "speculation-rules" := rfl

/-- The schema layer's per-member target report, as written in `MaslBundle.badTargets`. -/
def schemaBad (names : List String) (m : String × MaslSchema.Inst) (h : String) :
    Option (String × String) :=
  match MaslBundle.member? m.2 h with
  | none => none
  | some (.string target) =>
    if target != m.1 && names.contains target then none else some (m.1, h)
  | some _ => some (m.1, h)

theorem badTargets_eq {j : MaslSchema.Inst} {ms : List (String × MaslSchema.Inst)}
    (h : MaslBundle.member? j "resources" = some (.object ms)) :
    MaslBundle.badTargets j =
      ms.flatMap fun m => MaslBundle.targetHeaders.filterMap (schemaBad (ms.map (·.1)) m) := by
  unfold MaslBundle.badTargets
  rw [h]
  dsimp only
  congr 1; funext m; congr 1; funext name
  unfold schemaBad
  split <;> split <;> simp_all
  rename_i hne heq _
  exact absurd heq.symm (hne _)

theorem maslCheck_iff {paths : List String} {r : Masl.Resource}
    {fields : List (String × Masl.Value)} (ho : Masl.objectEntries r.metadata = some fields)
    (hd : Masl.distinct (fields.map Prod.fst) = true) (name : String) :
    maslCheck paths r name = true ↔ schemaBad paths (r.path, inst r.metadata) name = none := by
  unfold maslCheck schemaBad
  simp only [ho, Option.getD_some, MaslBundle.member?, objectEntries_some ho, lookup_member hd]
  cases Masl.member fields name with
  | none => simp
  | some x =>
    simp only [Option.map_some]
    cases hs : Masl.string? x with
    | none =>
      have hns : ∀ t, inst x ≠ .string t := fun t ht => by
        rw [← string?_iff, hs] at ht; cases ht
      simp
    | some t =>
      rw [string?_iff.mp hs]
      simp only [Masl.targetOK]
      cases (t != r.path && paths.contains t) <;> simp

theorem badTargets_nil_iff {ms : List (String × MaslSchema.Inst)} {names : List String} :
    (ms.flatMap fun m => MaslBundle.targetHeaders.filterMap (schemaBad names m)).isEmpty = true ↔
      ∀ m ∈ ms, schemaBad names m "sourcemap" = none ∧
        schemaBad names m "speculation-rules" = none := by
  simp only [List.isEmpty_iff, List.flatMap_eq_nil_iff, MaslBundle.targetHeaders,
    List.filterMap_cons, List.filterMap_nil]
  apply forall_congr'; intro m; apply forall_congr'; intro _
  cases schemaBad names m "sourcemap" <;> cases schemaBad names m "speculation-rules" <;> simp

/-- The processor's cross-resource rule is the schema layer's `targetsResolve`. -/
theorem crossResourceHeaders_iff {r : Masl.Value} (wf : Masl.wellFormed? r = true)
    {rs : List Masl.Resource} (hrs : Masl.resourceEntriesWith Masl.drisl r = some rs)
    {j : MaslSchema.Inst} (hj : MaslBundle.member? j "resources" = some (inst r)) :
    Masl.crossResourceHeaders rs = true ↔ MaslBundle.targetsResolve j = true := by
  unfold Masl.resourceEntriesWith at hrs
  cases ho : Masl.objectEntries r with
  | none => simp [ho] at hrs
  | some es =>
    obtain ⟨hd, hwf⟩ := wellFormed_entries wf ho
    simp only [ho, Option.bind_eq_bind, Option.bind_some] at hrs
    split at hrs
    · rename_i hp
      rw [objectEntries_some ho] at hj
      have hpaths : rs.map Masl.Resource.path = es.map Prod.fst :=
        mapM_map (fun a b hab => (resourceEntry_some hab).1) es hrs
      have hpairs : rs.map (fun x => (x.path, x.metadata)) = es :=
        (mapM_map (h' := id) (fun a b hab => by
          rw [(resourceEntry_some hab).1, (resourceEntry_some hab).2]; rfl) es hrs).trans
          (List.map_id es)
      unfold MaslBundle.targetsResolve
      rw [badTargets_eq hj, badTargets_nil_iff, crossResourceHeaders_eq, List.all_eq_true]
      have hnames : (es.map conv).map (·.1) = Masl.resourcePaths rs := by
        simp [Masl.resourcePaths, hpaths, Function.comp_def]
      rw [hnames]
      have hfields : ∀ x ∈ rs, ∃ fields, Masl.objectEntries x.metadata = some fields ∧
          Masl.distinct (fields.map Prod.fst) = true := by
        intro x hx
        have he : (x.path, x.metadata) ∈ es := hpairs ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
        obtain ⟨fields, hof⟩ := resourceEntry_object (mapM_isSome hrs _ he)
        exact ⟨fields, hof, (wellFormed_entries (hwf _ he) hof).1⟩
      constructor
      · intro h m hm
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        rw [← hpairs] at he
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
        obtain ⟨fields, hof, hdf⟩ := hfields x hx
        have hx' := h x hx
        rw [Bool.and_eq_true] at hx'
        exact ⟨(maslCheck_iff hof hdf _).mp hx'.1, (maslCheck_iff hof hdf _).mp hx'.2⟩
      · intro h x hx
        obtain ⟨fields, hof, hdf⟩ := hfields x hx
        have he : (x.path, x.metadata) ∈ es := hpairs ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
        obtain ⟨h1, h2⟩ := h (conv (x.path, x.metadata)) (List.mem_map.mpr ⟨_, he, rfl⟩)
        rw [Bool.and_eq_true]
        exact ⟨(maslCheck_iff hof hdf _).mpr h1, (maslCheck_iff hof hdf _).mpr h2⟩
    · cases hrs

/-! ## Version, optional members and the two directions -/

theorem isOne_inst {x : Masl.Value} (h : Masl.isOne x = true) : inst x = .number 1 := by
  unfold Masl.isOne at h
  split at h
  · rename_i u
    have : u = 1 := by simpa using h
    subst this
    rw [inst_scalar]
    rfl
  · cases h

theorem isOne_of_inst {x : Masl.Value}
    (hnf : ∀ f, x ≠ .scalar (.data (.number (.float f)))) (h : inst x = .number 1) :
    Masl.isOne x = true := by
  match x with
  | .map e => rw [inst_map] at h; cases h
  | .list e => rw [inst_list] at h; cases h
  | .scalar (.link c) => rw [inst_scalar] at h; cases h
  | .scalar (.data d) =>
    rw [inst_scalar] at h
    rcases d with _ | _ | _ | n | _ <;> try cases h
    rcases n with (u | u) | f
    · simp only [drislScalar, numberRat, Integer.toInt, Inst.number.injEq] at h
      simp only [Masl.isOne]
      have h1 : Int.ofNat u.toNat = 1 := by exact_mod_cast h
      have : u.toNat = 1 := Int.ofNat.inj h1
      exact beq_iff_eq.mpr (UInt64.toNat_inj.mp (by simpa using this))
    · simp only [drislScalar, numberRat, Integer.toInt, Inst.number.injEq] at h
      have : (Int.negSucc u.toNat) = 1 := by exact_mod_cast h
      cases this
    · exact absurd rfl (hnf f)

theorem go_cons {k : String} {x : Masl.Value} {t : RawSyn String Masl.Scalar .obj}
    (h : JsonSchema.MaslBundle.drislVersionInteger.go (.objCons k x t) = true) :
    JsonSchema.MaslBundle.drislVersionInteger.go t = true ∧
      (k = "version" → ∀ f, x ≠ .scalar (.data (.number (.float f)))) := by
  by_cases hk : k = "version"
  · subst hk
    refine ⟨?_, fun _ f hf => ?_⟩
    · match x with
      | .scalar (.data (.number (.float f))) => simp [MaslBundle.drislVersionInteger.go] at h
      | .scalar (.data (.number (.integer i))) => simpa [MaslBundle.drislVersionInteger.go] using h
      | .scalar (.data .null) => simpa [MaslBundle.drislVersionInteger.go] using h
      | .scalar (.data (.bool _)) => simpa [MaslBundle.drislVersionInteger.go] using h
      | .scalar (.data (.string _)) => simpa [MaslBundle.drislVersionInteger.go] using h
      | .scalar (.data (.bytes _)) => simpa [MaslBundle.drislVersionInteger.go] using h
      | .scalar (.link _) => simpa [MaslBundle.drislVersionInteger.go] using h
      | .map _ => simpa [MaslBundle.drislVersionInteger.go] using h
      | .list _ => simpa [MaslBundle.drislVersionInteger.go] using h
    · subst hf; simp [MaslBundle.drislVersionInteger.go] at h
  · exact ⟨by simpa [MaslBundle.drislVersionInteger.go, hk] using h, fun h => absurd h hk⟩

theorem drislVersionInteger_float (f : Float64Bits) (t : RawSyn String Masl.Scalar .obj) :
    MaslBundle.drislVersionInteger
      (.map (.objCons "version" (.scalar (.data (.number (.float f)))) t)) = false := by
  simp [MaslBundle.drislVersionInteger, MaslBundle.drislVersionInteger.go]

theorem version_float : (e : RawSyn String Masl.Scalar .obj) →
    MaslBundle.drislVersionInteger.go e = true →
      ∀ p ∈ Masl.members e, p.1 = "version" → ∀ f, p.2 ≠ .scalar (.data (.number (.float f)))
  | .objNil, _ => by simp [Masl.members]
  | .objCons k x t, h => by
    obtain ⟨ht, hx⟩ := go_cons h
    intro p hp
    simp only [Masl.members, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hx
    · exact version_float t ht p hp

theorem rootTargets_iff (es : List (String × Masl.Value)) :
    (es.all fun e => !Masl.targetHeaders.contains e.1) = true ↔
      Inst.hasKey (es.map conv) "sourcemap" = false ∧
        Inst.hasKey (es.map conv) "speculation-rules" = false := by
  simp [hasKey_conv, List.all_eq_true, List.any_eq_false, Masl.targetHeaders, forall_and]

/-- Read an optional field of the processor through `lookup`. -/
theorem optional_of {es : List (String × Masl.Value)}
    (hd : Masl.distinct (es.map Prod.fst) = true) {k : String} {P : MaslSchema.Inst → Prop}
    {check : Masl.Value → Bool} (hc : ∀ x, check x = true → P (inst x))
    (h : ∀ x, Masl.member es k = some x → check x = true) :
    ∀ y, Inst.lookup (es.map conv) k = some y → P y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (member_some_iff hd).mp hy
  exact hc x (h x hx)

theorem optional_to {es : List (String × Masl.Value)}
    (hd : Masl.distinct (es.map Prod.fst) = true) {k : String} {P : MaslSchema.Inst → Prop}
    {check : Masl.Value → Bool} (hc : ∀ x, P (inst x) → check x = true)
    (h : ∀ y, Inst.lookup (es.map conv) k = some y → P y) :
    ∀ x, Masl.member es k = some x → check x = true := fun x hx =>
  hc x (h _ ((member_some_iff hd).mpr ⟨x, hx, rfl⟩))

theorem member_mem {es : List (String × Masl.Value)} {k : String} {x : Masl.Value}
    (h : Masl.member es k = some x) : (k, x) ∈ es := by
  unfold Masl.member at h
  cases hf : es.filter (fun entry => entry.1 == k) with
  | nil => simp [hf] at h
  | cons p ps =>
    cases ps with
    | cons => simp [hf] at h
    | nil =>
      simp only [hf, Option.some.injEq] at h
      have : p ∈ es.filter (fun entry => entry.1 == k) := hf ▸ List.mem_singleton_self _
      obtain ⟨hm, hk⟩ := List.mem_filter.mp this
      simp only [beq_iff_eq] at hk
      rw [← hk, ← h]
      exact hm

theorem classify_bundle {v : Masl.Value} (hb : Masl.classify v = some .bundle) :
    ∃ es r, Masl.objectEntries v = some es ∧ Masl.member es "resources" = some r := by
  unfold Masl.classify at hb
  cases ho : Masl.objectEntries v with
  | none => simp [ho] at hb
  | some es =>
    simp only [ho] at hb
    cases hr : Masl.member es "resources" with
    | none =>
      simp only [hr, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hb
      split at hb <;> cases hb
    | some r => exact ⟨es, r, rfl, hr⟩

theorem classify_of {v : Masl.Value} {es : List (String × Masl.Value)} {r : Masl.Value}
    (ho : Masl.objectEntries v = some es) (hr : Masl.member es "resources" = some r) :
    Masl.classify v = some .bundle := by
  simp [Masl.classify, ho, hr]

theorem wellFormed_of_validate {v : Masl.Value} (h : Masl.validate v = true) :
    Masl.wellFormed? v = true := by
  unfold Masl.validate Masl.validateWith at h
  split at h
  · assumption
  · cases h

/-- MASL authoring validity in Bundle Mode gives the schema's core constraints and the
cross-resource check. -/
theorem core_of_validate {v : Masl.Value} (h : Masl.validate v = true)
    (hb : Masl.classify v = some .bundle) :
    ∃ ms, inst v = .object ms ∧ BundleCore ms ∧ MaslBundle.targetsResolve (inst v) = true := by
  have wf := wellFormed_of_validate h
  obtain ⟨es, r, ho, hr⟩ := classify_bundle hb
  obtain ⟨hd, hwf⟩ := wellFormed_entries wf ho
  have hv : Masl.validateEntriesWith Masl.drisl es = true := by
    simpa [Masl.validate, Masl.validateWith, wf, ho] using h
  simp only [Masl.validateEntriesWith, Bool.and_eq_true, hr, Option.bind_some, Masl.drisl] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨hsrc, hprev⟩, htype⟩, hcar⟩, hroots⟩, hhead⟩, hroot⟩, hmode⟩ := hv
  have hrl : Inst.lookup (es.map conv) "resources" = some (inst r) := by
    rw [lookup_member hd, hr]; rfl
  have hrwf : Masl.wellFormed? r = true := hwf _ (member_mem hr)
  split at hmode
  · cases hmode
  · rename_i rs hrs
    rw [Bool.and_eq_true] at hmode
    obtain ⟨ms', hms', hok⟩ := (resources_iff hrwf).mp ⟨rs, hrs, hmode.1⟩
    refine ⟨es.map conv, objectEntries_some ho, ⟨(rootTargets_iff es).mp hroot |>.1,
      (rootTargets_iff es).mp hroot |>.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hasKey_conv]; exact List.any_eq_true.mpr ⟨_, member_mem hr, by simp⟩
    · exact optional_of hd (check := fun x => (Masl.link? x).isSome) (fun x hx => link?_isSome.mp hx)
        (fun x hx => by simp only [hx] at hsrc; exact hsrc)
    · intro y hy; rw [hrl] at hy; cases hy; exact ⟨ms', hms', hok⟩
    · exact optional_of hd (check := fun x => (Masl.link? x).isSome) (fun x hx => link?_isSome.mp hx)
        (fun x hx => by simp only [hx] at hprev; exact hprev)
    · exact optional_of hd (check := fun x => Masl.string? x == some "ing.dasl.masl")
        (fun x hx => string?_iff.mp (by simpa using hx))
        (fun x hx => by simp only [hx] at htype; exact htype)
    · exact optional_of hd (check := Masl.isOne) (fun x hx => isOne_inst hx)
        (fun x hx => by simp only [hx] at hcar; exact hcar)
    · refine optional_of hd (check := fun value => match Masl.arrayValues value with
          | some values => values.all (Masl.link? · |>.isSome)
          | none => false) (fun x hx => ?_) (fun x hx => by simp only [hx] at hroots; exact hroots)
      split at hx
      · rename_i vs hvs
        refine ⟨vs.map inst, arrayValues_iff.mpr ⟨vs, hvs, rfl⟩, fun z hz => ?_⟩
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
        exact link?_isSome.mp (List.all_eq_true.mp hx w hw)
      · cases hx
    · exact (headerTypes_iff hd).mp hhead
    · exact (crossResourceHeaders_iff hrwf hrs (by simp [MaslBundle.member?, objectEntries_some ho, hrl])).mp hmode.2

theorem version_entries {v : Masl.Value} {es : List (String × Masl.Value)}
    (hver : MaslBundle.drislVersionInteger v = true) (ho : Masl.objectEntries v = some es) :
    ∀ p ∈ es, p.1 = "version" → ∀ f, p.2 ≠ .scalar (.data (.number (.float f))) := by
  match v, ho with
  | .map e, ho =>
    simp only [Masl.objectEntries, Option.some.injEq] at ho
    subst ho
    exact version_float e hver

/-- The schema's core constraints and the cross-resource check give MASL authoring validity in
Bundle Mode, for trees with unique names whose `version` is not a float. -/
theorem validate_of_core {v : Masl.Value} (wf : Masl.wellFormed? v = true)
    (hver : MaslBundle.drislVersionInteger v = true) {ms : List (String × MaslSchema.Inst)}
    (hj : inst v = .object ms) (core : BundleCore ms)
    (ht : MaslBundle.targetsResolve (inst v) = true) :
    Masl.validate v = true ∧ Masl.classify v = some .bundle := by
  obtain ⟨es, ho, rfl⟩ := inst_object hj
  obtain ⟨hd, hwf⟩ := wellFormed_entries wf ho
  obtain ⟨h1, h2, hkey, hsrc, hres, hprev, htype, hversion, hroots, hhead⟩ := core
  obtain ⟨r, hr⟩ : ∃ r, Masl.member es "resources" = some r := by
    rw [hasKey_conv] at hkey
    obtain ⟨p, hp, hpk⟩ := List.any_eq_true.mp hkey
    have := lookup_of_mem hd hp
    rw [show p.1 = "resources" by simpa using hpk] at this
    obtain ⟨x, hx, -⟩ := (member_some_iff hd).mp this
    exact ⟨x, hx⟩
  have hrl : Inst.lookup (es.map conv) "resources" = some (inst r) := by
    rw [lookup_member hd, hr]; rfl
  have hrwf : Masl.wellFormed? r = true := hwf _ (member_mem hr)
  refine ⟨?_, classify_of ho hr⟩
  simp only [Masl.validate, Masl.validateWith, wf, ho, ↓reduceIte, Masl.validateEntriesWith,
    Bool.and_eq_true, hr, Option.bind_some, Masl.drisl]
  obtain ⟨rs, hrs, hall⟩ := (resources_iff hrwf).mpr (hres _ hrl)
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, (headerTypes_iff hd).mpr hhead⟩,
    (rootTargets_iff es).mpr ⟨h1, h2⟩⟩, ?_⟩
  · cases hm : Masl.member es "src" with
    | none => rfl
    | some x =>
      have key := optional_to hd (P := fun y => ∃ c, y = .leaf (.link c))
        (check := fun x => (Masl.link? x).isSome) (fun x hx => link?_isSome.mpr hx) hsrc x hm
      exact key
  · cases hm : Masl.member es "prev" with
    | none => rfl
    | some x =>
      have key := optional_to hd (P := fun y => ∃ c, y = .leaf (.link c))
        (check := fun x => (Masl.link? x).isSome) (fun x hx => link?_isSome.mpr hx) hprev x hm
      exact key
  · cases hm : Masl.member es "$type" with
    | none => rfl
    | some x =>
      have key := optional_to hd (P := fun y => y = .string "ing.dasl.masl")
        (check := fun x => Masl.string? x == some "ing.dasl.masl")
        (fun x hx => by simp [string?_iff.mpr hx]) htype x hm
      exact key
  · cases hm : Masl.member es "version" with
    | none => rfl
    | some x =>
      exact isOne_of_inst (version_entries hver ho _ (member_mem hm) rfl)
        (hversion _ ((member_some_iff hd).mpr ⟨x, hm, rfl⟩))
  · cases hm : Masl.member es "roots" with
    | none => rfl
    | some x =>
      obtain ⟨xs, hxs, hlinks⟩ := hroots _ ((member_some_iff hd).mpr ⟨x, hm, rfl⟩)
      obtain ⟨vs, hvs, rfl⟩ := arrayValues_iff.mp hxs
      show (match Masl.arrayValues x with
        | some values => values.all (Masl.link? · |>.isSome)
        | none => false) = true
      rw [hvs]
      exact List.all_eq_true.mpr fun w hw => link?_isSome.mpr (hlinks _ (List.mem_map_of_mem hw))
  · have hrs' : Masl.resourceEntriesWith ⟨Masl.link?, Masl.link?⟩ r = some rs := hrs
    rw [hrs', Bool.and_eq_true]
    exact ⟨hall, (crossResourceHeaders_iff hrwf hrs
      (by simp [MaslBundle.member?, objectEntries_some ho, hrl])).mpr ht⟩

end Silmaril.Proofs.Formats.Dasl.MaslSchema
