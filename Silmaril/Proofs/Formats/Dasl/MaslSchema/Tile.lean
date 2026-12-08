module

public import Silmaril.Proofs.Formats.Dasl.MaslSchema.Bridge
public import Silmaril.Formats.Dasl.Masl.Tile

/-! The Web Tiles manifest schema `MaslBundle.tile` against `Masl.tileManifest`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Dasl.MaslSchema

open Silmaril.Formats Silmaril.Formats.Cbor.Drisl Silmaril.Formats.JsonSchema
open Silmaril.Formats.JsonSchema.Dasl Silmaril.Formats.Dasl
open Silmaril.Formats.JsonSchema.MaslBundle (bundle tile string)
open Silmaril.Formats.Dasl.MaslSchema (inst dialect manifestProperties ManifestValid)

/-! ## Schema side -/

theorem eval_tile_bundle (n : Nat) : eval dialect tile n = eval dialect bundle n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s v
    show stepWith Verdict.early dialect tile (eval dialect tile n) s v =
      stepWith Verdict.early dialect bundle (eval dialect bundle n) s v
    rw [ih]; rfl

theorem tile_root : tile.root = .obj [.ref "masl", .required ["name", "resources"],
    .properties [("resources", .obj [.required ["/"]])]] := rfl

local notation "E" => eval dialect bundle

theorem eval_required_slash {n : Nat} {y : MaslSchema.Inst} :
    E (n + 1) (.obj [.required ["/"]]) y = some true ↔ ∀ rs, y = .object rs →
      Inst.hasKey rs "/" = true := by
  rw [eval_obj_true]
  simp only [List.mem_singleton, forall_eq]
  by_cases hy : ∃ rs, y = .object rs
  · obtain ⟨rs, rfl⟩ := hy
    rw [run_required]
    simp
  · rw [run_required_nonobj fun ms h => hy ⟨ms, h⟩]
    exact ⟨fun _ rs h => absurd ⟨rs, h⟩ hy, fun _ => rfl⟩

theorem eval_tileRoot {n : Nat} {j : MaslSchema.Inst} :
    E (n + 4) tile.root j = some true ↔ E (n + 3) maslSchema j = some true ∧
      ∃ ms, j = .object ms ∧ Inst.hasKey ms "name" = true ∧
        Inst.hasKey ms "resources" = true ∧
        ∀ y, Inst.lookup ms "resources" = some y → ∀ rs, y = .object rs →
          Inst.hasKey rs "/" = true := by
  rw [tile_root, eval_obj_true]
  simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_imp_iff, implies_true,
    and_true, run_ref lookup_masl]
  constructor
  · rintro ⟨hm, hreq, hprops⟩
    refine ⟨hm, ?_⟩
    obtain ⟨ms, rfl, -⟩ := eval_masl.mp hm
    rw [run_required] at hreq
    rw [run_props] at hprops
    simp only [List.all_cons, List.all_nil, Bool.and_true, Option.some.injEq,
      Bool.and_eq_true] at hreq
    exact ⟨ms, rfl, hreq.1, hreq.2,
      fun y hy => eval_required_slash.mp (hprops _ List.mem_cons_self y hy)⟩
  · rintro ⟨hm, ms, rfl, hname, hres, hslash⟩
    refine ⟨hm, ?_, ?_⟩
    · rw [run_required]; simp [hname, hres]
    · rw [run_props]
      intro p hp y hy
      simp only [List.mem_singleton] at hp
      subst hp
      exact eval_required_slash.mpr (hslash y hy)

/-- What `tile` adds to `bundle`: a `name` member and a `/` resource. -/
theorem valid_tile_iff {j : MaslSchema.Inst} :
    Valid dialect tile j ↔ Valid dialect bundle j ∧ ∃ ms, j = .object ms ∧
      Inst.hasKey ms "name" = true ∧
      ∀ y, Inst.lookup ms "resources" = some y → ∀ rs, y = .object rs →
        Inst.hasKey rs "/" = true := by
  constructor
  · rintro ⟨k, hk⟩
    rw [eval_tile_bundle] at hk
    have hk' := eval_mono dialect bundle (Nat.le_add_right k 4) hk
    obtain ⟨hm, ms, rfl, hname, hres, hslash⟩ := eval_tileRoot.mp hk'
    exact ⟨⟨k + 4, eval_root.mpr ⟨hm, ms, rfl, hres⟩⟩, ms, rfl, hname, hslash⟩
  · rintro ⟨⟨k, hk⟩, ms, rfl, hname, hslash⟩
    have hk' := eval_mono dialect bundle (Nat.le_add_right k 4) hk
    obtain ⟨hm, ms', hms, hres⟩ := eval_root.mp hk'
    cases hms
    refine ⟨k + 4, ?_⟩
    rw [eval_tile_bundle]
    exact eval_tileRoot.mpr ⟨hm, ms, rfl, hname, hres, hslash⟩

theorem name_mem : ("name", string) ∈ manifestProperties := by
  rw [show manifestProperties = ("name", string) :: manifestProperties.drop 1 from rfl]
  exact List.mem_cons_self

theorem manifest_name {ms : List (String × MaslSchema.Inst)}
    (man : ManifestValid (.object ms)) {y : MaslSchema.Inst}
    (hy : Inst.lookup ms "name" = some y) : ∃ s, y = .string s := by
  obtain ⟨k, hk⟩ := manifestValid_iff.mp man
  exact eval_string.mp (eval_mono dialect bundle (Nat.le_add_right k 1) (hk _ name_mem y hy))

/-! ## Processor side -/

theorem hasRootResource_iff {r : Masl.Value} {rs : List Masl.Resource}
    (hrs : Masl.resourceEntriesWith Masl.drisl r = some rs) :
    ∃ es, Masl.objectEntries r = some es ∧
      (Masl.hasRootResource rs = Inst.hasKey (es.map conv) "/") := by
  unfold Masl.resourceEntriesWith at hrs
  cases ho : Masl.objectEntries r with
  | none => simp [ho] at hrs
  | some es =>
    refine ⟨es, rfl, ?_⟩
    simp only [ho, Option.bind_eq_bind, Option.bind_some] at hrs
    split at hrs
    · have hpaths : rs.map Masl.Resource.path = es.map Prod.fst :=
        mapM_map (fun a b hab => (resourceEntry_some hab).1) es hrs
      rw [hasKey_conv]
      unfold Masl.hasRootResource
      have := congrArg (List.any · (· == "/")) hpaths
      simpa [List.any_map, Function.comp_def] using this
    · cases hrs

theorem tileManifest_iff {v : Masl.Value} :
    Masl.tileManifest v = true ↔ Masl.validate v = true ∧ ∃ es r rs,
      Masl.objectEntries v = some es ∧ (∃ x, Masl.member es "name" = some x ∧
        (Masl.string? x).isSome = true) ∧ Masl.member es "resources" = some r ∧
      Masl.resourceEntriesWith Masl.drisl r = some rs ∧ Masl.hasRootResource rs = true := by
  unfold Masl.tileManifest Masl.tileManifestWith
  cases ho : Masl.objectEntries v with
  | none => simp
  | some es =>
    unfold Masl.tileFieldsWith
    cases hn : Masl.member es "name" with
    | none => simp [hn, Masl.validate]
    | some x =>
      cases hs : Masl.string? x with
      | none => simp [hn, hs]
      | some s =>
        cases hr : Masl.member es "resources" with
        | none => simp [hn, hs, hr]
        | some r =>
          cases hrs : Masl.resourceEntriesWith Masl.drisl r with
          | none => simp [hn, hs, hr, hrs]
          | some rs =>
            simp only [Option.bind_eq_bind, Option.bind_some, hn, hs, hr, hrs, Bool.and_eq_true]
            constructor
            · rintro ⟨h, hroot⟩
              exact ⟨h, es, r, rs, rfl, ⟨x, hn, by simp [hs]⟩, hr, hrs, hroot⟩
            · rintro ⟨h, es', r', rs', he, -, hr', hrs', hroot⟩
              cases he; rw [hr] at hr'; cases hr'; rw [hrs] at hrs'; cases hrs'
              exact ⟨h, hroot⟩

end Silmaril.Proofs.Formats.Dasl.MaslSchema
