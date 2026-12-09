module

public import Silmaril.Proofs.Formats.Dasl.MaslSchema.Eval
public import Silmaril.Formats.Dasl.MaslSchema.Defs

/-! What the `MaslBundle.bundle` schema accepts, as a predicate on objects, at explicit fuel. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Dasl.MaslSchema

open Silmaril.Formats Silmaril.Formats.JsonSchema Silmaril.Formats.JsonSchema.Dasl
open Silmaril.Formats.JsonSchema.MaslBundle (cidLink string httpHeaders bundle)
open Silmaril.Formats.Dasl.MaslSchema (Inst dialect maslProperties manifestProperties)

/-! ## The definitions of `bundle` -/

def resourceSchema : Schema :=
  .obj [.type ["object"], .required ["src"],
    .properties (("src", cidLink) :: httpHeaders.map (·, string))]

def resourcesSchema : Schema :=
  .obj [.type ["object"], .propertyNames (.obj [.pattern "^/"]),
    .additionalProperties (.ref "resource")]

def notTargets : Schema :=
  .obj [.anyOf [.obj [.required ["sourcemap"]], .obj [.required ["speculation-rules"]]]]

def maslSchema : Schema := .obj [.type ["object"], .not notTargets, .properties maslProperties]

theorem lookup_resource : bundle.defs.lookup "resource" = some resourceSchema := rfl
theorem lookup_resources : bundle.defs.lookup "resources" = some resourcesSchema := rfl
theorem lookup_masl : bundle.defs.lookup "masl" = some maslSchema := rfl
theorem bundle_root : bundle.root = .obj [.ref "masl", .required ["resources"]] := rfl

def versionSchema : Schema := .obj [.type ["integer"], .const (.number 1)]
def typeSchema : Schema := .obj [.const (.string "ing.dasl.masl")]
def rootsSchema : Schema := .obj [.type ["array"], .items cidLink]

/-- The MASL properties the processor also checks. -/
def coreProperties : List (String × Schema) :=
  [("src", cidLink), ("resources", .ref "resources"), ("prev", cidLink), ("$type", typeSchema),
    ("version", versionSchema), ("roots", rootsSchema)]

theorem maslProperties_split :
    maslProperties = coreProperties ++ manifestProperties ++ httpHeaders.map (·, string) := rfl

/-! ## Plans of the keywords used -/

section Plans
variable {defs : List (String × Schema)} {ks : List Keyword} {v : Inst}
  {ms : List (String × Inst)} {ans : Schema → Inst → Option Bool}

local notation "D" => dialect

theorem run_type {names : List String} :
    (plan D defs ks (.type names) v).bind (Plan.runWith Verdict.early ans) =
      some (names.any (v.hasType D)) := run_const

theorem run_const' {c : Json} :
    (plan D defs ks (.const c) v).bind (Plan.runWith Verdict.early ans) =
      some (v.beqv (.ofJson c)) := run_const

theorem run_required {names : List String} :
    (plan D defs ks (.required names) (.object ms)).bind (Plan.runWith Verdict.early ans) =
      some (names.all fun n => Inst.hasKey ms n) := run_const

theorem run_required_nonobj {names : List String} (h : ∀ ms, v ≠ .object ms) :
    (plan D defs ks (.required names) v).bind (Plan.runWith Verdict.early ans) = some true := by
  cases v <;> first | exact run_const | exact absurd rfl (h _)

theorem run_ref {name : String} {s : Schema} (h : defs.lookup name = some s) :
    (plan D defs ks (.ref name) v).bind (Plan.runWith Verdict.early ans) = some true ↔
      ans s v = some true := by
  simp only [plan, h, Option.map_some, Option.bind_some]
  exact (run_all (qs := [(s, v)])).trans (by simp)

theorem run_not' {s : Schema} :
    (plan D defs ks (.not s) v).bind (Plan.runWith Verdict.early ans) = some true ↔
      ans s v = some false := run_not

theorem run_props {ps : List (String × Schema)} :
    (plan D defs ks (.properties ps) (.object ms)).bind (Plan.runWith Verdict.early ans) =
      some true ↔ ∀ p ∈ ps, ∀ y, Inst.lookup ms p.1 = some y → ans p.2 y = some true :=
  run_properties

theorem run_additional {s : Schema} (hp : siblingProperties ks = [])
    (hq : siblingPatterns ks = []) :
    (plan D defs ks (.additionalProperties s) (.object ms)).bind
        (Plan.runWith Verdict.early ans) = some true ↔ ∀ m ∈ ms, ans s m.2 = some true := by
  simp only [plan, hp, hq, additionalQueries_nil, Option.map_some]
  refine (run_all).trans ?_
  simp only [List.mem_map, forall_exists_index, and_imp, Prod.forall, Prod.mk.injEq]
  exact ⟨fun h a b hab => h _ _ _ _ hab rfl rfl, fun h _ _ x y hxy e1 e2 => e1 ▸ e2 ▸ h x y hxy⟩

theorem run_names {s : Schema} :
    (plan D defs ks (.propertyNames s) (.object ms)).bind (Plan.runWith Verdict.early ans) =
      some true ↔ ∀ m ∈ ms, ans s (.string m.1) = some true := by
  refine run_all.trans ?_
  simp only [List.mem_map, forall_exists_index, and_imp, Prod.forall, Prod.mk.injEq]
  exact ⟨fun h a b hab => h _ _ _ _ hab rfl rfl, fun h _ _ x y hxy e1 e2 => e1 ▸ e2 ▸ h x y hxy⟩

theorem run_items {s : Schema} {xs : List Inst} (hp : siblingPrefix ks = 0) :
    (plan D defs ks (.items s) (.array xs)).bind (Plan.runWith Verdict.early ans) =
      some true ↔ ∀ x ∈ xs, ans s x = some true := by
  simp only [plan, hp, List.drop_zero]
  exact run_all.trans (by simp)

end Plans

/-! ## Leaf schemas -/

section Leaves
variable {n : Nat} {y : Inst}

local notation "E" => eval dialect bundle

theorem hasType_object {y : Inst} :
    y.hasType dialect "object" = true ↔ ∃ ms, y = .object ms := by
  cases y <;> simp [Inst.hasType]
  case leaf x => cases x <;> simp [Dasl.dialect]

theorem hasType_array {y : Inst} :
    y.hasType dialect "array" = true ↔ ∃ xs, y = .array xs := by
  cases y <;> simp [Inst.hasType]
  case leaf x => cases x <;> simp [Dasl.dialect]

theorem eval_cidLink : E (n + 1) cidLink y = some true ↔ ∃ c, y = .leaf (.link c) := by
  unfold cidLink
  rw [eval_obj_true]
  simp only [List.mem_singleton, forall_eq, run_type, List.any_cons, List.any_nil,
    Bool.or_false, Option.some.injEq]
  cases y <;> simp [Inst.hasType]
  case leaf x =>
    cases x with
    | bytes b => simp [Dasl.dialect]
    | link c => exact ⟨fun _ => ⟨c.1, c.2, rfl⟩, fun _ => by simp [Dasl.dialect]⟩

theorem eval_string : E (n + 1) string y = some true ↔ ∃ s, y = .string s := by
  unfold string
  rw [eval_obj_true]
  simp only [List.mem_singleton, forall_eq, run_type, List.any_cons, List.any_nil,
    Bool.or_false, Option.some.injEq]
  cases y <;> simp [Inst.hasType]
  case leaf x => cases x <;> simp [Dasl.dialect]

theorem eval_version : E (n + 1) versionSchema y = some true ↔ y = .number 1 := by
  unfold versionSchema
  rw [eval_obj_true]
  simp only [List.mem_cons, forall_eq_or_imp, run_type, run_const', List.any_cons,
    List.any_nil, Bool.or_false, Option.some.injEq, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  cases y <;> simp [Inst.hasType, Inst.beqv, Inst.ofJson, Inst.map]
  intro h; subst h; rfl

theorem eval_type : E (n + 1) typeSchema y = some true ↔ y = .string "ing.dasl.masl" := by
  unfold typeSchema
  rw [eval_obj_true]
  simp only [List.mem_singleton, forall_eq, run_const', Option.some.injEq]
  cases y <;> simp [Inst.beqv, Inst.ofJson, Inst.map]

theorem eval_roots :
    E (n + 2) rootsSchema y = some true ↔
      ∃ xs, y = .array xs ∧ ∀ x ∈ xs, ∃ c, x = .leaf (.link c) := by
  unfold rootsSchema
  rw [eval_obj_true]
  simp only [List.mem_cons, forall_eq_or_imp, run_type, List.any_cons, List.any_nil, Bool.or_false, Option.some.injEq,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, hasType_array]
  constructor
  · rintro ⟨⟨xs, rfl⟩, h⟩
    rw [run_items rfl] at h
    exact ⟨xs, rfl, fun x hx => eval_cidLink.mp (h x hx)⟩
  · rintro ⟨xs, rfl, h⟩
    refine ⟨⟨xs, rfl⟩, ?_⟩
    rw [run_items rfl]
    exact fun x hx => eval_cidLink.mpr (h x hx)

theorem eval_slash {k : String} :
    E (n + 1) (.obj [.pattern "^/"]) (.string k) = some true ↔ Dasl.Masl.path k = true := by
  rw [eval_obj_true]
  simp only [List.mem_singleton, forall_eq]
  show ((prefixRegex "^/" k).map Plan.const).bind _ = some true ↔ _
  have : prefixRegex "^/" k = some (Dasl.Masl.path k) := rfl
  rw [this, Option.map_some, run_const]
  simp

theorem eval_required {h : String} {ms : List (String × Inst)} :
    E (n + 1) (.obj [.required [h]]) (.object ms) = some (Inst.hasKey ms h) := by
  cases hk : Inst.hasKey ms h
  · show Verdict.early .all [(plan dialect bundle.defs _ (.required [h]) (.object ms)).bind
      (Plan.runWith Verdict.early (E n))] = some false
    rw [run_required]; simp [hk]; rfl
  · show Verdict.early .all [(plan dialect bundle.defs _ (.required [h]) (.object ms)).bind
      (Plan.runWith Verdict.early (E n))] = some true
    rw [run_required]; simp [hk]; rfl

theorem eval_notTargets {ms : List (String × Inst)} :
    E (n + 2) notTargets (.object ms) =
      some (Inst.hasKey ms "sourcemap" || Inst.hasKey ms "speculation-rules") := by
  show Verdict.early .all [Verdict.early (.count 1 none)
      [E (n + 1) (.obj [.required ["sourcemap"]]) (.object ms),
        E (n + 1) (.obj [.required ["speculation-rules"]]) (.object ms)]] = _
  rw [eval_required, eval_required]
  cases Inst.hasKey ms "sourcemap" <;> cases Inst.hasKey ms "speculation-rules" <;> rfl

end Leaves

/-! ## Definitions -/

/-- What `resourceSchema` asks of an object's members. -/
def ResourceOK (ms : List (String × Inst)) : Prop :=
  Inst.hasKey ms "src" = true ∧ (∀ z, Inst.lookup ms "src" = some z → ∃ c, z = .leaf (.link c)) ∧
    ∀ h ∈ httpHeaders, ∀ z, Inst.lookup ms h = some z → ∃ s, z = .string s

/-- What `resourcesSchema` asks of an object's members. -/
def ResourcesOK (ms : List (String × Inst)) : Prop :=
  (∀ m ∈ ms, Dasl.Masl.path m.1 = true) ∧ ∀ m ∈ ms, ∃ fs, m.2 = .object fs ∧ ResourceOK fs

/-- What `bundle` asks of the members of a document, outside the App Manifest properties. -/
def BundleCore (ms : List (String × Inst)) : Prop :=
  Inst.hasKey ms "sourcemap" = false ∧ Inst.hasKey ms "speculation-rules" = false ∧
    Inst.hasKey ms "resources" = true ∧
    (∀ y, Inst.lookup ms "src" = some y → ∃ c, y = .leaf (.link c)) ∧
    (∀ y, Inst.lookup ms "resources" = some y → ∃ rs, y = .object rs ∧ ResourcesOK rs) ∧
    (∀ y, Inst.lookup ms "prev" = some y → ∃ c, y = .leaf (.link c)) ∧
    (∀ y, Inst.lookup ms "$type" = some y → y = .string "ing.dasl.masl") ∧
    (∀ y, Inst.lookup ms "version" = some y → y = .number 1) ∧
    (∀ y, Inst.lookup ms "roots" = some y →
      ∃ xs, y = .array xs ∧ ∀ x ∈ xs, ∃ c, x = .leaf (.link c)) ∧
    ∀ h ∈ httpHeaders, ∀ y, Inst.lookup ms h = some y → ∃ s, y = .string s

section Defs
variable {n : Nat} {y : Inst}

local notation "E" => eval dialect bundle

theorem eval_ref {name : String} {s : Schema} (h : bundle.defs.lookup name = some s) :
    E (n + 1) (Schema.ref name) y = some true ↔ E n s y = some true := by
  unfold Schema.ref
  rw [eval_obj_true]
  simp only [List.mem_singleton, forall_eq]
  exact run_ref h

theorem eval_resource :
    E (n + 2) resourceSchema y = some true ↔ ∃ ms, y = .object ms ∧ ResourceOK ms := by
  unfold resourceSchema
  rw [eval_obj_true]
  simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_imp_iff, implies_true,
    and_true, run_type, List.any_cons, List.any_nil, Bool.or_false, Option.some.injEq,
    hasType_object]
  constructor
  · rintro ⟨⟨ms, rfl⟩, hreq, hprops⟩
    rw [run_required] at hreq
    rw [run_props] at hprops
    refine ⟨ms, rfl, by simpa using hreq, ?_, ?_⟩
    · intro z hz
      exact eval_cidLink.mp (hprops _ List.mem_cons_self z hz)
    · intro h hh z hz
      exact eval_string.mp
        (hprops (h, string) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨h, hh, rfl⟩)) z hz)
  · rintro ⟨ms, rfl, hsrc, hlink, hhead⟩
    refine ⟨⟨ms, rfl⟩, ?_, ?_⟩
    · rw [run_required]; simpa using hsrc
    · rw [run_props]
      intro p hp z hz
      rcases List.mem_cons.mp hp with rfl | hp
      · exact eval_cidLink.mpr (hlink z hz)
      · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp
        exact eval_string.mpr (hhead h hh z hz)

theorem eval_resources :
    E (n + 4) resourcesSchema y = some true ↔ ∃ ms, y = .object ms ∧ ResourcesOK ms := by
  unfold resourcesSchema
  rw [eval_obj_true]
  simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_imp_iff, implies_true,
    and_true, run_type, List.any_cons, List.any_nil, Bool.or_false, Option.some.injEq,
    hasType_object]
  constructor
  · rintro ⟨⟨ms, rfl⟩, hnames, hadd⟩
    rw [run_names] at hnames
    rw [run_additional rfl rfl] at hadd
    refine ⟨ms, rfl, fun m hm => eval_slash.mp (hnames m hm), fun m hm => ?_⟩
    exact eval_resource.mp ((eval_ref lookup_resource).mp (hadd m hm))
  · rintro ⟨ms, rfl, hpaths, hres⟩
    refine ⟨⟨ms, rfl⟩, ?_, ?_⟩
    · rw [run_names]; exact fun m hm => eval_slash.mpr (hpaths m hm)
    · rw [run_additional rfl rfl]
      exact fun m hm => (eval_ref lookup_resource).mpr (eval_resource.mpr (hres m hm))

theorem eval_masl {j : Inst} :
    E (n + 3) maslSchema j = some true ↔ ∃ ms, j = .object ms ∧
      Inst.hasKey ms "sourcemap" = false ∧ Inst.hasKey ms "speculation-rules" = false ∧
      ∀ p ∈ maslProperties, ∀ y, Inst.lookup ms p.1 = some y → E (n + 2) p.2 y = some true := by
  unfold maslSchema
  rw [eval_obj_true]
  simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_imp_iff, implies_true,
    and_true, run_type, List.any_cons, List.any_nil, Bool.or_false, Option.some.injEq,
    hasType_object, run_not']
  constructor
  · rintro ⟨⟨ms, rfl⟩, hnot, hprops⟩
    rw [eval_notTargets, Option.some.injEq, Bool.or_eq_false_iff] at hnot
    rw [run_props] at hprops
    exact ⟨ms, rfl, hnot.1, hnot.2, hprops⟩
  · rintro ⟨ms, rfl, h1, h2, hprops⟩
    refine ⟨⟨ms, rfl⟩, ?_, ?_⟩
    · rw [eval_notTargets, h1, h2]; rfl
    · rw [run_props]; exact hprops

theorem eval_root {j : Inst} :
    E (n + 4) bundle.root j = some true ↔
      E (n + 3) maslSchema j = some true ∧ ∃ ms, j = .object ms ∧
        Inst.hasKey ms "resources" = true := by
  rw [bundle_root, eval_obj_true]
  simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_imp_iff, implies_true,
    and_true, run_ref lookup_masl]
  constructor
  · rintro ⟨hm, hreq⟩
    refine ⟨hm, ?_⟩
    obtain ⟨ms, rfl, -⟩ := eval_masl.mp hm
    rw [run_required] at hreq
    exact ⟨ms, rfl, by simpa using hreq⟩
  · rintro ⟨hm, ms, rfl, hres⟩
    refine ⟨hm, ?_⟩
    rw [run_required]; simpa using hres

/-- `bundle` at fuel `n + 9`: its core constraints, and the App Manifest properties at `n + 7`. -/
theorem eval_bundle {j : Inst} :
    E (n + 9) bundle.root j = some true ↔ ∃ ms, j = .object ms ∧ BundleCore ms ∧
      ∀ p ∈ manifestProperties, ∀ y, Inst.lookup ms p.1 = some y →
        E (n + 7) p.2 y = some true := by
  rw [show n + 9 = (n + 5) + 4 from rfl, eval_root, show n + 5 + 3 = (n + 5) + 3 from rfl,
    eval_masl, maslProperties_split]
  simp only [List.mem_append, or_imp, forall_and, coreProperties, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq, List.mem_map]
  constructor
  · rintro ⟨⟨ms, rfl, h1, h2, ⟨⟨hsrc, hres, hprev, htype, hver, hroots⟩, hman⟩, hhead⟩,
      ms', hms', hkey⟩
    cases hms'
    refine ⟨ms, rfl, ⟨h1, h2, hkey, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_,
      fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun h hh y hy => ?_⟩, hman⟩
    · exact eval_cidLink.mp (hsrc y hy)
    · exact eval_resources.mp ((eval_ref lookup_resources).mp (hres y hy))
    · exact eval_cidLink.mp (hprev y hy)
    · exact eval_type.mp (htype y hy)
    · exact eval_version.mp (hver y hy)
    · exact eval_roots.mp (hroots y hy)
    · exact eval_string.mp (hhead (h, string) ⟨h, hh, rfl⟩ y hy)
  · rintro ⟨ms, rfl, ⟨h1, h2, hkey, hsrc, hres, hprev, htype, hver, hroots, hhead⟩, hman⟩
    refine ⟨⟨ms, rfl, h1, h2, ⟨⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_,
      fun y hy => ?_, fun y hy => ?_⟩, hman⟩, ?_⟩, ms, rfl, hkey⟩
    · exact eval_cidLink.mpr (hsrc y hy)
    · exact (eval_ref lookup_resources).mpr (eval_resources.mpr (hres y hy))
    · exact eval_cidLink.mpr (hprev y hy)
    · exact eval_type.mpr (htype y hy)
    · exact eval_version.mpr (hver y hy)
    · exact eval_roots.mpr (hroots y hy)
    · rintro p ⟨h, hh, rfl⟩ y hy
      exact eval_string.mpr (hhead h hh y hy)

end Defs

theorem manifestValid_iff {ms : List (String × Inst)} :
    Dasl.MaslSchema.ManifestValid (.object ms) ↔ ∃ n, ∀ p ∈ manifestProperties, ∀ y,
      Inst.lookup ms p.1 = some y → eval dialect bundle n p.2 y = some true := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => cases hk
    | succ k =>
      rw [eval_obj_true] at hk
      simp only [List.mem_singleton, forall_eq] at hk
      exact ⟨k, run_props.mp hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [eval_obj_true]
    simp only [List.mem_singleton, forall_eq]
    exact run_props.mpr hk

/-- Validity against `bundle`, as a predicate on the document's members. -/
theorem valid_bundle_iff {j : Inst} :
    Valid dialect bundle j ↔
      ∃ ms, j = .object ms ∧ BundleCore ms ∧ Dasl.MaslSchema.ManifestValid j := by
  constructor
  · rintro ⟨k, hk⟩
    have hk' := eval_mono dialect bundle (Nat.le_add_right k 9) hk
    obtain ⟨ms, rfl, core, man⟩ := eval_bundle.mp hk'
    exact ⟨ms, rfl, core, manifestValid_iff.mpr ⟨k + 7, man⟩⟩
  · rintro ⟨ms, rfl, core, man⟩
    obtain ⟨k, hk⟩ := manifestValid_iff.mp man
    refine ⟨k + 9, eval_bundle.mpr ⟨ms, rfl, core, fun p hp y hy => ?_⟩⟩
    exact eval_mono dialect bundle (Nat.le_add_right k 7) (hk p hp y hy)

end Silmaril.Proofs.Formats.Dasl.MaslSchema
