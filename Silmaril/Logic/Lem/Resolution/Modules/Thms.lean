module

public import Silmaril.Logic.Lem.Resolution.Modules.Defs
public import Silmaril.Logic.Lem.Resolution.Thms
import Silmaril.Proofs.Logic.Lem.Resolution.Modules

/-! # Module actions, lexical exports and qualified lookups across Lem files -/

public section
namespace Silmaril.Logic.Lem.Elaboration

variable {ns m : Namespace} {p k : Key} {x : String} {ps : List Surface.Path} {ms : List Namespace}

/-- All paths use the same pre-action environment and retain their order. -/
theorem moduleGroup_iff :
    ModuleGroup ns ps ms ↔ List.Forall₂ (fun p m => ns.ContainsModule (components p) m) ps ms :=
  Proofs.Modules.group_iff

theorem ModuleGroup.checked (h : ModuleGroup ns ps ms) : moduleGroup ns ps = .ok ⟨ms, h⟩ :=
  Proofs.Modules.check_group h

/-- An adapter cannot change the effect of an open, include or import. -/
theorem Action.modules_iff {t s a ps u js} :
    Action t s (.modules a ps) u js ↔ ∃ ms,
      List.Forall₂ (fun p m => s.visible.ContainsModule (components p) m) ps ms ∧
      u = s.useModules a ms ∧ js = [] :=
  Proofs.Modules.modules_iff

/-- An alias can shadow an inherited spelling. It publishes the original module. -/
theorem Action.alias_iff {t s n p u js} :
    Action t s (.moduleAlias n p) u js ↔ n.val ∉ s.modules ∧ ∃ m,
      s.visible.ContainsModule (components p) m ∧ u = s.putModule n.val m ∧ js = [] :=
  Proofs.Modules.alias_iff

/-- Every justified group succeeds at any fuel with any declaration planner. -/
theorem ModuleGroup.action_checked {fuel t s span a ps ms} (plan : Planner) (h : ModuleGroup s.visible ps ms) :
    actionWith plan fuel t s ⟨span, .modules a ps⟩ = .ok ⟨(s.useModules a ms, []), .modules h⟩ :=
  Proofs.Modules.action_modules plan h

/-- The first unresolved path determines the error, even after a valid prefix. -/
theorem ModuleGroup.missing {fuel t s span a ps ms p} (plan : Planner) (before : ModuleGroup s.visible ps ms)
    (after : List Surface.Path) (bad : ∀ m, ¬s.visible.ContainsModule (components p) m) :
    actionWith plan fuel t s ⟨span, .modules a (ps ++ p :: after)⟩ = .error (unknownModule p) :=
  Proofs.Modules.modules_missing plan before after bad

theorem alias_checked {fuel t s span n p m} (plan : Planner) (fresh : n.val ∉ s.modules)
    (h : s.visible.ContainsModule (components p) m) :
    actionWith plan fuel t s ⟨span, .moduleAlias n p⟩ = .ok ⟨(s.putModule n.val m, []), .alias fresh h⟩ :=
  Proofs.Modules.action_alias plan fresh h

/-- Failure to find the target takes precedence over a duplicate alias name. -/
theorem alias_missing {fuel t s span n p} (plan : Planner) (bad : ∀ m, ¬s.visible.ContainsModule (components p) m) :
    actionWith plan fuel t s ⟨span, .moduleAlias n p⟩ = .error (unknownModule p) :=
  Proofs.Modules.alias_missing plan bad

theorem alias_duplicate {fuel t s span n p m} (plan : Planner) (clash : n.val ∈ s.modules)
    (h : s.visible.ContainsModule (components p) m) :
    actionWith plan fuel t s ⟨span, .moduleAlias n p⟩ = reject n.span s!"duplicate module {repr n.val}" :=
  Proofs.Modules.duplicate_alias plan clash h

/-- Import variants record resolved identities. Only include variants re-export
entries. None of the five actions claims a local module name. -/
theorem Scope.useModules_effects (s : Scope) (a : Surface.ModuleAction) (ms : List Namespace) :
    let r := s.useModules a ms
    r.visible = (if a matches .importOnly then s.visible else ms.foldl Namespace.overlay s.visible) ∧
    r.exports = (if a matches .includeOnly | .includeImport then ms.foldl Namespace.overlay s.exports else s.exports) ∧
    r.requests = (if a matches .openOnly | .includeOnly then s.requests else ms.map Namespace.identity ++ s.requests) ∧
    r.modules = s.modules :=
  Proofs.Modules.effects s a ms

/-- Search the imported tables from right to left, then the old namespace. -/
theorem Namespace.overlay_values (ms : List Namespace) (ns : Namespace) (x : String) :
    (ms.foldl Namespace.overlay ns).values.lookup x =
      (ms.reverse.findSome? fun m => m.values.lookup x).or (ns.values.lookup x) :=
  Proofs.Modules.lookup_overlays (fun m => m.values.lookup x) (fun _ _ => List.lookup_append) ms ns

theorem Namespace.overlay_modules (ms : List Namespace) (ns : Namespace) (x : String) :
    (ms.foldl Namespace.overlay ns).modules.lookup x =
      (ms.reverse.findSome? fun m => m.modules.lookup x).or (ns.modules.lookup x) :=
  Proofs.Modules.lookup_overlays (fun m => m.modules.lookup x) (fun _ _ => List.lookup_append) ms ns

/-- A reservation, nominal or profile at the incoming spelling takes
precedence for all three kinds of type information. -/
theorem Namespace.overlay_typeSlots (ns m : Namespace) (x : String) :
    let slots := fun (u : Namespace) => (u.symbols.typeReservations.lookup x, u.typeAt [x], u.typeBindingAt [x])
    slots (ns.overlay m) =
      bif (m.symbols.typeReservations.lookup x).isSome || (m.typeAt [x]).isSome || (m.typeBindingAt [x]).isSome
      then slots m else slots ns :=
  Proofs.Modules.overlay_typeSlots ns m x

/-- A class reservation alone also hides both representations of an older type. -/
theorem Namespace.overlay_types (ns m : Namespace) (x : String) :
    ((ns.overlay m).typeAt [x], (ns.overlay m).typeBindingAt [x]) =
      if (m.symbols.typeReservations.lookup x).isSome || (m.typeAt [x]).isSome || (m.typeBindingAt [x]).isSome
      then (m.typeAt [x], m.typeBindingAt [x]) else (ns.typeAt [x], ns.typeBindingAt [x]) :=
  Proofs.Modules.overlay_types ns m x

/-- Two type lookups suffice when the incoming scope has no class at the spelling. -/
theorem Namespace.overlay_types_of_unreserved (ns m : Namespace) (x : String)
    (h : m.symbols.typeReservations.lookup x = none) :
    ((ns.overlay m).typeAt [x], (ns.overlay m).typeBindingAt [x]) =
      if (m.typeAt [x]).isSome || (m.typeBindingAt [x]).isSome then (m.typeAt [x], m.typeBindingAt [x])
      else (ns.typeAt [x], ns.typeBindingAt [x]) := by
  simpa [h] using ns.overlay_types m x

/-- A value at the root prevents qualified value lookup through that module. -/
theorem Namespace.resolves_child_iff (hm : ns.modules.lookup x = some m) (hne : p ≠ []) :
    ns.Resolves (x :: p) k ↔ ns.values.lookup x = none ∧ m.Resolves p k :=
  Proofs.Modules.child_iff hm hne

/-- A child inherits visibility and labels. It starts with empty exports,
local module binders, file requests and pending specifications. -/
theorem Scope.enter_scope (s : Scope) (x : String) (ds : List Surface.Decl) :
    let u := s.enter x ds
    u.visible = s.visible ∧ u.exports = .mk (s.path ++ [x]) [] [] ∧ u.labels = s.labels ∧
    u.modules = [] ∧ u.requests = [] ∧ u.pending = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Both aliases and completed submodules retain the exact table and identity. -/
theorem Scope.putModule_tables (s : Scope) (x : String) (m : Namespace) :
    let u := s.putModule x m
    u.visible.values = s.visible.values ∧ u.exports.values = s.exports.values ∧
    u.visible.modules = (x, m) :: s.visible.modules ∧ u.exports.modules = (x, m) :: s.exports.modules ∧
    u.modules = x :: s.modules ∧ u.requests = s.requests :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Labels are file-wide. The child's opens and requests stay in the child. -/
theorem Scope.leave_scope (s : Scope) (x : String) (inner : Scope) :
    let u := s.leave x inner
    u.visible = (s.putModule x inner.exports).visible ∧ u.exports = (s.putModule x inner.exports).exports ∧
    u.requests = s.requests ∧ u.pending = s.pending ∧ u.labels = inner.labels :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Qualification from outside the block consults only its exports. -/
theorem Scope.leave_resolves_iff (s : Scope) (x : String) (inner : Scope) (p k : Key) (hne : p ≠ []) :
    (s.leave x inner).exports.Resolves (x :: p) k ↔ s.exports.values.lookup x = none ∧ inner.exports.Resolves p k :=
  Proofs.Modules.leave_iff s x inner p k hne

variable {t : Surface.Target} {w v : World} {reg out : Registry} {fs gs : List Surface.File}

/-- For arbitrarily nested blocks, only immediate definitions and aliases
count towards freshness, in reverse source order. Without an include in
this block they account for all additions to its exported module table. -/
theorem Layout.local_modules {s ds u js} (h : Layout t s ds u js) :
    let names := (ds.filterMap fun d => moduleBinder d.val).reverse
    u.exports.identity = s.exports.identity ∧ u.modules = names ++ s.modules ∧
    (s.modules.Nodup → u.modules.Nodup) ∧
    ((∀ d ∈ ds, includesModules d.val = false) →
      u.exports.modules.map Prod.fst = names ++ s.exports.modules.map Prod.fst) :=
  Proofs.Modules.local_modules h

/-- Layout failures inside a child are reported before parent name clashes. -/
theorem traceLayout_child_error {plan origin fuel s span x body ds err}
    (bad : traceLayout plan t x.span fuel (s.enter x.val body) body = .error err) :
    traceLayout plan t origin (fuel + 1) s (⟨span, .moduleDef x body⟩ :: ds) = .error err := by
  rw [traceLayout, bad]; rfl

theorem Layout.child_identity {s : Scope} {x ds inner jobs} (h : Layout t (s.enter x ds) ds inner jobs) :
    inner.exports.identity = s.path ++ [x] := h.local_modules.1

theorem TypedFile.export_identity {f} (a : TypedFile t reg w f v) :
    a.finalScope.exports.identity = [a.name] := a.layout.local_modules.1

/-- Each top-level import contributes one resolved request per path,
including repetitions. Nested and backend imports add none. -/
theorem TypedFile.requests_length {f} (a : TypedFile t reg w f v) :
    a.finalScope.requests.length = f.imports.length :=
  Proofs.Modules.requests_length a

theorem TypedFile.requests_empty_iff {f} (a : TypedFile t reg w f v) :
    a.finalScope.requests = [] ↔ f.imports = [] := by
  rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, a.requests_length]

/-- Only exact file names contribute their transitive requirements. A qualified
request alone can schedule its root without making the file visible. -/
theorem mem_accessible_iff {reg : Registry} {paths : List Key} {y : String} :
    y ∈ accessible reg paths ↔ ∃ x i, [x] ∈ paths ∧ reg.lookup x = some i ∧ (y = x ∨ y ∈ i.requires) :=
  Proofs.Modules.accessible_iff

theorem publicNames_lookup (reg : Registry) (x : String) :
    (publicNames reg).modules.lookup x = (reg.lookup x).map Interface.exports :=
  Proofs.Modules.public_lookup reg x

/-- This also applies with built-in types and adapter rules. -/
theorem fileScope_lookup (reg : Registry) (w : World) (f : Surface.File) (name x : String) :
    (fileScope reg w f name).visible.modules.lookup x =
      if x ∈ accessible reg (f.imports.map components) then (reg.lookup x).map Interface.exports else none :=
  Proofs.Modules.visible reg w f name x

/-- Every checked file is fresh over the previous registry. -/
theorem Files.keep_interface (files : Files t reg w fs out v) {x i} (found : reg.lookup x = some i) :
    out.lookup x = some i :=
  Proofs.Modules.keep_interface files found

/-- Every previously exported spelling, including nested aliases, keeps its key. -/
theorem Files.keep_resolution (files : Files t reg w fs out v) {path key} (h : (publicNames reg).Resolves path key) :
    (publicNames out).Resolves path key :=
  Proofs.Modules.keep_value files h

/-- No lookup in the extended development is assumed. The new lookup
succeeds at the same path and scheme, with the transported symbol and
the same native value at every assignment. -/
theorem Build.append_value (a : Build t reg w fs) (b : Build t a.exports a.world gs) {path s}
    (old : Shallow.Value a path s) :
    ∃ now, Shallow.value? (a.append b) path s = some now ∧ now.key = old.key ∧
      now.symbol = b.files.extension.hom s old.symbol ∧ ∀ δ, now.apply δ = old.apply δ :=
  Proofs.Modules.append_value a b old

end Silmaril.Logic.Lem.Elaboration
