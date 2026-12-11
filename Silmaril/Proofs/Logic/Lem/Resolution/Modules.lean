module

public import Silmaril.Logic.Lem.Resolution.Modules.Defs
public import Silmaril.Logic.Lem.Resolution.Thms
import Silmaril.Logic.Lem.Elaboration.World.Thms

/-! # Module lookup, lexical blocks and persistence of qualified exports -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs.Modules

variable {ns m : Namespace} {p k : Key} {x : String} {ps : List Surface.Path} {ms : List Namespace}

theorem group_iff :
    ModuleGroup ns ps ms ↔ List.Forall₂ (fun p m => ns.ContainsModule (components p) m) ps ms := by
  constructor
  · intro h; induction h with
    | nil => exact .nil
    | cons hm _ ih => exact .cons hm ih
  · intro h; induction h with
    | nil => exact .nil
    | cons hm _ ih => exact .cons hm ih

theorem check_group (h : ModuleGroup ns ps ms) : moduleGroup ns ps = .ok ⟨ms, h⟩ := by
  induction h with
  | nil => rfl
  | cons hm _ ih =>
    rw [moduleGroup, hm.moduleAt, ih]
    rfl

private theorem common {plan fuel t s d} (h : adaptable d.val = false) :
    actionWith plan fuel t s d = action fuel t s d.span d.val := by
  simp only [actionWith, h, Bool.false_eq_true, ↓reduceDIte, dite_eq_ite, ite_self]

private theorem missing {ns : Namespace} {p : Surface.Path}
    (bad : ∀ m, ¬ns.ContainsModule (components p) m) : ns.moduleAt (components p) = none := by
  cases ns.moduleAt (components p) with
  | none => rfl
  | some m => exact (bad _ m.property).elim

private theorem group_missing {p} (before : ModuleGroup ns ps ms) (after : List Surface.Path)
    (bad : ∀ m, ¬ns.ContainsModule (components p) m) :
    moduleGroup ns (ps ++ p :: after) = .error (unknownModule p) := by
  induction before with
  | nil => simp only [List.nil_append, moduleGroup, missing bad]
  | cons hm _ ih => rw [List.cons_append, moduleGroup, hm.moduleAt, ih]; rfl

theorem action_modules {fuel t s span a ps ms} (plan : Planner) (h : ModuleGroup s.visible ps ms) :
    actionWith plan fuel t s ⟨span, .modules a ps⟩ = .ok ⟨(s.useModules a ms, []), .modules h⟩ := by
  rw [common rfl]
  simp only [action, active, check_group h]
  rfl

theorem modules_missing {fuel t s span a ps ms p} (plan : Planner) (before : ModuleGroup s.visible ps ms)
    (after : List Surface.Path) (bad : ∀ m, ¬s.visible.ContainsModule (components p) m) :
    actionWith plan fuel t s ⟨span, .modules a (ps ++ p :: after)⟩ = .error (unknownModule p) := by
  rw [common rfl]
  simp only [action, active, group_missing before after bad]
  rfl

theorem action_alias {fuel t s span n p m} (plan : Planner) (fresh : n.val ∉ s.modules)
    (h : s.visible.ContainsModule (components p) m) :
    actionWith plan fuel t s ⟨span, .moduleAlias n p⟩ = .ok ⟨(s.putModule n.val m, []), .alias fresh h⟩ := by
  rw [common rfl]
  simp only [action, active, h.moduleAt, dite_eq_left fresh]

theorem alias_missing {fuel t s span n p} (plan : Planner) (bad : ∀ m, ¬s.visible.ContainsModule (components p) m) :
    actionWith plan fuel t s ⟨span, .moduleAlias n p⟩ = .error (unknownModule p) := by
  rw [common rfl]
  simp only [action, active, missing bad]

theorem duplicate_alias {fuel t s span n p m} (plan : Planner) (clash : n.val ∈ s.modules)
    (h : s.visible.ContainsModule (components p) m) :
    actionWith plan fuel t s ⟨span, .moduleAlias n p⟩ = reject n.span s!"duplicate module {repr n.val}" := by
  rw [common rfl]
  simp only [action, active, h.moduleAt, clash, not_true_eq_false, ↓reduceDIte]

theorem lookup_overlays {α} (get : Namespace → Option α)
    (overlay : ∀ a b, get (a.overlay b) = (get b).or (get a)) (ms : List Namespace) (e : Namespace) :
    get (ms.foldl Namespace.overlay e) = (ms.reverse.findSome? get).or (get e) := by
  induction ms generalizing e with
  | nil => rfl
  | cons m ms ih =>
    rw [List.foldl_cons, ih, overlay, List.reverse_cons, List.findSome?_append, Option.or_assoc]
    cases h : get m <;> simp [h]

private theorem fold_publish (ms : List Namespace) (s : Scope) :
    ms.foldl Scope.publish s =
      {s with visible := ms.foldl Namespace.overlay s.visible, exports := ms.foldl Namespace.overlay s.exports} := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih => rw [List.foldl_cons, ih]; rfl

theorem effects (s : Scope) (a : Surface.ModuleAction) (ms : List Namespace) :
    let r := s.useModules a ms
    r.visible = (if a matches .importOnly then s.visible else ms.foldl Namespace.overlay s.visible) ∧
    r.exports = (if a matches .includeOnly | .includeImport then ms.foldl Namespace.overlay s.exports else s.exports) ∧
    r.requests = (if a matches .openOnly | .includeOnly then s.requests else ms.map Namespace.identity ++ s.requests) ∧
    r.modules = s.modules := by
  cases a <;> simp [Scope.useModules, fold_publish]

theorem modules_iff {t s a ps u js} :
    Action t s (.modules a ps) u js ↔ ∃ ms,
      List.Forall₂ (fun p m => s.visible.ContainsModule (components p) m) ps ms ∧
      u = s.useModules a ms ∧ js = [] := by
  constructor
  · intro h; cases h with
    | install _ _ bad => cases bad
    | inactive bad => cases bad
    | modules g => exact ⟨_, group_iff.mp g, rfl, rfl⟩
  · rintro ⟨_, h, rfl, rfl⟩; exact .modules (group_iff.mpr h)

theorem alias_iff {t s n p u js} :
    Action t s (.moduleAlias n p) u js ↔ n.val ∉ s.modules ∧ ∃ m,
      s.visible.ContainsModule (components p) m ∧ u = s.putModule n.val m ∧ js = [] := by
  constructor
  · intro h; cases h with
    | install _ _ bad => cases bad
    | inactive bad => cases bad
    | «alias» fresh hm => exact ⟨fresh, _, hm, rfl, rfl⟩
  · rintro ⟨fresh, _, hm, rfl, rfl⟩; exact .alias fresh hm

theorem child_iff (hm : ns.modules.lookup x = some m) (hne : p ≠ []) :
    ns.Resolves (x :: p) k ↔ ns.values.lookup x = none ∧ m.Resolves p k := by
  constructor
  · intro h
    cases h with
    | value => contradiction
    | child hv hg hr => cases Option.some.inj (hm.symm.trans hg); exact ⟨hv, hr⟩
  · rintro ⟨hv, hr⟩; exact .child hv hm hr

theorem accessible_iff {reg : Registry} {paths : List Key} {y : String} :
    y ∈ accessible reg paths ↔ ∃ x i, [x] ∈ paths ∧ reg.lookup x = some i ∧ (y = x ∨ y ∈ i.requires) := by
  rw [accessible, List.mem_eraseDups, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hy⟩
    cases p with
    | nil => cases hy
    | cons x xs =>
      cases xs with
      | cons => cases hy
      | nil =>
        cases eq : reg.lookup x with
        | none => simp [eq] at hy
        | some i => exact ⟨x, i, hp, eq, by simpa [eq] using hy⟩
  · rintro ⟨x, i, hp, he, hy⟩
    exact ⟨[x], hp, by simpa [he] using hy⟩

theorem public_lookup (reg : Registry) (x : String) :
    (publicNames reg).modules.lookup x = (reg.lookup x).map Interface.exports := by
  induction reg with
  | nil => rfl
  | cons p reg ih =>
    obtain ⟨n, i⟩ := p
    change (((n, i.exports) :: (publicNames reg).modules).lookup x) = _
    cases he : x == n <;> simp [List.lookup, he, ih]

private theorem filtered {α : Type} (reg : List (String × α)) (keep : String → Bool) (x : String) :
    (reg.filter (fun i => keep i.1)).lookup x = if keep x then reg.lookup x else none := by
  induction reg with
  | nil => simp
  | cons p reg ih =>
    obtain ⟨n, i⟩ := p
    rw [List.filter_cons]
    by_cases h : keep n <;> simp only [h, Bool.false_eq_true, ↓reduceIte, List.lookup, ih]
    all_goals cases e : x == n
    all_goals first | rfl | simp [eq_of_beq e, h]

theorem visible (reg : Registry) (w : World) (f : Surface.File) (name x : String) :
    (fileScope reg w f name).visible.modules.lookup x =
      if x ∈ accessible reg (f.imports.map components) then (reg.lookup x).map Interface.exports else none := by
  change (publicNames (reg.filter _)).modules.lookup x = _
  rw [public_lookup, filtered]
  simp only [List.contains_iff_mem]
  split <;> rfl

variable {t : Surface.Target} {w v : World} {reg out : Registry} {fs gs : List Surface.File}

theorem keep_interface (files : Files t reg w fs out v) {x i} (found : reg.lookup x = some i) :
    out.lookup x = some i := by
  induction files with
  | nil => exact found
  | cons f _ ih =>
    have ne : x ≠ f.name := by rintro rfl; rw [f.fresh] at found; cases found
    exact ih (by simp [TypedFile.register, List.lookup, beq_eq_false_iff_ne.mpr ne, found])

theorem keep_value (files : Files t reg w fs out v) {path key} (h : (publicNames reg).Resolves path key) :
    (publicNames out).Resolves path key := by
  cases h with
  | value hv => cases hv
  | child _ hm rest =>
    rw [public_lookup] at hm
    obtain ⟨i, hi, eq⟩ := Option.map_eq_some_iff.mp hm
    exact .child rfl (by rw [public_lookup, keep_interface files hi, Option.map_some, eq]) rest

theorem append_value (a : Build t reg w fs) (b : Build t a.exports a.world gs) {path s}
    (old : Shallow.Value a path s) :
    ∃ now, Shallow.value? (a.append b) path s = some now ∧ now.key = old.key ∧
      now.symbol = b.files.extension.hom s old.symbol ∧ ∀ δ, now.apply δ = old.apply δ := by
  let now : Shallow.Value (a.append b) path s :=
    ⟨old.key, keep_value b.files old.resolves, b.files.extension.hom s old.symbol, b.files.extension.lookup old.found⟩
  exact ⟨now, now.find, rfl, rfl, fun δ =>
    congrFun (congrFun (congrFun (b.files.extension.runtimeAt_reduct a.files.extension.types_eq) s) old.symbol) δ⟩

private theorem fold_identity (ms : List Namespace) (ns : Namespace) :
    (ms.foldl Namespace.overlay ns).identity = ns.identity := by
  induction ms generalizing ns with
  | nil => rfl
  | cons _ _ ih => rw [List.foldl_cons, ih]; rfl

private theorem reserves (xs : List String) (s : Scope) :
    let u := xs.foldl Scope.reserve s
    u.modules = s.modules ∧ u.exports.identity = s.exports.identity ∧
    u.exports.modules = s.exports.modules ∧ u.requests = s.requests := by
  induction xs generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons x _ ih => exact ih (s.reserve x)

private theorem skips (xs : List String) (s : Scope) (d : Surface.DeclNode) :
    let u := s.skip d xs
    u.modules = s.modules ∧ u.exports.identity = s.exports.identity ∧
    u.exports.modules = s.exports.modules ∧ u.requests = s.requests := by
  cases d <;> exact reserves xs s

private theorem installs (s : Scope) (p : Publication) (d : Surface.DeclNode) :
    let u := s.install p d
    u.modules = s.modules ∧ u.exports.identity = s.exports.identity ∧
    u.exports.modules = s.exports.modules ∧ u.requests = s.requests := by
  unfold Scope.install
  cases p.pending <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem atomic {s d u js} (h : Action t s d u js) :
    u.exports.identity = s.exports.identity ∧
    u.modules = (moduleBinder d).toList ++ s.modules ∧ (s.modules.Nodup → u.modules.Nodup) ∧
    (includesModules d = false →
      u.exports.modules.map Prod.fst = (moduleBinder d).toList ++ s.exports.modules.map Prod.fst) := by
  cases h with
  | @install d _ p _ _ enabled =>
    have nb : moduleBinder d = none := by cases d <;> first | rfl | cases enabled
    obtain ⟨names, ident, mods, _⟩ := installs s p d
    rw [nb, names, ident, mods]
    exact ⟨rfl, rfl, id, fun _ => rfl⟩
  | @inactive d xs bad =>
    have nb : moduleBinder d = none := by cases d <;> first | rfl | cases bad
    obtain ⟨names, ident, mods, _⟩ := skips xs s d
    rw [nb]
    exact ⟨ident, names, fun hx => names.symm ▸ hx, fun _ => congrArg (List.map Prod.fst) mods⟩
  | @modules a _ ms =>
    obtain ⟨_, exports, _, names⟩ := effects s a ms
    rw [exports, names]
    cases a <;> simp [fold_identity, moduleBinder, includesModules]
  | «alias» fresh => exact ⟨rfl, rfl, fun h => List.nodup_cons.mpr ⟨fresh, h⟩, fun _ => rfl⟩
  | _ => exact ⟨rfl, rfl, id, fun _ => rfl⟩

theorem local_modules {s ds u js} (h : Layout t s ds u js) :
    let names := (ds.filterMap fun d => moduleBinder d.val).reverse
    u.exports.identity = s.exports.identity ∧ u.modules = names ++ s.modules ∧
    (s.modules.Nodup → u.modules.Nodup) ∧
    ((∀ d ∈ ds, includesModules d.val = false) →
      u.exports.modules.map Prod.fst = names ++ s.exports.modules.map Prod.fst) := by
  induction h with
  | done => exact ⟨rfl, rfl, id, fun _ => rfl⟩
  | @step s d ds _ _ _ _ act _ ih =>
    obtain ⟨ident, names, nd, keys⟩ := atomic act
    obtain ⟨eq, ns, nodup, ks⟩ := ih
    refine ⟨eq.trans ident, ?_, nodup ∘ nd, ?_⟩
    · rw [ns, names]
      cases he : moduleBinder d.val <;> simp [he]
    · intro only
      rw [ks (fun d hy => only _ (.tail _ hy)), keys (only _ (.head _))]
      cases he : moduleBinder d.val <;> simp [he]
  | @nest s span n ds tail u _ _ _ fresh _ _ _ ih =>
    obtain ⟨eq, ns, nodup, ks⟩ := ih
    refine ⟨eq, ?_, fun h => nodup (List.nodup_cons.mpr ⟨fresh, h⟩), ?_⟩
    · rw [ns]; simp only [List.filterMap_cons, moduleBinder, List.reverse_cons, List.append_assoc]; rfl
    · intro only
      rw [ks (fun d hy => only _ (.tail _ hy))]
      simp only [List.filterMap_cons, moduleBinder, List.reverse_cons, List.append_assoc]; rfl

private def countImports (ds : List Surface.Decl) : Nat := (Surface.File.mk "" "" ds).imports.length

private theorem count_cons (d : Surface.Decl) (ds : List Surface.Decl) :
    countImports (d :: ds) = countImports [d] + countImports ds := by
  simp [countImports, Surface.File.imports]

private theorem action_count {s u js span d} (a : Action t s d u js) :
    u.requests.length = s.requests.length + countImports [⟨span, d⟩] := by
  cases a with
  | @install d _ p _ _ ok =>
    have hz : countImports [⟨span, d⟩] = 0 := by cases d <;> first | rfl | cases ok
    rw [hz, (installs s p d).2.2.2, Nat.add_zero]
  | @inactive d xs bad =>
    have hz : countImports [⟨span, d⟩] = 0 := by cases d <;> first | rfl | cases bad
    rw [hz]
    exact congrArg List.length (skips xs s d).2.2.2
  | @modules a ps ms h =>
    rw [(effects s a ms).2.2.1]
    have eq : ps.length = ms.length := by induction h <;> simp_all
    cases a <;> simp [countImports, Surface.File.imports, eq, Nat.add_comm]
  | _ => rfl

private theorem layout_count {s ds u js} (h : Layout t s ds u js) :
    u.requests.length = s.requests.length + countImports ds := by
  induction h with
  | done => rfl
  | @step _ d _ _ _ _ _ a _ ih =>
    cases d
    rw [ih, count_cons, action_count a, Nat.add_assoc]
  | nest _ _ _ _ ih => exact ih

theorem requests_length {f} (a : TypedFile t reg w f v) : a.finalScope.requests.length = f.imports.length := by
  have h := layout_count a.layout
  change a.finalScope.requests.length = 0 + f.imports.length at h
  exact h.trans (Nat.zero_add _)

theorem overlay_typeSlots (ns m : Namespace) (x : String) :
    let slots := fun (u : Namespace) => (u.symbols.typeReservations.lookup x, u.typeAt [x], u.typeBindingAt [x])
    slots (ns.overlay m) =
      bif (m.symbols.typeReservations.lookup x).isSome || (m.typeAt [x]).isSome || (m.typeBindingAt [x]).isSome
      then slots m else slots ns := by
  simp only [Namespace.typeAt, Namespace.typeBindingAt, Namespace.overlay, Namespace.symbols.eq_1, List.lookup_append]
  rw [filtered _ (fun k => (m.symbols.types.lookup k).isNone && (m.symbols.typeBindings.lookup k).isNone),
      filtered _ (fun k => (m.symbols.typeBindings.lookup k).isNone && (m.symbols.typeReservations.lookup k).isNone),
      filtered _ (fun k => (m.symbols.types.lookup k).isNone && (m.symbols.typeReservations.lookup k).isNone)]
  cases m.symbols.typeReservations.lookup x <;> cases m.symbols.types.lookup x <;>
    cases m.symbols.typeBindings.lookup x <;> rfl

theorem overlay_types (ns m : Namespace) (x : String) :
    ((ns.overlay m).typeAt [x], (ns.overlay m).typeBindingAt [x]) =
      if (m.symbols.typeReservations.lookup x).isSome || (m.typeAt [x]).isSome || (m.typeBindingAt [x]).isSome
      then (m.typeAt [x], m.typeBindingAt [x]) else (ns.typeAt [x], ns.typeBindingAt [x]) := by
  have h := congrArg Prod.snd (overlay_typeSlots ns m x)
  cases e : ((m.symbols.typeReservations.lookup x).isSome || (m.typeAt [x]).isSome || (m.typeBindingAt [x]).isSome) <;>
    simpa [e] using h

theorem leave_iff (s : Scope) (x : String) (inner : Scope) (p k : Key) (hne : p ≠ []) :
    (s.leave x inner).exports.Resolves (x :: p) k ↔ s.exports.values.lookup x = none ∧ inner.exports.Resolves p k := by
  have hm : (s.leave x inner).exports.modules.lookup x = some inner.exports := by
    change (((x, inner.exports) :: s.exports.modules).lookup x) = _
    simp
  exact child_iff hm hne

end Silmaril.Logic.Lem.Elaboration.Proofs.Modules
