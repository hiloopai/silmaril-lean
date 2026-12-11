module

public import Silmaril.Logic.Lem.Resolution.Modules.Lexical.Defs
public import Silmaril.Logic.Lem.Resolution.Modules.Thms

public section
namespace Silmaril.Logic.Lem.Elaboration.Lexical.Proofs
open Namespace

theorem project (ns : Namespace) :
    ns.lexical = .mk ns.identity ns.values (lexicalModules ns.modules) := by cases ns; rfl

theorem values (ns : Namespace) : ns.lexical.values = ns.values := by rw [project]; rfl

private theorem map_modules (ms : List (String × Namespace)) :
    lexicalModules ms = ms.map (fun (x, m) => (x, m.lexical)) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => cases m; simp only [lexicalModules, List.map_cons, ih]

theorem lookup (ns : Namespace) (x : String) :
    ns.lexical.modules.lookup x = (ns.modules.lookup x).map lexical := by
  rw [project]
  change (lexicalModules _).lookup x = _
  generalize ns.modules = ms
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨y, m⟩ := m
    cases e : x == y <;> simp [List.lookup, lexicalModules, e, ih]

theorem project_overlay (a b : Namespace) : (a.overlay b).lexical = a.lexical.overlay b.lexical := by
  rw [project, project a, project b]
  change mk _ _ (lexicalModules (b.modules ++ a.modules)) =
    mk _ _ (lexicalModules b.modules ++ lexicalModules a.modules)
  rw [map_modules, map_modules, map_modules, List.map_append]
  rfl

theorem project_fold (ns : Namespace) (ms : List Namespace) :
    (ms.foldl overlay ns).lexical = (ms.map lexical).foldl overlay ns.lexical := by
  induction ms generalizing ns with
  | nil => rfl
  | cons m ms ih => simp only [List.foldl_cons, List.map_cons, ih, project_overlay]

theorem contains {a p b} (h : ContainsModule a p b) :
    a.lexical.ContainsModule p b.lexical := by
  induction h with
  | here => exact .here _
  | child hm _ ih => exact .child (by rw [lookup, hm]; rfl) ih

theorem contains_iff {a p b} :
    ContainsModule (lexical a) p b ↔ ∃ m, a.ContainsModule p m ∧ m.lexical = b := by
  constructor
  · induction p generalizing a with
    | nil => intro h; cases h; exact ⟨a, .here _, rfl⟩
    | cons x xs ih =>
      intro h
      cases h with
      | child hm tail =>
        rw [lookup, Option.map_eq_some_iff] at hm
        obtain ⟨m, found, rfl⟩ := hm
        obtain ⟨n, next, eq⟩ := ih tail
        exact ⟨n, .child found next, eq⟩
  · rintro ⟨m, h, rfl⟩
    exact contains h

theorem resolves {a p k} : Resolves (lexical a) p k ↔ a.Resolves p k := by
  constructor
  · induction p generalizing a with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro h
      cases h with
      | value h => exact .value (by rwa [values] at h)
      | child hv hm next =>
        rw [lookup, Option.map_eq_some_iff] at hm
        obtain ⟨m, found, rfl⟩ := hm
        exact .child (by rwa [values] at hv) found (ih next)
  · intro h
    induction h with
    | value h => exact .value (by rwa [values])
    | child hv hm _ ih => exact .child (by rwa [values]) (by rw [lookup, hm]; rfl) ih

theorem group {a ps ms} (h : ModuleGroup a ps ms) :
    ModuleGroup a.lexical ps (ms.map lexical) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (contains h) ih

end Silmaril.Logic.Lem.Elaboration.Lexical.Proofs
