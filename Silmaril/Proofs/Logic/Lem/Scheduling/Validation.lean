module

public import Silmaril.Logic.Lem.Scheduling.Defs

public section
namespace Silmaril.Logic.Lem.Elaboration.Scheduling.Proofs
open Surface (File)

-- Names for the local loop bodies of validateAgainst.
private def collect (f : File) (seen : List String) : Check (ForInStep (List String)) := do
  let some name := moduleName f | reject (origin f) "invalid Lem module filename"
  if seen.contains name then reject (origin f) s!"duplicate file module {repr name}"
  return .yield (name :: seen)

private def request (names : List String) (p : Surface.Path) (_ : Unit) : Check (ForInStep Unit) := do
  unless names.contains (dependency p) do
    reject p.root.span s!"missing dependency {repr (dependency p)}"
  return .yield ()

private def requests (names : List String) (f : File) (_ : Unit) : Check (ForInStep Unit) := do
  forIn f.imports () (request names)
  return .yield ()

variable {reg : Registry} {fs : List File} {seen ns : List String}

private theorem validate_eq :
    validateAgainst reg fs = ((forIn fs (reg.map Prod.fst) collect).bind fun names =>
      forIn fs () (requests names)) := by
  change ((forIn fs (reg.map Prod.fst) collect).bind fun names =>
    (forIn fs () (requests names)).bind fun _ => .ok ()) = _
  congr 1
  funext names
  cases forIn fs () (requests names) <;> rfl

private theorem names_iff :
    forIn fs seen collect = .ok ns ↔
      none ∉ fs.map moduleName ∧ (fs.map moduleName).Nodup ∧
      (∀ x ∈ seen, some x ∉ fs.map moduleName) ∧ ns = (fs.filterMap moduleName).reverse ++ seen := by
  induction fs generalizing seen with
  | nil => simp [pure, Except.pure, eq_comm]
  | cons f fs ih =>
    rw [List.forIn_cons]
    cases hn : moduleName f with
    | none => simp [collect, hn, reject, bind, Except.bind]
    | some x =>
      by_cases h : x ∈ seen
      · simp [collect, hn, h, reject, bind, Except.bind]; grind only
      · simp [collect, hn, h, ih]; grind only

private theorem request_iff (ps : List Surface.Path) :
    forIn ps () (request ns) = .ok () ↔ ∀ p ∈ ps, dependency p ∈ ns := by
  induction ps with
  | nil => simp [pure, Except.pure]
  | cons p ps ih =>
    by_cases h : dependency p ∈ ns <;> simp [List.forIn_cons, request, h, reject, bind, Except.bind, pure, Except.pure, ih]

private theorem requests_iff :
    forIn fs () (requests ns) = .ok () ↔ ∀ f ∈ fs, ∀ x ∈ dependencies f, x ∈ ns := by
  induction fs with
  | nil => simp [pure, Except.pure]
  | cons f fs ih =>
    rw [List.forIn_cons]
    have req := request_iff (ns := ns) f.imports
    cases eq : forIn f.imports () (request ns) <;>
      simp [eq, requests, bind, Except.bind, pure, Except.pure, dependencies, ih] at * <;> grind only

theorem validate : validateAgainst reg fs = .ok () ↔ Closed (reg.map Prod.fst) fs := by
  rw [validate_eq]
  cases eq : forIn fs (reg.map Prod.fst) collect with
  | error e =>
    constructor
    · intro h; cases h
    · intro c
      have ok := names_iff.mpr ⟨c.named, c.distinct, c.fresh, rfl⟩
      rw [eq] at ok
      cases ok
  | ok ns =>
    obtain ⟨hn, hd, hf, rfl⟩ := names_iff.mp eq
    rw [Except.bind, requests_iff]
    have mem (x : String) : x ∈ (fs.filterMap moduleName).reverse ++ reg.map Prod.fst ↔
        x ∈ reg.map Prod.fst ∨ some x ∈ fs.map moduleName := by
      rw [List.mem_append, List.mem_reverse, List.mem_filterMap, List.mem_map (f := moduleName), or_comm]
    simp only [mem]
    exact ⟨fun c => ⟨hn, hd, hf, c⟩, Closed.supplied⟩

end Silmaril.Logic.Lem.Elaboration.Scheduling.Proofs
