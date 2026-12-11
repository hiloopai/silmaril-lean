module

public import Silmaril.Logic.Lem.Reconstruction.Language.Files
public import Silmaril.Logic.Lem.Resolution.Modules.Thms
public import Silmaril.Logic.Lem.Pattern.Occurrence.Thms

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Inactive.Proofs
open Elaboration

variable {t : Surface.Target} {s z : Scope} {d : Surface.Decl} {xs : List String}

theorem decl_iff {g u} (off : active t d.val = false) (names : reservations s d.val = some xs)
    (free : xs.any s.aliases.contains = false) :
    DeclTyped t s g d z u ↔ z = s.skip d.val xs ∧ u = g := by
  constructor
  · intro h
    cases h with
    | atomic a _ hs =>
      obtain ⟨rfl, rfl⟩ := a.inactive_effect off names
      cases hs
      exact ⟨rfl, rfl⟩
    | nest => cases off
  · rintro ⟨rfl, rfl⟩
    exact .atomic (.inactive off names free) (.inactive off) (.nil _)

theorem trace_iff {ds js sites} (off : active t d.val = false) (names : reservations s d.val = some xs)
    (free : xs.any s.aliases.contains = false) :
    Elaboration.Trace t s (d :: ds) z js sites ↔
      ∃ rest, sites = (s, d) :: rest ∧ Elaboration.Trace t (s.skip d.val xs) ds z js rest := by
  have record (rest) : recordSite t s d rest = (s, d) :: rest := by simp [recordSite, recorded, off]
  constructor
  · intro h
    cases h with
    | step a more =>
      obtain ⟨rfl, rfl⟩ := a.inactive_effect off names
      exact ⟨_, record _, more⟩
    | nest => cases off
  · rintro ⟨rest, rfl, h⟩
    rw [← record]
    exact .step (xs := []) (.inactive off names free) h

private theorem reserves (s : Scope) (xs : List String) (x : String) :
    let u := xs.foldl Scope.reserve s
    u.path = s.path ∧
      u.visible.values.lookup x = (if x ∈ xs then some (s.key x) else s.visible.values.lookup x) ∧
      u.exports.values.lookup x = (if x ∈ xs then some (s.key x) else s.exports.values.lookup x) := by
  induction xs generalizing s with
  | nil => simp
  | cons y xs ih =>
    obtain ⟨hp, hv, he⟩ := ih (s.reserve y)
    refine ⟨hp, ?_, ?_⟩
    all_goals rw [List.foldl_cons]; first | rw [hv] | rw [he]
    all_goals
      by_cases e : x = y <;>
        simp [Scope.reserve, Scope.publish, Namespace.overlay, Namespace.mk, Namespace.values,
          Scope.key, List.lookup_cons, beq_eq_decide, e]

theorem lookup (s : Scope) (d : Surface.DeclNode) (xs : List String) (x : String) :
    let u := s.skip d xs
    u.visible.values.lookup x = (if x ∈ xs then some (s.key x) else s.visible.values.lookup x) ∧
    u.exports.values.lookup x = (if x ∈ xs then some (s.key x) else s.exports.values.lookup x) := by
  cases d <;> exact (reserves s xs x).2

theorem unavailable {g u x} (off : active t d.val = false) (names : reservations s d.val = some xs)
    (free : xs.any s.aliases.contains = false) (h : DeclTyped t s g d z u)
    (reserved : x ∈ xs) (absent : g.values.lookup (s.key x) = none) :
    ∀ ns ∈ [z.visible, z.exports], ¬∃ k a, ns.Resolves [x] k ∧ u.known k a := by
  obtain ⟨rfl, rfl⟩ := (decl_iff off names free).mp h
  have got := lookup s d.val xs x
  simp only [reserved, ite_true] at got
  intro ns mem ⟨k, a, resolved, known⟩
  have here : ns.values.lookup x = some (s.key x) := by
    rcases List.mem_cons.mp mem with rfl | more
    · exact got.1
    · cases List.mem_singleton.mp more; exact got.2
  cases resolved.unique (.value here)
  cases absent.symm.trans known

theorem constructor {ts rs rules x} (tag : x ∈ Indreln.Source.constructorNames rs rules) :
    let u := s.skip (.relations ts rs rules) (Indreln.Source.valueNames rs rules)
    u.visible.constructorAt [x] = some (s.key x) ∧ u.exports.constructorAt [x] = some (s.key x) := by
  let ys := Indreln.Source.valueNames rs rules
  let v := ys.foldl Scope.reserve s
  let u := s.skip (.relations ts rs rules) ys
  have got := lookup s (.relations ts rs rules) ys x
  have mem : x ∈ ys := List.mem_append_right _ tag
  simp only [mem, ite_true] at got
  have k : v.key x = s.key x := congrArg (· ++ [x]) (reserves s ys x).1
  have key : s.key x ∈ (Indreln.Source.constructorNames rs rules).map v.key :=
    k ▸ List.mem_map_of_mem tag
  have hv : s.key x ∈ u.visible.symbols.constructors := List.mem_append_left _ key
  have he : s.key x ∈ u.exports.symbols.constructors := List.mem_append_left _ key
  change u.visible.values.lookup x = _ ∧ u.exports.values.lookup x = _ at got
  change u.visible.constructorAt [x] = _ ∧ u.exports.constructorAt [x] = _
  simp [Namespace.constructorAt, got, hv, he]

private theorem nominal (s : Scope) (xs : List String) (x : String) (mem : x ∈ xs) :
    (xs.map fun y => (y, Indreln.Source.Adapter.nullary s.path y)).lookup x =
      some (Indreln.Source.Adapter.nullary s.path x) := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    by_cases eq : x = y
    · simp [eq]
    · simp [List.lookup_cons, beq_false_of_ne eq, ih ((List.mem_cons.mp mem).resolve_left eq)]

theorem witness {ts rs rules x} (mem : x ∈ Indreln.Source.witnessNames rs) :
    let u := s.skip (.relations ts rs rules) xs
    x ∈ u.typeNames ∧ ∀ ns ∈ [u.visible, u.exports],
      ns.typeAt [x] = some (Indreln.Source.Adapter.nullary s.path x) ∧
      ns.typeBindingAt [x] = none ∧ ns.symbols.typeReservations.lookup x = none := by
  let v := xs.foldl Scope.reserve s
  let e := Namespace.table [] [] []
    {types := (v.witnessTypes rs).map fun c => (c.name, c)
     constructors := (Indreln.Source.constructorNames rs rules).map v.key}
  have got : e.typeAt [x] = some (Indreln.Source.Adapter.nullary s.path x) := by
    have path : v.path = s.path := (reserves s xs x).1
    simpa [e, Scope.witnessTypes, Namespace.typeAt, Namespace.symbols, path, Function.comp_def]
      using nominal s _ x mem
  have slot (n : Namespace) :
      (n.overlay e).typeAt [x] = some (Indreln.Source.Adapter.nullary s.path x) ∧
      (n.overlay e).typeBindingAt [x] = none ∧ (n.overlay e).symbols.typeReservations.lookup x = none := by
    have h := n.overlay_typeSlots e x
    simp [got] at h
    exact ⟨h.2.1, h.2.2, h.1⟩
  refine ⟨List.mem_append_left _ mem, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨slot v.visible, slot v.exports⟩

theorem destructure {ts b pat rhs}
    (original : Pattern.Linker.lhs? s.visible (.value (.plain ts b)) = some (pat, rhs))
    (primary : (bindingRhs b).any (fun a => s.specAlias a.1.val) = false) :
    reservations s (.value (.plain ts b)) = patternReservations s.visible pat := by
  cases b with
  | mk head ann body =>
    cases head with
    | value p =>
      cases simpleHead : simple p with
      | none =>
        simp [Pattern.Linker.lhs?, Pattern.Linker.needsPattern, simpleHead] at original
        cases original.1
        simp [reservations, plainReservations, bindingRhs, simpleHead, headPattern, Pattern.Expression.localBindingWith]
      | some pair =>
        obtain ⟨x, ty⟩ := pair
        simp [Pattern.Linker.lhs?, Pattern.Linker.needsPattern, simpleHead] at original
        simp [bindingRhs, simpleHead] at primary
        obtain ⟨tag, rfl, _⟩ := original
        simp [reservations, plainReservations, bindingRhs, simpleHead, primary, Option.isSome_iff_ne_none.mp tag,
          headPattern, Pattern.Expression.localBindingWith]
    | function x ps =>
      simp [Pattern.Linker.lhs?] at original
      simp [bindingRhs] at primary
      obtain ⟨tag, rfl, _⟩ := original
      simp [reservations, plainReservations, bindingRhs, primary, Option.isSome_iff_ne_none.mp tag,
        headPattern, Pattern.Expression.localBindingWith]

open Core
theorem binders {I : TypeModel} {O : @Pattern.Observations I} {F : Fragment} {M : Model F}
    {n : Nat} {a : Ty n} (R : Pattern.Resolver M n) {pat : Surface.Pattern} {v : {p : Pattern.Pat M a // p.Linear}}
    (roles : ∀ x, R.bindsName [] x = NameRestriction.rowBinder s.visible [] x)
    (typed : R.resolve [] pat a = .ok v) (names : patternReservations s.visible pat = some xs) :
    v.val.occurrences.map Pattern.BindingAt.name = xs := by
  rw [R.occurrence_names typed, funext roles]
  unfold patternReservations at names
  dsimp only at names
  split at names
  · cases names
  · exact Option.some.inj names

end Silmaril.Logic.Lem.Reconstruction.Language.Inactive.Proofs
