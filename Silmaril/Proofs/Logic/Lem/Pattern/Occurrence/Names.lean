module

public import Silmaril.Logic.Lem.Pattern.Occurrence.Names
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Resolver.Proofs
open Core
variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : Model F}
  {n : Nat} {a b : Ty n} (R : Resolver M n) (l : Locals n)

private def ids (p : Pat M a) := (p.scope []).map Prod.fst
private def names := Expression.namesWith (R.bindsName l)
private def many (ps : List Surface.Pattern) := (ps.map (names R l)).reverse.flatten
private def Good (src : Surface.Pattern) : Prop :=
  ∀ {a : Ty n} {p : Pat M a}, R.check l src a = .ok p → ids p = names R l src

private theorem both (p q : Pat M a) : ids (.both p q) = ids q ++ ids p := by
  unfold ids; rw [Pat.scope, q.scope_eq, List.map_append]

private theorem pair (p : Pat M a) (q : Pat M b) :
    ids (Pat.pair R.data p q) = ids q ++ ids p := both _ _

private theorem many_cons (p ps) : many R l (p :: ps) = many R l ps ++ names R l p := by
  simp [many]

private theorem tuple_names (s : Surface.Span) (ps : List Surface.Pattern)
    (ih : ∀ t ∈ ps, Good R l t) {p : Pat M a}
    (e : R.tuple s (ps.map (R.check l)) a = .ok p) : ids p = many R l ps := by
  induction ps generalizing a with
  | nil => simp [Resolver.tuple, Resolver.fail] at e
  | cons t ts rest =>
    cases ts with
    | nil => simpa [many] using ih t (.head _) e
    | cons u us =>
      cases a <;> simp only [List.map_cons, Resolver.tuple] at e <;> try contradiction
      rename_i a b
      cases ep : R.check l t a <;> rw [ep] at e <;> try contradiction
      cases eq : R.tuple s ((u :: us).map (R.check l)) b <;>
        simp only [List.map_cons] at eq <;> rw [eq] at e <;> cases e
      rw [pair, many_cons, ih t (.head _) ep, rest (fun v hv => ih v (.tail _ hv)) eq]

private theorem list_names (ps : List Surface.Pattern) (ih : ∀ t ∈ ps, Good R l t) {xs : List (Pat M a)}
    (e : ps.mapM (fun t => R.check l t a) = .ok xs) :
    (xs.map ids).reverse.flatten = many R l ps := by
  induction ps generalizing xs with
  | nil => cases e; rfl
  | cons t ts rest =>
    rw [List.mapM_cons] at e
    cases hp : R.check l t a <;> cases hq : ts.mapM (fun t => R.check l t a) <;>
      rw [hp,hq] at e <;> cases e
    simp [many_cons, ih t (.head _) hp, rest (fun u hu => ih u (.tail _ hu)) hq]

private theorem sequence_names (xs : List (Pat M a)) :
    ids (Pat.sequence R.data R.primitives xs) = (xs.map ids).reverse.flatten := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change ids (Pat.pair R.data p (Pat.sequence R.data R.primitives ps)) = _
    rw [pair, ih]; simp

private theorem record_names (fs : List (Surface.Path × Surface.Pattern)) (seen)
    (ih : ∀ t ∈ fs, Good R l t.2) {p : Pat M a}
    (e : R.record a seen (fs.map fun f => (f.1, R.check l f.2)) = .ok p) :
    ids p = many R l (fs.map Prod.snd) := by
  induction fs generalizing seen p with
  | nil => cases e; rfl
  | cons t ts rest =>
    simp only [List.map_cons, Resolver.record] at e
    cases hf : R.member? t.1 a <;> rw [hf] at e <;> try contradiction
    rename_i f
    by_cases mem : f.key ∈ seen <;> simp [mem, Resolver.fail] at e
    · cases e
    cases hp : R.check l t.2 f.type <;> rw [hp] at e <;> try contradiction
    cases hq : R.record a (f.key :: seen) (ts.map fun f => (f.1, R.check l f.2)) <;> rw [hq] at e <;> cases e
    rw [both, List.map_cons, many_cons, rest _ (fun v hv => ih v (.tail _ hv)) hq]
    have ht := ih _ (.head _) hp
    exact congrArg _ ht

private theorem fold_names (ps : List (Pat M a)) :
    ids (ps.foldr Pat.both .wild) = (ps.map ids).reverse.flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [both, ih]

private theorem elements_names (V : VectorFamily M n) {w : Nat} (ps : List (Pat M V.elem)) (h : ps.length = w) :
    ids (V.elements (fun i => ps.get (i.cast h.symm))) = (ps.map ids).reverse.flatten := by
  subst w
  rw [VectorFamily.elements, fold_names, List.map_ofFn]
  change (List.ofFn (ids ∘ ps.get)).reverse.flatten = _
  rw [← List.map_ofFn, show List.ofFn ps.get = ps from List.ofFn_getElem]

private theorem ok_bind {α β : Type} (x : α) (f : α → Result β) : Except.ok x >>= f = f x := rfl

private theorem vector_names (s : Surface.Span) (ps : List Surface.Pattern) (ih : ∀ t ∈ ps, Good R l t)
    {p : Pat M a} (e : R.vector s (ps.map (R.check l)) a = .ok p) : ids p = many R l ps := by
  unfold Resolver.vector at e
  cases hv : R.vector? a <;> rw [hv] at e <;> try contradiction
  rename_i v
  obtain ⟨V,w,rfl⟩ := v
  simp only [List.mapM_map, Function.comp_def] at e
  cases hs : ps.mapM (fun t => R.check l t V.elem) <;> rw [hs] at e <;> try contradiction
  simp only [ok_bind] at e
  split at e <;> cases e
  exact (elements_names _ _ ‹_›).trans (list_names R l ps ih hs)

private theorem segment_names (s : Surface.Span) (V : VectorFamily M n) (k start) (ps : List Surface.Pattern)
    (ih : ∀ t ∈ ps, Good R l t) {p : Pat M (V.ty k)}
    (e : Resolver.segments s V k start (ps.map fun t => (R.knownWidth t, R.check l t)) = .ok p) :
    ids p = many R l ps := by
  induction ps generalizing start p with
  | nil => simp only [List.map_nil, Resolver.segments] at e; split at e <;> cases e; rfl
  | cons t ts rest =>
    simp only [List.map_cons, Resolver.segments] at e
    let finish (w : Nat) : Result (Pat M (V.ty k)) := do
      if fits : start + w ≤ k then
        let p ← R.check l t (V.ty w)
        let q ← Resolver.segments s V k (start+w) (ts.map fun t => (R.knownWidth t, R.check l t))
        return .both (V.segment start w fits p) q
      else Resolver.fail s "vector segment outside the input"
    have done (w : Nat) (e : finish w = .ok p) : ids p = many R l (t :: ts) := by
      unfold finish at e
      split at e <;> try contradiction
      cases hp : R.check l t (V.ty w) <;> rw [hp] at e <;> try contradiction
      cases hq : Resolver.segments s V k (start+w) (ts.map fun t => (R.knownWidth t, R.check l t)) <;>
        rw [hq] at e <;> cases e
      rw [both, many_cons, rest _ (fun v hv => ih v (.tail _ hv)) hq]
      have ht := ih _ (.head _) hp
      exact congrArg _ ht
    split at e
    · exact done _ e
    · split at e
      · exact done _ e
      · cases e

private theorem app_names (s : Surface.Span) (id : Surface.Path) (ps : List Surface.Pattern)
    (ih : ∀ t ∈ ps, Good R l t) {p : Pat M a}
    (e : R.application l id (ps.map (R.check l)) a = .ok p) :
    ids p = names R l ⟨s,.app id ps⟩ := by
  let head := if id.rest.isEmpty && (l.lookup id.root.val).isSome then none else R.head? id
  have bare (emp : id.rest.isEmpty) :
      R.bindsName l id.root = !head.any (fun h => h.arity == 0) := by
    cases id
    cases List.isEmpty_iff.mp emp
    simp [bindsName, head]; split <;> simp_all
  unfold Resolver.application at e
  simp only [List.length_map] at e
  rw [show (if id.rest.isEmpty && (l.lookup id.root.val).isSome then none else R.head? id) = head from rfl] at e
  cases ps with
  | nil =>
    unfold names
    rw [Expression.namesWith]
    cases hh : head with
    | none =>
      simp [hh] at e
      split at e <;> cases e
      simp [ids, Pat.scope, *]
    | some h =>
      by_cases hz : h.arity = 0
      · simp [hh, hz] at e
        cases hi : h.instantiate a <;> rw [hi] at e <;> try contradiction
        rename_i c
        cases c <;> simp [Constructor.arity] at e <;> cases e
        by_cases emp : id.rest.isEmpty <;> simp [emp, bare, hh, hz, ids, Constant.pat, Pat.scope]
      · simp [hh, hz] at e
        split at e <;> cases e
        simp [ids, Pat.scope, *]
  | cons t ts =>
    cases hh : head <;> simp [hh] at e <;> try contradiction
    rename_i h
    split at e <;> try contradiction
    rename_i he
    cases hi : h.instantiate a <;> rw [hi] at e <;> try contradiction
    rename_i c
    cases c with
    | constant v => simp [Constructor.arity, he] at e; cases e
    | applied k b m v =>
      simp only [Constructor.arity] at e
      by_cases ok : k + 1 = h.arity <;> simp [ok] at e <;> try contradiction
      cases ht : R.tuple id.root.span ((t :: ts).map (R.check l)) b <;>
        simp only [List.map_cons] at ht <;> rw [ht] at e <;> cases e
      unfold names; rw [Expression.namesWith] <;> try exact List.cons_ne_nil _ _
      have namesEq := tuple_names R l _ _ ih ht
      exact namesEq

private theorem lit_names (s : Surface.Span) (v : Surface.Literal) {p : Pat M a}
    (e : R.literal s v a = .ok p) : ids p = [] := by
  unfold Resolver.literal at e
  split at e
  all_goals split at e <;> cases e; rfl

private theorem checked (src : Surface.Pattern) : Good R l src := by
  have ih (t) (_ : sizeOf t < sizeOf src) : Good R l t := checked t
  intro a p e
  rcases src with ⟨s,z⟩
  cases z with
  | app id ps =>
    rw [Resolver.check] at e
    apply app_names R l s id ps _ e
    intro u hu; apply ih; decreasing_tactic
  | wild => rw [Resolver.check] at e; cases e; simp [ids, Pat.scope, names, Expression.namesWith]
  | lit v =>
    rw [Resolver.check] at e
    unfold names; rw [Expression.namesWith]
    exact lit_names R s v e
  | paren t =>
    rw [Resolver.check] at e
    unfold names; rw [Expression.namesWith]
    exact ih t (by decreasing_tactic) e
  | typed t ty =>
    rw [Resolver.check] at e
    split at e <;> try contradiction
    split at e <;> try contradiction
    unfold names; rw [Expression.namesWith]
    exact ih t (by decreasing_tactic) e
  | alias t x =>
    rw [Resolver.check] at e
    cases hp : R.check l t a <;> rw [hp] at e <;> cases e
    unfold names; rw [Expression.namesWith]
    have hs := ih t (by decreasing_tactic) hp
    exact congrArg (x.val :: ·) hs
  | add x k =>
    unfold names; rw [Expression.namesWith]
    by_cases h : a = .nat
    · subst a; rw [Resolver.check] at e; cases e; rfl
    · rw [Resolver.check] at e <;> try assumption
      split at e
      · cases e; rfl
      · split at e
        · split at e <;> cases e <;> rfl
        · cases e
  | tuple ps =>
    rw [Resolver.check] at e
    unfold names; rw [Expression.namesWith]
    apply tuple_names R l s ps _ e
    intro u hu; apply ih; decreasing_tactic
  | vector ps =>
    rw [Resolver.check] at e
    unfold names; rw [Expression.namesWith]
    apply vector_names R l s ps _ e
    intro u hu; apply ih; decreasing_tactic
  | vectorConcat ps =>
    rw [Resolver.check] at e
    cases hv : R.vector? a <;> rw [hv] at e <;> try contradiction
    rename_i v
    obtain ⟨V,w,rfl⟩ := v
    cases hp : Resolver.segments s V w 0 (ps.map fun t => (R.knownWidth t, R.check l t)) <;>
      simp only [hp] at e <;> cases e
    unfold names; rw [Expression.namesWith]
    apply segment_names R l s V w 0 ps _ hp
    intro u hu; apply ih; decreasing_tactic
  | record fs =>
    rw [Resolver.check] at e
    have go (u) (hu : u ∈ fs) : Good R l u.2 := ih u.2 (by have := List.sizeOf_lt_of_mem hu; cases u; simp_all; omega)
    unfold names; rw [Expression.namesWith]
    simpa only [many, names, List.map_map, Function.comp_def] using record_names R l fs [] go e
  | cons t u =>
    cases a <;> simp only [Resolver.check] at e <;> try contradiction
    rename_i b
    cases hp : R.check l t b <;> cases hq : R.check l u (.list b) <;> simp only [hp,hq] at e <;> cases e
    unfold names; rw [Expression.namesWith]
    have ht := ih t (by decreasing_tactic) hp
    have hu := ih u (by decreasing_tactic) hq
    rename_i x y
    change ids (Pat.pair R.data x y) = names R l u ++ names R l t
    rw [pair, hu, ht]
  | list ps =>
    cases a <;> simp only [Resolver.check] at e <;> try contradiction
    rename_i b
    cases hp : ps.mapM (fun t => R.check l t b) <;> simp only [hp] at e <;> cases e
    unfold names; rw [Expression.namesWith, sequence_names]
    apply list_names R l ps _ hp
    intro u hu; apply ih; decreasing_tactic
termination_by sizeOf src

theorem resolve_names {src : Surface.Pattern} {v : {p : Pat M a // p.Linear}}
    (ok : R.resolve l src a = .ok v) :
    (v.val.scope []).map Prod.fst = Expression.namesWith (R.bindsName l) src := by
  unfold resolve at ok
  cases e : R.check l src a <;> rw [e] at ok <;> try contradiction
  simp only [ok_bind] at ok
  split at ok <;> cases ok
  exact checked R l src e
end Silmaril.Logic.Lem.Pattern.Resolver.Proofs
