module

public import Silmaril.Logic.Lem.Pattern.Linker.Defs
public import Silmaril.Logic.Lem.Elaboration.Shape.Thms
import Silmaril.Logic.Lem.Datatype.Adapter.Observation.Thms
import Silmaril.Logic.Lem.Resolution.Thms

/-! # Grouping of original pattern results -/

public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Keys.Proofs
open Core Elaboration
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {δ : Shape.Locals Γ} {rows : Expression.Rows} {src : Surface.Expr} {k : Ty ps.length}

section
variable {a b : Ty ps.length}

theorem agree_iff {n} {a : Ty n} (ks : List (Ty n)) (k : TupleShape.Key a) :
    (Shape.Demand.agree a ks).map Subtype.val = some k ↔
      k.val ∈ ks ∧ ∀ u ∈ ks, u = k.val := by
  constructor
  · intro h
    obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact v.property
  · rintro ⟨member, all⟩
    cases ks with
    | nil => simp at member
    | cons v vs =>
      have eq := all v List.mem_cons_self
      subst v
      have h : TupleShape.Valid k.val ∧ TupleShape.lower k.val = a ∧ ∀ v ∈ vs, v = k.val :=
        ⟨k.property.1, k.property.2, fun v hv => all v (List.mem_cons_of_mem _ hv)⟩
      simp only [Shape.Demand.agree, dite_eq_left h, Option.map_some]

private theorem operand_at {f fuel k} {fn : Checked w ns ps ls Γ f (.arr a b)}
    (amb : ¬ TupleShape.clear a) (h : Shape.operand fuel δ fn = some k) :
    TupleShape.lower k = a ∧ ∃ r, Shape.Grouping w ns ps ls Γ δ f (.arr k r) := by
  unfold Shape.operand at h
  simp [amb] at h
  cases he : fn.shape (Shape.read fuel) δ with
  | none => simp [he] at h
  | some x =>
    simp only [he, Option.bind_some] at h
    have lower := x.val.property.2
    have grouped : Shape.Grouping w ns ps ls Γ δ f x.val.val := x.property
    generalize x.val.val = g at *
    cases g <;> cases h
    exact ⟨(Ty.arr.inj lower).1, _, grouped⟩

private theorem checked_operand {hook : GroupExpressionHook w} {fuel f s p}
    {fn : Checked w ns ps ls Γ f.val (.arr a b)} {previous arg}
    (amb : ¬ TupleShape.clear a)
    (ok : checkArgument fuel (synthGroup w hook ns ps fuel) δ f ⟨s, .ident p⟩ fn previous = .ok arg) :
    ∃ k r, TupleShape.lower k = a ∧ Shape.Grouping w ns ps ls Γ δ (.ident p) k ∧
      Shape.Grouping w ns ps ls Γ δ f.val (.arr k r) := by
  unfold checkArgument at ok
  cases he : Shape.operand fuel δ fn with
  | some k =>
    obtain ⟨lower, r, grouped⟩ := operand_at amb he
    cases h : synthGroup w hook ns ps fuel ls Γ δ ⟨s, .ident p⟩ (some a) (some k) with
    | error e => simp [he, h, bind, Except.bind] at ok
    | ok v => exact ⟨k, r, lower, (synthGroup_expected h (fun _ => rfl)).2.2, grouped⟩
  | none =>
    simp only [he] at ok
    suffices ∃ x : Checked w ns ps ls Γ (.ident p) a, ∃ z, Shape.atOperand fuel δ fn x = some z by
      obtain ⟨_, v, _⟩ := this
      obtain ⟨u, hu, hv⟩ := v.property
      exact ⟨u.val, v.val.val, u.property.2, hu, hv⟩
    cases previous with
    | some x =>
      cases hx : Shape.atOperand fuel δ fn x with
      | none => simp [bind, Except.bind, pure, Except.pure, amb, hx, reject] at ok
      | some v => exact ⟨x, v, hx⟩
    | none =>
      cases h : (synthGroup w hook ns ps fuel ls Γ δ ⟨s, .ident p⟩ (some a) none).bind (requireType s a) with
      | error _ => rw [h] at ok; cases ok
      | ok x =>
        rw [h] at ok
        cases hx : Shape.atOperand fuel δ fn x with
        | none => simp [bind, Except.bind, amb, hx, reject] at ok
        | some v => exact ⟨x, v, hx⟩

theorem local_argument {hook : GroupExpressionHook w} {fuel f s p} {i : Fin ls.length}
    {fn : Checked w ns ps ls Γ f.val (.arr a b)} {previous arg}
    (amb : ¬ TupleShape.clear a) (bare : p.rest = []) (shadow : ls.finIdxOf? p.root.val = some i)
    (ok : checkArgument fuel (synthGroup w hook ns ps fuel) δ f ⟨s, .ident p⟩ fn previous = .ok arg) :
    ∃ k r, δ i = some k ∧ ¬ TupleShape.clear k.val ∧ TupleShape.lower k.val = a ∧
      Shape.Grouping w ns ps ls Γ δ f.val (.arr k.val r) := by
  obtain ⟨k, r, hk, hu, hf⟩ := checked_operand amb ok
  have notClear : ¬ TupleShape.clear k := by
    intro hc
    have lowered := (TupleShape.ordinary (TupleShape.clear_ordinary hc)).2
    exact amb (hk ▸ lowered.symm ▸ hc)
  obtain ⟨_, v, hv, rfl⟩ := (Shape.Grouping.local_iff shadow notClear (Datatype.Adapter.Projects.bare bare)).mp hu
  exact ⟨v, r, hv, notClear, hk, hf⟩

theorem local_call {hook : GroupExpressionHook w} {fuel s t f x} {i j : Fin ls.length}
    {fn : Checked w ns ps ls Γ (.ident ⟨f, []⟩) (.arr a b)} {previous arg}
    (amb : ¬ TupleShape.clear a) (callee : ls.finIdxOf? f.val = some i) (user : ls.finIdxOf? x.val = some j)
    (ok : checkArgument fuel (synthGroup w hook ns ps fuel) δ
      ⟨s, .ident ⟨f, []⟩⟩ ⟨t, .ident ⟨x, []⟩⟩ fn previous = .ok arg) :
    ∃ key dom r, δ i = some key ∧ δ j = some dom ∧ key.val = .arr dom.val r ∧ TupleShape.lower dom.val = a := by
  obtain ⟨d, r, hd, ha, lower, hf⟩ := local_argument amb rfl user ok
  have arr : ¬ TupleShape.clear (.arr d.val r) := by simp [TupleShape.clear, ha]
  obtain ⟨_, k, hk, eq⟩ := (Shape.Grouping.local_iff (p := ⟨f, []⟩)
    callee arr (Datatype.Adapter.Projects.bare rfl)).mp hf
  exact ⟨k, d, r, hk, hd, eq.symm, lower⟩

end

theorem imported_iff {v : World} (f : Extension w v) {name : Key} {p : Surface.Path}
    {s : Scheme} {c : w.frag.Const s} {g : Shape.Scheme s}
    (found : w.lookup name = some ⟨s, c⟩) (stored : w.inferred.lookup name = some ⟨s, g⟩)
    (free : ls.finIdxOf? p.root.val = none) (path : ns.Resolves (components p) name)
    (amb : ¬TupleShape.clear k) :
    Shape.Grouping v ns ps ls Γ δ (.ident p) k ↔
      ∃ τ : Fin s.arity → Ty ps.length, (∀ i, TupleShape.Valid (τ i)) ∧ k = g.val.subst τ := by
  have kept := (f.inferred_lookup found).trans stored
  have key : Shape.sourceScheme v ns name s = some g :=
    (Shape.sourceScheme_inferred kept ns s g).mpr rfl
  have lookup := f.lookup found
  change v.lookup name = some ⟨s, f.hom s c⟩ at lookup
  have ordinary := Datatype.Adapter.IndexedName.excluded path lookup
  rw [Shape.Grouping.global_iff free amb (Datatype.Adapter.Projects.resolved free path) ordinary]
  constructor
  · rintro ⟨id, entry, x, σ, hp, he, hx, valid, eq⟩
    cases path.unique hp
    cases Option.some.inj (lookup.symm.trans he)
    cases Option.some.inj (key.symm.trans hx)
    exact ⟨σ, valid, eq⟩
  · rintro ⟨τ, valid, eq⟩
    exact ⟨name, _, g, τ, path, lookup, key, valid, eq⟩

theorem record_iff {base fs} (amb : ¬ TupleShape.clear k) :
    Shape.Grouping w ns ps ls Γ δ (.record base fs) k ↔
      ∃ ks, Shape.Supplied w ns ps ls Γ δ base fs k ks := by
  constructor
  · intro h
    cases h with
    | clear c => exact (amb c).elim
    | record keys src sel vals => exact ⟨keys, src, fun i => ⟨sel i, vals i⟩⟩
  · rintro ⟨ks, before, fields⟩
    exact .record ks before (fun i => (fields i).1) (fun i => (fields i).2)

theorem match_iff (amb : ¬ TupleShape.clear k) :
    Shape.Grouping w ns ps ls Γ δ (.cases (some src) rows) k ↔ ∃ a ss,
      Shape.Grouping w ns ps ls Γ δ src.val a ∧ Shape.ArmScopes w ns ps ⟨ls, Γ, δ⟩ a rows ss ∧
      Shape.ArmResults w ns ps rows ss k := by
  constructor
  · intro h
    cases h with
    | clear c => exact (amb c).elim
    | matchRows h hs hb => exact ⟨_, _, h, hs, hb⟩
  · rintro ⟨a, ss, h, hs, hb⟩
    exact .matchRows h hs hb

theorem function_iff {a b : Ty ps.length} (amb : ¬ TupleShape.clear (.arr a b)) :
    Shape.Grouping w ns ps ls Γ δ (.cases none rows) (.arr a b) ↔ ∃ ss,
      Shape.ArmScopes w ns ps ⟨ls, Γ, δ⟩ a rows ss ∧ Shape.ArmResults w ns ps rows ss b := by
  constructor
  · intro h
    cases h with
    | clear c => exact (amb c).elim
    | functionRows hs hb => exact ⟨_, hs, hb⟩
  · rintro ⟨ss, hs, hb⟩
    exact .functionRows hs hb

theorem let_iff {x e} (amb : ¬ TupleShape.clear k) :
    Shape.Grouping w ns ps ls Γ δ (.letIn x e) k ↔
      Shape.Grouping w ns ps ls Γ δ (.cases (some (Shape.localRow ns x).2) [((Shape.localRow ns x).1, e)]) k := by
  refine ⟨?_, Shape.Grouping.binding⟩
  intro h
  cases h with
  | clear c => exact (amb c).elim
  | binding g => exact g

theorem parameter_iff {p qs e} (amb : ¬ TupleShape.clear k) :
    Shape.Grouping w ns ps ls Γ δ (.lambda (p :: qs) e) k ↔
      Shape.Grouping w ns ps ls Γ δ (.cases none [(p, curry qs e)]) k := by
  refine ⟨?_, Shape.Grouping.parameter⟩
  intro h
  cases h with
  | clear c => exact (amb c).elim
  | parameter g => exact g

theorem local_result {item ss} (hs : Shape.ArmScopes w ns ps ⟨ls, Γ, δ⟩ item rows ss)
    (hr : Shape.ArmResults w ns ps rows ss k) (amb : ¬ TupleShape.clear k)
    (i : Fin rows.length) {path : Surface.Path} {j : Fin ls.length} {x : TupleShape.Key (Γ j)}
    (blank : Shape.armNames w ns ls (rows.get i).1 = []) (body : (rows.get i).2.val = .ident path)
    (idx : ls.finIdxOf? path.root.val = some j) (known : δ j = some x)
    (last : Datatype.Adapter.Projects.Terminal ns ls (.ident path)) : k = x.val := by
  have hx := hs.2.2 i
  dsimp only at hx
  rw [blank] at hx
  have empty {v : Shape.DoScope ps.length}
      (h : Shape.Projected w ns ps (rows.get i).1 item [] ⟨ls, Γ, δ⟩ v) :
      v = ⟨ls, Γ, δ⟩ := by cases h; rfl
  have hb := hr i
  rw [empty hx, body] at hb
  obtain ⟨_, y, hy, he⟩ := (Shape.Grouping.local_iff idx amb last).mp hb
  exact he.trans (congrArg Subtype.val (Option.some.inj (hy.symm.trans known)))

private def Slot (w : World) (ns : Namespace) (ps : List String)
    (p : Surface.Pattern) (item : Ty ps.length) (x : String) (s : Shape.DoScope ps.length) : Prop :=
  ∃ (i : Fin s.names.length) (key : TupleShape.Key (s.ctx i)),
    s.names.finIdxOf? x = some i ∧ s.keys i = some key ∧ Projects w ns ps p (some item) x key.val

private theorem projected_slot {p item xs s t x} (h : Shape.Projected w ns ps p item xs s t)
    (before : (x ∈ xs ∧ ¬ Shape.Fresh ns s.names x) ∨ Slot w ns ps p item x s) :
    Slot w ns ps p item x t := by
  induction h with
  | nil => simpa using before
  | @fresh y ys s t free _ ih =>
    apply ih
    rcases before with ⟨mem, old⟩ | slot
    · rcases List.mem_cons.mp mem with rfl | tail
      · exact (old free).elim
      · exact .inl ⟨tail, old⟩
    · exact .inr slot
  | @cons y ys s t a valid proj _ ih =>
    apply ih
    by_cases eq : y = x
    · subst y
      right
      refine ⟨(0 : Fin (s.names.length + 1)), ⟨a, valid, rfl⟩, ?_, rfl, proj⟩
      simp [Shape.DoScope.push, List.finIdxOf?_cons]
    rcases before with ⟨mem, old⟩ | ⟨j, key, idx, known, origin⟩
    · left
      refine ⟨(List.mem_cons.mp mem).resolve_left (Ne.symm eq), fun fresh => old ?_⟩
      exact ⟨fun h => fresh.1 (List.mem_cons_of_mem _ h), fresh.2⟩
    · right
      refine ⟨j.succ, key, ?_, known, origin⟩
      simp [Shape.DoScope.push, List.finIdxOf?_cons, eq, idx]

theorem shadow_result {item ss} (hs : Shape.ArmScopes w ns ps ⟨ls, Γ, δ⟩ item rows ss)
    (hr : Shape.ArmResults w ns ps rows ss k) (amb : ¬ TupleShape.clear k)
    (i : Fin rows.length) {path : Surface.Path} (body : (rows.get i).2.val = .ident path)
    (mem : path.root.val ∈ Shape.armNames w ns ls (rows.get i).1)
    (old : ¬ Shape.Fresh ns ls path.root.val)
    (last : Datatype.Adapter.Projects.Terminal ns (ss i).names (.ident path)) :
    path.rest = [] ∧ Projects w ns ps (rows.get i).1 (some item) path.root.val k := by
  obtain ⟨j, x, idx, known, origin⟩ := projected_slot (hs.2.2 i) (.inl ⟨mem, old⟩)
  have hb := hr i
  rw [body] at hb
  obtain ⟨bare, y, hy, he⟩ := (Shape.Grouping.local_iff idx amb last).mp hb
  rw [he, Option.some.inj (hy.symm.trans known)]
  exact ⟨bare, origin⟩

theorem signed_hook {hook : GroupExpressionHook w} {fuel e hint}
    {u : Synth w ns ps ls Γ e.val}
    (ok : synthGroup w hook ns ps (fuel+1) ls Γ δ e hint (some k) = .ok u)
    (used : (hook ns ps (synthGroup w hook ns ps fuel) ls Γ δ e hint (some k)).isSome)
    (required : passesGrouping false e.val k = false) (amb : ¬ TupleShape.clear u.1) :
    ∃ key : TupleShape.Key u.1, key.val = k ∧ Shape.Of w ns ps ls Γ δ e.val key := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp used
  rw [synthGroup] at ok
  dsimp only at ok
  rw [hv] at ok
  cases v with
  | error _ => cases ok
  | ok v =>
    have h := ok
    dsimp only [bind, Except.bind, Option.isNone] at h
    cases hk : Shape.keyAt v.1 k with
    | none => simp [hk, reject] at h
    | some key =>
      cases hc : TupleShape.clear v.1 with
      | true =>
        simp [hk, hc] at h
        exact (amb ((Except.ok.inj h) ▸ hc)).elim
      | false =>
        cases hv : Shape.readExpected w ns ps ls Γ δ (fuel+1) e.val v.1 (some key) with
        | none => simp [hk, hc, hv, required, reject] at h
        | some found =>
          by_cases same : found.val.val = k
          · simp [hk, hc, hv, same] at h
            cases Except.ok.inj h
            exact ⟨found.val, same, found.property⟩
          · simp [hk, hc, hv, same, reject] at h

theorem unsigned_hook {P : Profile} {t : Surface.Target} {D : TypeModel} {r : Rules}
    (i : Component (rulesWith P t D) r D) (hr : w.rules = some r) (hd : w.types = D)
    (ev : P.Evidence w.frame) (go : RecurKeys w ns ps) (e : Surface.Expr) (hint : Option (Ty ps.length))
    {u : Synth w ns ps ls Γ e.val}
    (ok : expressionHookKeys i hr hd ev ns ps go ls Γ δ e hint none = some (.ok u)) :
    HasGrouping δ u := by
  have extract (r : Option (Check (Synth w ns ps ls Γ e.val)))
      (h : checkResult δ e none r = some (.ok u)) : HasGrouping δ u := by
    cases r with
    | none => cases h
    | some r =>
      cases r with
      | error _ => cases h
      | ok v =>
        change some ((resultGrouping δ e v).map fun _ => v) = some (.ok u) at h
        cases he : resultGrouping δ e v with
        | error _ => simp [he, Except.map] at h
        | ok p =>
          simp [he, Except.map] at h
          subst u
          exact p.down
  exact extract _ ok

private theorem ambiguous_key {a : Ty ps.length} (amb : ¬ TupleShape.clear a) (key : TupleShape.Key a) :
    ¬ TupleShape.clear key.val := by
  intro clear
  have lower := (TupleShape.ofClear key.val clear).property.2
  have eq : key.val = a := lower.symm.trans key.property.2
  exact amb (eq ▸ clear)

theorem match_rows {u : Synth w ns ps ls Γ (.cases (some src) rows)}
    (h : HasGrouping δ u) (amb : ¬ TupleShape.clear u.1) :
    ∃ k : TupleShape.Key u.1, ∃ a ss, Shape.Grouping w ns ps ls Γ δ src.val a ∧
      Shape.ArmScopes w ns ps ⟨ls, Γ, δ⟩ a rows ss ∧ Shape.ArmResults w ns ps rows ss k.val := by
  obtain ⟨k, hk⟩ := h (by simp [needsResult, amb])
  exact ⟨k, (match_iff (ambiguous_key amb k)).mp hk⟩

theorem function_rows {u : Synth w ns ps ls Γ (.cases none rows)} {a b}
    (h : HasGrouping δ u) (arrow : u.1 = .arr a b) (amb : ¬ TupleShape.clear b) :
    ∃ (x : TupleShape.Key a) (y : TupleShape.Key b), ∃ ss,
      Shape.ArmScopes w ns ps ⟨ls, Γ, δ⟩ x.val rows ss ∧ Shape.ArmResults w ns ps rows ss y.val := by
  obtain ⟨k, hk⟩ := h (by simp [needsResult, arrow, amb])
  have ka := ambiguous_key (by simp [arrow, TupleShape.clear, amb]) k
  have inv {z} (g : Shape.Grouping w ns ps ls Γ δ (.cases none rows) z) (hz : ¬ TupleShape.clear z) :
      ∃ x y ss, z = .arr x y ∧ Shape.ArmScopes w ns ps ⟨ls, Γ, δ⟩ x rows ss ∧
        Shape.ArmResults w ns ps rows ss y := by
    cases g with
    | clear c => exact (hz c).elim
    | functionRows p r => exact ⟨_, _, _, rfl, p, r⟩
  obtain ⟨x, y, ss, eq, hp, hr⟩ := inv hk ka
  have hv : TupleShape.Valid x ∧ TupleShape.Valid y := by
    simpa [eq, TupleShape.Valid, TupleShape.allowed] using k.property.1
  have he : TupleShape.lower x = a ∧ TupleShape.lower y = b := by
    simpa [eq, TupleShape.lower, arrow] using k.property.2
  exact ⟨⟨x, hv.1, he.1⟩, ⟨y, hv.2, he.2⟩, ss, hp, hr⟩

private theorem at_unique {n} {a : Ty n} {x : Shape.IndexedMember} {f g}
    (h : x.At a f) (k : x.At a g) : f = g := by
  obtain ⟨ν, ts, ha, rfl⟩ := h
  obtain ⟨μ, us, hb, rfl⟩ := k
  exact congrArg _ ((Ty.named_eq_iff ..).mp (ha.symm.trans hb)).1

theorem selector_unique {p f g} (hf : ns.HasSelector p f) (hg : ns.HasSelector p g) :
    f = g := by
  obtain ⟨k, m, h, hm, hf⟩ := hf
  obtain ⟨j, q, e, hq, hg⟩ := hg
  cases Option.some.inj (h.symm.trans e)
  cases hm.unique hq
  exact Option.some.inj (hf.symm.trans hg)

theorem selectorAt_unique {n p f g} {a : Ty n}
    (hf : ns.HasSelectorAt p a f) (hg : ns.HasSelectorAt p a g) : f = g := by
  obtain ⟨k, m, h, hm, hf⟩ := hf
  obtain ⟨j, q, e, hq, hg⟩ := hg
  cases Option.some.inj (h.symm.trans e)
  cases hm.unique hq
  rcases hf with h | ⟨h, x, hx, here⟩ <;>
    rcases hg with h' | ⟨h', y, hy, there⟩
  · exact Option.some.inj (h.symm.trans h')
  · cases h.symm.trans h'
  · cases h.symm.trans h'
  · cases Option.some.inj (hx.symm.trans hy)
    exact at_unique here there

theorem instance_at {n} {r : Surface.Path} {c : TypeCtor} {sizes : Fin c.numArity → Nat}
    {body item : Ty c.arity} {f : TupleShape.Key body} {τ : Fin c.arity → Ty n} {b : Ty n}
    (known : ns.HasSelectorAt r (.named c sizes τ) ⟨⟨c.arity, body⟩, f⟩)
    (decl : f.val = .arr (.named c sizes Ty.param) item) :
    Selects ns r (.named c sizes τ) b ↔ (∀ i, TupleShape.Valid (τ i)) ∧ b = item.subst τ := by
  have instantiate (σ : Fin c.arity → Ty n) :
      f.val.subst σ = .arr (.named c sizes σ) (item.subst σ) := by
    rw [decl, Ty.subst, Ty.subst_named]
    rfl
  constructor
  · rintro ⟨g, hg, σ, valid, eq⟩
    cases selectorAt_unique known hg
    change f.val.subst σ = .arr (.named c sizes τ) b at eq
    rw [instantiate] at eq
    obtain ⟨same, value⟩ := Ty.arr.inj eq
    have : σ = τ := ((Ty.named_eq_iff ..).mp same).2
    subst σ
    exact ⟨valid, value.symm⟩
  · rintro ⟨valid, rfl⟩
    exact ⟨_, known, τ, valid, instantiate τ⟩

theorem indexed_iff {n} {r : Surface.Path} {k : Key} {m : Namespace} {x : Shape.IndexedMember}
    (label : ns.fieldAt (components r) = some k) (scope : ns.ContainsModule (components r).dropLast m)
    (fresh : m.symbols.fieldKeys.lookup k = none) (found : m.symbols.indexedFields.lookup k = some x)
    {item : Numeric.Ty x.parent.arity x.parent.numArity}
    (decl : x.key.val = .arr (.named x.parent NumExpr.var Numeric.Ty.param) item)
    (ν : Numeric.Assignment x.parent.numArity) (τ : Fin x.parent.arity → Ty n) (b : Ty n) :
    Selects ns r (.named x.parent ν τ) b ↔
      (∀ i, TupleShape.Valid (τ i)) ∧ b = (item.erase ν).subst τ := by
  have known : ns.HasSelectorAt r (.named x.parent ν τ) (x.specialize ν) :=
    ⟨k, m, label, scope, .inr ⟨fresh, x, found, ν, τ, rfl, rfl⟩⟩
  apply instance_at (f := x.key.erase ν) known
  change x.key.val.erase ν = _
  rw [decl]
  rfl

theorem constructor_unique {n p f g} {a : Ty n}
    (hf : ConstructorScheme w ns p a f) (hg : ConstructorScheme w ns p a g) : f = g := by
  cases hf with
  | ordinary h found original =>
    cases hg with
    | ordinary h' e o =>
      cases Option.some.inj (h.symm.trans h')
      cases Option.some.inj (found.symm.trans e)
      cases Option.some.inj (original.symm.trans o)
      rfl
    | indexed h' absent _ _ _ _ _ =>
      cases Option.some.inj (h.symm.trans h')
      cases found.symm.trans absent
  | indexed h absent scope key _ _ here =>
    cases hg with
    | ordinary h' found _ =>
      cases Option.some.inj (h.symm.trans h')
      cases found.symm.trans absent
    | indexed h' _ other next _ _ there =>
      cases Option.some.inj (h.symm.trans h')
      cases scope.unique other
      cases Option.some.inj (key.symm.trans next)
      exact at_unique here there

/-- A curried arrow ending at a nominal head has one ordered domain
list, even if one of the domains is itself a function. -/
private theorem arrows_inj {n c ν} (xs ys : List (Ty n)) (τ σ : Fin c.arity → Ty n)
    (h : xs.foldr Ty.arr (.named c ν τ) = ys.foldr Ty.arr (.named c ν σ)) :
    xs = ys ∧ τ = σ := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, ((Ty.named_eq_iff ..).mp h).2⟩
    | cons _ _ => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨rfl, eq⟩ := Ty.arr.inj h
      obtain ⟨rfl, rfl⟩ := ih ys eq
      exact ⟨rfl, rfl⟩

theorem domains_indexed_iff {n} {r : Surface.Path} {x : Shape.IndexedMember}
    {items : List (Numeric.Ty x.parent.arity x.parent.numArity)}
    (decl : x.key.val = items.foldr Numeric.Ty.arr (.named x.parent NumExpr.var Numeric.Ty.param))
    (ν : Numeric.Assignment x.parent.numArity) (τ : Fin x.parent.arity → Ty n)
    (known : ConstructorScheme w ns r (.named x.parent ν τ) (x.specialize ν)) (ds : List (Ty n)) :
    Domains w ns r (.named x.parent ν τ) ds ↔
      (∀ i, TupleShape.Valid (τ i)) ∧ ds = items.map (fun a => (a.erase ν).subst τ) := by
  have instantiate (σ : Fin x.parent.arity → Ty n) :
      (x.key.val.erase ν).subst σ =
        (items.map (fun a => (a.erase ν).subst σ)).foldr Ty.arr (.named x.parent ν σ) := by
    rw [decl]
    clear decl
    induction items with
    | nil =>
      change (Ty.named x.parent ν Ty.param).subst σ = _
      rw [Ty.subst_named]
      rfl
    | cons a as ih => simp only [List.foldr_cons, List.map_cons, Numeric.Ty.erase, Ty.subst, ih]
  constructor
  · rintro ⟨f, hf, σ, valid, eq⟩
    cases constructor_unique known hf
    change (x.key.val.erase ν).subst σ = _ at eq
    have e := (instantiate σ).symm.trans eq
    obtain ⟨values, same⟩ := arrows_inj _ _ _ _ e
    subst σ
    exact ⟨valid, values.symm⟩
  · rintro ⟨valid, rfl⟩
    exact ⟨_, known, τ, valid, instantiate τ⟩

end Silmaril.Logic.Lem.Pattern.Linker.Keys.Proofs
