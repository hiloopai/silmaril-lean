module

public import Silmaril.Logic.Lem.Elaboration.Shape.Expression
public import Silmaril.Logic.Lem.Elaboration.Layout.Defs
import Silmaril.Proofs.Logic.Lem.Elaboration.Shape.Lookup

public section
namespace Silmaril.Logic.Lem.Elaboration.Shape.Proofs
open Core (Ty Ctx)
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {δ : Locals Γ} {k : Ty ps.length}

private theorem type_tuple (x y : Surface.Ty) (zs : List Surface.Ty)
    (ks : Fin (zs.length + 2) → Ty ps.length)
    (h : ∀ i, TypeIn ns ps ((x :: y :: zs).get i).val (TupleShape.lower (ks i))) :
    TypeIn ns ps (.tuple (x :: y :: zs)) (TupleShape.lower (TupleShape.tuple (List.ofFn ks))) := by
  induction zs generalizing x y with
  | nil => simpa [List.ofFn_succ, TupleShape.tuple, TupleShape.lower] using TypeIn.prod (h 0) (h 1)
  | cons z zs ih =>
    have tail := ih y z (fun i => ks i.succ) (fun i => h i.succ)
    have both := TypeIn.tuple (t := x) (h 0) tail
    simpa only [List.length_cons, List.ofFn_succ, TupleShape.lower_tuple, List.map_cons, TupleShape.nest] using both

theorem lower {t} (h : TypeOf ns ps t k) : TypeIn ns ps t (TupleShape.lower k) := by
  induction h with
  | clear ht hc => rw [(TupleShape.ordinary (TupleShape.clear_ordinary hc)).2]; exact ht
  | paren _ ih => exact .paren ih
  | list hp _ ih => exact .list hp ih
  | arrow _ _ ih ig => exact .arr ih ig
  | named _ _ hn safe sizes width _ ih =>
    rw [TupleShape.lower_named safe]
    exact .named hn sizes width ih
  | @binding _ _ _ _ key ok ks _ found args _ _ _ agree _ =>
    rw [TupleShape.lower_subst, TupleShape.Symbolic.lower_erase, key.property.2, funext agree]
    exact .binding found args ok
  | @tuple ts ks width _ ih =>
    match ts with
    | [] | [_] => simp at width
    | x :: y :: zs => exact type_tuple x y zs ks ih

theorem ascribed {t s out d jobs name env rhs b}
    (step : Action t s d out jobs) (job : Job.definition name env none rhs ∈ jobs)
    (slot : out.exports.schemeSlot name = some (some b)) :
    env = s.visible ∧ Ascribed env rhs.val b := by
  cases step with
  | install | claim => cases List.mem_singleton.mp job
  | @value ts binding x src active head fresh ok extra =>
    obtain ⟨rfl, rfl, bare, rfl⟩ := Job.definition.inj (List.mem_singleton.mp job)
    have absent : s.promisedKey x.val = none := by simp [Scope.promisedKey, ← bare]
    simp [Scope.bindKey, Scope.publish, Namespace.overlay, Namespace.schemeSlot, Namespace.symbols, absent] at slot
    cases extra with
    | none => simp at slot
    | some k =>
      have eq : k.val = b := by simpa using slot
      exact ⟨rfl, eq ▸ k.property.2⟩
  | _ => simp at job

theorem bound_key {p ts e} (table : tableType p ts) (found : ns.typeBindingAt (components p) = some e)
    (amb : ¬ TupleShape.clear k) :
    TypeOf ns ps (.app p ts) k ↔
      ∃ args, TypeArgs ns ps ts args ∧ ∃ (ok : Datatype.Source.Arg.Fits args e.params)
        (width : e.params.types.length = (slots ts).length) (ks : Fin e.params.types.length → Ty ps.length),
        ∃ f, e.HasKey f ∧ k = (f.val.erase (sizes e args ok)).subst ks ∧
        (∀ i, TypeOf ns ps ((slots ts).get (i.cast width)).val (ks i)) ∧
        (∀ i, TupleShape.lower (ks i) = actual e args ok i) := by
  constructor
  · intro h
    cases h with
    | clear _ hc => exact (amb hc).elim
    | list path _ => simp [tableType, path] at table
    | named _ missing => simp [found] at missing
    | binding ok ks _ h hs hc width keys agree =>
      cases Option.some.inj (found.symm.trans h)
      exact ⟨_, hs, ok, width, ks, _, hc, rfl, keys, agree⟩
  · rintro ⟨_, hs, ok, width, ks, _, hc, rfl, keys, agree⟩
    exact .binding ok ks table found hs hc width keys agree

theorem annotation_tuple {R : Surface.TypeNode → Ty ps.length → Prop} {ts : List Surface.Ty} (amb : ¬ TupleShape.clear k) :
    TypeLayout ns ps R (.tuple ts) k ↔
      2 ≤ ts.length ∧ ∃ ks : Fin ts.length → Ty ps.length,
        k = TupleShape.tuple (List.ofFn ks) ∧ ∀ i, TypeLayout ns ps R (ts.get i).val (ks i) := by
  constructor
  · intro h
    cases h with
    | clear _ hc => exact (amb hc).elim
    | tuple ks hn hs => exact ⟨hn, ks, rfl, hs⟩
  · rintro ⟨hn, ks, rfl, hs⟩
    exact .tuple ks hn hs

theorem expression_tuple {es : List Surface.Expr} (amb : ¬ TupleShape.clear k) :
    Grouping w ns ps ls Γ δ (.tuple es) k ↔
      2 ≤ es.length ∧ ∃ ks : Fin es.length → Ty ps.length,
        k = TupleShape.tuple (List.ofFn ks) ∧ ∀ i, Grouping w ns ps ls Γ δ (es.get i).val (ks i) := by
  constructor
  · intro h
    cases h with
    | clear hc => exact (amb hc).elim
    | tuple ks hn hs => exact ⟨hn, ks, rfl, hs⟩
  · rintro ⟨hn, ks, rfl, hs⟩
    exact .tuple ks hn hs

theorem local_key {p : Surface.Path} {i : Fin ls.length}
    (shadow : ls.finIdxOf? p.root.val = some i) (amb : ¬ TupleShape.clear k)
    (last : Datatype.Adapter.Projects.Terminal ns ls (.ident p)) :
    Grouping w ns ps ls Γ δ (.ident p) k ↔
      p.rest = [] ∧ ∃ x, δ i = some x ∧ k = x.val := by
  constructor
  · intro h
    cases h with
    | clear hc => exact (amb hc).elim
    | valuePath split _ => exact (last _ split).elim
    | localKey hl hp hx =>
      cases Option.some.inj (hl.symm.trans shadow)
      exact ⟨hp, _, hx, rfl⟩
    | globalKey _ hl _ _ _ _ | indexedKey hl _ _ => simp [shadow] at hl
  · rintro ⟨hp, x, hx, rfl⟩
    exact .localKey shadow hp hx

theorem global_key {p : Surface.Path}
    (free : ls.finIdxOf? p.root.val = none) (amb : ¬ TupleShape.clear k)
    (last : Datatype.Adapter.Projects.Terminal ns ls (.ident p))
    (ordinary : ∀ id, ¬ Datatype.Adapter.IndexedName w ns p id) :
    Grouping w ns ps ls Γ δ (.ident p) k ↔
      ∃ key entry x σ, ns.Resolves (components p) key ∧ w.lookup key = some entry ∧
        Shape.sourceScheme w ns key entry.1 = some x ∧ (∀ i, TupleShape.Valid (σ i)) ∧ k = x.val.subst σ := by
  constructor
  · intro h
    cases h with
    | clear hc => exact (amb hc).elim
    | valuePath split _ => exact (last _ split).elim
    | localKey hl _ _ => simp [free] at hl
    | indexedKey _ hk _ => exact (ordinary _ hk).elim
    | globalKey σ _ hk he hx ha => exact ⟨_, _, _, σ, hk, he, hx, ha, rfl⟩
  · rintro ⟨_, _, _, σ, hk, he, hx, ha, rfl⟩
    exact .globalKey σ free hk he hx ha

theorem global_instance {p : Surface.Path} {a} {x : TupleShape.Key a}
    (free : ls.finIdxOf? p.root.val = none) (amb : ¬ TupleShape.clear a)
    (last : Datatype.Adapter.Projects.Terminal ns ls (.ident p))
    (ordinary : ∀ id, ¬ Datatype.Adapter.IndexedName w ns p id)
    (h : Of w ns ps ls Γ δ (.ident p) x) :
    ∃ key entry f τ, ns.Resolves (components p) key ∧ w.lookup key = some entry ∧
      sourceScheme w ns key entry.1 = some f ∧ (∀ i, TupleShape.Valid (τ i)) ∧
      x.val = f.val.subst τ ∧ a = entry.1.body.subst (fun i => TupleShape.lower (τ i)) := by
  have unknown : ¬ TupleShape.clear x.val := by
    intro hc
    have eq : a = x.val := x.property.2.symm.trans (TupleShape.ordinary (TupleShape.clear_ordinary hc)).2
    exact amb (eq.symm ▸ hc)
  obtain ⟨key, entry, f, τ, hk, he, hf, ha, eq⟩ := (global_key free unknown last ordinary).mp h
  refine ⟨key, entry, f, τ, hk, he, hf, ha, eq, ?_⟩
  calc
    a = TupleShape.lower x.val := x.property.2.symm
    _ = _ := by rw [eq, TupleShape.lower_subst, f.property.2]

private theorem same_slot {i j : Fin ls.length}
    (f : (q : TupleShape.Key (Γ i)) → TupleShape.Valid q.val ∧ TupleShape.lower q.val = Γ j)
    (eq : i = j) : ((δ i).bind fun q => some ⟨q.val, f q⟩) = δ j := by
  subst i
  cases δ j <;> rfl

theorem forward_self : δ.forward (ls := ls) ls Γ = δ := by
  funext i
  simp [guard, Locals.forward]
  apply same_slot
  exact Fin.ext (by simp)

theorem forward_push (x : String) (a : Ty ps.length) :
    δ.forward (ls := ls) (x :: ls) (Γ.push a) = δ.push a none := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [guard, Locals.forward, Locals.push]; rfl
  · simp [guard, Locals.forward, Locals.push, Core.Ctx.push]
    change _ = δ j
    apply same_slot
    exact Fin.ext (by simp)

theorem promised {t s out x ascii src b} (h : Action t s (.spec x ascii src) out [])
    (hk : out.promisedKey x.val = some b) :
    ∃ env sig, (env = s.visible ∨ env = .mk [] [] []) ∧ SpecifiesIn env src sig ∧
      ∃ key : Scheme sig.scheme, TypeOf env sig.params src.body.val key.val ∧ b = ⟨sig.scheme, key⟩ := by
  cases h with
  | inactive ha => cases ha
  | spec _ _ hs shape =>
    rw [specified] at hk
    cases shape with
    | none => cases hk
    | some z => exact ⟨_, _, .inr rfl, hs, z.val, z.property, (Option.some.inj hk).symm⟩
  | scopedSpec _ _ _ hs shape =>
    rw [specified] at hk
    cases shape with
    | none => cases hk
    | some z => exact ⟨_, _, .inl rfl, hs, z.val, z.property, (Option.some.inj hk).symm⟩

theorem priority {α} (x a y b : Option α) :
    ((x <|> y.map (fun z => a.getD z)) <|> (a <|> b)) = ((x <|> a) <|> (y <|> b)) := by
  cases x <;> cases a <;> cases y <;> rfl

theorem typed {e t} (amb : ¬ TupleShape.clear k) :
    Grouping w ns ps ls Γ δ (.typed e t) k ↔
      AscribedType ns ps t k ∧ Grouping w ns ps ls Γ δ e.val k := by
  constructor
  · intro h
    cases h with
    | clear hc => exact (amb hc).elim
    | typed ht he => exact ⟨ht, he⟩
  · rintro ⟨ht, he⟩
    exact .typed ht he

theorem list {e es} (amb : ¬ TupleShape.clear k) :
    Grouping w ns ps ls Γ δ (.list (e :: es)) (.list k) ↔
      Grouping w ns ps ls Γ δ e.val k ∧ ∀ i, Grouping w ns ps ls Γ δ (es.get i).val k := by
  constructor
  · intro h
    cases h with
    | clear hc => exact (amb hc).elim
    | list he hs => exact ⟨he, hs⟩
  · rintro ⟨he, hs⟩
    exact .list he hs

theorem groupPriority {α} (g x a h y b : Option α) :
    ((g <|> h.map (fun z => (x <|> a).getD z)) <|> ((x <|> y.map (fun z => a.getD z)) <|> (a <|> b))) =
      ((g <|> (x <|> a)) <|> (h <|> (y <|> b))) := by
  rw [priority x a y b]
  exact priority g (x <|> a) h (y <|> b)

theorem installPriority {α β} (f : α → β) (k x : Option β) (a : Option α) (j y : Option β) (b : Option α) :
    (((k <|> (x <|> a.map f)) <|> j) <|>
      (((x <|> a.map f) <|> (y <|> b.map f)) <|> (a <|> b).map f)) =
    ((k <|> (x <|> a.map f)) <|> (j <|> (y <|> b.map f))) := by
  have eq : (((x <|> a.map f) <|> (y <|> b.map f)) <|> (a <|> b).map f) =
      ((x <|> a.map f) <|> (y <|> b.map f)) := by
    cases x <;> cases a <;> cases y <;> cases b <;> rfl
  rw [eq]
  cases k <;> cases x <;> cases a <;> cases j <;> rfl

end Silmaril.Logic.Lem.Elaboration.Shape.Proofs
