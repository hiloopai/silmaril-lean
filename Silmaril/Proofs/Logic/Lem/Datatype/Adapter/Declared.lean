module

public import Silmaril.Logic.Lem.Datatype.Adapter.Patterns
public import Silmaril.Logic.Lem.Datatype.Adapter.Declaration.Regular
public import Silmaril.Logic.Lem.Elaboration.Thms

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Proofs
open Core Elaboration
variable {H : Header} {G : Group H} {P : Prepared} {r : Rules} {ds : List Surface.TypeDef}

private theorem bound {path E F d} (h : Source.Declares path E d F) :
    Source.Fresh path E d ∧ ∃ entry,
      F.declared = (E.bind path d.name.val entry).declared ∧
      F.visible = (E.bind path d.name.val entry).visible := by
  cases h <;> exact ⟨by assumption, _, rfl, rfl⟩

private theorem stable {path E G ds} (h : Source.DeclaresAll path E ds G) (x : String)
    (mem : path ++ [x] ∈ E.declared) :
    G.visible.lookup (path ++ [x]) = E.visible.lookup (path ++ [x]) := by
  induction h with
  | nil => rfl
  | @cons E F G d ds hdr rest ih =>
    obtain ⟨fresh, e, names, table⟩ := bound hdr
    have ne : x ≠ d.name.val := fun eq => fresh.name (eq ▸ mem)
    rw [ih (by rw [names]; exact List.mem_cons_of_mem _ mem), table]
    cases path <;> simp [Source.Env.bind, List.lookup_cons, show (x == d.name.val) = false by simp [ne]]

private theorem splitGroup {path E G d post} (pre : List Surface.TypeDef)
    (h : Source.DeclaresAll path E (pre ++ d :: post) G) :
    ∃ F R, Source.DeclaresAll path E pre F ∧ Source.Declares path F d R ∧ Source.DeclaresAll path R post G := by
  induction pre generalizing E with
  | nil => cases h with | cons first rest => exact ⟨_, _, .nil, first, rest⟩
  | cons a as ih =>
    cases h with
    | cons first rest =>
      obtain ⟨_, _, before, current, after⟩ := ih rest
      exact ⟨_, _, .cons first before, current, after⟩

theorem abbreviation {s : Scope} (a : Assigned P s ds) {pre d post rhs}
    (pos : ds = pre ++ d :: post) (src : d.body = .abbrev rhs) :
    let p := Source.profile d.params
    let out := s.install a.pub (.types ds)
    ∃ (F : Source.Env) (t : p.Ty) (saved : Option (TupleShape.Symbolic.Key t)),
      let entry := Source.Entry.mk p t saved
      Source.DeclaresAll s.path (environment a.batch.before s.visible ds) pre F ∧
      Source.Forms F p rhs.val (.ty t) ∧ Source.Frozen F p rhs.val t saved ∧
      P.ledger.visible.lookup (s.key d.name.val) = some entry ∧
      out.visible.typeBindingAt [d.name.val] = some entry ∧
      out.exports.typeBindingAt [d.name.val] = some entry := by
  subst ds
  obtain ⟨F, R, before, one, rest⟩ := splitGroup pre a.batch.declared
  obtain ⟨t, saved, rfl, formed, frozen⟩ := one.abbreviation src
  obtain ⟨entry, kept, lookup, visible, exports⟩ := a.binding d (by simp)
  have eq := stable rest d.name.val (by simp [Source.Env.bind])
  change a.batch.scope.visible.lookup (s.key d.name.val) = _ at eq
  rw [lookup] at eq
  have held : entry = ⟨_, t, saved⟩ := by
    cases hp : s.path <;> simpa [Source.Env.bind, List.lookup_cons, hp] using eq
  subst entry
  exact ⟨_, t, saved, before, formed, frozen, kept, visible, exports⟩

theorem regular {P : Prepared} {v : World} {ds} {S : Schema}
    (src : Declared P v S.header.modulePath ds)
    (names : (Source.inductives ds).map (·.name.val) = S.header.names)
    (same : UniqueAt P S) :
    ∃ h : S.group.Realizes v.types,
      ∀ i c x, (S.group.body i).constructorName c = some x → Exports v.frame h i c x := by
  obtain ⟨s, path, a, _, meaning⟩ := src
  cases a with
  | nested a =>
    exact (same.2.2 _ a.allocated (a.path.trans path) (a.members.trans names)).elim
  | indexed a =>
    exact (same.2.1 _ a.allocated (by rw [← a.same]; exact path) (by rw [← a.same]; exact names)).elim
  | regular a =>
    obtain ⟨h, hc⟩ := meaning
    have eq : schema a.batch = S := a.same.trans (same.1 _ a.allocated
      (by rw [← a.same]; exact path) (by rw [← a.same]; exact names))
    rw [← eq]
    exact ⟨h, hc⟩

private theorem transport {w v : Frame} (hd : v.types = w.types)
    (f : @Pattern.Includes w.types _ _ (v.runtimeAt hd) w.runtime)
    (vals : letI := w.types; ∀ k c, w.lookup k = some c → v.lookup k = some (c.map f.hom))
    (fams : letI := w.types; ∀ k c, w.familyAt k = some c → v.familyAt k = some (c.map f.hom))
    {h : G.Realizes w.types} {i : H.Index} {c : G.Tag i} {x : String}
    (ok : Exports w h i c x) : Exports v (hd.symm ▸ h) i c x := by
  cases w; cases v; cases hd
  unfold Exports at *
  split at ok <;> simp_all only [↓reduceIte]
  · obtain ⟨z, found, law⟩ := ok
    let _ := ‹TypeModel›
    refine ⟨f.hom _ z, vals _ _ found, fun δ xs => ?_⟩
    exact (congrArg (fun M : Model _ => Curried.uncurry δ _ _ (M _ z δ) xs) f.agrees).trans (law δ xs)
  · obtain ⟨g, found⟩ := ok
    let _ := ‹TypeModel›
    exact ⟨includeThrough f g, fams _ _ found⟩

private theorem mixedTransport {w v : Frame} (hd : v.types = w.types)
    (f : @Pattern.Includes w.types _ _ (v.runtimeAt hd) w.runtime)
    (vals : letI := w.types; ∀ k c, w.lookup k = some c → v.lookup k = some (c.map f.hom))
    (fams : letI := w.types; ∀ k c, w.familyAt k = some c → v.familyAt k = some (c.map f.hom))
    {heads : H.Index → TypeCtor} {L : Indexed.Labels G heads} {h : L.Realizes w.types}
    {i : H.Index} {c : G.Tag i} {x : String} (ok : Mixed.Exports w h i c x) :
    Mixed.Exports v (hd.symm ▸ h) i c x := by
  cases w; cases v; cases hd
  let _ := ‹TypeModel›
  obtain ⟨g, found⟩ := ok
  refine ⟨includeThrough f g, ?_⟩
  split at found <;> simp_all only [↓reduceIte]
  · exact vals _ _ found
  · exact fams _ _ found

theorem after {w : Frame} {v finish : World} {s d pub} (e : Extension v finish)
    (rule : Declaration P w s d pub v.frame) : Declaration P w s d pub finish.frame := by
  obtain ⟨hw, hv, ds, shape, a, same, semantics⟩ := rule
  refine ⟨hw, e.types_eq.trans hv, ds, shape, a, same, ?_⟩
  let _ := v.types
  let f : Pattern.Includes (finish.runtimeAt e.types_eq) v.runtime := ⟨e.hom, e.runtime_reduct⟩
  cases a with
  | regular a =>
    obtain ⟨h, meanings⟩ := semantics
    have types : v.frame.types = finish.frame.types := e.types_eq.symm
    exact ⟨types ▸ h, fun i c x hx =>
      transport (w := v.frame) (v := finish.frame) e.types_eq f
        (fun _ _ hk => e.lookup hk) (fun _ _ hk => e.family hk) (meanings i c x hx)⟩
  | nested a => exact Nested.Link.Exposes.after semantics e
  | indexed a =>
    obtain ⟨h, meanings⟩ := semantics
    have types : v.frame.types = finish.frame.types := e.types_eq.symm
    exact ⟨types ▸ h, fun i c x hx =>
      mixedTransport (w := v.frame) (v := finish.frame) e.types_eq f
        (fun _ _ hk => e.lookup hk) (fun _ _ hk => e.family hk) (meanings i c x hx)⟩

theorem declaredIn {D inputs} (b : DevelopmentWith r D inputs) {path}
    (owns : Governed P r ds) (src : InSources inputs path (.types ds)) : Declared P b.world path ds := by
  obtain ⟨s, span, p, key, valid, w, job, ext, _⟩ := b.adapted src rfl rfl
  obtain ⟨q, hq, certificate⟩ := job.justified
  have eq := Option.some.inj (hq.symm.trans ((job.extension.comp ext).rules_eq.symm.trans
    b.files.extension.rules_eq))
  subst q
  have rule := owns w.frame s span p job.world.frame
    (certificate.imp_right (fun ⟨cs, step, _⟩ => ⟨cs, step⟩))
  obtain ⟨_, _, ds', shape, a, pub, meanings⟩ := after ext rule
  cases Surface.DeclNode.types.inj shape
  exact ⟨s, key, a, pub ▸ valid, meanings⟩

theorem governed_union {q : Rules} (l : Governed P r ds) (h : Governed P q ds)
    (eq : r.target = q.target) : Governed P (r.union q eq) ds := by
  rintro w s span p v ((hl | hr) | ⟨cs, hl | hr⟩)
  · exact l _ _ _ _ _ (.inl hl)
  · exact h _ _ _ _ _ (.inl hr)
  · exact l _ _ _ _ _ (.inr ⟨cs, hl⟩)
  · exact h _ _ _ _ _ (.inr ⟨cs, hr⟩)

theorem pattern_governed (profile : Pattern.Linker.Profile) (t : Surface.Target) (D : TypeModel) :
    Governed P (Pattern.Linker.rulesWith profile t D) ds := by
  rintro _ _ _ _ _ (bad | ⟨_, _, _, _, _, _, _, eq, _⟩)
  · exact bad.elim
  · cases eq

end Silmaril.Logic.Lem.Datatype.Adapter.Proofs
