module

public import Silmaril.Logic.Lem.Resolution.Modules.Lexical.Defs
public import Silmaril.Logic.Lem.Resolution.Modules.Thms
import Silmaril.Proofs.Logic.Lem.Resolution.Modules.Lexical.Projection

public section
namespace Silmaril.Logic.Lem.Elaboration.Lexical.Proofs

private def Adds (s u : Scope) (vs : Bindings) : Prop :=
  u.path = s.path ∧ u.requests = s.requests ∧
  u.visible.lexical = s.visible.lexical.overlay (.mk [] vs []) ∧
  u.exports.lexical = s.exports.lexical.overlay (.mk [] vs [])

private theorem added (a : Namespace) (vs : Bindings) (sym : Symbols) :
    (a.overlay (.table [] vs [] sym)).lexical = a.lexical.overlay (.mk [] vs []) := by
  rw [project_overlay]; rfl

private theorem combined (a : Namespace) (vs ws : Bindings) :
    ((a.lexical.overlay (.mk [] vs [])).overlay (.mk [] ws [])) =
      a.lexical.overlay (.mk [] (ws ++ vs) []) := by
  rw [project]
  change Namespace.mk _ (ws ++ (vs ++ a.values)) _ = Namespace.mk _ ((ws ++ vs) ++ a.values) _
  rw [List.append_assoc]; rfl

private theorem Adds.trans {s u v xs ys} (h : Adds s u xs) (g : Adds u v ys) : Adds s v (ys ++ xs) := by
  refine ⟨g.1.trans h.1, g.2.1.trans h.2.1, ?_, ?_⟩
  · rw [g.2.2.1, h.2.2.1, combined]
  · rw [g.2.2.2, h.2.2.2, combined]

private theorem reserve (s : Scope) (xs : List String) :
    Adds s (xs.foldl Scope.reserve s) (xs.reverse.map fun x => (x, s.key x)) := by
  induction xs generalizing s with
  | nil =>
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> rw [List.foldl_nil, project] <;> rfl
  | cons x xs ih =>
    have h : Adds s (s.reserve x) [(x, s.key x)] := ⟨rfl, rfl, added .., added ..⟩
    rw [List.reverse_cons, List.map_append]
    exact h.trans (ih _)

private theorem skips (s : Scope) (d : Surface.DeclNode) (xs : List String) :
    Adds s (s.skip d xs) (xs.reverse.map fun x => (x, s.key x)) := by
  have h := reserve s xs
  cases d <;> try exact h
  exact h.trans (ys := []) ⟨rfl, rfl, added .., added ..⟩

private theorem append_values (a : Namespace) (vs : Bindings) (sym : Symbols) :
    (a.overlay (.table [] vs [] sym)).values = vs ++ a.values := rfl

theorem install (s : Scope) (p : Publication) (d : Surface.DeclNode) :
    let e := Namespace.mk [] (published s.path d p) []
    (s.install p d).requests = s.requests ∧
    (s.install p d).visible.lexical = s.visible.lexical.overlay e ∧
    (s.install p d).exports.lexical = s.exports.lexical.overlay e := by
  unfold published Scope.install
  cases p.pending <;>
    simp only [Scope.specify, Scope.advance, Scope.publish, Scope.key, added, combined,
      append_values, show (Namespace.mk s.path [] []).values = [] from rfl, List.append_nil, true_and]

private theorem put (s : Scope) (x : String) (m : Namespace) :
    let e := Namespace.mk [] [] [(x, m.lexical)]
    (s.putModule x m).visible.lexical = s.visible.lexical.overlay e ∧
    (s.putModule x m).exports.lexical = s.exports.lexical.overlay e := by
  simp only [Scope.putModule, Scope.advance, Scope.publish, project_overlay]
  exact ⟨rfl, rfl⟩

private theorem id_map (ms : List Namespace) :
    (ms.map Namespace.lexical).map Namespace.identity = ms.map Namespace.identity := by
  rw [List.map_map]
  apply List.map_congr_left
  intro m _
  cases m; rfl

private theorem binding {C s u v d ds vs} (a : adaptable d.val = true)
    (c : C s.path d.val vs) (h : Projects C u ds v) (adds : Adds s u vs) :
    Projects C s (d :: ds) v := by
  obtain ⟨es, rs, b, e, r⟩ := h
  rw [adds.1, adds.2.2.1] at b
  rw [adds.2.2.2] at e
  rw [adds.2.1] at r
  exact ⟨_, rs, .binding a c b, e, r⟩

private theorem inactive_binding {t s d xs} (off : active t d = false) (r : reservations s d = some xs) :
    adaptable d = true := by
  cases d <;> first | rfl | cases off | cases r

private theorem use_path (s : Scope) (a : Surface.ModuleAction) (ms : List Namespace) :
    (s.useModules a ms).path = s.path := by
  have h : (ms.foldl Scope.publish s).path = s.path := by
    induction ms generalizing s with
    | nil => rfl
    | cons m ms ih => exact ih (s.publish m)
  cases a <;> first | rfl | exact h

private theorem step {t s span d u v xs ds jobs sites} (a : Action t s d u xs)
    (sub : xs ⊆ jobs) (record : active t d = false → ∀ as ∈ sites, (s, ⟨span, d⟩) ∈ as)
    (h : Projects (Offered t jobs sites) u ds v) :
    Projects (Offered t jobs sites) s (⟨span, d⟩ :: ds) v := by
  cases a with
  | @install d l p _ _ allow =>
    exact binding allow (.install (sub (List.mem_singleton_self _))) h ⟨rfl, install s p d⟩
  | scopedSpec | spec =>
    exact binding rfl (.ordinary rfl .spec) h ⟨rfl, rfl, added .., added ..⟩
  | value on rhs =>
    exact binding rfl (.ordinary on (.value rhs)) h ⟨rfl, rfl, added .., added ..⟩
  | inactive off res =>
    exact binding (inactive_binding off res) (.inactive off res (record off)) h (skips s _ _)
  | claim | inactiveClaim =>
    obtain ⟨es, rs, b, e, r⟩ := h
    exact ⟨es, rs, .claim b, e, r⟩
  | @«alias» x _ m _ found =>
    obtain ⟨es, rs, b, e, r⟩ := h
    rw [(put s x.val m).1] at b
    rw [(put s x.val m).2] at e
    exact ⟨_, rs, .alias (contains found) b, e, r⟩
  | @modules a ps ms g =>
    obtain ⟨es, rs, b, e, r⟩ := h
    obtain ⟨vis, exp, req, _⟩ := s.useModules_effects a ms
    rw [use_path, vis] at b
    rw [exp] at e
    rw [req] at r
    refine ⟨_, _, .modules (ds := ds) (es := es) (rs := rs) (group g) ?_, ?_, ?_⟩
    · cases a <;> simpa [project_fold] using b
    · cases a <;> simpa [project_fold, List.foldl_append] using e
    · rw [id_map]
      cases a <;> simpa [List.append_assoc] using r

private theorem projects {t s ds u js jobs recordedSites sites} (h : Trace t s ds u js recordedSites)
    (sub : js ⊆ jobs) (within : ∀ as ∈ sites, recordedSites ⊆ as) :
    Projects (Offered t jobs sites) s ds u := by
  induction h with
  | done => exact ⟨[], [], .done, rfl, rfl⟩
  | @step s d _ _ _ xs ys ss a _ ih =>
    obtain ⟨span, d⟩ := d
    apply step a (fun _ hj => sub (List.mem_append_left ys hj))
    · intro off as ha
      apply within as ha
      simp [recordSite, recorded, off]
    · apply ih (fun _ hj => sub (List.mem_append_right xs hj))
      intro as ha i hi
      apply within as ha
      unfold recordSite
      split <;> simp [hi]
  | @nest s span x body ds inner out xs ys left right _ _ ih tail =>
    obtain ⟨bs, br, child, pub, _⟩ := ih (fun _ hj => sub (List.mem_append_left ys hj))
      (fun as ha _ hi => within as ha (List.mem_append_left right hi))
    obtain ⟨es, rs, b, e, r⟩ := tail (fun _ hj => sub (List.mem_append_right xs hj))
      (fun as ha _ hi => within as ha (List.mem_append_right left hi))
    simp only [Scope.leave, (put s x.val inner.exports).1, (put s x.val inner.exports).2, pub] at b e
    exact ⟨_, rs, .nest child b, e, r⟩

theorem trace {t s ds u js sites} (h : Trace t s ds u js sites) :
    Projects (Offered t js (some sites)) s ds u :=
  projects h (fun _ hj => hj) (by simp)

theorem has_trace {t s ds u js} (h : Layout t s ds u js) : ∃ sites, Trace t s ds u js sites := by
  induction h with
  | done => exact ⟨_, .done⟩
  | step a _ ih => obtain ⟨_, ih⟩ := ih; exact ⟨_, .step a ih⟩
  | nest _ _ _ ih tail =>
    obtain ⟨_, ih⟩ := ih
    obtain ⟨_, tail⟩ := tail
    exact ⟨_, .nest ih tail⟩

theorem layout {t s ds u js} (h : Layout t s ds u js) :
    Projects (Offered t js none) s ds u := by
  obtain ⟨_, g⟩ := has_trace h
  exact projects g (fun _ hj => hj) (by simp)

end Silmaril.Logic.Lem.Elaboration.Lexical.Proofs
