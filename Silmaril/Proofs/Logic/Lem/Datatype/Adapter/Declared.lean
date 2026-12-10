module

public import Silmaril.Logic.Lem.Datatype.Adapter.Patterns
public import Silmaril.Logic.Lem.Elaboration.Thms

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Proofs
open Core Elaboration
variable {H : Header} {G : Group H} {P : Prepared} {r : Rules} {ds : List Surface.TypeDef}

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

theorem after {w : Frame} {v finish : World} {s d pub} (e : Extension v finish)
    (rule : Declaration P w s d pub v.frame) : Declaration P w s d pub finish.frame := by
  obtain ⟨hw, hv, ds, shape, a, same, h, meanings⟩ := rule
  have final : a.batch.group.Realizes finish.types := e.types_eq.symm ▸ h
  refine ⟨hw, e.types_eq.trans hv, ds, shape, a, same, final, fun i c x hx => ?_⟩
  let _ := v.types
  let f : Pattern.Includes (finish.runtimeAt e.types_eq) v.runtime := ⟨e.hom, e.runtime_reduct⟩
  exact transport (w := v.frame) (v := finish.frame) e.types_eq f
    (fun _ _ hk => e.lookup hk) (fun _ _ hk => e.family hk) (meanings i c x hx)

theorem declaredIn {D inputs} (b : DevelopmentWith r D inputs) {path}
    (owns : Governed P r ds) (src : InSources inputs path (.types ds)) : Declared P b.world path ds := by
  obtain ⟨s, span, p, key, valid, w, job, ext, _⟩ := b.adapted src rfl rfl
  obtain ⟨q, hq, certificate⟩ := job.justified
  have eq := Option.some.inj (hq.symm.trans ((job.extension.comp ext).rules_eq.symm.trans
    b.files.extension.rules_eq))
  subst q
  have rule := owns w.frame s span p job.world.frame
    (certificate.imp_right (fun ⟨cs, step, _⟩ => ⟨cs, step⟩))
  obtain ⟨_, _, ds', shape, a, pub, h, meanings⟩ := after ext rule
  cases Surface.DeclNode.types.inj shape
  exact ⟨s, key, a, pub ▸ valid, h, meanings⟩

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
