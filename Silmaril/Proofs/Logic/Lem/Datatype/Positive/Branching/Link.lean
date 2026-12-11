module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Link
public import Silmaril.Logic.Lem.Elaboration.Thms

public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Proofs
open Core Elaboration
variable {C : Description} [Labels.Carriers C] [Labels.View C] {P : Prepared C} {t : Surface.Target} {s : Scope} {d : Surface.Decl} {p : Publication}

private theorem through {w v u : Frame} (hd : u.types = v.types)
    (f : @Pattern.Includes v.types _ _ (u.runtimeAt hd) v.runtime)
    (vals : letI := v.types; ∀ k c, v.lookup k = some c → u.lookup k = some (c.map f.hom))
    (ok : P.Declaration w s d p v) : P.Declaration w s d p u := by
  cases v; cases u; cases hd
  let _ := ‹TypeModel›
  obtain ⟨e, eq, ds, src, a, pub, h, exposed⟩ := ok
  refine ⟨e, eq, ds, src, a, pub, h, fun i c x hx => ?_⟩
  obtain ⟨g, found⟩ := exposed i c x hx
  exact ⟨includeThrough f g, vals _ _ found⟩

theorem after {w v u : World} (ok : P.Declaration w.frame s d p v.frame) (e : Extension v u) :
    P.Declaration w.frame s d p u.frame :=
  letI := v.types
  through (v := v.frame) (u := u.frame) e.types_eq ⟨e.hom, e.runtime_reduct⟩ (fun _ _ hk => e.lookup hk) ok

theorem typeJob {w l ds} (hr : w.rules = some (P.policy t)) (i : CheckedInstallation w s ⟨l, .types ds⟩ p) :
    P.Declaration w.frame s ⟨l, .types ds⟩ p i.world.frame := by
  obtain ⟨r, eq, ok⟩ := i.justified
  cases Option.some.inj (eq.symm.trans hr)
  rcases ok with (ok | bad) | ⟨cs, bad | ⟨_, _, _, _, _, _, impossible, _⟩, _⟩
  · exact ok
  · exact bad.elim
  · exact bad.elim
  · cases impossible

theorem declaredIn {path inputs ds} (b : DevelopmentWith (P.policy t) P.types inputs)
    (src : InSources inputs path (.types ds)) :
    ∃ s l p w, s.path = path ∧ p.valid s ∧ P.Declaration w s ⟨l, .types ds⟩ p b.world.frame := by
  obtain ⟨s, l, p, key, valid, w, job, e, _⟩ := b.adapted src rfl rfl
  have hr := (job.extension.comp e).rules_eq.symm.trans b.files.extension.rules_eq
  exact ⟨s, l, p, w.frame, key, valid, after (typeJob hr job) e⟩

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Proofs
