module

public import Silmaril.Logic.Lem.Datatype.Nested.Link.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms

public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Link.Proofs
open Core Elaboration
variable {path : Key} {E : Source.Env} {d : Surface.TypeDef} {b : Declaration path E d}

theorem dimensions_inj {L K : Layout} (e : dimensions L = dimensions K) : L = K := by
  cases L with | mk m a d =>
    cases K with | mk n b f =>
      have h : m = n := by simpa [dimensions] using congrArg List.length e
      cases h
      have rows : (fun i => List.ofFn (d i)) = (fun i => List.ofFn (f i)) := List.ofFn_inj.mp e
      have sizes : a = b := funext fun i => by simpa using congrArg List.length (congrFun rows i)
      cases sizes
      have eq : d = f := funext fun i => List.ofFn_inj.mp (congrFun rows i)
      cases eq; rfl

theorem exposes (w : World) (h : b.family.Realizes w.types) (fresh : ∀ c, (w.lookup (b.key c)).isNone)
    (all : ∀ c, resolve b (b.key c) = some c) :
    Exposes (w.install (primitives b w h fresh)).frame b := by
  refine ⟨h, fun c => ⟨.inr ⟨c, rfl⟩, ?_, fun _ => rfl⟩⟩
  simp [World.frame, World.install, World.batch, primitives, names, all, Entry.map, Hom.right]

private theorem through {w v : Frame} (hd : v.types = w.types)
    (f : @Pattern.Includes w.types _ _ (v.runtimeAt hd) w.runtime)
    (vals : letI := w.types; ∀ k c, w.lookup k = some c → v.lookup k = some (c.map f.hom))
    (ok : Exposes w b) : Exposes v b := by
  cases w; cases v; cases hd
  let _ := ‹TypeModel›
  obtain ⟨h, meanings⟩ := ok
  refine ⟨h, fun c => ?_⟩
  obtain ⟨z, found, law⟩ := meanings c
  exact ⟨f.hom _ z, vals _ _ found, fun δ =>
    (congrArg (fun M : Model _ => M _ z δ) f.agrees).trans (law δ)⟩

theorem after {v u : World} (e : Extension v u) (ok : Exposes v.frame b) : Exposes u.frame b :=
  letI := v.types
  through (w := v.frame) (v := u.frame) e.types_eq ⟨e.hom, e.runtime_reduct⟩ (fun _ _ hk => e.lookup hk) ok

theorem declaredIn {S ledger t D inputs} (dev : DevelopmentWith (rules S ledger t) D inputs)
    (src : InSources inputs path (.types [d])) :
    ∃ s, s.path = path ∧ ∃ a : Formed S ledger s d,
      (publication a.val.val).valid s ∧ Exposes dev.world.frame a.val.val := by
  obtain ⟨s, span, p, key, valid, w, job, ext, _⟩ := dev.adapted src rfl rfl
  obtain ⟨d', shape, a, pub, ok⟩ := installed S ledger job
    ((job.extension.comp ext).rules_eq.symm.trans dev.files.extension.rules_eq)
  cases (List.cons.inj (Surface.DeclNode.types.inj shape)).1
  exact ⟨s, key, a, pub ▸ valid, after ext ok⟩

end Silmaril.Logic.Lem.Datatype.Nested.Link.Proofs
