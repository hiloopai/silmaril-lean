module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Defs
import Mathlib.Data.List.OfFn

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Proofs

open Elaboration
variable {t dst : Surface.Target} {fs : List Surface.File} {reg : Registry} {w : World}
  {kind : Surface.Component} {path : Surface.Path} {xs : List Surface.Name} {rep : Surface.TermRep}

private theorem eq_target : (t == dst) = true ↔ t = dst := by
  cases t <;> cases dst <;> simp <;> rfl

theorem termJob_iff (b : Build t reg w fs) (owner : Key) :
    (∃ s l pub, s.path = owner ∧
      Job.install s ⟨l, .directive (.termRep dst kind path xs rep)⟩ pub ∈ b.files.jobs) ↔
      InSources fs owner (.directive (.termRep dst kind path xs rep)) ∧ t = dst := by
  constructor
  · rintro ⟨s, l, pub, rfl, j⟩
    have on := b.install_origin j
    exact ⟨on.1, by simpa [active, directiveTargets, selected, eq_target] using on.2.1⟩
  · rintro ⟨src, rfl⟩
    obtain ⟨s, l, pub, eq, _, j⟩ := b.adaptedJob src (by simp [active, directiveTargets, selected, eq_target]) rfl
    exact ⟨s, l, pub, eq, j⟩

theorem instance_sound {n d : Nat} (ids : w.Identities) (x : Core.Linked w.frag n d)
    (r : Core.Ref w.frag n) {k : Key} (found : w.lookup k = some ⟨r.scheme, r.sym⟩)
    (ok : instance? ids x = some (k, List.ofFn r.args)) : x = .global r := by
  cases x <;> try {cases ok}
  case global z =>
    obtain ⟨s, c, args⟩ := r
    obtain ⟨s', c', args'⟩ := z
    obtain ⟨⟨_, lookup⟩, _, he⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨rfl, same⟩ := Prod.mk.inj he
    obtain ⟨rfl, eq⟩ := Sigma.mk.inj (Option.some.inj (lookup.symm.trans found))
    cases eq_of_heq eq
    cases List.ofFn_injective same
    rfl

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Proofs
