module

public import Silmaril.Logic.Lem.CrossTarget.Defs
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Thms
import Silmaril.Logic.Lem.Resolution.Thms

namespace Silmaril.Logic.Lem.CrossTarget.Proofs
open Elaboration
variable {t u : Surface.Target} {r r' : Registry} {w v : World} {xs ys : List Surface.File}
variable {a : Build t r w xs} {b : Build u r' v ys}

public theorem declared {k s} : CrossTarget.declared a k = some (.value s) ↔
    (∃ c, a.world.lookup k = some ⟨s, c⟩) ∨
      ((publicNames a.exports).unavailable k = some s ∧ a.world.lookup k = none ∧ a.world.familyAt k = none) := by
  unfold CrossTarget.declared profile
  cases h : a.world.lookup k with
  | none =>
    cases e : a.world.familyAt k <;> cases m : (publicNames a.exports).unavailable k <;> simp
  | some value =>
    rcases value with ⟨s', c⟩
    change some (Profile.value s') = _ ↔ _
    simp only [Option.some.injEq, Profile.value.injEq, Option.some_ne_none,
      false_and, and_false, or_false]
    exact ⟨fun e => by subst s; exact ⟨c, rfl⟩, fun ⟨_, eq⟩ => congrArg Sigma.fst eq⟩

public theorem undefined (ok : Availability a b) {k dst path args}
    (src : InSources xs k (.directive (.termRep dst .function path args .undefined)))
    (on : active t (.directive (.termRep dst .function path args .undefined))) :
    ∃ (sc : Scope) (n : Surface.Name) (ascii : Option String) (ty : Surface.Scheme) (sig : Signature) (ns : Namespace),
      let id := k ++ [n.val]
      sc.path = k ∧ sc.visible.Resolves (components path) id ∧
      InSources xs k (.spec n ascii ty) ∧ SpecifiesIn ns ty sig ∧
      (id, sig) ∈ a.exports.unavailable ∧
      (∀ before, Extension before a.world → before.lookup id = none ∧ before.familyAt id = none) ∧
      CrossTarget.declared b id = some (.value sig.scheme) := by
  obtain ⟨sc, n, ascii, ty, sig, ns, where_, resolved, spec, valid, _, mem⟩ := a.undefinedSource src on
  exact ⟨sc, n, ascii, ty, sig, ns, where_, resolved, spec, valid, mem, fun _ e => a.noImplementation ok.left mem e,
    (ok.schemes _ (List.mem_append_left _ mem)).2⟩

public theorem refuse {ss manual} (d : Linked ss manual) {name k sig}
    (mem : (k, sig) ∈ d.hol.development.exports.unavailable ++ d.isa.development.exports.unavailable)
    (res : (exports d.hol).Resolves name k) (sp : Surface.Span) :
    (d.require name sp).isOk = false := by
  cases e : d.require name sp with
  | error _ => rfl
  | ok s =>
    have key := s.hol.unique res
    have av := d.consistent.availability
    rcases List.mem_append.mp mem with l | r
    · obtain ⟨x, y⟩ := d.hol.development.noImplementation av.left l (.id _)
      have found := s.left
      rw [key, profile, x, y] at found
      cases found
    · obtain ⟨x, y⟩ := d.isa.development.noImplementation av.right r (.id _)
      have found := s.right
      rw [key, profile, x, y] at found
      cases found

end Silmaril.Logic.Lem.CrossTarget.Proofs
