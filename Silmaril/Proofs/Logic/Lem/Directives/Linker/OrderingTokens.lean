module

public import Silmaril.Logic.Lem.Directives.Linker.OrderingTokens.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Thms

public section
namespace Silmaril.Logic.Lem.Directives.Linker.OrderingTokens.Proofs
open Core Elaboration

theorem linked {inputs owner dir} (P : Datatype.Adapter.Prepared)
    (b : DevelopmentWith ((rules .hol).union (P.rules .hol) rfl) P.types inputs)
    (src : InSources inputs owner (.directive dir)) (on : active .hol (.directive dir)) :
    ∃ s : Scope, s.path = owner ∧ (TypeSite .hol s (.directive dir) ∨
      ∃ (o : Ordering) (c : b.world.frag.Const sig.scheme), ValueSite .hol s (.directive dir) o ∧
        b.world.lookup (constructorKey o) = some ⟨sig.scheme, c⟩ ∧
        Realized .hol s (.directive dir) (annotateKey (constructorKey o)) b.world) := by
  obtain ⟨s, span, p, path, _, w, i, f, _⟩ := b.adapted src on rfl
  refine ⟨s, path, ?_⟩
  have e := i.extension.comp f
  have hr := e.rules_eq.symm.trans b.files.extension.rules_eq
  obtain ⟨q, policy, h⟩ := i.justified
  cases Option.some.inj (policy.symm.trans hr)
  rcases h with (direct | ⟨_, _, _, bad, _⟩) | ⟨cs, (step | bad), ok⟩
  · exact .inl direct.1
  · cases bad
  · obtain ⟨install, o, c, site, found, pub, _⟩ := step
    exact .inr ⟨o, e.hom _ c, site, e.lookup found, pub ▸ install.realized ok i.extension f⟩
  · exact bad.elim

open Datatype

theorem tagged {w : Frame} {H : Header} {G : Group H} {h : G.Realizes w.types}
    {i : H.Index} {tag : G.Tag i} {o} {c : w.frag.Const sig.scheme}
    (owner : H.modulePath = head.modulePath) (data : Datatype.Adapter.Exposes w h i tag (name o))
    (found : w.lookup (constructorKey o) = some ⟨sig.scheme, c⟩) :
    letI := w.types
    ∃ e : sig.scheme = Datatype.Adapter.scheme G i tag,
      ∀ δ xs, Curried.uncurry δ _ _ (((e ▸ body c) : Body w.frag _).value w.runtime δ) xs =
        h.make Datatype.Adapter.anchor δ i tag xs := by
  let _ := w.types
  obtain ⟨z, hz, law⟩ := data
  rw [owner] at hz
  have same := Option.some.inj (found.symm.trans hz)
  have aux (a : Scheme) (y : w.frag.Const a) (id : (⟨sig.scheme, c⟩ : Entry w.frag) = ⟨a, y⟩) :
      ∃ e : sig.scheme = a, ((e ▸ body c) : Body w.frag a).value w.runtime = w.runtime a y := by
    cases id
    exact ⟨rfl, body_value w.runtime c⟩
  obtain ⟨e, eq⟩ := aux _ z same
  exact ⟨e, fun δ xs => by rw [eq]; exact law δ xs⟩

end Silmaril.Logic.Lem.Directives.Linker.OrderingTokens.Proofs
