module

public import Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Source
public import Silmaril.Logic.Lem.Standard.Denotation.Thms

public section
namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Proofs
open Core Elaboration Library.Collections CrossTarget Standard.Denotation
open Development (linked)
variable {t : Surface.Target} {ss : Sources} {d : Spine t ss} {k : Key} {q : Classes.Qualified}

private theorem runtime {w : World} {D : TypeModel} (hd : w.types = D) :
    (⟨D, w.runtimeAt hd⟩ : Interpretation w.frag) = Development.runtime w := by
  cases hd; rfl

theorem denotes (s : Source d k q) (ref : Shallow.Value d.development k q.lower) (key : ref.key = k) :
    letI := d.types
    ∃ src : s.RHS,
      (∀ P C (N : (linked d.development P C).Model), HasData d.world N.val → src.Agrees N.val) ∧
      ∀ δ ds v, s.denotes src δ ds v ↔ v = Curried.uncurry δ (q.domains Ty.param) q.plain.body (ref.apply δ) ds := by
  rcases s with ⟨a, rfl, o⟩
  obtain ⟨src, ok⟩ := qualified o
  refine ⟨src, ok, ?_⟩
  have data := d.world.dataLaw (by rw [d.development.files.extension.rules_eq]; rfl)
  have law : src.Agrees (Development.runtime d.world) := ok _ _ (Development.adaptedModel _) data
  rw [← runtime d.development.files.extension.types_eq] at law
  have eq := Option.some.inj (a.lookup.symm.trans (key ▸ ref.found))
  unfold RHS.Agrees at law
  rw [eq_of_heq (Sigma.mk.inj eq).2] at law
  exact law

open Library.Collections.Sets.Iteration (bounded)
variable {p : Standard.Prepared t} {r : Rules} {inc : Component p.rules r p.types}
  {h : Hooks (some r) p.types} {b : SourceDevelopmentWith r p.types ss}

theorem closure (s : Source (.ofCombined p inc h b) (utils "down_closure") downQ)
    (c : Verified p inc b.development) (lib : Client.Schemas.Imports p b.development) :
    letI := p.types
    ∃ src : s.RHS,
      (∀ P C (N : (linked b.development P C).Model), HasData b.development.world N.val → src.Agrees N.val) ∧
      ∀ (δ : TyEnv 1) (ds : Env δ (downQ.domains Ty.param)) (v : Val δ downQ.plain.body),
        s.denotes src δ ds v ↔ ∀ R x, p.carriers.elts δ elt (v R x) =
          bounded (predecessors (edges p.carriers δ R)) (c.deps.budget δ (ds (1 : Fin 2)) R) {x} := by
  obtain ⟨src, ok, atSite⟩ := denotes s c.code.ref c.code.canonical
  refine ⟨src, ok, fun δ ds v => (atSite δ ds v).trans ?_⟩
  change v = c.code.ref.apply δ (ds (0 : Fin 2)) (ds (1 : Fin 2)) ↔ _
  constructor
  · rintro rfl R x
    exact c.exported lib δ _ _ R x
  · intro law
    funext R x
    apply (Library.Collections.Sets.Iteration.carrier p.carriers δ).injective
    exact (law R x).trans (c.exported lib δ _ _ R x).symm

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Proofs
