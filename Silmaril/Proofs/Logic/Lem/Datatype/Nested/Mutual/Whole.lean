module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Whole
public import Silmaril.Logic.Lem.Development.Source.Thms
public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.Shallow.Defs
public import Silmaril.Logic.Lem.Datatype.Nested.Mutual.Linked

public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Mutual.Proofs
open Core Positive.Branching
variable {H : Header} {G : Group H} {L : Labels G nested} {v : Elaboration.Frame}

theorem linked_iff (h : L.Realizes v.types)
    (all : ∀ i c, ∃ x, (G.body i).constructorName c = some x ∧ L.Exports v h i c x)
    (δ : TyEnv H.params) (P : Predicate v.types Adapter.anchor δ) :
    LinkedClosed h δ P ↔ ∀ e x, P e x := by
  constructor
  · intro hh
    apply (induction_iff h Adapter.anchor δ P).mp
    refine ⟨hh.1, fun i σ c xs ih => ?_⟩
    obtain ⟨_, _, f, _, step⟩ := hh.2 i c
    exact runtime_make f i c _ xs ▸ step σ xs ih
  · intro truth
    refine ⟨fun k => truth (.var k), fun i c => ?_⟩
    obtain ⟨x, hx, f, hf⟩ := all i c
    exact ⟨x, hx, f, hf, fun σ _ _ => truth (.app i σ) _⟩

theorem installed {P : Prepared nested} {w s d p} (ok : P.Declaration w s d p v) :
    ∃ h : P.schema.labels.Realizes v.types,
      ∀ i c, ∃ x, (P.schema.group.body i).constructorName c = some x ∧
        P.schema.labels.Exports v h i c x := by
  obtain ⟨_, _, ds, _, a, _, h, exposed⟩ := ok
  have names : ∀ i c, ∃ x, (P.schema.group.body i).constructorName c = some x := by
    rw [← a.property.1]
    exact fun i c => named (a.val.bodies i) c
  refine ⟨h, fun i c => ?_⟩
  obtain ⟨x, eq⟩ := names i c
  exact ⟨x, eq, exposed i c x eq⟩

open Reconstruction.Whole
variable {C : Description} [Labels.Carriers C] [Labels.View C] {P : Prepared C}
  {t : Surface.Target} {fs} (dev : Elaboration.DevelopmentWith (P.policy t) P.types fs)

theorem observation (x : BatchTree (P.source t) t fs (Reconstruction.eraseBuild dev))
    (ok : x.Matches (P.alignment t)) {k} (a : Shallow.NamedClaim dev k) (b : Bool) (run : a.claim.run = b) :
    let S := Development.adapted dev
    ∃ u ∈ goals dev x ok, u.claim = a.claim.obligation ∧
      (u.Holds (Development.runtime u.claim.origin) (Prepared.direct dev u) ↔ b = true) ∧
      (∀ V, ((Development.hol4 V).I.obj S).Entails ∅ (HOL4.FromLem.Family.sentence V u.claim.sentence) ↔ b = true) ∧
      ((Development.isabelle.I.obj S).Entails ∅ (ToIsabelle.translate u.claim.sentence) ↔ b = true) := by
  have mem := dev.obligation_mem (List.mem_of_find?_eq_some a.found)
  rw [← goals_eq dev x ok] at mem
  obtain ⟨u, hu, eq⟩ := List.mem_map.mp mem
  have truth : u.Holds (Development.runtime u.claim.origin) (Prepared.direct dev u) ↔ b = true := by
    rw [← u.origin_iff _ _ (Prepared.realized dev u), ← Development.obligation_origin, eq,
      Development.concrete_iff, run]
  obtain ⟨hl, isa⟩ := u.targets dev _ (Prepared.realized dev u)
  exact ⟨u, hu, eq, truth, fun V => (hl V).trans truth, isa.trans truth⟩

end Silmaril.Logic.Lem.Datatype.Nested.Mutual.Proofs
