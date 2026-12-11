module

public import Silmaril.Logic.Lem.Datatype.Nested.Mutual.Linked
public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Whole
public import Silmaril.Logic.Lem.Development.Source.Thms
public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.Shallow.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Nested.Mutual.Whole

/-! # Recovering the constructor and both target observations after linking -/

public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Mutual
open Core Positive.Branching
variable {H : Header} {G : Group H} {L : Labels G nested} {v : Elaboration.Frame}

theorem linked_iff (h : L.Realizes v.types)
    (all : ∀ i c, ∃ x, (G.body i).constructorName c = some x ∧ L.Exports v h i c x)
    (δ : TyEnv H.params) (P : Predicate v.types Adapter.anchor δ) :
    LinkedClosed h δ P ↔ ∀ e x, P e x := Proofs.linked_iff h all δ P

theorem installed {P : Prepared nested} {w s d p} (ok : P.Declaration w s d p v) :
    ∃ h : P.schema.labels.Realizes v.types,
      ∀ i c, ∃ x, (P.schema.group.body i).constructorName c = some x ∧
        P.schema.labels.Exports v h i c x := Proofs.installed ok

open Reconstruction.Whole
variable {C : Description} [Labels.Carriers C] [Labels.View C] {P : Prepared C}
  {t : Surface.Target} {fs} (dev : Elaboration.DevelopmentWith (P.policy t) P.types fs)

theorem observation (x : BatchTree (P.source t) t fs (Reconstruction.eraseBuild dev))
    (ok : x.Matches (P.alignment t)) {k} (a : Shallow.NamedClaim dev k) (b : Bool) (run : a.claim.run = b) :
    let S := Development.adapted dev
    ∃ u ∈ goals dev x ok, u.claim = a.claim.obligation ∧
      (u.Holds (Development.runtime u.claim.origin) (Prepared.direct dev u) ↔ b = true) ∧
      (∀ V, ((Development.hol4 V).I.obj S).Entails ∅ (HOL4.FromLem.Family.sentence V u.claim.sentence) ↔ b = true) ∧
      ((Development.isabelle.I.obj S).Entails ∅ (ToIsabelle.translate u.claim.sentence) ↔ b = true) :=
  Proofs.observation dev x ok a b run

end Silmaril.Logic.Lem.Datatype.Nested.Mutual
