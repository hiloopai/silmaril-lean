module

public import Silmaril.Logic.Lem.Reconstruction.Language.Soundness
public import Silmaril.Logic.Lem.Reconstruction.Standard

/-! # Source obligations in the three induced development rooms -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration
variable {r : Rules} {D : TypeModel} {fs : List Surface.File}

/-- The destination is independent of the selection of source bodies. -/
inductive Destination where
  | hol
  | hol4 (names : HOL4.FromLem.Family.Supply)
  | isabelle

def Destination.valid (v : Destination) (d : DevelopmentWith r D fs) (q : Obligation d.world) : Prop :=
  let S := Lem.Development.adapted d
  match v with
  | .hol => (Lem.Development.hol.I.obj S).Entails ∅ (ToHOL.sentence q.sentence)
  | .hol4 V => ((Lem.Development.hol4 V).I.obj S).Entails ∅ (HOL4.FromLem.Family.sentence V q.sentence)
  | .isabelle => (Lem.Development.isabelle.I.obj S).Entails ∅ (ToIsabelle.translate q.sentence)

private theorem internal (d : DevelopmentWith r D fs) (q : Obligation d.world) :
    (Lem.Development.hol.I.obj (Lem.Development.adapted d)).Entails ∅ (ToHOL.sentence q.sentence) ↔
      q.body.sentence.holds (Lem.Development.runtime q.origin) := by
  have h := (Lem.Development.adapted_sentence d q.sentence).trans (Lem.Development.obligation_origin q)
  exact Set.image_empty _ ▸ (Lem.Development.hol_entails _ ∅ _).symm.trans h

theorem Destination.valid_iff (v : Destination) (d : DevelopmentWith r D fs) (q : Obligation d.world) :
    v.valid d q ↔ q.body.sentence.holds (Lem.Development.runtime q.origin) :=
  match v with
  | .hol => internal d q
  | .hol4 V => (obligation_targets d q).1 V
  | .isabelle => (obligation_targets d q).2

def targetStatements (d : DevelopmentWith r D fs) (v : Destination) : Statements :=
  d.obligations.map fun q => (q.key, v.valid d q)

theorem targetStatements_eq (d : DevelopmentWith r D fs) (v : Destination) :
    targetStatements d v = stated d.obligations :=
  List.map_congr_left fun q _ => congrArg (Prod.mk q.key) (propext (v.valid_iff d q))

variable {seed : Option Publication} {g u : Store} {out : Registry} {z : World}
    (x : Language.Development ⟨r.target, seed⟩ [] g out u)
    (code : Files r.target [] (World.start r D) x.order out z)

/-- The same valuations model the chosen source tree for each choice
of room. Positions, repeated labels and false obligations survive. -/
theorem Development.targets {I : Basis D} {f : Symbols g (World.start r D)} {b : Symbols u z}
    (h : History I rfl f b x.files code) (v : Destination) :
    x.Models I (f.read (World.start r D).runtime) (b.read (z.runtimeAt code.extension.types_eq))
      (targetStatements (x.lower code) v) := by
  rw [targetStatements_eq]
  exact h.models

/-- Pair with `History.append` to retain the source laws and the
bijective reduct and named goals of the prefix. -/
theorem Development.continues {exp k endWorld}
    (y : Language.Development ⟨r.target, seed⟩ out u exp k)
    (next : Files r.target out z y.order exp endWorld) :
    Lem.Development.Continues (x.lower code) ((x.append y).lower (code.append next)) :=
  Lem.Development.append_continues (x.lower code) (y.lower next)

end Silmaril.Logic.Lem.Reconstruction.Language
