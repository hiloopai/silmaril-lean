module

public import Silmaril.Logic.Lem.Reconstruction.Language.Targets
public import Silmaril.Logic.Lem.Reconstruction.Language.Sized.Mixed.Thms

/-! # Emitted families and issued histories in each induced target interpretation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Sized.Mixed
open Core Elaboration Shallow.Sized
variable {F : Fragment} {t : Surface.Target} {ss : Sources}

/-- Each sentence is on the actual final fragment. Isabelle uses
model expansion and HOL4 uses the selected naming supply. -/
def valid (v : Destination) (M : Interpretation F) (p : Sentence F) : Prop :=
  match v with
  | .hol => ToHOL.family.holds M (ToHOL.sentence p)
  | .hol4 V => HOL4.FromLem.Family.family.holds M (HOL4.FromLem.Family.sentence V p)
  | .isabelle => (ToIsabelle.translate p).holds (ToIsabelle.expand M)

theorem valid_iff (v : Destination) (M : Interpretation F) (p : Sentence F) :
    valid v M p ↔ p.holds M := by
  cases v <;> simp only [valid, ToHOL.sat_iff, HOL4.FromLem.Family.sat_iff,
    ToIsabelle.satisfaction, ToIsabelle.restrict_expand]

variable {g u : Store} {w z : World} {ns : Namespace} {kind : Surface.ClaimKind} {e : Surface.Expr}
    {s : Schema g ns kind e} {ts : s.Terms} {f : Symbols g w}

/-- Either justification of the width domain suffices. No loader or
history match is required to interpret the emitted sentences. -/
theorem emitted_iff (v : Destination) (a : s.Code ts f) (i : Extension w z) (M : Interpretation z.frag)
    (I : Inputs M.types) (laws : ∀ ν, (a ν).Realized I (M.reduct i.hom).terms) :
    (∀ ν, valid v M ((a.ground ν).map i.hom)) ↔ s.Holds ts I ((f.after i).read M.terms) :=
  (forall_congr' fun _ => valid_iff v M _).trans (a.models_iff i M I laws)

variable {b : History.Linked t ss} {k : Key} {i : Extension w b.world} {a : s.Code ts f} {q : History.Goal b.world}

/-- All admitted widths under an arbitrary final model. -/
theorem family_iff (v : Destination) (h : Matches b g s k i a.ground q) (M : Interpretation b.world.frag)
    (I : Inputs M.types) (laws : ∀ ν, (a ν).Realized I (M.reduct i.hom).terms) :
    (∀ p ∈ q.sentences b, valid v M p) ↔ s.Holds ts I ((f.after i).read M.terms) := by
  rw [h.sentences, Set.forall_mem_range]
  exact emitted_iff v a i M I laws

def targetStatements (b : History.Linked t ss) (v : Destination) : Statements :=
  b.files.goals.map fun q => (q.key, ∀ p ∈ q.sentences b, valid v (Lem.Development.runtime b.world) p)

theorem targetStatements_eq (b : History.Linked t ss) (v : Destination) :
    targetStatements b v = statements b b.files.goals :=
  List.map_congr_left fun q _ => congrArg (Prod.mk q.key)
    (propext ((forall₂_congr fun _ _ => valid_iff v _ _).trans (q.models_iff b)))

variable {I : Language.Basis b.world.types} {seed : Option Publication}
    {first : Symbols g (World.start b.policy.rules b.policy.types)} {last : Symbols u b.world}
    {trees : ChainTree ⟨t, seed⟩ [] g b.files.order b.exports u}

/-- Ordered obligations of these source trees in each induced model.
Repeated names and false claims remain in the list. -/
theorem Files.targets (h : Files b I seed last first b.files trees) (v : Destination) :
    (development b trees).Models I (first.read ((World.start b.policy.rules b.policy.types).runtimeAt
      b.files.extension.types_eq.symm)) (last.read b.world.runtime) (targetStatements b v) := by
  rw [targetStatements_eq]
  exact h.models

end Silmaril.Logic.Lem.Reconstruction.Language.Sized.Mixed
