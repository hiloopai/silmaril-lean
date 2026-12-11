module

public import Silmaril.Logic.HOL4.FromLem.Family.Model.Thms
import Silmaril.Proofs.Logic.HOL4.FromLem.Family.Compiler

@[expose] public section

/-! # From the Lem institution to HOL4 and sorted HOL families -/

namespace Silmaril.Logic.HOL4.FromLem.Family

open Lem CategoryTheory
open Silmaril.Inst (Comorphism)

variable {n d : Nat} {F G : Core.Fragment} {T : Core.TypeModel} {l : Layout n}
variable {Γ : Core.Ctx n d} {a : Core.Ty n} {Δ : List (Ty l.vocab.ops n)}

/-- At a selected offset in a shared table, check both the types and the
resolved identities of all the instances, then evaluate compositionally. -/
theorem eval_emit (b : Binding F l) (M : Core.Model F) (δ : Core.TyEnv n)
    (t : Core.Term F Γ a) (k : Nat) (fit : Segment Core.Ref.type l.table.slots k (Lem.ToHOL.refs t))
    (linked : Segment id b.refs k (Lem.ToHOL.refs t)) (v : Slots l.vocab.lib Γ Δ)
    (ρ : Core.Env δ Γ) (η : Env (l.vocab.model T δ) (Δ.map (Fam.subst l.vocab.parameters.args)))
    (vars : ∀ i, HEq ((Term.var ((v i).subst l.vocab.parameters.args)).denote (model b M δ) η) (ρ i)) :
    HEq ((emit l k t fit v).denote (model b M δ) η) (t.eval M δ ρ) :=
  Proofs.Logic.HOL4.FromLem.Family.eval_emit b M δ t k fit linked v ρ η vars

theorem sat_at (b : Binding F l) (M : Core.Model F) (δ : Core.TyEnv n)
    (t : Core.Term F Γ .bool) (k : Nat)
    (fit : Segment Core.Ref.type l.table.slots k (Lem.ToHOL.refs t))
    (linked : Segment id b.refs k (Lem.ToHOL.refs t)) :
    (room l.sig).Sat (.mk (model b M δ)) (sentenceAt l k t fit) ↔ ∀ ρ, t.eval M δ ρ = true :=
  Proofs.Logic.HOL4.FromLem.Family.sat_at b M δ t k fit linked

theorem sentence_map (V : Supply) (f : Core.Hom F G) (p : Core.Sentence F) :
    sentence V (p.map f) = family.map f (sentence V p) :=
  Proofs.Logic.HOL4.FromLem.Family.sentence_map V f p

theorem sat_iff (V : Supply) (M : Core.Interpretation F) (p : Core.Sentence F) :
    family.holds M (sentence V p) ↔ p.holds M :=
  forall_congr' fun δ => sat_at (l := automatic (V _) p.body) (Lem.ToHOL.binding p.body)
    M.terms δ p.body 0 (Segment.whole _) (fun i r h => by simpa [Lem.ToHOL.binding] using h)

/-- A concrete polymorphic link and a generated monomorphic component
give the same answer at the assignment of the named ground instance. -/
theorem named_iff {O : TypeOps} {S : Signature O} {B : Library O} {L : Link B F S}
    {M : Core.Model F} {N : Model S} (std : Standard B N.families) (agree : Agrees L M N)
    (p : Core.Sentence F) (σ : Fin p.params → Ty O 0) (V : Vocabulary p.params) :
    let l := automatic V p.body
    (room S).Sat (.mk N) (assertion L p σ) ↔
      (room l.sig).Sat (.mk (model (l := l) (Lem.ToHOL.binding p.body) M (params N.families σ)))
        (sentenceAt l 0 p.body (Segment.whole _)) :=
  (assertion_iff std agree p σ).trans (sat_at (l := automatic V p.body)
    (Lem.ToHOL.binding p.body) M _ p.body 0 (Segment.whole _)
    (fun i r h => by simpa [Lem.ToHOL.binding] using h)).symm

noncomputable def lower (V : Supply) : Comorphism Core.institution family.institution :=
  family.lower (sentence V) (sentence_map V) (sat_iff V)

theorem lower_modelExpansive (V : Supply) : (lower V).ModelExpansive :=
  family.lower_modelExpansive _ _ _

/-- One model throughout, even with unrelated parameter counts and bindings. -/
theorem entails_iff (V : Supply) (E : Set (Core.Sentence F)) (p : Core.Sentence F) :
    (Core.plain.room F).Entails E p ↔
      (family.plain.room F).Entails (sentence V '' E) (sentence V p) :=
  Comorphism.entails_iff (lower V) (lower_modelExpansive V) F E p

def sorted (l : Layout n) := kernelRoom l.vocab.ops

noncomputable def expand (l : Layout n) (N : (room l.sig).Mod) : (sorted l).Mod :=
  Discrete.mk N.as.toKernel

theorem restrict_expand (b : Binding F l) M δ :
    (kernelCorridor l.sig).mod.obj (expand l (family.induce (l := l) b M δ)) =
      family.induce (l := l) b M δ :=
  congrArg Discrete.mk (Model.restrict_toKernel _)

noncomputable def toSorted : Comorphism family.institution (family.expanded sorted expand).institution :=
  family.post sorted expand (fun l => kernelCorridor l.sig) restrict_expand

theorem composed_modelExpansive (V : Supply) : (Comorphism.comp (lower V) toSorted).ModelExpansive :=
  Comorphism.ModelExpansive.comp (lower_modelExpansive V)
    (family.post_modelExpansive sorted expand _ restrict_expand)

theorem composed_entails_iff (V : Supply) (E : Set (Core.Sentence F)) (p : Core.Sentence F) :
    let c := Comorphism.comp (lower V) toSorted
    (Core.plain.room F).Entails E p ↔
      ((family.expanded sorted expand).plain.room F).Entails (c.sen F '' E) (c.sen F p) :=
  Comorphism.entails_iff _ (composed_modelExpansive V) F E p

end Silmaril.Logic.HOL4.FromLem.Family
