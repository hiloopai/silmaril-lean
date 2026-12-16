module

public import Silmaril.SSA.MixedDerivations.Relation.Defs

@[expose] public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open SSA.Guarded.Ref
open scoped ProdAlg Pointwise

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {I : Interpretation 𝔸 S (State 𝔸 F)} (T : ThrModel I)
  (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸)) (app : F → Val 𝔸 → T.Fml)

/-- A specification only has to work on the single instruction, with
no logical frame, thread tokens or continuation. Fresh replies avoid
the incoming known names. This is a partial safety test; it does not
ask that an outcome exist. -/
def Fits {k : S.EOp} (sp : Spec I k) (fresh : Prop) : Prop :=
  ∀ (a : I.ty (S.esrc k)) (b : I.ty sp.G) D V p,
    supp (𝔸 := 𝔸) a ⊆ D → supp (𝔸 := 𝔸) b ⊆ D → Known D V p →
    (project p, Obs.none) ∈ liftS (sp.pre a b) →
    Held (machine f) (meaning T.sem) (clauses T f app)
      (fun x => liftS {w | w ∈ sp.post a b x ∧ (fresh → Disjoint (supp (𝔸 := 𝔸) x) D)})
      D V (Tree.thrF (I.act k a)) p Obs.none

end Silmaril.SSA.MixedDerivations
