module

public import Silmaril.SSA.MixedDerivations.Relation.Defs
public import Silmaril.SSA.MixedSafety.Stage.Thms

@[expose] public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open SSA.Guarded.Ref
open scoped ProdAlg Pointwise

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {I : Interpretation 𝔸 S (State 𝔸 F)} (T : ThrModel I)
  (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸)) (app : F → Val 𝔸 → T.Fml)

/-- The invariant reserve and frame fit the known holding in the
whole. The initial pool has no outstanding handles or locks. -/
structure Initial (D : Finset 𝔸) (V : RA.View 𝔸) (p g z : Atomic.APart 𝔸 F T.Fml) : Prop where
  known : Known D V p
  fits : ∃ x gx, Atomic.AtInv (meaning T.sem) app x z.1 ∧ Join x g gx ∧ Join p gx z
  handles : z.2.1 = FMap.empty
  locks : z.2.2.1 = FMap.empty
  support : supp (𝔸 := 𝔸) z ⊆ D

variable {X : Type} [Nominal 𝔸 X]

/-- Relabel the machine actions and erase only the thread annotations. -/
noncomputable abbrev start (hb : f.RetBij) (c : T.Tr X) :=
  St.init (Tree.forget (Tree.relabel (ghostMap I.ty (State 𝔸 F) f) (ghostMap_retBij hb) c))

/-- The actual initial pool admits the mixed world. Its memory is
the history component of the whole. Its exit post retains cells. -/
def Starts (hb : f.RetBij) (A : Post 𝔸 F T.Fml X) (D : Finset 𝔸) (V : RA.View 𝔸)
    (c : T.Tr X) (o : Obs) (g z : Atomic.APart 𝔸 F T.Fml) : Prop :=
  ∃ d, AGoodG I.ty (meaning T.sem) app (fun _ => resultSet A o) (fun _ => ∅)
    g D (start T f hb c) (Views.init V) z.1.1 d z

end Silmaril.SSA.MixedDerivations
