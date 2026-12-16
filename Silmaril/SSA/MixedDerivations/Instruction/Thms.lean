module

public import Silmaril.SSA.MixedDerivations.Instruction.Defs
public import Silmaril.SSA.MixedDerivations.Relation.Thms
import Silmaril.Proofs.SSA.MixedDerivations.Instruction

public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open SSA.Guarded.Ref
open scoped ProdAlg Pointwise

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {I : Interpretation 𝔸 S (State 𝔸 F)} (T : ThrModel I)
  (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸)) (app : F → Val 𝔸 → T.Fml)

/-- The isolated test establishes the full typed instruction rule,
including the logical frame and the fresh-result side condition. -/
theorem opAt (hb : f.RetBij) {k : S.EOp} {sp : Spec I k} {fr : Prop}
    (hsp : Fits T f app sp fr) : (relation T f app).OpAt sp fr :=
  Proofs.SSA.MixedDerivations.opAt T f app hb hsp

/-- Relabel just one typed instruction. The ghost extension leaves
its reply alone after the conversion specified by the signature map. -/
theorem mapped_act (hb : f.RetBij) (k : S.EOp) (a : I.ty (S.esrc k)) :
    Tree.relabel (ghostMap I.ty (State 𝔸 F) f) (ghostMap_retBij hb)
      (Tree.thrF (Fml := T.Fml) (I.act k a)) =
    Tree.relabel (ghostIncl 𝔸 (Atomic.asig 𝔸) I.ty (State 𝔸 F)) ghostIncl_retBij
      (SSA.Tree.node (⟨.inl (f.kind k), f.arg k a⟩ : (thrSigF 𝔸 T.Fml (Atomic.asig 𝔸)).Act)
        fun r => Tree.ret (f.ret k r)) :=
  Proofs.SSA.MixedDerivations.mapped_act T f hb k a

/-- Test an isolated instruction in Krishnaswami's atomic relation.
No ghost steps or typed continuations occur on the right. -/
theorem instruction_iff (hb : f.RetBij) (hi : f.Inj) (k : S.EOp) (a : I.ty (S.esrc k))
    (A : Post 𝔸 F T.Fml (I.ty (S.etrg k))) (D : Finset 𝔸) (V : RA.View 𝔸)
    (p : Atomic.APart 𝔸 F T.Fml) :
    Held (machine f) (meaning T.sem) (clauses T f app) A D V (Tree.thrF (I.act k a)) p Obs.none ↔
    Atomic.Protocols.ASafe (meaning T.sem) app (fun _ => resultSet A Obs.none) (fun _ => ∅) D V
      (SSA.Tree.node (⟨.inl (f.kind k), f.arg k a⟩ : (thrSigF 𝔸 T.Fml (Atomic.asig 𝔸)).Act)
        fun r => Tree.ret (f.ret k r)) p :=
  Proofs.SSA.MixedDerivations.instruction_iff T f app hb hi k a A D V p

end Silmaril.SSA.MixedDerivations
