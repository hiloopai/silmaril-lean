module

public import Silmaril.SSA.MixedDerivations.Instruction.Defs
public import Silmaril.SSA.MixedDerivations.Relation.Thms

public section
namespace Silmaril.Proofs.SSA.MixedDerivations
open Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg Pointwise

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {I : Ref.ModelD16 𝔸 S (State 𝔸 F)} (T : Ref.ThrModelD16 I)
  (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸)) (app : F → Val 𝔸 → T.Fml)

/-- The isolated test establishes the full typed instruction rule,
including the logical frame and the fresh-result side condition. -/
theorem opAt (hb : f.RetBij) {k : S.EOp} {sp : Ref.SpecD16 I k} {fr : Prop}
    (hsp : Fits T f app sp fr) : (relation T f app).OpAt sp fr := by
  rintro Γ l A v e R γ d hd h ⟨V, p, o⟩ hp D hD hk
  let a := I.val v γ
  let b := I.val e γ
  let B : Post 𝔸 F T.Fml (I.ty (S.etrg k)) := fun x =>
    liftS {w | w ∈ sp.post a b x ∧ (fr → Disjoint (supp (𝔸 := 𝔸) x) D)}
  have hs : Held (machine f) (meaning T.sem) (clauses T f app)
      (fun x => star (B x) (R.sat γ)) D V (Tree.thrF (I.act k a)) p o := by
    apply held_frame (machine_grows f hb) (P := liftS (sp.pre a b)) _ hp hk
    intro q t hq hK
    have ht : t = Obs.none := hq.2.2
    subst t
    exact hsp a b D V q ((Ref.supp_valD16 v γ).trans hD) ((Ref.supp_valD16 e γ).trans hD) hK hq
  refine held_bind (clauses_names T f app) hd hD hk hs ?_
  rintro x U q t D' hsub hx hK ⟨w, r, ⟨⟨hw, hf⟩, hz⟩, hr, hj⟩
  apply h x (fun hfr => (hf hfr).mono_right hD) (U, q, t) ⟨w, r, ⟨hw, hz⟩, hr, hj⟩ D' _ hK
  rw [Ref.supp_consD16 (A := S.etrg k) γ x]
  exact Finset.union_subset (hD.trans hsub) hx

/-- Relabel just one typed instruction. The ghost extension leaves
its reply alone after the conversion specified by the signature map. -/
theorem mapped_act (hb : f.RetBij) (k : S.EOp) (a : I.ty (S.esrc k)) :
    Tree.relabel (ghostMap I.ty (State 𝔸 F) f) (ghostMap_retBij hb)
      (Tree.thrF (Fml := T.Fml) (I.act k a)) =
    Tree.relabel (ghostIncl 𝔸 (Atomic.asig 𝔸) I.ty (State 𝔸 F)) ghostIncl_retBij
      (SSA.Tree.node (⟨.inl (f.kind k), f.arg k a⟩ : (thrSigF 𝔸 T.Fml (Atomic.asig 𝔸)).Act)
        fun r => Tree.ret (f.ret k r)) := by
  change Tree.relabel _ _ (Tree.thrF (SSA.Tree.node (⟨.inl k, a⟩ : I.sig.Act) Tree.ret)) = _
  erw [Tree.thrF_node_mk, Tree.relabel_act, Tree.relabel_act]
  congr 1
  funext b
  erw [Tree.thrF_ret, Tree.relabel_ret, Tree.relabel_ret]
  rfl

/-- Test an isolated instruction in Krishnaswami's atomic relation.
No ghost steps or typed continuations occur on the right. -/
theorem instruction_iff (hb : f.RetBij) (hi : f.Inj) (k : S.EOp) (a : I.ty (S.esrc k))
    (A : Post 𝔸 F T.Fml (I.ty (S.etrg k))) (D : Finset 𝔸) (V : RA.View 𝔸)
    (p : Atomic.APart 𝔸 F T.Fml) :
    Held (machine f) (meaning T.sem) (clauses T f app) A D V (Tree.thrF (I.act k a)) p Obs.none ↔
    Atomic.Protocols.ASafe (meaning T.sem) app (fun _ => resultSet A Obs.none) (fun _ => ∅) D V
      (SSA.Tree.node (⟨.inl (f.kind k), f.arg k a⟩ : (thrSigF 𝔸 T.Fml (Atomic.asig 𝔸)).Act)
        fun r => Tree.ret (f.ret k r)) p := by
  unfold Held machine clauses
  rw [← relabel_iff (ghostMap_retBij hb) (ghostMap_inj hi), mapped_act T f hb k a]
  exact atomic_iff I.ty

end Silmaril.Proofs.SSA.MixedDerivations
