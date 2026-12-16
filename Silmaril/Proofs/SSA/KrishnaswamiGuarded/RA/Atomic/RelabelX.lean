module

public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.RelabelX.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/RelabelX.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem] {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X] {f : ActSig.Hom 𝔸 S S'}
  {M' : Machine 𝔸 (S'.withView 𝔸) Mem} {E' : XFam 𝔸 S' Mem Fml} {Q : RPostQ 𝔸 Mem Fml X}
  {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 Mem Fml}

theorem RSafeXF.proof_relabel (hf : f.RetBij) {R : RSafeRel 𝔸 S Mem Fml X}
    {R' : RSafeRel 𝔸 S' Mem Fml X}
    (hR : ∀ Q Sp D V c p, R Q Sp D V c p → R' Q Sp D V (Tree.relabel f hf c) p)
    (hF : RSafeXF (M'.restrict f.withView) semR (XFam.comap f E') R Q Sp D V c p) :
    RSafeXF M' semR E' R' Q Sp D V (Tree.relabel f hf c) p where
  sup := Tree.relabel_supports hF.sup
  view := hF.view
  old ho := RSafeDF.relabel hf hR (hF.old fun k v κ e => by
    subst e
    have h0 := ho (f.kind k) (f.arg k v) _ (Tree.relabel_act f hf k v κ)
    show (E' (f.kind k)).map (XCl.comap f k) = none
    rw [h0]
    rfl)
  extra k' v' κ' C' e hC' := by
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k | k, v⟩, κ, rfl⟩
    · rw [Tree.relabel_bot] at e
      exact (Tree.bot_ne_node _ _ e).elim
    · rw [Tree.relabel_ret] at e
      exact (Tree.ret_ne_node _ _ _ e).elim
    · replace e := (Tree.relabel_act f hf k v κ).symm.trans e
      have ha := Tree.node_act_inj e
      cases ha
      obtain rfl := Tree.node_inj e
      have hC : XFam.comap f E' k = some (XCl.comap f k C') := by
        show (E' (f.kind k)).map (XCl.comap f k) = _
        rw [hC']
        rfl
      exact C'.mono (fun D' V' b' p' h => hR _ _ _ _ _ _ h) (hF.extra k v κ _ rfl hC)
    · replace e := (Tree.relabel_thr f hf k v κ).symm.trans e
      exact (Sum.inr_ne_inl (ActSig.Act.mk.inj (Tree.node_act_inj e)).1).elim

theorem RSafeXF.proof_of_relabel (hf : f.RetBij) (hi : f.Inj) {R' : RSafeRel 𝔸 S' Mem Fml X}
    (hF : RSafeXF M' semR E' R' Q Sp D V (Tree.relabel f hf c) p) :
    RSafeXF (M'.restrict f.withView) semR (XFam.comap f E')
      (fun Q Sp D V c p => R' Q Sp D V (Tree.relabel f hf c) p) Q Sp D V c p where
  sup := (Tree.supports_relabel_iff hi).1 hF.sup
  view := hF.view
  old ho := RSafeDF.of_relabel hf hi (hF.old fun k' v' κ' e => by
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k | k, v⟩, κ, rfl⟩
    · rw [Tree.relabel_bot] at e
      exact (Tree.bot_ne_node _ _ e).elim
    · rw [Tree.relabel_ret] at e
      exact (Tree.ret_ne_node _ _ _ e).elim
    · replace e := (Tree.relabel_act f hf k v κ).symm.trans e
      have ha := Tree.node_act_inj e
      cases ha
      exact Option.map_eq_none_iff.1 (ho k v κ rfl)
    · replace e := (Tree.relabel_thr f hf k v κ).symm.trans e
      exact (Sum.inr_ne_inl (ActSig.Act.mk.inj (Tree.node_act_inj e)).1).elim)
  extra k v κ C e hC := by
    subst e
    obtain ⟨C', hC', rfl⟩ := Option.map_eq_some_iff.1 hC
    exact hF.extra (f.kind k) (f.arg k v) _ C' (Tree.relabel_act f hf k v κ) hC'

theorem RSafeX.proof_relabel (hf : f.RetBij)
    (hs : RSafeX (M'.restrict f.withView) semR (XFam.comap f E') Q Sp D V c p) :
    RSafeX M' semR E' Q Sp D V (Tree.relabel f hf c) p := by
  refine RSafeX.coind (R := fun Q Sp D V c' p => ∃ c : Tree (thrSigF 𝔸 Fml S).R X,
    c' = Tree.relabel f hf c ∧
      RSafeX (M'.restrict f.withView) semR (XFam.comap f E') Q Sp D V c p) ?_ ⟨c, rfl, hs⟩
  rintro Q Sp D V _ p ⟨c, rfl, hs⟩
  exact RSafeXF.proof_relabel hf (fun _ _ _ _ c _ h => ⟨c, rfl, h⟩) hs.unfold

theorem proof_rSafeX_relabel_iff (hf : f.RetBij) (hi : f.Inj) :
    RSafeX M' semR E' Q Sp D V (Tree.relabel f hf c) p ↔
      RSafeX (M'.restrict f.withView) semR (XFam.comap f E') Q Sp D V c p := by
  refine ⟨fun hs => ?_, RSafeX.proof_relabel hf⟩
  refine RSafeX.coind
    (R := fun Q Sp D V c p => RSafeX M' semR E' Q Sp D V (Tree.relabel f hf c) p) ?_ hs
  intro Q Sp D V c p hs
  exact RSafeXF.proof_of_relabel hf hi hs.unfold

end RAV

end SSA
