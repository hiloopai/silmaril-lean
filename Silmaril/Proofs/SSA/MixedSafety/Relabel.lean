module

public import Silmaril.SSA.MixedSafety.Relabel.Defs
public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.Relabel.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Safe.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSafety

open Silmaril.SSA.MixedSafety
open _root_.SSA SSA.RAV SSA.Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  {M F : Type} [NomSepAlg 𝔸 M] [Nominal 𝔸 F]
  {X : Type} [Nominal 𝔸 X] {f : ActSig.Hom 𝔸 S T} {E : XFam 𝔸 T M F}
  {N : Machine 𝔸 (T.withView 𝔸) M} {sem : RSem 𝔸 M F}
  {Q : RPostQ 𝔸 M F X} {Z : RPostS 𝔸 M F} {D : Finset 𝔸}
  {V : RA.View 𝔸} {p : Part 𝔸 M F} {c : Tree (thrSigF 𝔸 F S).R X}

omit [Nominal 𝔸 X] in
private theorem old_image (hf : f.RetBij) (ho : XOld (pullFamily f E) c) :
    XOld E (Tree.relabel f hf c) := by
  intro j b d h
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k | t, v⟩, κ, rfl⟩
  · exact (Tree.bot_ne_node _ _ ((Tree.relabel_bot f hf).symm.trans h)).elim
  · exact (Tree.ret_ne_node _ _ _ ((Tree.relabel_ret f hf x).symm.trans h)).elim
  · have ha := Tree.node_act_inj ((Tree.relabel_act f hf k v κ).symm.trans h)
    cases ha
    simpa only [pullFamily, Option.map_eq_none_iff] using ho k v κ rfl
  · have ha := Tree.node_act_inj ((Tree.relabel_thr f hf t v κ).symm.trans h)
    exact (Sum.inr_ne_inl (ActSig.Act.mk.inj ha).1).elim

omit [Nominal 𝔸 X] in
private theorem has_clause (ho : ¬ XOld (pullFamily f E) c) :
    ∃ (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree (thrSigF 𝔸 F S).R X)
      (C : XCl 𝔸 T M F (f.kind k)),
      c = SSA.Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 F S).Act) κ ∧ E (f.kind k) = some C := by
  classical
  by_contra! h
  apply ho
  intro k v κ rfl
  cases he : E (f.kind k) with
  | none => simp only [pullFamily, he, Option.map_none]
  | some C => exact (h k v κ C rfl he).elim

theorem relabel_safe (hf : f.RetBij)
    (hs : RSafeX (N.restrict f.withView) sem (pullFamily f E) Q Z D V c p) :
    RSafeX N sem E Q Z D V (Tree.relabel f hf c) p := by
  let R : RSafeRel 𝔸 T M F X := fun Q Z D V t p =>
    ∃ s, RSafeX (N.restrict f.withView) sem (pullFamily f E) Q Z D V s p ∧
      Tree.relabel f hf s = t
  refine RSafeX.coind (R := R) ?_ ⟨c, hs, rfl⟩
  rintro Q Z D V t p ⟨s, h, rfl⟩
  by_cases ho : XOld (pullFamily f E) s
  · exact RSafeXF.of_old (RSafeDF.relabel hf (fun _ _ _ _ s _ h => ⟨s, h, rfl⟩)
      (h.unfold.old ho)) (old_image hf ho)
  · obtain ⟨k, v, κ, C, rfl, he⟩ := has_clause ho
    have hc : pullFamily f E k = some (pullClause f k C) := by rw [pullFamily, he]; rfl
    have ht := Tree.relabel_supports (f := f) (hf := hf) h.supports
    rw [Tree.relabel_act] at ht ⊢
    apply RSafeXF.of_extra he ht h.supp_view
    exact C.mono (fun _ _ b _ hb => ⟨κ (f.ret k b), hb, rfl⟩) (h.unfold.extra k v κ _ rfl hc)

theorem safe_of_relabel (hf : f.RetBij) (hi : f.Inj)
    (hs : RSafeX N sem E Q Z D V (Tree.relabel f hf c) p) :
    RSafeX (N.restrict f.withView) sem (pullFamily f E) Q Z D V c p := by
  let R : RSafeRel 𝔸 S M F X := fun Q Z D V t p =>
    RSafeX N sem E Q Z D V (Tree.relabel f hf t) p
  refine RSafeX.coind (R := R) ?_ hs
  intro Q Z D V s p h
  change RSafeX N sem E Q Z D V (Tree.relabel f hf s) p at h
  by_cases ho : XOld (pullFamily f E) s
  · exact RSafeXF.of_old (RSafeDF.of_relabel hf hi (h.unfold.old (old_image hf ho))) ho
  · obtain ⟨k, v, κ, C, rfl, he⟩ := has_clause ho
    have hc : pullFamily f E k = some (pullClause f k C) := by rw [pullFamily, he]; rfl
    apply RSafeXF.of_extra hc ((Tree.supports_relabel_iff hi).mp h.supports) h.supp_view
    exact h.unfold.extra _ _ _ C (Tree.relabel_act f hf k v κ) he

end Silmaril.Proofs.SSA.MixedSafety
