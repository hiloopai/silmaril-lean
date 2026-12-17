module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelowRo.Thms
public import Silmaril.SSA.UniformTotal.Invariant.Thms

/-! Independent Silmaril proofs for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/total-runs.md` §10.5 at
`60339516e2b6f1faa0aac140207081adfca4c53e`. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.TotalBounds.Proofs.Closure

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {Post : PostL T l} {s D : Finset A} {c : T.Tr (I.lab l)} {q : LPart A W T.Fml}
  {P J F : Set (LPart A W T.Fml)}

theorem pointwise_below (hw : NomSepAlg.W1 A W) (h : Pointwise Post s c P) :
    (SSA.Ref.scTotBelow T).ValidAt Post s c P := by
  intro q hq D hD hK
  obtain ⟨b, hb⟩ := h q hq
  have upper : (scTot T).ValidAt Post s b {q} := by
    rintro z rfl E hE hKn
    exact (hb E hE hKn).2
  exact SSA.Ref.scTotBelow_sub_leRet hw hK (hb D hD hK).1
    (SSA.Ref.scTot_validAt_below upper q rfl D hD hK)

theorem recover_below_held (hw : NomSepAlg.W1 A W) (free : ∀ f v, v ∈ T.sem f → NoHeld v)
    (h : (SSA.Ref.scTotBelow T).safe Post D c q) (st : HasStart I.sig (I.lab l) T.sem D q.1)
    (ro : RoR I.Mt T.sem D c q.1)
    (ok : q.2 = Obs.none ∨ ∃ m O, q.2.Allows m O ∧ HeldInv T.lvl q.1 O) :
    ∃ x, LeRet I.Mt T.sem D c (Tree.ret x) q.1 ∧ q ∈ Post x := by
  obtain ⟨m, O, ha⟩ := SSA.Ref.exists_allows q.2
  obtain ⟨x, hx⟩ := (SSA.Ref.scTotBelow_safe_totBelow h ha).ends_of_ro st ro
  obtain ⟨_, E, b, hE, hle, ht⟩ := h
  have stE : HasStart I.sig (I.lab l) T.sem E q.1 := HasStart.any st
  have bound : Bounds Post E c b q := ⟨hle, ht⟩
  obtain ⟨y, hy, mem⟩ := recover_held hw free stE (.inl ⟨x, hx.mono hE⟩) bound ok
  exact ⟨x, hx, (LeRet.ret_unique stE hy (hx.mono hE)) ▸ mem⟩

theorem below_iff_pointwise_held (hw : NomSepAlg.W1 A W) (free : ∀ f v, v ∈ T.sem f → NoHeld v)
    (ok : ∀ q ∈ P, q.2 = Obs.none ∨ ∃ m O, q.2.Allows m O ∧ HeldInv T.lvl q.1 O)
    (ro : ∀ q ∈ P, RoR I.Mt T.sem (s ∪ supp q.1) c q.1)
    (fit : ∀ q ∈ P, HasStart I.sig (I.lab l) T.sem (s ∪ supp q.1) q.1) :
    (SSA.Ref.scTotBelow T).ValidAt Post s c P ↔ Pointwise Post s c P := by
  refine ⟨?_, pointwise_below hw⟩
  intro h q hq
  obtain ⟨x, hx, hm⟩ := recover_below_held hw free
    (h q hq _ Finset.subset_union_left Finset.subset_union_right)
    (fit q hq) (ro q hq) (ok q hq)
  exact ⟨Tree.ret x, fun _ hs hqD => bound_return (hx.mono (Finset.union_subset hs hqD)) hm⟩

theorem below_pointwise_held (hw : NomSepAlg.W1 A W) (free : ∀ f v, v ∈ T.sem f → NoHeld v)
    (h : (SSA.Ref.scTotBelow T).ValidAt Post s c P)
    (ok : ∀ q ∈ P ∩ J, q.2 = Obs.none ∨ ∃ m O, q.2.Allows m O ∧ HeldInv T.lvl q.1 O)
    (ro : ∀ q ∈ P ∩ J, RoR I.Mt T.sem (s ∪ supp q.1) c q.1)
    (fit : ∀ q ∈ P ∩ J, HasStart I.sig (I.lab l) T.sem (s ∪ supp q.1) q.1) :
    Pointwise (T := T) (fun x => star (Post x ∩ J) F) s c (star (P ∩ J) F) := by
  rintro qf ⟨q, f, hq, hf, hj⟩
  obtain ⟨x, hx, hm⟩ := recover_below_held hw free
    (h q hq.1 _ Finset.subset_union_left Finset.subset_union_right)
    (fit q hq) (ro q hq) (ok q hq)
  exact ⟨Tree.ret x, fun _ hs hK => frame_return hw hx hm hq.2 hf hj hs hK⟩

theorem below_roInv_held {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
    {P J F : CAssn T Γ} {δ : Fx} (hw : NomSepAlg.W1 A W)
    (free : ∀ f v, v ∈ T.sem f → NoHeld v)
    (ok : ∀ γ q, q ∈ (P.and J).sat γ → q.2 = Obs.none ∨
      ∃ m O, q.2.Allows m O ∧ HeldInv T.lvl q.1 O)
    (fit : ∀ γ q, q ∈ (P.and J).sat γ → HasStart I.sig (I.lab l) T.sem (supp γ ∪ supp q.1) q.1)
    (h : (SSA.Ref.scTotBelow T).ValidReg L r P) (effect : V4b3f8f5b.SC.CEffRegR L r P δ)
    (ro : δ.ro) (φ : Fx) :
    (SSA.Ref.scTotBelow T).ValidReg (((L.and J).star F).seq φ) r ((P.and J).star F) := by
  intro γ
  have pw := below_pointwise_held (J := J.sat γ) (F := F.sat γ) hw free (h γ) (ok γ)
    (fun q hq => (effect .ro ro γ q hq.1 _ Finset.subset_union_left Finset.subset_union_right).2)
    (fit γ)
  have heq : (((L.and J).star F).seq φ).at γ = fun x => star (L.at γ x ∩ J.sat γ) (F.sat γ) := by
    funext x
    rw [LTyR.at_seq, LTyR.at_star, LTyR.at_and]
  rw [heq]
  exact pointwise_below hw pw

end SSA.Pool.TotalBounds.Proofs.Closure
