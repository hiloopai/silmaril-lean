module

import Silmaril.SSA.KrishnaswamiTotalClosures.Thms

/-! Silmaril clients of Neel Krishnaswami's *ssa-v2*, total runs §10.
See `NOTICES/KrishnaswamiSSA`. -/

namespace SSA.TotalClosuresClient

open Nom SepAlg
open scoped Pointwise ProdAlg

section Trees

variable {A W F : Type} [DecidableEq A] [Infinite A] {S : ActSig}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {D : Finset A} {p : Part A W F} {m : WithTop ℕ} {O : Finset ℕ}

private abbrev Bit : Type := PUnit ⊕ PUnit

private noncomputable def twice : Bit → Tree (thrSigF A F S).R (PUnit ⊕ Bit)
  | .inl _ => Tree.ret (.inr (.inr .unit))
  | .inr _ => Tree.ret (.inl .unit)

/-- Both branches of the body post are used. The first round continues
at rank zero. The next one returns with the initial part and lockset. -/
theorem twoRounds (w : NomSepAlg.W1 A W) (pers : ∀ a, M.PersAct a)
    (equiv : M.Equivariant) (noInv : M.NoInvent)
    (perm : ∀ (π : FinPerm A) f q, q ∈ sem f → π • q ∈ sem (π • f)) :
    SC.Pool.TotCl M sem lvl (fun O' _ => {z | z.2 = p ∧ O' = O}) (fun _ _ => ∅) D
      (Tree.dagger twice (.inl .unit)) p m O := by
  let J : ℕ → PostT A W F Bit := fun n O' _ =>
    {z | z.2 = p ∧ O' = O ∧ n = Sum.elim (fun _ => 1) (fun _ => 0) z.1}
  refine SC.Pool.TotCl.dagger w pers equiv noInv perm Nat.lt_wfRel.wf
    (J := J) (n := 1) (sc := ∅) ?_ (fun _ _ _ _ => subset_rfl) ?_
    (Finset.empty_subset _) (fun π _ => Tree.smul_ret π _) ⟨rfl, rfl, rfl⟩
  · intro π _ z
    cases z <;> exact Tree.smul_ret π _
  · rintro n O' B z q _ _ ⟨hp, ho, hn⟩
    cases z with
    | inl _ =>
      subst n
      exact SC.Pool.TotCl.ret (fun _ _ _ _ => subset_rfl)
        (fun π _ => Tree.smul_ret π _) ⟨0, Nat.zero_lt_succ 0, hp, ho, rfl⟩
    | inr _ =>
      exact SC.Pool.TotCl.ret (fun _ _ _ _ => subset_rfl)
        (fun π _ => Tree.smul_ret π _) ⟨hp, ho⟩

/-- The return bound is unique and supported by the smaller reservation,
even when the witness uses extra names. -/
theorem uniqueBound {X : Type} [Nominal A X] {Q : PostT A W F X}
    {c : Tree (thrSigF A F S).R X}
    (st : Pool.HasStart S X sem D p) (h : SC.Pool.TotBelow M sem lvl Q D c p m O)
    (ro : Pool.RoR M sem D c p) :
    ∃! x, supp x ⊆ D ∧ Pool.LeRet M sem D c (Tree.ret x) p :=
  let ⟨x, hx⟩ := h.ends_of_ro st ro
  ⟨x, ⟨hx.supp_ret, hx⟩, fun _ hy => Pool.LeRet.ret_unique st hy.2 hx⟩

end Trees

open Designated Designated.Ref Designated.SC

/-- Start with ordinary total validity. Strengthen through the pointwise
closure and obtain hereditary validity without a separate return premise. -/
theorem strengthenBoth {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
    {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {I : Model A 𝒟 W}
    {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P J F : CAssn T Γ} {δ : Fx}
    (hw : NomSepAlg.W1 A W) (free : ∀ γ e, NoLockset (L.at γ e))
    (st : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D, Pool.HasStart I.sig (I.lab l) T.sem D q.1)
    (total : (scTot T).ValidReg L r P) (eff : V4b3f8f5b.SC.CEffRegR L r P δ)
    (ro : δ.ro) (φ : Fx) :
    (SSA.Ref.scTotBelow T).ValidReg (((L.and J).star F).seq φ) r ((P.and J).star F) ∧
    (SSA.Ref.scTotCl T).ValidReg (((L.and J).star F).seq φ) r ((P.and J).star F) := by
  have h := SSA.Ref.scTotBelow_roInvAtR (F' := J) (F := F) hw free st
    (fun γ => SSA.Ref.scTot_validAt_below (total γ)) eff ro φ
  exact ⟨h, fun γ => SSA.Ref.scTotBelow_validAt_cl (h γ)⟩

end SSA.TotalClosuresClient
