module

public import Silmaril.SSA.NoStartRO.Exit.Thms
public import Silmaril.SSA.NoStartRO.Rule.Defs
public import Silmaril.SSA.TotalRuns.Hereditary.Thms

/-! At a fitting input use Neel Krishnaswami's `roInv_mem_post`.
Else enlarge the reservation to support a return at the unchanged part.
For necessity only post inhabitation is used. -/

public section

namespace SSA.NoStartRO.Proofs

open _root_.SSA.Ref _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P J F : CAssn T Γ}

theorem strengthen_below
    (hw : NomSepAlg.W1 A W) (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (localAct : ∀ a, I.mach.LocalAct a) (indep : ∀ γ x, NoLockset (L.at γ x))
    (valid : (scTotCl T).ValidReg L r P)
    (ro : ∀ γ q, q ∈ P.sat γ → ∀ D, supp γ ⊆ D → supp q.1 ⊆ D → Pool.RoR I.Mt T.sem D (r.den γ) q.1)
    (unfit : AdmitsReturn L P J) (φ : Fx) :
    (scTotBelow T).ValidReg (((L.and J).star F).seq φ) r ((P.and J).star F) := by
  have runs : (scRuns T).ValidReg L r P :=
    fun γ q h D hD hq => scTotCl_safe_validP (valid γ q h D hD hq)
  intro γ q mem D env part
  refine ⟨scRuns_roInv_leRet hw (.inr indep) runs ro φ γ q mem D env part, ?_⟩
  change supp (𝔸 := A) q.1 ⊆ D at part
  obtain ⟨u, f, ⟨entry, inv⟩, frame, j⟩ := mem
  have known := (supp_left_of_join hw j).trans part
  have safe := valid γ u entry D env known
  have hv := scTotCl_safe_validP safe
  by_cases st : Pool.HasStart I.sig (I.lab l) T.sem ∅ u.1
  · obtain ⟨m, O, ok⟩ := exists_allows u.2
    obtain ⟨x, le⟩ := TotalRuns.Hereditary.ends_of_ro hw (Model.mt_persAct localAct hw)
      (Model.mt_equivariant he) (Model.mt_noInvent hi hw) T.sem_smul st.any (safe m O ok)
      (ro γ u entry D env known)
    exact ⟨D, Tree.ret x, subset_rfl, SC.Pool.LeRet.frame_runs hw T.sem_smul le j.1,
      scTot_ret le.supp_ret part (roInv_mem_post (indep γ x) st.any hv le inv frame j φ)⟩
  · obtain ⟨x, exit⟩ := unfit γ u entry inv st
    let E := D ∪ supp x
    have grow : D ⊆ E := Finset.subset_union_left
    have names : supp x ⊆ E := Finset.subset_union_right
    have le : Pool.LeRet I.Mt T.sem E (r.den γ) (Tree.ret x) u.1 :=
      Pool.LeR.of_not_hasStart (fun h => st h.any) (hv.mono grow).sup (Machine.supports_ret_of_supp names)
    have post : q ∈ (((L.and J).star F).seq φ).at γ x := by
      rw [Designated.Ref.LTyR.at_seq, Designated.Ref.LTyR.at_star, Designated.Ref.LTyR.at_and]
      exact ⟨u, f, ⟨exit, inv⟩, frame, j⟩
    exact ⟨E, Tree.ret x, grow, SC.Pool.LeRet.frame_runs hw T.sem_smul le j.1,
      scTot_ret names (part.trans grow) post⟩

theorem admitsReturn_of_strengthened {φ : Fx}
    (exactJ : ∀ γ q u, q ∈ J.sat γ → u ∈ J.sat γ → q.2 = u.2 → q = u)
    (domain : ∀ γ q, q ∈ P.sat γ → q ∈ J.sat γ → ¬ Pool.HasStart I.sig (I.lab l) T.sem ∅ q.1 →
      Reserved T.sem q.1 ∧ ∃ m O, q.2.Allows m O ∧ ∀ R, ¬ Below (T.lvl R) m O)
    (valid : (scTotCl T).ValidReg (((L.and J).star .emp).seq φ) r ((P.and J).star .emp)) :
    AdmitsReturn L P J := by
  intro γ q entry inv unfit
  obtain ⟨res, m, O, allowed, low⟩ := domain γ q entry inv unfit
  have keep : q.2.set O = q.2 := by
    rcases allowed with e | e <;> rw [e] <;> rfl
  have start : q ∈ ((P.and J).star .emp).sat γ := ⟨q, emp, ⟨entry, inv⟩, rfl, join_emp _⟩
  have total := valid γ q start (supp γ ∪ supp q.1) Finset.subset_union_left
    Finset.subset_union_right m O allowed
  obtain ⟨_, _, post | stop⟩ := hereditary_exit low res total
  · obtain ⟨⟨x, p⟩, exit, _⟩ := post
    rw [Designated.Ref.LTyR.at_seq, Designated.Ref.LTyR.at_star, Designated.Ref.LTyR.at_and] at exit
    obtain ⟨u, _, ⟨out, preserved⟩, rfl, j⟩ := exit
    have same : (p, q.2.set O) = u := join_func j (join_emp _)
    exact ⟨x, (exactJ γ q u inv preserved (keep.symm.trans (congrArg Prod.snd same))).symm ▸ out⟩
  · exact (Set.not_nonempty_empty stop).elim

end SSA.NoStartRO.Proofs
