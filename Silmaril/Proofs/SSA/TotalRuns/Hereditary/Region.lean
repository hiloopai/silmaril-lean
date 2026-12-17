module

public import Silmaril.Proofs.SSA.TotalRuns.Hereditary.Scheduler
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MachBlock.Thms
public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelowRo.Thms

/-! Specialize to the hereditary meaning of a closed region. The
calculation of the exit lockset follows **Neel Krishnaswami**'s
threadwise end theorem in the designated model, Conc/Closed. -/

public section
namespace SSA.TotalRuns.Hereditary.Proofs

open _root_.SSA.Ref _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Y : S.Ty} {φ : Fx} {P : CAssn T []} {Q : CAssn T [Y]}
  {r : CTm T [] .nil (.arr Y) .reg} {Pre : Set W}

theorem closed_region (hw : NomSepAlg.W1 A W) (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (localAct : ∀ a, I.mach.LocalAct a) (nb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hr : (scTotCl T).ValidReg (.arr Y ((Designated.Ref.obsA T [Y] ⊤ ∅).star Q) φ) r P)
    (entry : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart A W T.Fml) ∈ P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal (run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) := by
  apply total_triple (sem := T.sem) (lvl := T.lvl) hw (Model.mt_persAct localAct hw)
    (Model.mt_equivariant he) (Model.mt_noInvent hi hw) T.sem_smul (Model.mt_not_blocked nb) (supports_exitPostT Q)
  intro w mem
  have names : supp (𝔸 := A) (PUnit.unit : I.env []) ⊆ supp w :=
    (supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _)
  have part : supp (𝔸 := A) ((w, emp) : Part A W T.Fml) ⊆ supp w := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
  have safe := hr .unit _ (entry w mem) (supp w) names part ⊤ ∅ (Obs.allows_self _ _)
  refine ⟨_, _, safe, ?_⟩
  rintro O _ y ⟨⟨qo, qq, ⟨ho, obs⟩, valid, j⟩, _⟩
  have lock : Join qo.2 qq.2 (Obs.obs ⊤ O) := j.2
  rw [obs] at lock
  have bare : qq.2 = Obs.none := by
    rcases Obs.join_iff.mp lock with ⟨e, _⟩ | ⟨e, _⟩
    · exact Obs.noConfusion e
    exact e
  rw [bare] at lock
  have empty := (Obs.obs.inj (join_func lock (Obs.join_none_right _))).2
  have world : Join qo.1 qq.1 y.2 := j.1
  rw [ho] at world
  refine ⟨?_, empty⟩
  show ((y.2, Obs.none) : LPart A W T.Fml) ∈ Q.sat ((PUnit.unit, y.1) : I.env [Y])
  rw [join_func world (join_comm (join_emp qq.1)), ← bare]
  exact valid

theorem ro_inv {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P J F : CAssn T Γ}
    (hw : NomSepAlg.W1 A W) (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (localAct : ∀ a, I.mach.LocalAct a) (indep : ∀ γ x, NoLockset (L.at γ x))
    (st : ∀ γ q, q ∈ P.sat γ → Pool.HasStart I.sig (I.lab l) T.sem ∅ q.1)
    (valid : (scTotCl T).ValidReg L r P)
    (ro : ∀ γ q, q ∈ P.sat γ → ∀ D, supp γ ⊆ D → supp q.1 ⊆ D → Pool.RoR I.Mt T.sem D (r.den γ) q.1)
    (φ : Fx) : (scTotCl T).ValidReg (((L.and J).star F).seq φ) r ((P.and J).star F) := by
  apply scTotCl_roInv_of_ends hw indep (fun γ q mem _ => (st γ q mem).any) valid _ φ
  intro γ q mem D env part
  obtain ⟨m, O, allowed⟩ := exists_allows q.2
  exact (ro γ q mem D env part).resolve_right
    (not_le_bot hw (Model.mt_persAct localAct hw) (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
      T.sem_smul (st γ q mem).any (valid γ q mem D env part m O allowed))

end SSA.TotalRuns.Hereditary.Proofs
