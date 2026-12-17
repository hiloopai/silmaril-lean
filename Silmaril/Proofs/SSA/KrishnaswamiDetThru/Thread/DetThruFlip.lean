module

public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruOrder.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.TEqChoice.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRCut.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffRSeg.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThruFlip.lean
   Revision 54a6cc9d1e617a33fcd017ce324b6fc3eac4483d. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V54a6cc9d.Proofs

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Pool

open _root_.SSA.Pool
open SSA.V54a6cc9d.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
variable (S X sem) in
theorem hasStart_emp (D : Finset 𝔸) (h : W) :
    HasStart S X sem D ((h, emp) : Part 𝔸 W Fml) := by
  obtain ⟨t⟩ : Nonempty 𝔸 := inferInstance
  refine ⟨SSA.Pool.Env.quiet 𝔸 W Fml X, inferInstance, D ∪ {t} ∪ supp ((h, emp) : Part 𝔸 W Fml),
    ((emp, emp) : Part 𝔸 W Fml), t, Tbl.nil, none,
    Finset.subset_union_left.trans Finset.subset_union_left,
    ⟨SSA.Pool.Env.quiet_named _, ?_, Tbl.supports_nil, Finset.subset_union_right,
      (fun Q hQ => nomatch hQ), fun π _ => NomSepAlg.smul_emp (W := Part 𝔸 W Fml) π⟩,
    ⟨_, fitsAt_one (join_emp h)⟩⟩
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self t))

end SC.Pool

namespace Machine.Sched

open _root_.SSA.Pool SSA.V54a6cc9d.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} (𝒮 : M.Sched)

theorem leRet_ret_flip (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅) {b : S.R 𝒮.ch}
    (hb : b = 𝒮.l ∨ b = 𝒮.r) (D : Finset 𝔸) (p : Part 𝔸 W Fml) :
    LeRet M sem D (Tree.ret b) (Tree.thrF (Tree.op 𝒮.ch)) p := by
  have hsb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R (S.R 𝒮.ch)) :=
    fun π _ => by rw [Tree.smul_ret, 𝒮.fix_res]
  have hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R (S.R 𝒮.ch)) p :=
    ValidRuns.ret hsb fun _ _ => trivial
  have hv' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.thrF (Tree.op 𝒮.ch) : Tree (thrSigF 𝔸 Fml S).R (S.R 𝒮.ch)) p :=
    validRuns_of_safeD ((𝒮.safeD_flip (fun _ => ∅) D p).conseq (fun _ _ _ => trivial)
      fun _ => subset_rfl)
  refine LeR.of_cut hW hE hI hsem hnb hv hv' ?_
  have e : Tree.cut (Tree.thrF (Tree.op 𝒮.ch) : Tree (thrSigF 𝔸 Fml S).R (S.R 𝒮.ch)) =
      Tree.node (R := S.R) 𝒮.ch fun b => Tree.cut (Tree.ret b) := by
    have h := 𝒮.cut_thrF_op_bind (Fml := Fml) Tree.ret
    rwa [Tree.bind_ret] at h
  have hsup := Tree.supports_cut (𝔸 := 𝔸) (Fml := Fml) hv'.sup
  rw [e] at hsup ⊢
  exact Machine.RefNom.of_step fun g w _ => 𝒮.step_node _ hsup hb w

theorem not_detThru (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅) {D : Finset 𝔸} {p : Part 𝔸 W Fml}
    (hs : HasStart S (S.R 𝒮.ch) sem D p) :
    ¬ DetThru M sem D (Tree.thrF (Tree.op 𝒮.ch)) p := by
  intro h
  obtain ⟨D₁, g, t, T, o, hD, hK, hF⟩ := hs.quiet
  have key : ∀ b : S.R 𝒮.ch, (b = 𝒮.l ∨ b = 𝒮.r) → ∃ D',
      (sys M sem (SSA.Pool.Env.quiet 𝔸 W Fml (S.R 𝒮.ch))).SReach
        (D₁, Cfg.one T t (Tree.thrF (Tree.op 𝒮.ch)) p o, g) (D', Cfg.done T t b p o, g) := by
    intro b hb
    obtain ⟨z, hz⟩ := hF (Tree.ret b)
    have hst : (sys M sem (SSA.Pool.Env.quiet 𝔸 W Fml (S.R 𝒮.ch))).step
        (D₁, Cfg.one T t (Tree.ret b) p o, g) (D₁ ∪ ∅ ∪ supp z.1, Cfg.done T t b p o, g) :=
      EStep.mk hz (Step.ret (FMap.val_single_self _ _)) (Finset.disjoint_empty_left _)
    exact LeRet.sreach_end (leRet_ret_flip 𝒮 hW hE hI hsem hnb hb D p) hD hK (hF _)
      (Relation.ReflTransGen.single hst) Cfg.done_pool
  obtain ⟨D₂, hl⟩ := key 𝒮.l (Or.inl rfl)
  obtain ⟨D₃, hr⟩ := key 𝒮.r (Or.inr rfl)
  obtain ⟨π, -, hπ, -⟩ := h.done_unique hD hK (hF _) hl hr
  exact 𝒮.ne ((𝒮.fix_res π 𝒮.l).symm.trans hπ)

end Machine.Sched

end SSA.V54a6cc9d.Proofs
