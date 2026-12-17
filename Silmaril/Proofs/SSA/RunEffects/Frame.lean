module

public import Silmaril.SSA.RunEffects.Structural.Thms

/-! For the nonblocking test, move the frame to the observer as in
Neel Krishnaswami's SC/Thread/PoolValidFrame and Silmaril's
Refinement.Reorder.frame. Use the no-fault domain of a single tree. -/

public section

namespace SSA.RunEffects.Reserved

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}

namespace Proofs

open SepAlg NoFault

variable (hw : NomSepAlg.W1 A W)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
  {f pf : Part A W F}
include hw hs

theorem nb_frame (dom : Domain M sem (fun _ => ∅) D c p)
    (h : NbR M sem (fun _ => ∅) D c p) (j : Join p f pf) : NbR M sem (fun _ => ∅) D c pf := by
  apply NbR.iff_nb.mpr
  rintro E _ B q t T o sub start tok ⟨z, fit⟩ _ rfl q' ⟨K, σ, run, live, dead⟩
  obtain ⟨gf, jf⟩ := fit.join_of_thr (FMap.val_single_self _ _) j
  have names := start.part
  rw [part_W1 hw _ _ _ j, Finset.union_subset_iff] at names
  have hg : supp gf ⊆ B := by
    rw [part_W1 hw _ _ _ jf]
    exact Finset.union_subset (start.env.supp_part (Finset.Subset.refl _) start.state) names.2
  have init : Start (E.framed sem t f) B T t p o (q, some gf) :=
    ⟨start.env.framed hw hs start.id names.2, start.id, start.tbl, names.1, start.tok,
      supports_pair start.state fun π hπ => congrArg some (supports_iff_supp.mpr hg π hπ)⟩
  rw [← Cfg.one_setThr T t c p pf o] at fit
  have unframed : Fits sem (Cfg.one T t c p o) gf :=
    ⟨z, (fitsAt_thr_iff (FMap.val_single_self _ _) j jf).mp fit⟩
  have nf := dom.free (E.framed sem t f) B (q, some gf) t T o sub init tok unframed
  have sound := Sound.of_known hw (E := E.framed sem t f) (u := (B, Cfg.one T t c p o, (q, some gf)))
    (init.known (dom.supports.mono sub)) unframed (free_iff_no_lFault.mp nf)
  have ok : FrSound M sem E t f B (Cfg.one T t c p o) (q, some gf) := by
    rintro ⟨L, τ, r⟩ path
    exact ⟨sound _ path, fun κ x ent => Reorder.no_principal_stop hw hs dom
      (E.framed sem t f) B (q, some gf) t T o sub init tok unframed L τ r path κ x ent L subset_rfl⟩
  have inv := frInv_sound (M := M) (sem := sem) (E := E) (t := t) (f := f)
  obtain ⟨⟨L, τ, r⟩, path, rel⟩ := (frame_sim_of inv).reach (FrRelOf.one ok j jf) run
  have ids : σ.pool.dom = τ.pool.dom := by
    cases rel with
    | thr ht _ _ _ => exact Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some ht)
    | out _ _ _ => rfl
    | done => rfl
  exact NbR.iff_nb.mp h (E.framed sem t f) B (q, some gf) t T o sub init tok unframed
    Observations.dead rfl r ⟨L, τ, path, ids ▸ live, (unframe_sim_of inv).dead rel dead⟩

end Proofs
end SSA.RunEffects.Reserved

namespace SSA.RunEffects.Reserved

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {μ : Mode} {L L' : LTyR T.parts Γ l} {N : LTyR T.parts Γ k}
  {r r' : CTm T Γ ξ l .reg} {t t' : CTm T Γ ξ l (.lab k)} {P : CAssn T Γ}
  {δ δ' : Fx} {π : Pred} {γ : I.env Γ} {D : Finset A} {q : LPart A W T.Fml}
  {c d : T.Tr (I.lab l)}

variable (hw : NomSepAlg.W1 A W) (F : CAssn T Γ)
include hw

namespace Proofs

theorem frame {f qf : LPart A W T.Fml} (e : EffAtR π L D c q)
    (j : Join q f qf) : EffAtR π (L.star F) D c qf := by
  constructor
  · apply Pool.ValidRuns.conseq (e.1.frame hw T.sem_smul j.1) (fun _ y hy => ?_) (fun _ => subset_rfl)
    obtain ⟨_, _, tag⟩ := hy
    change ((L.star F).fx y.1).has π
    rwa [LTyR.fx_star]
  · cases π with
    | ro => exact Ro.frame hw T.sem_smul e.2 j.1
    | det => exact DetR.frame hw T.sem_smul e.2 j.1
    | nb => exact nb_frame hw T.sem_smul (Refinement.RunOrder.domain e.1) e.2 j.1

theorem frameReg (h : CEffReg L r P δ) : CEffReg (L.star F) r (P.star F) δ := by
  rintro π tag γ q ⟨a, f, ha, _, j⟩ D hd hk
  exact frame hw F (h π tag γ a ha D hd ((supp_left_of_join hw j).trans hk)) j

theorem frameLab (h : CEffLab L t N) : CEffLab (L.star F) t (N.star F) := by
  intro π γ x tag q hq D hd hk
  rw [LTyR.fx_star] at tag
  rw [LTyR.at_star] at hq
  obtain ⟨a, f, ha, _, j⟩ := hq
  exact frame hw F (h π γ x tag a ha D hd ((supp_left_of_join hw j).trans hk)) j

end Proofs
end SSA.RunEffects.Reserved
