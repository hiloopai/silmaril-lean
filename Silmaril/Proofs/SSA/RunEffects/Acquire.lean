module

public import Silmaril.SSA.RunEffects.Locks.Thms
public import Silmaril.SSA.RunEffects.Typing.Thms
public import Silmaril.SSA.RunEffects.Acquire.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ThreadRuns.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetyNode.Thms

/-!
# Typing a whole acquisition

The decomposition of the assertion and its reconstruction after acquisition
adapt Neel Krishnaswami's `scRuns_acquire`, `lean/SSA/SC/Conc/ThreadRuns.lean`
at `82249052`. Silmaril proves the new nonblocking and exit obligations.
-/

public section

namespace SSA.RunEffects

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {F : CAssn T Γ}
  {R : FmlIn T Γ} {v : Tm S .pure ξ.ctx (.base T.lck)} {m : WithTop ℕ} {O : Finset ℕ}

theorem Proofs.acquire (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
    (h : Reg .part L r ((((Designated.Ref.obsA T Γ m (insert R.lv O)).star R.assn).star
      (heldA 1 one_pos (le_refl 1) v.lg R)).star F) Fx.nbOnly) :
    Reg .part L (.acquire v r) (((Designated.Ref.obsA T Γ m O).star
      (lockA 1 one_pos (le_refl 1) v.lg R)).star F) Fx.nbOnly := by
  refine ⟨Designated.Ref.SafeRel.ValidReg.acquire (scRuns_acquire he hw hi hl) (fun x : False => x.elim) h.1, ?_⟩
  intro π hπ γ q hq D hD hqD
  cases π with
  | ro => exact hπ.elim
  | det => exact hπ.elim
  | nb =>
    have sup := supports_mono hD ((CTm.acquire v r).supports_den γ)
    rw [CTm.den_acquire] at sup ⊢
    obtain ⟨a, f, ⟨_, _, ⟨e₁, e₂⟩, ⟨c₁, c₂, prec⟩, ha⟩, hf, hj⟩ := hq
    let ℓ := T.lckN.nm (I.val v.lg γ)
    let cl := LCell.full false (R.at γ)
    have ec : a.1 = cell W ℓ cl := by
      have eq := ha.1
      rw [e₁, c₁] at eq
      exact join_func eq (join_comm (join_emp _))
    have eo : a.2 = Obs.obs m O := by
      have eq := ha.2
      rw [e₂, c₂] at eq
      exact join_func eq (Obs.join_none_right _)
    have tok : f.2 = Obs.none ∧ q.2 = Obs.obs m O := by
      have eq := hj.2
      rw [eo] at eq
      rcases Obs.join_iff.mp eq with ⟨bad, _⟩ | ⟨empty, _⟩
      · cases bad
      · rw [empty] at eq
        exact ⟨empty, join_func eq (Obs.join_none_right _)⟩
    have full : Join f.1 (cell W ℓ cl) q.1 := ec ▸ join_comm hj.1
    have next : ∀ u ∈ T.sem (R.at γ), ∀ b w, Join f.1 (cell W ℓ (cl.setHeld true)) b → Join b u w →
        At .nb L γ (D ∪ supp u) (r.den γ) (w, Obs.obs m (insert R.lv O)) := by
      intro u hu b w joined inv
      have supported : supp w ⊆ D ∪ supp u := by
        rw [psupp hw inv, psupp hw joined, supp_cell_setHeld, ← psupp hw full]
        exact Finset.union_subset_union_left hqD
      obtain ⟨y, hy, hyw⟩ := join_assoc joined inv
      apply h.2 .nb trivial γ _ _ _ (hD.trans Finset.subset_union_left) supported
      refine ⟨(y, Obs.obs m (insert R.lv O)), f, ⟨(u, Obs.obs m (insert R.lv O)),
        (cell W ℓ (cl.setHeld true), Obs.none),
        ⟨(emp, Obs.obs m (insert R.lv O)), (u, Obs.none), ⟨rfl, rfl⟩, ⟨hu, rfl⟩, join_obs u _⟩,
        ⟨rfl, rfl, prec⟩, ⟨join_comm hy, Obs.join_none_right _⟩⟩, hf, join_comm hyw, ?_⟩
      rw [tok.1]
      exact Obs.join_none_right _
    refine ⟨Nb.acquire hw full sup (fun u hu b w hb hw' => (next u hu b w hb hw').1), ?_⟩
    refine Pool.ValidRuns.acquire hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
      (Model.mt_noInvent hi hw) T.sem_smul (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
      sup rfl full (fun u hu b w hb hw' => ?_)
    rw [tok.2, ← postD_set L γ (Obs.obs m O) (insert R.lv O)]
    exact (next u hu b w hb hw').2

theorem Proofs.acquireSeq (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
    {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} {δ : Fx}
    (h : Reg .part L r ((((Designated.Ref.obsA T Γ m (insert R.lv O)).star R.assn).star
      (heldA x hx hx' v.lg R)).star F) δ) :
    Reg .part L (.acquire v r) (((Designated.Ref.obsA T Γ m O).star
      (lockA x hx hx' v.lg R)).star F) ((acquireFx x).both δ) :=
  ⟨Designated.Ref.SafeRel.ValidReg.acquire (scRuns_acquire he hw hi hl) (fun x : False => x.elim) h.1,
    fun π tags => by
      obtain ⟨gen, cont⟩ := Fx.has_both.mp tags
      cases π with
      | ro => exact gen.elim
      | det => exact gen.elim
      | nb =>
        change x = 1 at gen
        subst x
        exact (Proofs.acquire he hi hw hl (h.subEff ⟨False.elim, False.elim, fun _ => cont⟩)).2
          .nb trivial⟩

end SSA.RunEffects
