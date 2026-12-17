module

public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRCut.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.SafeDChoice.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms
public import Silmaril.SSA.Refinement.LocalOutcomes.Compatibility.Thms

/-!
Branch validity for the designated state-preserving choice.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 8,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. Silmaril extension, 17 December 2026.
-/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

namespace Machine.Sched

variable (𝒮 : M.Sched)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem move_before {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    {l : MvLbl 𝔸 W Fml X} {g g' : Part 𝔸 W Fml} {σ : Cfg 𝔸 S W Fml X}
    (hm : Move sem (Cfg.one T t c p o) g l σ g') : σ = Cfg.one σ.toTbl t c p o := by
  cases hm with
  | quiet _ => rfl
  | node _ _ => rfl
  | cont h _ _ => cases h

/-- An observer may move any number of times before the flip. Each such
move leaves the same thread and part at another named, fitting start. -/
private theorem valid_pick {k : S.R 𝒮.ch → Tree (thrSigF 𝔸 Fml S).R X}
    (hk : FunSupports (↑D : Set 𝔸) k)
    (hv : ∀ b, b = 𝒮.l ∨ b = 𝒮.r → ValidRuns M sem Q Sp D (k b) p) :
    ValidRuns M sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) k) p := by
  let root : Tree (thrSigF 𝔸 Fml S).R X := Tree.node ⟨.inl 𝒮.ch.kind, 𝒮.ch.arg⟩ k
  have hs := 𝒮.supports_thrF_bind hk
  rw [𝒮.thrF_op_bind] at hs ⊢
  refine ⟨hs, ?_⟩
  intro E _ D₁ q t T o hD start ho fit D' σ' q' run
  suffices key : ∀ (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q),
      (sys M sem E).Reach u (D', σ', q') → ∀ U, u.2.1 = Cfg.one U t root p o →
      D ⊆ u.1 → Start E u.1 U t p o u.2.2 → OkAt M sem Q Sp t D' σ' from
    key _ run T rfl hD start
  intro u hr
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro U he _ _
    change σ' = _ at he
    subst σ'
    refine ⟨?_, (fun _ _ _ e => by cases e), ?_⟩
    · rintro ⟨s, a, r, hit, fault⟩
      obtain rfl : s = t := Finset.mem_singleton.1 (FMap.mem_dom_of_eq_some hit)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((FMap.val_single_self ..).symm.trans hit))
      have bad := LocalOutcomes.thrFault_base_iff.1 fault
      have heq := (LocalOutcomes.actionFault_iff_of_pers 𝒮.persAct
        (𝒮.supp_ch ▸ Finset.empty_subset _)).1 bad
      rw [𝒮.step_eq] at heq
      cases heq
    · intro κ r hit
      have e := (Prod.mk.inj (Option.some.inj ((FMap.val_single_self ..).symm.trans hit))).1
      cases Tree.node_act_inj e
  | head tr rest ih =>
    intro U he sub st
    rcases tr with step | ⟨acc, move⟩
    · cases step with
      | @mk G σ σ₁ q₁ s B N z hz step _ =>
        change σ = _ at he
        subst σ
        have he : s = t := Finset.mem_singleton.1 step.mem_pool
        subst s
        obtain ⟨e, w, b, w', x, _, hj, ⟨O, hO, mem, hb, _⟩, hx, _, dest⟩ :=
          step.base_inv (show (Cfg.one U t root p o).pool.val t = some (root, p) from FMap.val_single_self ..)
        obtain ⟨_, eqw, sides⟩ := 𝒮.mem_inv hO mem hb
        subst w'
        obtain rfl : x = p.1 := join_cancel hx hj.1
        rw [dest, Cfg.one_setThr'] at rest
        have grow : G ⊆ G ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
        exact (hv b sides).runs E _ q₁ t U o (sub.trans grow) (st.mono grow) ho
          (fits_one_iff.1 ⟨z, hz⟩) D' σ' q' rest
    · cases move with
      | @mk G σ σ₁ q₁ q₂ B N l z hz env mv fit fresh =>
        change σ = _ at he
        subst σ
        have em : (sys M sem E).move (G, Cfg.one U t root p o, q₁) acc
            (G ∪ N ∪ supp z.1, σ₁, q₂) := .mk hz env mv fit fresh
        have known := Known.move (st.known (hs.mono (Finset.coe_subset.2 sub))) em
        have dest := move_before mv
        rw [dest] at known
        exact ih σ₁.toTbl dest (sub.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          known.start

theorem RunChoice.validRuns_choice
    (h : ValidRuns M sem Q Sp D c p) (h' : ValidRuns M sem Q Sp D c' p) :
    ValidRuns M sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c')) p := by
  refine valid_pick 𝒮 (𝒮.funSupports_pick h.sup h'.sup) ?_
  rintro b (rfl | rfl)
  · rw [𝒮.pick_l]
    exact h
  · rw [𝒮.pick_r]
    exact h'

theorem RunChoice.validRuns_of_choice
    (h : ValidRuns M sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c')) p) :
    ValidRuns M sem Q Sp D c p ∧ ValidRuns M sem Q Sp D c' p := by
  rw [𝒮.thrF_op_bind] at h
  have branch (b : S.R 𝒮.ch) (hb : b = 𝒮.l ∨ b = 𝒮.r) :
      ValidRuns M sem Q Sp D (𝒮.pick c c' b) p := by
    have hs := Tree.supports_node_sub h.sup b
    change Supports (↑(D ∪ supp b) : Set 𝔸) (𝒮.pick c c' b) at hs
    rw [𝒮.supp_res, Finset.union_empty] at hs
    refine ⟨hs, ?_⟩
    intro E _ D₁ q t T o hD hk ho ⟨z, hf⟩ D' σ' q' hr
    let a : (thrSigF 𝔸 Fml S).Act := ⟨.inl 𝒮.ch.kind, 𝒮.ch.arg⟩
    let root : Tree (thrSigF 𝔸 Fml S).R X := Tree.node a (𝒮.pick c c')
    let σ := Cfg.one T t root p o
    have hF : FitsAt sem σ (E.part q) z := fitsAt_one_iff.1 hf
    have ht : σ.pool.val t = some (root, p) := FMap.val_single_self ..
    obtain ⟨e, he, hj⟩ := hF.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht))
    rw [Cfg.part_thr_of ht] at hj
    have ha : M.ActStep 𝒮.ch z.1 ∅ b z.1 := by
      refine ⟨_, 𝒮.step_eq _, ?_, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
      rcases hb with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hst := Pool.Step.base (sem := sem) ht he hj ha hj.1
    have hsZ := (hk.known (h.sup.mono (Finset.coe_subset.2 hD))).supp_whole hF
    have heq : D₁ ∪ (supp z.1 ∪ supp (b, z.1)) ∪ supp z.1 = D₁ := by
      rw [supp_prod, 𝒮.supp_res, Finset.empty_union,
        Finset.union_self, Finset.union_eq_left.2 hsZ, Finset.union_eq_left.2 hsZ]
    have step : (sys M sem E).step (D₁, σ, q)
        (D₁, Cfg.one T t (𝒮.pick c c' b) p o, q) := by
      have st := EStep.mk (D := D₁) hF hst (Finset.disjoint_empty_left _)
      rw [heq, Cfg.one_setThr'] at st
      exact st
    exact h.runs E D₁ q t T o hD hk ho ⟨z, hF⟩ D' σ' q' (hr.head (.inl step))
  have l := branch 𝒮.l (Or.inl rfl)
  have r := branch 𝒮.r (Or.inr rfl)
  rw [𝒮.pick_l] at l
  rw [𝒮.pick_r] at r
  exact ⟨l, r⟩

end Machine.Sched
end SSA
