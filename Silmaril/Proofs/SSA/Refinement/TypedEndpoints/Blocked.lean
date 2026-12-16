module

public import Silmaril.SSA.Refinement.TypedEndpoints.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqAgreeCut.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.TEqChoice.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlongPeak.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
import Silmaril.Proofs.SSA.Refinement.TypedEndpoints.Segment

/-!
# A blocked action in the first segment

New proofs of **Neel Krishnaswami**'s obstruction in *ssa-v2*,
`notes/concurrent/refinement.md` §4.4 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
Use his scheduler and frame comparisons. Persistence extends blocking
at the owned state to every fitting frame.
-/

public section

namespace SSA.Refinement.TypedEndpoints.Proofs

universe u

open Nom Pool
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {s D : Finset A}

variable (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

open Machine SepAlg

variable (flip : M.Sched) {a : S.Act} {x : X} {h : W}

private theorem blocked_in_frame (pers : M.PersAct a) (blocked : M.step a h = some ∅)
    {g w : W} (j : Join h g w) : M.step a w = some ∅ := by
  have defined : M.step a h ≠ none := by rw [blocked]; exact Option.some_ne_none _
  cases eq : M.step a w with
  | none => exact (pers.safe defined j eq).elim
  | some O =>
    congr 1
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro o mem
    obtain ⟨B, b, y, ⟨O', out, hm, sub, fresh⟩, avoid, _⟩ :=
      (LocalOutcomes.fresh_outcome eq o (supp a)).mp mem
    obtain ⟨v, jv⟩ := pers.frame defined j out hm sub avoid fresh
    obtain ⟨V, he, hv⟩ := pers.move defined j out hm sub avoid fresh jv (join_emp h)
      (join_emp v) (by simp [NomSepAlg.supp_emp])
    rw [Option.some.inj (he.symm.trans blocked)] at hv
    exact hv

include hW hE hI in
theorem blocked_agree (pers : M.PersAct a) (blocked : M.step a h = some ∅)
    (ha : supp a ⊆ s) (hx : supp x ⊆ s) (hh : supp h ⊆ s) :
    M.AgreeNom s (flip.oplus (Tree.node a fun _ => Tree.ret x) (Tree.ret x)) (Tree.ret x) h := by
  let ret : Tree S.R X := Tree.ret x
  let wait := Tree.node a fun _ => ret
  have sr : Supports (↑s : Set A) ret := Tree.supports_ret_iff.mpr ((supp_supports x).mono hx)
  have sw : Supports (↑s : Set A) wait := Tree.supports_node_const ((supp_supports a).mono ha) sr
  have sc := flip.supports_oplus sw sr
  -- Returns bounds completed paths. Here the left arm has no first step.
  have bound : M.Returns h x 1 wait h := by
    unfold wait
    rw [Tree.node_eq_op_bind]
    refine .op (fun _ => id) ?_
    intro g w B y w' v j st _
    obtain ⟨O, _, he, mem, _⟩ := st.node_inv
    rw [Option.some.inj (he.symm.trans (blocked_in_frame pers blocked j))] at mem
    exact mem.elim
  have lower := (bound.refNom hh hx).relHalf hE sr hh
  have idRet : M.RelHalf (fun _ x y _ => x = y) s ret ret h := RelHalf.ret (fun _ _ => rfl)
  apply agreeNom_iff.mpr
  constructor
  · apply RelHalf.refNom hI hW sc sr hh
    apply flip.relHalf_bind
    rintro b (rfl | rfl)
    · rw [flip.pick_l]; exact lower
    · rw [flip.pick_r]; exact idRet
  · apply RelHalf.refNom hI hW sr sc hh
    apply RelHalf.of_step_right _ idRet
    intro g w _
    have e := Tree.node_eq_op_bind flip.ch (flip.pick wait ret)
    have st := flip.step_node (flip.pick wait ret) (s := s) (by rw [e]; exact sc) (.inr rfl) w
    rwa [flip.pick_r, e] at st

omit [Nominal A F] [Nominal A X] in
private theorem lift_choice (b e : Tree S.R X) :
    (Tree.thrF (flip.oplus b e) : Tree (thrSigF A F S).R X) =
      Tree.bind (Tree.thrF (Tree.op flip.ch)) (flip.pick (Tree.thrF b) (Tree.thrF e)) := by
  rw [Sched.oplus, Tree.thrF_bind]
  congr 1
  funext i
  exact flip.pick_map Tree.thrF b e i

include hW hE hI in
theorem blocked_teq (pers : M.PersAct a) (blocked : M.step a h = some ∅)
    (ha : supp a ⊆ s) (hx : supp x ⊆ s) (hh : supp h ⊆ s) :
    let b := flip.oplus (Tree.node a fun _ => Tree.ret x) (Tree.ret x)
    let p : Part A W F := (h, emp)
    M.TEqRev sem (fun _ => {(x, p)}) (fun _ => ∅) s (Tree.thrF b) (Tree.thrF (Tree.ret x)) p := by
  intro b p
  let ret : Tree S.R X := Tree.ret x
  let wait := Tree.node a fun _ => ret
  have sr : Supports (↑s : Set A) ret := Tree.supports_ret_iff.mpr ((supp_supports x).mono hx)
  have sw : Supports (↑s : Set A) wait := Tree.supports_node_const ((supp_supports a).mono ha) sr
  have hp : supp p ⊆ s := by simpa [p, supp_prod, NomSepAlg.supp_emp] using hh
  let Q := fun _ : Finset A => ({(x, p)} : Set (X × Part A W F))
  have r : M.SafeDRev sem Q (fun _ => ∅) s (Tree.thrF ret) p := by
    rw [show ret = Tree.ret x from rfl, Tree.thrF_ret]
    exact safeD_retRev (Tree.supports_ret_iff.mpr ((supp_supports x).mono hx)) rfl
  have w : M.SafeDRev sem Q (fun _ => ∅) s (Tree.thrF wait) p := by
    have sup := Tree.thrF_supports (Fml := F) sw
    unfold wait at sup ⊢
    rw [Tree.thrF_node] at sup ⊢
    refine safeD_baseRev sup ?_
    intro g v j
    have eq := blocked_in_frame pers blocked j
    refine ⟨by rw [eq]; exact Option.some_ne_none _, ?_⟩
    rintro B y v' ⟨O, he, mem, _⟩ _
    rw [Option.some.inj (he.symm.trans eq)] at mem
    exact mem.elim
  have l : M.SafeDRev sem Q (fun _ => ∅) s (Tree.thrF b) p := by
    rw [show b = flip.oplus wait ret from rfl, lift_choice]
    exact flip.safeD_choice (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) w r
  apply TEqRev.of_agreeNom_cut hE hI hW monotone_const monotone_const hp l r
  exact agree_cut hW hE hI hp (flip.supports_oplus sw sr) sr
    (blocked_agree hW hE hI flip pers blocked ha hx hh)

omit [Nominal A X] in
theorem blocked_endpoints (t : A) (x : X) (blocked : M.step a h = some ∅) :
    let b := flip.oplus (Tree.node a fun _ => Tree.ret x) (Tree.ret x)
    let p : Part A W F := (h, emp)
    let E := Pool.Env.still X (emp : Part A W F)
    StuckAt M sem E D (Cfg.one Tbl.nil t (Tree.thrF b) p none) .unit .unit ∧
      ¬ StuckAt M sem E D (Cfg.one Tbl.nil t (Tree.ret x) p none) .unit .unit := by
  intro b p E
  refine ⟨?_, not_stuckAt_ret ⟨_, fitsAt_one (join_emp h)⟩⟩
  let wait : Tree (thrSigF A F S).R X := Tree.thrF (Tree.node a fun _ => Tree.ret x)
  let k := flip.pick wait (Tree.thrF (Tree.ret x))
  let σ := Cfg.one Tbl.nil t (Tree.thrF b) p none
  let τ := Cfg.one Tbl.nil t wait p none
  have val : σ.pool.val t =
      some (Tree.node (⟨.inl flip.ch.kind, flip.ch.arg⟩ : (thrSigF A F S).Act) k, p) := by
    simp only [σ, Cfg.one, FMap.val_single, ↓reduceIte]
    unfold b
    rw [lift_choice, flip.thrF_op_bind]
  have fit : FitsAt sem σ (E.part .unit) p := fitsAt_one (join_emp h)
  obtain ⟨f, rest, j⟩ := fit.prod.take (i := Slot.thr t) (Cfg.thr_mem_slots.mpr (by simp [σ, Cfg.one]))
  have join : Join p f p := by simpa [Cfg.part, val] using j
  have act : M.ActStep flip.ch p.1 ∅ flip.l p.1 :=
    ⟨_, flip.step_eq _, Or.inl rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  have st := Pool.Step.base (sem := sem) val rest join act (part_join_iff.mp join).1
  have target : σ.setThr t (k flip.l) (p.1, p.2) = τ := by
    rw [show k flip.l = wait from flip.pick_l _ _]
    exact Cfg.one_setThr' _ _ _ _ _ _ _
  rw [target] at st
  refine ⟨_, τ, Relation.ReflTransGen.single (.inl (EStep.mk fit st (Finset.disjoint_empty_left _))),
    Finset.singleton_ne_empty _, ?_, ?_⟩
  · unfold τ wait
    rw [Tree.thrF_node]
    exact one_not_atBot
  · rintro _ (s | ⟨_, mv⟩)
    · cases s with
      | @mk _ _ _ _ i _ _ _ _ step _ =>
        have eq : i = t := Finset.mem_singleton.mp step.mem_pool
        subst i
        apply LocalOutcomes.step_not_waits (show FitsAt sem τ (E.part .unit) p from fitsAt_one (join_emp h))
          (FMap.val_single_self ..) step
        unfold wait
        rw [Tree.thrF_node, LocalOutcomes.waits_node]
        exact blocked
    · cases mv with
      | mk _ offer _ _ _ => exact offer

theorem blocked_not_le (t : A) (x : X) (blocked : M.step a h = some ∅) :
    let b := flip.oplus (Tree.node a fun _ => Tree.ret x) (Tree.ret x)
    ¬ NoFault.LeS M sem (fun _ => ∅) s (Tree.thrF b) (Tree.thrF (Tree.ret x)) (h, emp) := by
  intro b le
  let p : Part A W F := (h, emp)
  let E := Pool.Env.still X (emp : Part A W F)
  let D := insert t (s ∪ supp p)
  have start : Start E D Tbl.nil t p none .unit :=
    ⟨Pool.Env.still_named (by simp [NomSepAlg.supp_emp]), Finset.mem_insert_self .., Tbl.supports_nil,
      Finset.subset_union_right.trans (Finset.subset_insert ..), by simp, fun _ _ => rfl⟩
  obtain ⟨yes, no⟩ := blocked_endpoints (sem := sem) (D := D) flip t x blocked
  rw [Tree.thrF_ret] at le
  exact no ((le.pool E D .unit t Tbl.nil none (Finset.subset_union_left.trans (Finset.subset_insert ..))
    start (stopOk_empty _) ⟨_, fitsAt_one (join_emp h)⟩).extra _ rfl .unit yes)

include hW hM hE hI hsem flip in
theorem i0_iff_teq [Nonempty X] :
    (∀ a w, M.step a w ≠ some ∅) ↔
      ∀ (Q : Finset A → Set (X × Part A W F)) Sp s c d p, Monotone Q → Monotone Sp →
        M.TEqRev sem Q Sp s c d p → NoFault.EquivS M sem Sp s c d p := by
  constructor
  · intro i0 Q Sp s c d p hQ hSp eq
    exact equiv_of_teq hW hM hE hI hsem i0 hQ hSp eq
  · intro bridge a w blocked
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨t⟩ := Infinite.nonempty A
    let s : Finset A := supp a ∪ supp x ∪ supp w
    have eq := blocked_teq (s := s) (sem := sem) (x := x) hW hE hI flip (hM a) blocked
      (Finset.subset_union_left.trans Finset.subset_union_left)
      (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right
    exact blocked_not_le flip t x blocked (bridge _ _ _ _ _ _ monotone_const monotone_const eq).1

include hW hM hE hI hsem flip in
theorem i0_iff_agreeNom [Nonempty X] :
    (∀ a w, M.step a w ≠ some ∅) ↔
      ∀ s (b e : Tree S.R X) (p : Part A W F), supp p ⊆ s →
        Supports (↑s : Set A) b → Supports (↑s : Set A) e →
        M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) s (Tree.thrF b) p →
        M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) s (Tree.thrF e) p →
        M.AgreeNom s b e p.1 → NoFault.EquivS M sem (fun _ => ∅) s (Tree.thrF b) (Tree.thrF e) p := by
  constructor
  · intro i0 s b e p hp hb he hc hd eq
    exact equiv_of_agreeNom hW hE hI hsem i0 hp hb he hc hd eq
  · intro bridge a w blocked
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨t⟩ := Infinite.nonempty A
    let s : Finset A := supp a ∪ supp x ∪ supp w
    have ha : supp a ⊆ s := Finset.subset_union_left.trans Finset.subset_union_left
    have hx : supp x ⊆ s := Finset.subset_union_right.trans Finset.subset_union_left
    have hw : supp w ⊆ s := Finset.subset_union_right
    have sr : Supports (↑s : Set A) (Tree.ret x : Tree S.R X) :=
      Tree.supports_ret_iff.mpr ((supp_supports x).mono hx)
    have sb := flip.supports_oplus (Tree.supports_node_const ((supp_supports a).mono ha) sr) sr
    have eq := blocked_teq (sem := sem) hW hE hI flip (hM a) blocked ha hx hw
    have comp := bridge _ _ _ _ eq.unfold.part sb sr
      (eq.unfold.safe.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl))
      (eq.unfold.safe'.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl))
      (blocked_agree hW hE hI flip (hM a) blocked ha hx hw)
    exact blocked_not_le flip t x blocked comp.1

end SSA.Refinement.TypedEndpoints.Proofs
