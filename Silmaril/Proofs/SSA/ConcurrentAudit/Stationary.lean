module

public import Silmaril.SSA.NonblockingPaths.Op.Thms
public import Silmaril.SSA.ConcurrentAudit.Frame.Thms
public import Silmaril.SSA.Krishnaswami.Par.Triple.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiAgree.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PiSafeTEq.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms

/-! New bridges for Neel Krishnaswami's *ssa-v2*, concurrent model §5.8
and the last step of P9. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.ConcurrentAudit.Proofs

open Nom SepAlg Machine

variable {A W X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {J K : Tree S.R X → W → Prop} {h w : W}
  {c c' : Tree S.R X} {D : Finset A}

theorem stationary_iff (he : M.Equivariant) (hi : M.NoInvent)
    (sc : Supports (↑D : Set A) c) (sc' : Supports (↑D : Set A) c')
    (ag : M.AgreeNom D c c' w) :
    M.out c w = M.out c' w ↔ (M.Faults c w ↔ M.Faults c' w) := by
  rw [out_eq_iff]
  refine ⟨And.left, fun nf => ⟨nf, fun _ => ?_⟩⟩
  exact ⟨fun _ => ⟨ag.exitsTo he, ag.symm.exitsTo he⟩,
    ag.diverges he hi sc, ag.symm.diverges he hi sc'⟩

theorem fixed_agreement (he : M.Equivariant) (hi : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    (sc : Supports (↑D : Set A) c) (sc' : Supports (↑D : Set A) c')
    (hj : M.PersInv J) (hc : J c h) (hk : M.PersInv K) (hc' : K c' h)
    (ag : M.AgreeNom D c c' h) : M.Agree c c' {h} := by
  rintro _ rfl f w j
  obtain ⟨l, r⟩ := agreeNom_iff.mp (ag.mono (Finset.subset_union_left (s₂ := supp f)))
  have ag' := agreeNom_iff.mpr ⟨frame_refinement w1 hj hc l j Finset.subset_union_right,
    frame_refinement w1 hk hc' r j Finset.subset_union_right⟩
  have sub := Finset.coe_subset.mpr (Finset.subset_union_left (s₁ := D) (s₂ := supp f))
  exact (stationary_iff he hi (sc.mono sub) (sc'.mono sub) ag').mpr
    (iff_of_false (hj.not_faults hc j) (hk.not_faults hc' j))

theorem fixed_ro (he : M.Equivariant) (hi : M.NoInvent) (sc : Supports (↑D : Set A) c)
    (ro : M.psiRo X D c h) : M.Ro c {h} := by
  rintro _ rfl f w j
  obtain ⟨nf, ag | ⟨x, ag⟩⟩ := ro f w j
  · refine ⟨nf, .inl ⟨ag.symm.diverges he hi ?_ (M.diverges_bot), fun o ex => ?_⟩⟩
    · exact fun π _ => Tree.smul_bot π
    · obtain ⟨_, _, _, e, -⟩ := ag.exitsTo he ex
      exact M.not_exits_bot e
  · refine ⟨nf, .inr ⟨x, ag.symm.exitsTo he ⟨∅, x, w, .ret _ _, rfl⟩,
      fun div => M.not_diverges_ret (ag.diverges he hi ?_ div), fun o ex => ?_⟩⟩
    · exact sc.mono (Finset.coe_subset.mpr Finset.subset_union_left)
    · obtain ⟨B, y, w', e, rfl⟩ := ag.exitsTo he ex
      obtain ⟨rfl, rfl, rfl⟩ := M.exits_ret_iff.mp e
      rfl

private theorem alone (hj : M.PersInv J) {B : Finset A} {x : X} {w' f : W}
    (e : M.Exits c w B x w') :
    ∀ {h}, J c h → Join h f w → ∃ k, Join k f w' ∧ M.Exits c h B x k := by
  induction e with
  | ret => exact fun _ j => ⟨_, j, .ret _ _⟩
  | step st _ ih =>
    intro h hc j
    obtain ⟨k, j', hc'⟩ := hj.frame hc j st
    obtain ⟨k', jf, e⟩ := ih hc' j'
    exact ⟨k', jf, .step (hj.step_alone hc j st j') e⟩

theorem fixed_nb (hi : M.NoInvent) (sc : Supports (↑D : Set A) c)
    (hj : M.PersInv J) (hc : J c h) (nb : M.psiNb X D c h) : M.Nb D c {h} := by
  rintro _ rfl f w j
  obtain ⟨nf, atW⟩ := nb f w j
  refine ⟨nf, ?_, fun B x w' e _ => ?_⟩
  · rcases atW (Env.triv A W) _ PUnit.unit PUnit.unit subset_rfl (Env.triv_named _)
      (Env.triv_supports _ _) (Env.triv_fits _ _) _ _ _ _ (.refl _ _ _ _) with
      ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, r, d⟩
    · exact .inr ⟨_, _, _, _, e.exits_triv.1, rfl⟩
    · exact .inl (r.reaches_triv.diverges (ADiv.diverges_triv d))
  · obtain ⟨k, jf, ek⟩ := alone hj e hc j
    exact ⟨k, jf, ek.supp_subset_union hi sc⟩

open scoped ProdAlg

theorem pool_fixed {F : Type u} [Nominal A F] {sem : F → Set (Part A W F)}
    (he : M.Equivariant) (hi : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    (hs : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (sc : Supports (↑D : Set A) c) (sc' : Supports (↑D : Set A) c')
    (eq : Pool.Equiv M sem D (Tree.thrF c) (Tree.thrF c') (h, emp)) :
    M.Agree c c' {h} := by
  rintro k hk f w j
  obtain rfl : k = h := hk
  have sub := Finset.subset_union_left (s₁ := D) (s₂ := supp w)
  have sup := sc.mono (Finset.coe_subset.mpr sub)
  have sup' := sc'.mono (Finset.coe_subset.mpr sub)
  have jf : Join ((k, emp) : Part A W F) (f, emp) (w, emp) := ⟨j, join_emp _⟩
  have eq' := (eq.frame w1 hs jf).mono sub
  have ag := eq'.agreeNom w1 he hi hs sup sup' Finset.subset_union_right
  have safe {t : Tree S.R X} (ht : Pool.SafeRet M sem D (Tree.thrF t) (k, emp)) :
      ¬ M.Faults t w := by
    have nf := SafeD.not_faults_cut he hi ht j
    rw [Tree.cut_thrF] at nf
    exact not_faults_of_bind he (Tree.funSupports_ret_inl (↑D : Set A)) nf
  exact (stationary_iff he hi sup sup' ag).mpr (iff_of_false (safe eq.1.safe) (safe eq.1.safe'))

open NonblockingPaths.Op

private theorem not_ends {a : S.Act} {k : S.R a → Tree S.R X} {g : W}
    {q q' : (stationary A g).Q} (bad : ¬ ∃ w, Join h g w) (eq : Tree.node a k = c) :
    ¬ M.AEnds (stationary A g) D c h q q' := by
  rintro (⟨_, _, _, _, e⟩ | ⟨_, _, _, _, r, d⟩)
  · cases e with
    | ret => exact Tree.ret_ne_node _ _ _ eq.symm
    | move m => exact m.elim
    | step j => exact bad ⟨_, j⟩
  · cases r with
    | refl =>
      rcases d.unfold with b | ⟨w, _, _, _, _, j, _⟩
      · exact Tree.bot_ne_node _ _ (eq.trans b).symm
      · exact bad ⟨w, j⟩
    | step j => exact bad ⟨_, j⟩
    | move m => exact m.elim

/-- At a frame incompatible with the initial part, return can still exit.
An action node can neither exit nor diverge there if the frame stands still. -/
theorem incompatible_start {a : S.Act} {k : S.R a → Tree S.R X} {g : W}
    (bad : ¬ ∃ w, Join h g w) :
    (∀ x : X, M.AExits (stationary A g) D (Tree.ret x) h .unit ∅ ∅ x h .unit) ∧
      ¬ M.AEnds (stationary A g) D (Tree.node a k) h .unit .unit := by
  exact ⟨fun _ => .ret _ _ _ _, not_ends bad rfl⟩

/-- Removing initial fit from `NbAt` adds exactly universal compatibility
for any tree headed by an action. The empty part has that compatibility. -/
theorem nb_without_fit_iff {a : S.Act} {k : S.R a → Tree S.R X} :
    (∀ (E : Env A W) [MulAction (FinPerm A) E.Q] (G : Finset A) (q q' : E.Q),
      D ∪ supp h ⊆ G → E.Named G → Supports (↑G : Set A) q →
      ∀ B N c' h', M.ARuns E G (Tree.node a k) h q B N c' h' q' →
        M.AEnds E G (Tree.node a k) h q q') ↔
      M.NbAt D (Tree.node a k) h ∧ ∀ g, ∃ w, Join h g w := by
  constructor
  · intro all
    refine ⟨fun E _ G q q' sub named sq _ => all E G q q' sub named sq, fun g => ?_⟩
    by_contra bad
    let G := D ∪ supp h ∪ supp g
    exact (incompatible_start bad).2 (all (stationary A g) G .unit .unit Finset.subset_union_left
      (stationary_named Finset.subset_union_right) (fun _ _ => rfl) ∅ ∅ _ _ (.refl _ _ _ _))
  · rintro ⟨nb, compat⟩ E _ G q q' sub named sq
    exact nb E G q q' sub named sq (compat _)

end SSA.ConcurrentAudit.Proofs
