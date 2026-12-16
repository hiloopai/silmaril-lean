module

public import Silmaril.Proofs.SSA.Refinement.DeterministicPools.Alone
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafeTEq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqRo.Thms

/-!
# From termination on the owned state to totality on runs

Independent criteria for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.5(ii–iii). I0 excludes empty
choices everywhere. Alternatively I9 transports an available choice
on the part to the frame, so absence of blocking on the part suffices.
-/

public section

namespace SSA.Refinement.DeterministicPools.Proofs

universe u

open Nom Pool
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {s D : Finset A} {p : Part A W F} {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {t : A} {q : E.Q} {T : Tbl A W F} {o : Option F}
  {Sp : Finset A → Set (Part A W F)}
  {b : Tree S.R X}

variable (hW : NomSepAlg.W1 A W) (hM : Machine.Acts M.PersAct b) (hE : M.Equivariant)
  (hI : M.NoInvent)

open SepAlg LocalOutcomes

include hW hM in
theorem domain (hb : Supports (↑s : Set A) b) (nf : ¬ M.Faults b p.1) :
    NoFault.Domain M sem Sp s (Tree.thrF b) p := by
  refine ⟨Tree.thrF_supports hb, ?_⟩
  rintro E _ D q t T o sub st _ _ ⟨K, σ, r⟩ pre ⟨i, d, y, hit, fault⟩
  have known := st.known (Tree.thrF_supports (Fml := F) (hb.mono sub))
  have id := FMap.mem_dom_of_eq_some hit
  rcases residual hW hM known nf pre with he | ⟨U, e, h, rfl, reach, safe⟩
  · exact Finset.notMem_empty i (he ▸ id)
  obtain rfl : i = t := Finset.mem_singleton.mp id
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((FMap.val_single_self ..).symm.trans hit))
  rcases Tree.cases e with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · obtain ⟨_, _, eq, _⟩ := fault
    rw [Tree.thrF_bot] at eq
    exact Tree.bot_ne_node _ _ eq
  · obtain ⟨_, _, eq, _⟩ := fault
    rw [Tree.thrF_ret] at eq
    exact Tree.ret_ne_node _ _ _ eq
  · rw [Tree.thrF_node] at fault
    apply threadFault_node.mp fault
    intro bad
    have pers := (ClosedPoolSafety.acts_of_reaches hM reach).node.1
    exact safe ⟨_, _, a, κ, .refl .., rfl, (actionFault_iff_of_w1_pers hW pers).mp bad⟩

include hW hM in
private theorem total (hb : Supports (↑s : Set A) b) (nf : ¬ M.Faults b p.1)
    (nd : ¬ M.Diverges b p.1)
    (progress : ∀ a κ h g w, M.Reaches b p.1 (Tree.node a κ) h → Join h g w → M.step a w ≠ some ∅) :
    NoFault.RunTotal M sem Set.univ Sp s (Tree.thrF b) p := by
  intro E _ D q t T o _ sub st _ fit r
  have known := st.known (Tree.thrF_supports (Fml := F) (hb.mono sub))
  refine ⟨fun dv => nd (diverges_alone hW hM known nf dv), ?_⟩
  rintro ⟨K, σ, pre, live, _, no⟩
  obtain ⟨z, hf⟩ := fits_reach pre fit
  rcases residual hW hM known nf pre with he | ⟨U, d, h, rfl, reach, safe⟩
  · exact live he
  rcases Tree.cases d with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact nd (reach.diverges (M.diverges_bot))
  · rw [Tree.thrF_ret] at no hf
    exact no _ (.inl (.mk hf (.ret (FMap.val_single_self ..)) (Finset.disjoint_empty_left _)))
  · have pers := (ClosedPoolSafety.acts_of_reaches hM reach).node.1
    have ok : ¬ ActionFault M K a h := fun bad =>
      safe ⟨_, _, a, κ, .refl .., rfl, (actionFault_iff_of_w1_pers hW pers).mp bad⟩
    rw [Tree.thrF_node] at no hf
    obtain ⟨g, _, join, _⟩ := hf.hole (FMap.val_single_self ..)
    obtain ⟨O, eq, moves⟩ := base_outcomes hf (FMap.val_single_self ..) ok (supp z.1)
    have ne : O ≠ ∅ := fun e => progress a κ h g.1 z.1 reach join (eq.trans (congrArg some e))
    obtain ⟨out, mem⟩ := Set.nonempty_iff_ne_empty.mpr ne
    obtain ⟨_, _, _, _, fresh, _, _, step, _⟩ := (moves out).mp mem
    exact no _ (.inl (.mk hf step fresh))

include hW hM in
theorem total_of_progress (h0 : ∀ a w, M.step a w ≠ some ∅) (hb : Supports (↑s : Set A) b)
    (nf : ¬ M.Faults b p.1) (nd : ¬ M.Diverges b p.1) :
    NoFault.RunTotal M sem Set.univ Sp s (Tree.thrF b) p :=
  total hW hM hb nf nd (fun a _ _ _ w _ _ => h0 a w)

include hW in
theorem total_of_local (loc : Machine.Acts M.LocalAct b) (hb : Supports (↑s : Set A) b)
    (nf : ¬ M.Faults b p.1) (nb : ¬ M.Blocked b p.1) (nd : ¬ M.Diverges b p.1) :
    NoFault.RunTotal M sem Set.univ Sp s (Tree.thrF b) p := by
  refine total hW (loc.mono (fun _ h => h.persAct)) hb nf nd ?_
  intro a κ h g w reach join empty
  have defined : M.step a h ≠ none := fun e => nf ⟨_, _, a, κ, reach, rfl, e⟩
  obtain ⟨O, eq⟩ := Option.ne_none_iff_exists'.mp defined
  have ne : O ≠ ∅ := fun e => nb ⟨_, _, a, κ, reach, rfl, eq.trans (congrArg some e)⟩
  obtain ⟨out, mem⟩ := Set.nonempty_iff_ne_empty.mpr ne
  obtain ⟨_, _, h', ⟨_, act, hit, sub, dis⟩, fresh, _⟩ :=
    (fresh_outcome eq out (supp a ∪ supp g)).mp mem
  have actLocal := (ClosedPoolSafety.acts_of_reaches loc reach).node.1
  obtain ⟨_, _, _, eq', hit'⟩ := actLocal.move defined (join_emp h) act hit sub
    (fresh.mono_right Finset.subset_union_left) dis (join_emp h') join
    (fresh.mono_right Finset.subset_union_right)
  rw [Option.some.inj (eq'.symm.trans empty)] at hit'
  exact hit'

include hW hM hE hI in
/-- Total-mode safety of the lifted base tree implies totality on runs
under I0. This does not extend total-mode safety to arbitrary open waits. -/
theorem total_of_typed {lvl : F → ℕ} {Q : PostT A W F X} {P : PostP A W F}
    {m : WithTop ℕ} {O : Finset ℕ}
    (h0 : ∀ a w, M.step a w ≠ some ∅) (safe : M.SafeDTotRev True sem lvl Q P s (Tree.thrF b) p m O) :
    NoFault.RunTotal M sem Set.univ Sp s (Tree.thrF b) p := by
  have cont : FunSupports (↑s : Set A) (fun x : X => (Tree.ret (.inl x) : Tree S.R (Tree.End A F S X))) :=
    fun π _ x => Tree.smul_ret π _
  have nf := safe.safeD.not_faults_cut hE hI (join_emp p.1)
  have nd := safe.not_diverges_cut hE hI trivial _ _ (join_emp p.1)
  rw [Tree.cut_thrF] at nf nd
  refine total_of_progress hW hM h0 (supports_base safe.supports) ?_ (fun h => nd (h.bind_left hE cont))
  intro bad
  apply nf
  exact Machine.Halts.bind_left hE (fun π a w e => by rw [hE, e]; rfl) cont bad

end SSA.Refinement.DeterministicPools.Proofs
