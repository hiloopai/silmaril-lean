module

public import Silmaril.SSA.Refinement.Outer.Segment.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitNb.Thms

/-!
# Segment nonblocking excludes reachable deadlocks under I0

The start of the run invariant follows Krishnaswami’s `NbU.of_piSafe`.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Refinement.Outer

open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
  {c d : Tree (thrSigF 𝔸 Fml S).R X}

variable (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
  (hP : ∀ a, M.PersAct a)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (h0 : ∀ a w, M.step a w ≠ some ∅)

namespace Proofs

include h0 in
theorem not_stuck_of_nb {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (nb : M.PiSafeRev sem M.psiNb (thrGen .nb) Q Sp D c p)
    {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {K : Finset 𝔸}
    {q q' : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (sub : D ⊆ K) (st : Start E K T t p o q) (ok : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T t c p o) (E.part q)) :
    ¬ StuckAt M sem E K (Cfg.one T t c p o) q q' := by
  rintro ⟨L, σ, run, live, dead⟩
  have good := good_one_of_safeDRev hs sub ok fit
  have tok : StopOk sem Sp (tokOne t o |>.val t) := (tokOne_val_self t o).symm ▸ ok
  have one : ∀ i x r, (Cfg.one T t c p o).pool.val i = some (x, r) →
      i = t ∧ x = c ∧ r = p := by
    intro i x r hit
    have e : i = t := Finset.mem_singleton.mp
      ((FMap.dom_single t (c, p)) ▸ FMap.mem_dom_of_eq_some hit)
    subst i
    exact ⟨rfl, Prod.mk.inj (Option.some.inj (hit.symm.trans (FMap.val_single_self _ _)))⟩
  have init : NbInv M sem E (K, Cfg.one T t c p o, q) (K, Cfg.one T t c p o, q) := by
    refine NbInv.start good ?_ (fun i x r h => ?_) (fun i x r h _ => ?_)
    · show (FMap.single t (c, p)).dom ⊆ K
      rw [FMap.dom_single]
      exact Finset.singleton_subset_iff.mpr st.id
    · obtain ⟨rfl, rfl, rfl⟩ := one i x r h
      exact NbFresh.mid ⟨D, sub, nb.conseq (fun _ => Set.subset_univ _) (StopOk.stopPost tok)⟩
    · obtain ⟨rfl, rfl, rfl⟩ := one i x r h
      exact Machine.psiNb_mono nb.unfold.seg sub
  have inv := init.reach run
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr live
  obtain ⟨⟨x, r⟩, hx⟩ := FMap.mem_dom_iff.mp hi
  obtain ⟨z, hz⟩ := inv.good.fits
  have waits := ((LocalOutcomes.disabled_iff hz
    (LocalOutcomes.reachRev_not_localFault good run) dead.1).mp dead.2).1 i x r hx
  have atEnd : σ.AtEnd i := by
    rcases (LocalOutcomes.waits_iff_of_progress h0 _).mp waits with
      ⟨ℓ, κ, _, rfl, _⟩ | ⟨j, κ, _, rfl, _⟩
    · exact ⟨_, _, _, hx, Tree.cut_thr .acquire ℓ κ⟩
    · exact ⟨_, _, _, hx, Tree.cut_thr .join j κ⟩
  obtain ⟨v, step⟩ := nb_progress inv.good inv.mid atEnd
  exact dead.2 v (.inl step)

include h0 in
theorem five_of_nb {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (nb : M.PiSafeRev sem M.psiNb (thrGen .nb) Q Sp D c p)
    (le : Pool.LeSRev M sem Sp D c d p) : NoFault.LeS M sem Sp D c d p := by
  refine ⟨NoFault.Domain.of_safe le.safe, NoFault.Domain.of_safe le.safe',
    fun E _ K q t T o sub st ok fit => ⟨showsLeS_iff.mp le.shows E K q t T o sub st ok fit, ?_⟩⟩
  rintro _ rfl _ hit
  exact (not_stuck_of_nb h0 le.safe nb sub st ok fit hit).elim

include hW hE hI hP hsem h0 in
/-- At a return type the deterministic generators permit only returns
at the end of the cut. Neither machine tree need be syntactically a lift. -/
theorem runs_of_four {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hp : supp p.1 ⊆ D) (le : Pool.LeRev M sem D d c p)
    (nb : M.PiSafeRev sem M.psiNb (thrGen .nb) Q (fun _ => ∅) D d p)
    (det : M.PiSafeRev sem M.psiDet (thrGen .det) Q' (fun _ => ∅) D c p)
    (nd : ¬ M.Diverges (Tree.cut c) p.1) :
    Pool.EquivRet M sem D d c p := by
  have x := le.safe.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  have y := le.safe'.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  have h := five_of_nb h0 nb le
  have back := reverse hW hE hI hP hsem h0 hp le.safe' det.unfold.seg
    (Machine.PiSafeRev.ends_exits det fun _ _ _ gen => thrGen_det gen) nd h
  exact ⟨(RunOrder.leR_iff x y).mpr h, (RunOrder.leR_iff y x).mpr back⟩

end Proofs

end SSA.Refinement.Outer
