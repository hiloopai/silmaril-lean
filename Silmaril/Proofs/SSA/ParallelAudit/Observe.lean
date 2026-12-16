module

public import Silmaril.SSA.ParallelAudit.Select.Thms
public import Silmaril.SSA.ParallelAudit.Witness.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlong.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeCut.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/lab-assertions-threads.md` §10.5.
New Silmaril proofs for the observable cases using his functional ghost action.
See NOTICES/KrishnaswamiSSA for provenance. -/

public section

universe u

namespace SSA

open Nom SepAlg Machine
open scoped Pointwise ProdAlg

variable {𝔸 W Fml : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Srt : Type u} {El : Srt → Type u} [∀ t, Nominal 𝔸 (El t)] {t : Srt}

namespace Pool.ParallelProofs

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem functional_iff_disjoint_frames {X : Type u} [Nominal 𝔸 X] (F : Fam 𝔸 X W) :
    F.Functional ↔ ∀ a b, a ≠ b → Disjoint (star (F.sat a) Set.univ) (star (F.sat b) Set.univ) := by
  constructor
  · intro hf a b ne
    refine Set.disjoint_left.mpr ?_
    rintro w ⟨p, g, hp, _, j⟩ ⟨q, l, hq, _, k⟩
    exact ne (hf (join_comm j) (join_comm k) hp hq)
  · intro hd w g p l q a b j k hp hq
    by_contra ne
    exact Set.disjoint_left.mp (hd a b ne) ⟨p, g, hp, trivial, join_comm j⟩ ⟨q, l, hq, trivial, join_comm k⟩

variable {F : Fam 𝔸 (El t) W} {D : Finset 𝔸} {p : Part 𝔸 W Fml} {a : El t}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem smul_observe (π : FinPerm 𝔸) :
    π • observeT S t F = observeT S t (π • F) := by
  unfold observeT
  erw [Tree.smul_op]
  rfl

theorem observe_selects (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (q : Part 𝔸 W Fml), q ∈ sem φ → π • q ∈ sem (π • φ))
    (hf : F.Functional) (hF : supp F ⊆ D) (hp : supp p ⊆ D) (ha : p.1 ∈ star (F.sat a) Set.univ) :
    supp a ⊆ D ∧
      (M.withGhostT El).SafeD sem (fun _ => {(a, p)}) (fun _ => ∅) D (Tree.thrF (observeT S t F)) p ∧
      Equiv (M.withGhostT El) sem D (Tree.thrF (observeT S t F)) (Tree.ret a) p := by
  have sa : supp a ⊆ D := by
    obtain ⟨x, y, hx, _, j⟩ := ha
    rw [supp_prod, hW _ _ _ j] at hp
    exact (hf.supp_witness hx).trans (Finset.union_subset hF
      (Finset.subset_union_left.trans (Finset.subset_union_left.trans hp)))
  have hc : Supports (↑D : Set 𝔸) (observeT S t F) := by
    intro π fix
    rw [smul_observe, smul_eq_of_fixes_supp (fun b hb => fix b (hF hb))]
  have safe : (M.withGhostT El).SafeD sem (fun _ => {(a, p)}) (fun _ => ∅) D
      (Tree.thrF (observeT S t F)) p := by
    have hs := Tree.thrF_supports (Fml := Fml) hc
    erw [observeT, Tree.op, Tree.thrF_node] at hs ⊢
    refine safeD_base hs fun g w j => ?_
    obtain ⟨x, y, hx, k⟩ := join_star ha j
    have e := withGhostT_step_observe_of (M₀ := M) hW hf k hx
    refine ⟨e.trans_ne (Option.some_ne_none _), fun B b v ⟨O, h, m, _⟩ _ => ?_⟩
    rw [Option.some.inj (h.symm.trans e)] at m
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Res.mk_empty_eq (Set.mem_singleton_iff.mp m).symm)
    refine ⟨p.1, j, ?_⟩
    erw [Tree.thrF_ret]
    exact safeD_ret (supports_ret_of_supp
      (sa.trans (Finset.subset_union_left.trans Finset.subset_union_left))) rfl
  refine ⟨sa, safe, ?_⟩
  rw [← Tree.thrF_ret]
  exact Equiv.of_agreeNom hW (withGhostT_equivariant hE) (withGhostT_noInvent hI hW) hsem hp
    hc (supports_ret_of_supp sa) (safe.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl))
    (by rw [Tree.thrF_ret]; exact safeD_ret (supports_ret_of_supp sa) trivial)
    (agreeNom_observe hW hf ha D)

end Pool.ParallelProofs

end SSA
