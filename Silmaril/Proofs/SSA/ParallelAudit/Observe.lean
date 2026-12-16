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

section Exists

variable {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  {ty : HoleTy 𝔸 W Fml H} {r r' : Fill 𝔸 (ghostSig 𝔸 S El W) Fml H} {s : Finset 𝔸}
  (P : El t → (k : H.Kind) → H.Arg k → Set (Part 𝔸 W Fml))
  (G : (k : H.Kind) → H.Arg k → Fam 𝔸 (El t) W)

theorem ctxEq_functional_exists [Nonempty Fml] [Nonempty (El t)]
    (hs : ∀ k, FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (G k))
    (hf : ∀ k z, (G k z).Functional)
    (hP : ∀ a k z p, p ∈ P a k z → p.1 ∈ star ((G k z).sat a) Set.univ)
    (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, M.LocalAct a) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (he : Fill.CtxEq (M.withGhostT El) sem (ty.withWitness P) s r.ignoreWitness r'.ignoreWitness) :
    Fill.CtxEq (M.withGhostT El) sem (ty.unionPre P) s r r' := by
  refine Fill.ctxEq_observed_exists P (fun k z => Tree.thrF (observeT S t (G k z))) ?_ ?_
    hW (withGhostT_persAct hL hW) (withGhostT_equivariant hE) (withGhostT_noInvent hI hW) hsem he
  · intro k π fix z
    rw [Tree.smul_thrF, smul_observe, hs k π fix z]
  · rintro k z D p hz hp ⟨a, ha⟩
    have hG := (supp_subset ((hs k).apply z)).trans (Finset.union_subset (Finset.empty_subset _) hz)
    obtain ⟨sa, safe, eq⟩ := observe_selects hW hE hI hsem (hf k z) hG hp (hP a k z p ha)
    exact ⟨a, sa, ha, safe, eq⟩

end Exists

section Binary

variable {𝔸 W Fml : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  {S H : ActSig} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Srt : Type} {El : Srt → Type} [∀ t, Nominal 𝔸 (El t)] {t : Srt}
  {ty : HoleTy 𝔸 W Fml H} {r r' : Fill 𝔸 (ghostSig 𝔸 S El W) Fml H}
  (P : Bool → (k : H.Kind) → H.Arg k → Set (Part 𝔸 W Fml))
  (G : (k : H.Kind) → H.Arg k → Fam 𝔸 (El t) W) (bit : El t → Bool)

theorem ctxEq_functional_union [Nonempty Fml]
    (hs : ∀ k, FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (G k))
    (hf : ∀ k z, (G k z).Functional) (hb : ∀ (π : FinPerm 𝔸) a, bit (π • a) = bit a)
    (hP : ∀ i k z p, p ∈ P i k z → ∃ a, bit a = i ∧ p.1 ∈ star ((G k z).sat a) Set.univ)
    (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, M.LocalAct a) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (he : ∀ i, Fill.CtxEq (M.withGhostT El) sem {ty with pre := P i} ∅ r r') :
    Fill.CtxEq (M.withGhostT El) sem (ty.unionPre P) ∅ r r' := by
  let d : El t → Tree (thrSigF 𝔸 Fml (ghostSig 𝔸 S El W)).R Bool := fun a => Tree.ret (bit a)
  have hd : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) d := by
    intro π _ a
    unfold d
    rw [Tree.smul_ret, hb]
    rfl
  refine Fill.ctxEq_observed_union P (fun k z => (Tree.thrF (observeT S t (G k z))).bind d) ?_ ?_
    hW (withGhostT_persAct hL hW) (withGhostT_equivariant hE) (withGhostT_noInvent hI hW) hsem he
  · intro k π fix z
    rw [Tree.smul_bind, Tree.smul_thrF, smul_observe, hs k π fix z]
    congr 1
    funext a
    rw [hd π fix, smul_inv_smul]
  · rintro k z D p hz hp ⟨i, hi⟩
    obtain ⟨a, rfl, ha⟩ := hP i k z p hi
    have hG := (supp_subset ((hs k).apply z)).trans (Finset.union_subset (Finset.empty_subset _) hz)
    obtain ⟨sa, safe, eq⟩ := observe_selects hW hE hI hsem (hf k z) hG hp ha
    have ret : ∀ E : Finset 𝔸, D ⊆ E →
        (M.withGhostT El).SafeD sem (fun _ => {(bit a, p)}) (fun _ => ∅) E (d a) p :=
      fun E h => safeD_ret (supports_mono (Finset.union_subset (Finset.empty_subset _) (sa.trans h))
        (hd.apply a)) rfl
    have safe' : (M.withGhostT El).SafeD sem (fun _ => {(bit a, p)}) (fun _ => ∅) D
        ((Tree.thrF (observeT S t (G k z))).bind d) p := by
      apply SafeD.bind hd (Finset.empty_subset _) safe
      intro E b q h _ hbp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbp
      exact ret E h
    refine ⟨bit a, hi, safe', ?_⟩
    change Equiv (M.withGhostT El) sem D _ (d a) p
    rw [← Tree.ret_bind a d]
    apply Equiv.bind_left hW (withGhostT_persAct hL hW) (withGhostT_equivariant hE)
      (withGhostT_noInvent hI hW) hsem hd (Finset.empty_subset _) eq
      (safe'.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl))
    rw [Tree.ret_bind]
    exact (ret D (Finset.Subset.refl _)).conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)

end Binary

end Pool.ParallelProofs

end SSA
