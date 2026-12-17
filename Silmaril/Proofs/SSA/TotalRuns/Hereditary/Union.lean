module

public import Silmaril.SSA.TotalRuns.Hereditary.Defs
public import Silmaril.SSA.Refinement.NoFault.Bridge.Union.Thms

/-! The first local fault would belong to one of the two readings of a split.
For **Neel Krishnaswami**’s SC semantics, *ssa-v2*, concurrent total runs §10.4. -/

@[expose] public section
universe u
namespace SSA.TotalRuns.Hereditary.Proofs

open Pool SC.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}

variable {cl : Prop} {D U : Finset A} {σ τ : Cfg A S W F X} {i : A}
  {p g : Part A W F} {o : Option F} {c : Tree (thrSigF A F S).R X} {rk : A → Ordinal.{u}}

variable (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
  (hs : ∀ (π : FinPerm A) f, ∀ p ∈ sem f, π • p ∈ sem (π • f))

include hw hp he hi hs

theorem sound {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}
    (kn : Known E D σ q) (fit : Fits sem σ (E.part q)) (val : ThreadwiseValid M sem D σ) :
    Sound M sem E (D, σ, q) := by
  generalize hn : σ.pool.dom.card = n
  induction n using Nat.strong_induction_on generalizing E σ q with
  | ind n ih =>
    by_cases empty : σ.pool.dom = ∅
    · apply GoodRev.sound
      refine ⟨fit, fun i _ _ h => ?_⟩
      exact (Finset.notMem_empty i (empty ▸ FMap.mem_dom_of_eq_some h)).elim
    obtain ⟨i, mem⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨⟨c, p⟩, hit⟩ := FMap.mem_dom_iff.mp mem
    obtain ⟨V, Q, Sp, incl, valid, stop⟩ := val i c p hit
    obtain ⟨a, rel, st, f⟩ := kn.split_at hw hp he hi hs fit hit
    have sing := (valid.valid hw incl st stop f).sound
    let one := Cfg.one σ.toTbl i c p (σ.tok.val i)
    let tail := (σ.dropThr i).dropTok i
    let peer := one.withTbl Tbl.nil
    have lr : Split σ one (tail.withTbl Tbl.nil) := by cases rel; assumption
    have rl : Split σ tail peer := Refinement.NoFault.swap_split lr
    obtain ⟨z, big⟩ := fit
    obtain ⟨b, prod⟩ := rl.side_exists big.prod
    have small : tail.pool.dom.card < n := hn ▸ Finset.card_erase_lt_of_mem mem
    have sk := (st.known (valid.sup.mono (Finset.coe_subset.mpr incl))).pool
    have pk : Supports (↑D : Set A) peer := Cfg.supports_withTbl sk Tbl.supports_nil
    have tk := Cfg.supports_dropTok (Cfg.supports_dropThr kn.pool (Finset.mem_coe.mpr st.id))
      (Finset.mem_coe.mpr st.id)
    have bk := Cfg.supports_prod pk (supports_iff_supp.mpr (kn.env.supp_part subset_rfl kn.state)) prod
    let watch := E.beside M sem fun _ => False
    have kt : Known watch D tail (peer, b, q) :=
      ⟨st.env, tk, supports_pair pk (supports_pair bk kn.state)⟩
    have rest : ThreadwiseValid M sem D tail := by
      intro j d r hj
      have ne : j ≠ i := Finset.ne_of_mem_erase (FMap.mem_dom_of_eq_some hj)
      change ∃ _ _ _, _ ∧ _ ∧ StopOk _ _ ((σ.tok.erase i).val j)
      rw [FMap.val_erase_of_ne _ ne]
      exact val _ _ _ (rl.pool.left hj)
    have many := ih _ small kt ⟨z, rl.fitsAt_left prod big⟩ rest rfl
    have rel' : JRel sem E (D, σ, q) (D, tail, (peer, b, q)) :=
      .mk rl prod ⟨z, big⟩ subset_rfl (Cfg.ids_subset pk)
    have apart : Disjoint (tail.pool.dom ∪ tail.out.dom) (peer.pool.dom ∪ peer.out.dom) := by
      change Disjoint (σ.pool.dom.erase i ∪ σ.out.dom) ({i} ∪ ∅)
      rw [Finset.union_empty, Finset.disjoint_singleton_right]
      intro h
      exact (Finset.mem_union.mp h).elim (fun e => Finset.ne_of_mem_erase e rfl) (Finset.disjoint_left.mp big.out mem)
    exact (Both.mk rel rel' sing many apart).sound hw (fun _ h => h) (fun _ h => h)

end SSA.TotalRuns.Hereditary.Proofs
