module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Multiple.Gate

/-! Reconstruct the entire merged pool from a drained endpoint.
Preserve Krishnaswami's table, run tokens, residual ownership and peer. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs.Multiple

open Nom SepAlg Machine Pool Designated.SC.Std Sys.MarkRank
open scoped ProdAlg
noncomputable section

variable {A X Y Z : Type} [DecidableEq A] [Infinite A]

def solo (σ : Scene A X) (t : A) (w : (thr A).Tr Y) (p : State A) : Scene A Y :=
  ⟨σ.toTbl, FMap.single t (w, p), σ.tok, FMap.empty, σ.rest⟩

variable {σ : Scene A X} {ρ : Scene A Y} {t : A} {x : X} {p : State A}
  {f : X → (thr A).Tr Y}

theorem solo_set (σ : Scene A X) (t : A) (w w' : (thr A).Tr Y) (p p' : State A) :
    (solo σ t w p).setThr t w' p' = solo σ t w' p' := by
  unfold solo Cfg.setThr
  congr 1
  apply FMap.ext_val; funext i
  by_cases eq : i = t
  · subst i
    simp
  simp [eq]

theorem returned {τ : Scene A X} (un : Unret σ.out.dom σ τ) (pr : PRel (Cont f) NoRes τ ρ)
    (drain : σ.pool.dom = ∅) (only : ∀ s ∈ σ.out.dom, s = t) (out : σ.out.val t = some (x, p)) :
    ρ = solo σ t (f x) p := by
  obtain ⟨y, r, eq, _, ht, _⟩ := un.pend t (FMap.mem_dom_of_eq_some out)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans out))
  obtain ⟨w, hw, he⟩ := pr.thr ht
  rw [show w = Tree.bind _ f from he, Tree.ret_bind] at hw
  have pool : ρ.pool = FMap.single t (f y, r) := by
    apply FMap.ext_val; funext i
    by_cases eq : i = t
    · subst i
      rw [FMap.val_single_self, hw]
    rw [FMap.val_single_of_ne eq]
    apply FMap.not_mem_dom_iff.mp
    rw [pr.pool.dom_eq, un.pool_dom, drain, Finset.empty_union]
    exact fun m => eq (only i m)
  have no : ρ.out = FMap.empty := by
    apply FMap.ext_val; funext i
    exact FMap.not_mem_dom_iff.mp (by rw [pr.out.dom_eq, pr.out_empty]; simp)
  obtain ⟨T, a, k, b, v⟩ := ρ
  obtain rfl : T = σ.toTbl := pr.tbl.trans un.tbl
  obtain rfl : k = σ.tok := pr.tok.trans un.tok
  obtain rfl : v = σ.rest := pr.rest.trans un.rest
  obtain rfl : b = FMap.empty := no
  obtain rfl : a = FMap.single t (f y, r) := pool
  rfl

theorem joined_scene {E : Watch A Y} {U D : Finset A} {q : E.Q} {z : Peer E}
    (br : BRel (thr A).sem E f (D, σ, z) (U, ρ, q))
    (drain : σ.pool.dom = ∅) (only : ∀ s ∈ σ.out.dom, s = t) (out : σ.out.val t = some (x, p)) :
    q = z.2.2 ∧ Split ρ (solo σ t (f x) p) z.1 := by
  obtain ⟨_, w, un, pr, j, _⟩ := br
  rw [returned un pr drain only out] at j
  rcases z with ⟨z, g, e⟩
  cases j with | mk split _ _ _ _ => exact ⟨rfl, split⟩

end
end SSA.LoopConversion.SilentTransfer.Proofs.Multiple
