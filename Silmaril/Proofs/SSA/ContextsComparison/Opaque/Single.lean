module

public import Silmaril.Proofs.SSA.ContextsComparison.Opaque.Replay

/-! # Thread nodes are unavailable with an exclusive external frame -/

public section

noncomputable section

namespace SSA.ContextsComparison.Opaque.Proofs

open Nom Ref SepAlg
open scoped ProdAlg

local instance : SepAlg Piece := (inferInstance : NomSepAlg ℤ Piece).toSepAlg

variable {X : Type} [Nominal ℤ X] {Q : Finset ℤ → Set (X × Piece)}
  {c : threads.Tr X} {D : Finset ℤ} {v w : World}

abbrev start (c : threads.Tr X) := St.init (Tree.forget c)

theorem known (h : Supports (↑D : Set ℤ) c) : supp (start c) ⊆ D :=
  supp_subset fun π hπ => by
    rw [start, St.init, St.smul_mk, Tree.smul_fs, Tree.forget_supports h π hπ,
      FMap.smul_empty, FMap.smul_empty]

theorem only_main {i : Thr ℤ} {d : Tree (thrSig ℤ I.sig).R X}
    (hc : Supports (↑D : Set ℤ) c) (h : (start c).tree i = some d) :
    i = Thr.main ∧ Tree.forget c = d := by
  have m := St.mem_threads.mpr ⟨_, h⟩
  rw [start, St.threads_init, Finset.mem_singleton] at m
  subst i
  exact ⟨rfl, Option.some.inj ((St.tree_init_main ⟨D, Tree.forget_supports hc⟩).symm.trans h)⟩

theorem done_ret {x : X} (h : Supports (↑D : Set ℤ) (Tree.ret x : threads.Tr X)) :
    (start (Tree.ret x)).Done x := by
  refine St.done_iff.mpr ⟨?_, fun i d hd => ?_⟩
  · rw [start, St.tree_init_main ⟨D, Tree.forget_supports h⟩, Tree.forget_ret]
  · exact .inl ⟨x, (only_main h hd).2.symm.trans (Tree.forget_ret x)⟩

private theorem no_invariant {P : threads.Fml} {p q : Piece} (j : Join v blue w)
    (hm : p ∈ threads.sem P) (hj : Join p q (piece v)) : False := by
  change p = piece both at hm
  subst p
  obtain ⟨_, bad, _⟩ := join_xchg hj.1 j
  exact Obs.not_join_obs bad.2

private theorem no_handle {a : ℤ} {P : threads.Fml} {p : Piece}
    (h : Join p (hdl World a P) (piece v)) : False := by
  cases hdl_sub ⟨p, h⟩

private theorem no_cell {ℓ : ℤ} {cl : LCell threads.Fml} {p : Piece}
    (h : Join p (SSA.cell World ℓ cl) (piece v)) : False := by
  obtain ⟨_, bad, _⟩ := cell_sub ⟨p, h⟩
  cases bad

theorem no_thread (hc : I.Mt.SafeD threads.sem Q (fun _ => ∅) D c (piece v))
    (j : Join v blue w) {i : Thr ℤ} {k : ThrKind} {a : ThrKind.Arg ℤ k}
    {d : ThrKind.Ret ℤ k → Tree (thrSig ℤ I.sig).R X}
    (h : (start c).tree i = some (Tree.node ⟨.inr k, a⟩ d)) : False := by
  obtain ⟨arg, κ, e, _⟩ := Tree.forget_eq_node (only_main hc.supports h).2
  have hs := hc.unfold
  cases k with
  | stop => exact hs.stop κ e
  | fork =>
    obtain ⟨_, p, q, hm, hj, _⟩ := hs.fork arg.1 arg.2 κ e
    exact no_invariant j hm hj
  | newlock =>
    obtain ⟨_, p, q, hm, hj, _⟩ := hs.newlock arg κ e
    exact no_invariant j hm hj
  | join =>
    obtain ⟨_, _, hj, _⟩ := hs.join arg κ e
    exact no_handle hj
  | detach =>
    obtain ⟨_, _, hj, _⟩ := hs.detach arg κ e
    exact no_handle hj
  | acquire =>
    obtain ⟨_, _, _, hj, _⟩ := hs.acquire arg κ e
    exact no_cell hj
  | release =>
    obtain ⟨_, _, _, _, _, hj, _⟩ := hs.release arg κ e
    exact no_cell hj
  | destroy =>
    obtain ⟨_, _, hj, _⟩ := hs.destroy arg κ e
    exact no_cell hj

end SSA.ContextsComparison.Opaque.Proofs
