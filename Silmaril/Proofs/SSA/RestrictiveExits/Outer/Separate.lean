module

public import Silmaril.Proofs.SSA.RestrictiveExits.Outer.Exchange
public import Silmaril.Proofs.SSA.RestrictiveExits.Outer.Structural
public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Separate

/-! # Unreachable scheduler entries require an outer cancellation schema -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Outer.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

open _root_.SSA.Std
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m n : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

open _root_.SSA.HeapTest Uniform

theorem sound {j : CJudg T (eff 𝔸)} (d : Der (specs 𝔸) (eff 𝔸) (ax 𝔸) exchanges j) :
    Holds (inner j) := by
  induction d with
  | base h => exact rules h
  | step n d h ih => exact step n (d.mono (fun i a => ⟨pinned (h i a), ih i a⟩))
  | law t d e => exact exchange t d e

-- Include the support of the environment as well as the heap.
-- This also covers open instances such as whole-lock cancellation.
theorem start {P : CAssn T Γ} {γ : (I).env Γ} (h : (P.sat γ).Nonempty) :
    ∃ z s, Here γ z (P.sat γ) s := by
  obtain ⟨v, p⟩ := h
  obtain ⟨D⟩ := HeapTest.World.initial (𝔸 := 𝔸)
  let F := supp (𝔸 := 𝔸) (γ, v)
  let E : HeapTest.World 𝔸 := ⟨D.names ∪ ↑F, D.within.mono Set.subset_union_left,
    (D.outside.sdiff F.finite_toSet).mono (by intro x t j; exact j.elim t.1 t.2)⟩
  have k : E.Knows (γ, v) := Set.subset_union_right
  obtain ⟨a, b⟩ := (knows_pair ..).mp k
  exact ⟨⟨v.1.2, v.2, emp⟩, (E, v.1.1), a, b, v, p, join_emp v⟩

theorem separate {P : CAssn T []} (h : (P.sat ()).Nonempty) :
    ¬ Der (specs 𝔸) (eff 𝔸) (ax 𝔸) exchanges
      (.eqReg true .top (Scheduler.one.emb T) (Scheduler.two.emb T) P) := by
  intro d
  obtain ⟨z, s, a⟩ := start h
  exact unmarked s ((sound d rfl () z s a).2 ▸ marked s)

end Silmaril.SSA.RestrictiveExits.Outer.Arguments
