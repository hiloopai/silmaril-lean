module

public import Silmaril.SSA.CASTypedContext.Thms

@[expose] public section
namespace SSA.CASChild.Proofs

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

open Designated.Ref
open Designated (ETm)
variable {T : Pure A} {l : T.sig.LTy}
abbrev physicalTree (T : Pure A) {l : T.sig.LTy} (r : CTm T.threads [] .nil l .reg) :
    Flip.Program A (T.interp.lab l) := r.erased.den₀ T.threads (T.interp.cenv .nil .unit)

omit [Nominal A X] in
/-- Erasure cannot remove a node from the image of the physical signature. -/
private theorem keep (T : Pure A) {u : Flip.Program A X} {v : CASContinuation.Code A X}
    (h : T.interp.Erases (embed u) v) : embed u = v := by
  let R := fun t v : CASContinuation.Code A X =>
    (∃ u, t = embed u) ∧ T.interp.Erases t v
  refine Tree.eq_of_bisim R ?_ ⟨⟨_, rfl⟩, h⟩
  rintro _ v ⟨⟨u, rfl⟩, h⟩
  rcases Tree.cases u with rfl | ⟨x, rfl⟩ | ⟨⟨k, a⟩, κ, rfl⟩
  · unfold embed at *
    rw [Tree.relabel₀_bot] at h ⊢
    exact .inl h.of_bot.symm
  · unfold embed at *
    rw [Tree.relabel₀_ret] at h ⊢
    exact .inl h.of_ret.symm
  cases k with
  | inl k =>
    erw [embed, Tree.relabel₀_act] at h ⊢
    obtain ⟨r, eq, children⟩ := h.of_node (fun bad => bad)
    exact .inr (.inr (.inr ⟨_, _, _, rfl, eq, fun b => ⟨⟨_, rfl⟩, children b⟩⟩))
  | inr k =>
    erw [embed, Tree.relabel₀_thr] at h ⊢
    obtain ⟨r, eq, children⟩ := h.of_node (fun bad => bad)
    exact .inr (.inr (.inr ⟨_, _, _, rfl, eq, fun b => ⟨⟨_, rfl⟩, children b⟩⟩))

theorem tree_of_embed {r : CTm T.threads [] .nil l .reg} {u : Flip.Program A (T.interp.lab l)}
    (eq : Tree.forget (r.den .unit) = embed u) : physicalTree T r = u := by
  apply Tree.relabel₀_injective (f := incl A) (hf := ghostIncl_retBij) ghostIncl_inj
  have er := CTm.den_erased_reg r .unit
  rw [eq] at er
  exact (ETm.relabel_den₀_reg r.erased _).trans (keep T er).symm

theorem label_equiv {j : T.sig.LTy} (r : CTm T.threads [] .nil l (.lab j))
    (π : FinPerm A) (x : T.interp.lab j) :
    π • r.erased.den₀ T.threads (T.interp.cenv .nil .unit) x =
      r.erased.den₀ T.threads (T.interp.cenv .nil .unit) (π • x) := by
  apply Tree.relabel₀_injective (f := T.interp.inclG) (hf := ghostIncl_retBij) ghostIncl_inj
  rw [← Tree.smul_relabel₀]
  have e := ETm.relabel_den₀ (T := T.threads) r.erased (T.interp.cenv .nil .unit)
  rw [e x, e (π • x)]
  exact ETm.tree_smul (T := T.threads) π r.erased (T.interp.cenv .nil .unit) x

end
end SSA.CASChild.Proofs
