module

public import Silmaril.Proofs.SSA.AtomicVisibility.Accounting.Budget
public import Silmaril.SSA.AtomicVisibility.Accounting.Thms

public section

namespace SSA.AtomicVisibility.Accounting.Proofs

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

variable {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A (S.withView A) (Mem A)} {MC : Machine A (S.withView A) (CMem A Fam)}
  {MB : Beside M MC} {E : XFam A S (CMem A Fam) Fml} {Wx : WExt MB E}
variable [Nominal A X]

private theorem old {D : Finset A} {σ σ' : St A S X} {vs vs' : Views A}
    {d d' : WData A S (CMem A Fam) Fml X} {r r' : Reserve A Fam Fml}
    {l : A} {t : ℕ} {h : Hist A} {e : Val A × RA.View A}
    (flow : Flow D σ vs d r σ' vs' d' r') (fresh : ∀ k ∈ r'.locs, k ∉ r.locs → k ∉ D)
    (live : r'.Has l h) (msg : h.msg t = some e) (ne : t ≠ h.lastTs) :
    (∃ h₀, r.Has l h₀ ∧ h₀.msg t = some e) ∧
    ∀ a ∈ D, ∀ u, circulating a u l t σ' vs' d' + stored a u l t r' ≤
      circulating a u l t σ vs d + stored a u l t r := by
  cases flow with
  | keep le => exact ⟨⟨h, live, msg⟩, fun a ha u => add_le_add_left (le a ha u l t) _⟩
  | @act i c p' V' x' r' hi grow ch =>
    obtain ⟨prev, le⟩ := change ch grow fresh live msg ne
    refine ⟨prev, fun a ha u => ?_⟩
    change circulating a u l t _ _ (d.setThr i c p') + _ ≤ _
    rw [edited a u l t hi]
    linarith [le a ha u]

variable
  {semR : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}
  {Qm : RPostQ A (CMem A Fam) Fml X} {Spm : RPostS A (CMem A Fam) Fml}
  {g : APart A Fam Fml} {w w' : Assignment A Fam Fml X S}
  {l : A} {t : ℕ} {h : Hist A} {ρ : APart A Fam Fml}

/-- Retain a semantic witness for each message, even after its concrete
deposit leaves the reserve. Its budget is relative to the whole at issue. -/
@[expose] def Past (semR : RSem A (CMem A Fam) Fml) (app : Fam → Val A → Fml)
    (w : Assignment A Fam Fml X S) : Prop :=
  ∀ l h Q n, w.reserve.Has l h → w.whole.1.2.val l = some (ACell.full Q n) →
    ∀ t e, h.msg t = some e → ∃ ρ z, ρ ∈ semR (app Q e.1) e.2 ∧ Sub ρ z ∧
      supp (𝔸 := A) ρ ⊆ w.known ∧ ∀ a ∈ supp (𝔸 := A) ρ, ∀ u,
        amount a u l t w + mass a u ρ ≤ capacity a u z

theorem advance (fit : Aligned Wx semR app Qm Spm g w) (fit' : Aligned Wx semR app Qm Spm g w')
    (more : w.known ⊆ w'.known) (keep : Retained w.known w.whole.1.2 w'.whole.1.2)
    (flow : Flow w.known w.cfg.1 w.cfg.2 w.data w.reserve w'.cfg.1 w'.cfg.2 w'.data w'.reserve)
    (past : Past semR app w) : Past semR app w' := by
  intro l h Q n hl cell t e msg
  by_cases last : t = h.lastTs
  · subst t
    obtain rfl := Option.some.inj (msg.symm.trans (h.reads_last 0).1)
    obtain ⟨Q', h', ρ, ok, ec⟩ := fit'.2.2.1 l hl.1
    have eq : Q' = Q := congrArg ACell.fam (Option.some.inj (ec.symm.trans cell))
    subst Q'
    have same := has_unique ok.join hl.2
    subst h'
    have sub : Sub ρ (w'.reserve.part l) := ⟨_, ok.join⟩
    have sub' := sub.trans (at_sub fit' hl.1)
    exact ⟨ρ, w'.whole, ok.last, sub', known_sub fit' sub', fun a _ u => budget fit' hl.1 sub a u⟩
  · have fresh : ∀ k ∈ w'.reserve.locs, k ∉ w.reserve.locs → k ∉ w.known := by
      intro k hk out known
      obtain ⟨_, _, _, _, eq⟩ := fit'.2.2.1 k hk
      rw [keep k known (eq.trans_ne (Option.some_ne_none _)), fit.2.2.2 k out] at eq
      cases eq
    obtain ⟨⟨h₀, hl₀, msg₀⟩, le⟩ := old flow fresh hl msg last
    obtain ⟨_, _, _, _, e₀⟩ := fit.2.2.1 l hl₀.1
    have known := fit.1.zD (names w.whole
      (Finset.mem_union_left _ (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some e₀))))
    have same := keep l known (cell.trans_ne (Option.some_ne_none _))
    obtain ⟨ρ, z, valid, sub, names, bound⟩ := past l h₀ Q n hl₀ (same.symm.trans cell) t e msg₀
    exact ⟨ρ, z, valid, sub, names.trans more, fun a ha u =>
      (add_le_add_left (le a (names ha) u) _).trans (bound a ha u)⟩

theorem chain {w w' : World A Fam Fml X} {B : Finset A} (path : Machine.Chain (Linked semR app Qm Spm g) w B w')
    (fit : Fits semR app Qm Spm g w) (past : Past semR app (parts w)) :
    Fits semR app Qm Spm g w' ∧ Past semR app (parts w') := by
  induction path with
  | refl => exact ⟨fit, past⟩
  | @step u v _ _ _ link _ ih =>
    obtain ⟨⟨_, _, more, fit', _⟩, keep, flow⟩ := link
    exact ih fit' (advance (Wx := Protocols.atExt semR app) (w := parts u) (w' := parts v)
      fit fit' more keep flow past)

theorem empty (cells : w.whole.1.2 = FMap.empty) : Past semR app w := by
  intro l h Q n _ e
  rw [cells, FMap.val_empty] at e
  cases e

end SSA.AtomicVisibility.Accounting.Proofs
