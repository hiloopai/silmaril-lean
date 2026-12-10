module

public import Silmaril.Logic.Isabelle.Logics.ILL.Tensor.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.ILL.Tensor

open Silmaril.Logic.Isabelle.Logics.ILL
open Restricted

private theorem sep_single (m n : ℕ) :
    counting.sep {m} {n} = {m + n} := by
  ext x
  change (∃ a b : ℕ, a + b = x ∧ a = m ∧ b = n) ↔ x = m + n
  grind

theorem denote_tally (a : Formula) {p} (hp : Tensor p) :
    denote (tally a) p = {(factors p).count a} := by
  induction hp with
  | atom => rfl
  | tens _ _ ia ib =>
    rw [denote, ia, ib, factors, List.count_append]
    exact sep_single _ _

theorem pack_tally (a : Formula) (g : Context) (hg : ∀ p ∈ g, Tensor p) :
    pack (tally a) g = {(g.flatMap factors).count a} := by
  induction g with
  | nil => rfl
  | cons p g ih =>
    rw [pack, denote_tally a (hg p (.head _)), ih (fun _ hm => hg _ (.tail _ hm)),
      List.flatMap_cons, List.count_append]
    exact sep_single _ _

theorem tally_iff (a : Formula) {g : Context} {p} (hg : ∀ q ∈ g, Tensor q) (hp : Tensor p) :
    sat (tally a) (.seq g p) ↔ (g.flatMap factors).count a = (factors p).count a := by
  rw [sat, pack_tally a g hg, denote_tally a hp]
  exact Set.singleton_subset_singleton

end Silmaril.Proofs.Logic.Isabelle.Logics.ILL.Tensor
