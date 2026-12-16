module

public import Silmaril.SSA.ContextsComparison.Historical.Defs
import Silmaril.Proofs.SSA.ContextsComparison.Historical.Experiment

/-! # Coverage with the removed absence test and its exclusion by the run token -/

public section

namespace SSA.ContextsComparison.Historical

open Nom SepAlg Pool
open scoped ProdAlg

variable {𝔸 W F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
  {sem : F → Set (Part 𝔸 W F)} {q : F} {a b : 𝔸}

/-- Removing the stopped child first permits the observer to move. -/
theorem join_join (hne : a ≠ b) (he : emp ∈ sem q) :
    Sees sem a (table W q a b) (owned W q a b) [.join a, .join b] ∧
    ¬ Sees sem a (table W q a b) (owned W q a b) [.join b, .join a] :=
  Proofs.join_join hne he

/-- Detaching removes the same entry when the postcondition is exactly empty. -/
theorem detach_join (hne : a ≠ b) (he : sem q = {emp}) :
    Sees sem a (table W q a b) (owned W q a b) [.detach a, .join b] ∧
    ¬ Sees sem a (table W q a b) (owned W q a b) [.join b, .detach a] :=
  Proofs.detach_join hne he

/-- In the pinned semantics even an absent entry requires a run token to stop. -/
theorem stop_needs_token {t t' : Tbl 𝔸 W F} {g g' r : Part 𝔸 W F}
    (h : EAct sem t g (.stop a r) t' g') : ∃ q : F, g.2.2.2.val a = some ⟨q⟩ :=
  Proofs.stop_needs_token h

variable {S : ActSig} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {D : Finset 𝔸}

/-- Either pair of subjects is safe with both handles at the empty formula. -/
theorem both_safe (M : Machine 𝔸 S W) (d : Bool) (ha : a ∈ D) (hb : b ∈ D) (hne : a ≠ b)
    (he : sem q = {emp}) :
    SafeRet M sem D (code [command d a, .join b]) (owned W q a b) ∧
    SafeRet M sem D (code [.join b, command d a]) (owned W q a b) :=
  Proofs.both_safe M d ha hb hne he

end SSA.ContextsComparison.Historical
