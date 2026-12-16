module

public import Silmaril.SSA.HavocDerivations.Defs

/-! # Size restrictions and an unbounded chain of heap cells -/

@[expose] public section

namespace SSA.HavocDerivations

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

local notation "I" => model 𝔸

/-- A finite nonempty chain of distinct keys. The last cell contains
the number zero and every earlier cell points to its successor. -/
inductive Chain : 𝔸 → Heap 𝔸 → Prop
  | last (l : 𝔸) : Chain l (Heap.single l (.num 0))
  | link {l x : 𝔸} {u w : Heap 𝔸} : Join (Heap.single l (.name x)) u w → Chain x u → Chain l w

variable {l : 𝔸} {h : Heap 𝔸}

omit [Infinite 𝔸] in
theorem chain_smul (π : FinPerm 𝔸) (c : Chain l h) : Chain (π l) (π • h) := by
  induction c with
  | last => rw [Heap.smul_single]; exact .last _
  | link j _ ih => exact .link (by simpa only [Heap.smul_single, Val.smul_name] using NomSepAlg.join_smul π j) ih

/-- All nonempty chains from the given root. -/
noncomputable def chains : Assn I [.base .loc] where
  sat γ := {u | Chain γ.2 u}
  smul_mem π _ _ h := chain_smul π h

/-- Restrict the size of the part owned at entry. No bound is placed
on the concurrent remainder or on the refill. -/
def upToSize (P : Assn (model 𝔸) Γ) (n : ℕ) : Assn (model 𝔸) Γ where
  sat γ := {h | h ∈ P.sat γ ∧ h.dom.card ≤ n}
  smul_mem π γ h hh := ⟨P.smul_mem π γ h hh.1, by simpa using hh.2⟩

theorem upToSize_mono (Q : Assn (model 𝔸) Γ) {n m : ℕ} (hn : n ≤ m) :
    (upToSize Q n).Entails (upToSize Q m) :=
  fun _ _ h => ⟨h.1, h.2.trans hn⟩

theorem upToSize_le (Q : Assn (model 𝔸) Γ) (n : ℕ) : (upToSize Q n).Entails Q :=
  fun _ _ h => h.1

end SSA.HavocDerivations
