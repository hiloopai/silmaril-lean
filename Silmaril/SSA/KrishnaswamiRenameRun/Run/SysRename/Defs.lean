module

public import Silmaril.SSA.Krishnaswami.Run.Sys.Thms
public import Silmaril.SSA.Krishnaswami.Nom.Restriction.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Machine/Run/SysRename.lean
   Revision 4a624ed5280b4ac5e75b33e45f8e074778a19d78. See NOTICES/KrishnaswamiSSA. -/

/-! System restrictions and statewise renaming for §4.15 (D4). -/

@[expose] public section

namespace SSA

open Nom

namespace Sys

variable {𝔸 : Type*} {St : Type*}

/-- The system `S` with its steps and moves into the states of `P` only. -/
def into (S : Sys St) (P : St → Prop) : Sys St where
  step s s' := S.step s s' ∧ P s'
  move s b s' := S.move s b s' ∧ P s'
  bot := S.bot

/-- The states of `S` have names known, and the runs of `S` are equivariant from the states of
`K`. -/
structure Renames (S : Sys St) (act : FinPerm 𝔸 → St → St) (nm : St → Finset 𝔸)
    (K : St → Prop) : Prop where
  /-- the permutations act -/
  mul : ∀ π ρ s, act (π * ρ) s = act π (act ρ s)
  /-- the names known of a state permuted -/
  nm_act : ∀ π s, nm (act π s) = (nm s).map π.toEmbedding
  /-- the names known of a state of `K` support it -/
  fixes : ∀ π s, K s → (∀ a ∈ nm s, π a = a) → act π s = s
  /-- a permutation that fixes the names known of a state of `K` takes runs to runs -/
  sim : ∀ π s, K s → (∀ a ∈ nm s, π a = a) → Sim S S (fun u v => v = act π u)
  /-- a transition from a state of `K` comes to a state of `K` that knows more -/
  keep : ∀ s s', K s → S.tr s s' → K s' ∧ nm s ⊆ nm s'

/-- The names known at `u` are those known at `s₀` and names of `F`, and `u` is a state of `good`
that a run from `s₀` comes to, renamed by a permutation that fixes the names known at `s₀`. -/
def Renamed (S : Sys St) (act : FinPerm 𝔸 → St → St) (nm : St → Finset 𝔸) (s₀ : St) (F : Set 𝔸)
    (good : St → Prop) (u : St) : Prop :=
  (↑(nm u) : Set 𝔸) ⊆ ↑(nm s₀) ∪ F ∧
    ∃ (π : FinPerm 𝔸) (v : St), (∀ a ∈ nm s₀, π a = a) ∧ S.Reach s₀ v ∧ good v ∧ u = act π v

end Sys

end SSA
