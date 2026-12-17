module

public import Silmaril.SSA.KrishnaswamiRenameRun.Run.SysRename.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRenameRun.Run.SysRename

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Machine/Run/SysRename.lean
   Revision 4a624ed5280b4ac5e75b33e45f8e074778a19d78. See NOTICES/KrishnaswamiSSA. -/

/-! Restrict marked runs or divergence to states with names in a prescribed set. -/

public section

namespace SSA

open Nom

namespace Sys

variable {𝔸 : Type*} {St : Type*}

variable {S : Sys St} {P : St → Prop}

theorem Reach.of_into {s s' : St} (h : (S.into P).Reach s s') : S.Reach s s' :=
  Proofs.Reach.of_into h

/-- A run into the states of `P` comes to a state of `P`, or it has no transition. -/
theorem Reach.into_mem {s s' : St} (h : (S.into P).Reach s s') : s' = s ∨ P s' :=
  Proofs.Reach.into_mem h

theorem Inf.of_into {s : St} (h : (S.into P).Inf s) : S.Inf s :=
  Proofs.Inf.of_into h

theorem Div.of_into {s : St} (h : (S.into P).Div s) : S.Div s :=
  Proofs.Div.of_into h

/-- A permutation that agrees with `π` on `A` and sends the rest of `A'` into the infinite set
`F`. -/
theorem exists_perm_into (π : FinPerm 𝔸) (A A' : Finset 𝔸) {F : Set 𝔸} (hF : F.Infinite) :
    ∃ π' : FinPerm 𝔸, (∀ a ∈ A, π' a = π a) ∧ ∀ a ∈ A', a ∉ A → π' a ∈ F :=
  Proofs.exists_perm_into π A A' hF

namespace Renames

variable {act : FinPerm 𝔸 → St → St} {nm : St → Finset 𝔸} {K : St → Prop}

/-- Along a run from a state of `K` the states are of `K` and know more. -/
theorem reach (hR : S.Renames act nm K) {v w : St} (hK : K v) (h : S.Reach v w) :
    K w ∧ nm v ⊆ nm w :=
  Proofs.Renames.reach hR hK h

/-- The names known of a state that knows less, renamed, are among those of one that knows
more. -/
theorem bound_mono (hR : S.Renames act nm K) {x y : St} (π : FinPerm 𝔸) {U : Set 𝔸}
    (hxy : nm x ⊆ nm y) (hb : (↑(nm (act π y)) : Set 𝔸) ⊆ U) :
    (↑(nm (act π x)) : Set 𝔸) ⊆ U :=
  Proofs.Renames.bound_mono hR π hxy hb

/-- Two permutations that agree on the names known of a state of `K` take it to one state. -/
theorem act_congr (hR : S.Renames act nm K) {v : St} (hK : K v) {π π' : FinPerm 𝔸}
    (h : ∀ a ∈ nm v, π' a = π a) : act π' v = act π v :=
  Proofs.Renames.act_congr hR hK h

/-- **The next piece.**  A renaming of `v` that fixes the names known at `s₀` is changed, on the
names that `v` does not know, so that the names that `v'` knows and `v` does not go into `F`. -/
theorem extend (hR : S.Renames act nm K) {s₀ v v' : St} (hKv : K v) (h0 : nm s₀ ⊆ nm v)
    {F : Set 𝔸} (hF : F.Infinite) (π : FinPerm 𝔸) (hπ : ∀ a ∈ nm s₀, π a = a)
    (hb : (↑(nm (act π v)) : Set 𝔸) ⊆ ↑(nm s₀) ∪ F) :
    ∃ π' : FinPerm 𝔸, (∀ a ∈ nm s₀, π' a = a) ∧ act π' v = act π v ∧
      (↑(nm (act π' v')) : Set 𝔸) ⊆ ↑(nm s₀) ∪ F :=
  Proofs.Renames.extend hR hKv h0 hF π hπ hb

/-- A run renamed is a run into the states that are `Renamed`, when its last state is, for a set
`good` of states that is closed backwards under the transitions. -/
theorem reach_into (hR : S.Renames act nm K) {good : St → Prop}
    (hgood : ∀ x y, S.tr x y → good y → good x) {s₀ v w : St} (hK₀ : K s₀) {F : Set 𝔸}
    (π : FinPerm 𝔸) (hπ : ∀ a ∈ nm s₀, π a = a) (hs : S.Reach s₀ v) (h : S.Reach v w)
    (hb : (↑(nm (act π w)) : Set 𝔸) ⊆ ↑(nm s₀) ∪ F) (hg : good w) :
    (S.into (Renamed S act nm s₀ F good)).Reach (act π v) (act π w) :=
  Proofs.Renames.reach_into hR hgood hK₀ π hπ hs h hb hg

end Renames

variable {act : FinPerm 𝔸 → St → St} {nm : St → Finset 𝔸} {K : St → Prop}

/-- **The lemma of (D4)** (refinement.md 4.15, "`Unif`: third reading").  From a state of `K` from
which the system has a run with infinitely many marked moves, and for an infinite set `F` of names:
there is such a run every state of which knows only the names known at the start and names of `F`,
and is the image, by a finite renaming that fixes the names known at the start, of a state from
which the system has a run with infinitely many marked moves. -/
theorem Inf.rename (hR : S.Renames act nm K) {s₀ : St} (hK₀ : K s₀) {F : Set 𝔸}
    (hF : F.Infinite) (h : S.Inf s₀) : (S.into (Renamed S act nm s₀ F S.Inf)).Inf s₀ :=
  Proofs.Inf.rename hR hK₀ hF h

/-- The same for a divergence: from a state of `K` from which the system takes steps for ever, or
comes by steps to a state at `⊥`, it does so through states that know only the names known at the
start and names of `F`. -/
theorem Div.rename (hR : S.Renames act nm K) {s₀ : St} (hK₀ : K s₀) {F : Set 𝔸}
    (hF : F.Infinite) (h : S.Div s₀) : (S.into (Renamed S act nm s₀ F S.Div)).Div s₀ :=
  Proofs.Div.rename hR hK₀ hF h

end Sys

end SSA
