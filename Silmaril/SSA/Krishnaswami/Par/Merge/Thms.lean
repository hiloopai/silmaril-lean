module

public import Silmaril.SSA.Krishnaswami.Par.Merge.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.Merge

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Merge.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {α β : Type*} (C : α → β → Prop)

variable {C}

namespace Cov

/-- The first part is compatible with the first frame. -/
theorem head {h : α} {hs : List α} {g : β} {gs : List β} (c : Cov C (h :: hs) (g :: gs)) :
    C h g :=
  proof_head c

/-- The first part can be replaced by one with more room. -/
theorem replace_head {h h₀ : α} (hle : ∀ g, C h g → C h₀ g) {l : List α} {gs : List β}
    (c : Cov C l gs) : ∀ {tl : List α}, l = h :: tl → Cov C (h₀ :: tl) gs :=
  @proof_replace_head α β C h h₀ hle l gs c

/-- The first part can be dropped, if the next has more room. -/
theorem drop_head {h h₁ : α} (hle : ∀ g, C h g → C h₁ g) {l : List α} {gs : List β}
    (c : Cov C l gs) : ∀ {tl : List α}, l = h :: h₁ :: tl → Cov C (h₁ :: tl) gs :=
  @proof_drop_head α β C h h₁ hle l gs c

/-- What holds of the runs through two sequences of parts holds after a common prefix. -/
theorem congr {a a' : α} {l l' : List α}
    (H : ∀ gs : List β, Cov C (a :: l) gs → Cov C (a' :: l') gs) (pre : List α) :
    ∀ gs : List β, Cov C (pre ++ a :: l) gs → Cov C (pre ++ a' :: l') gs :=
  proof_congr H pre

/-- A part with less room than the part before it can be dropped. -/
theorem drop_of_le_left {h₀ h h₁ : α} (hle : ∀ g, C h g → C h₀ g) {tl : List α} {l : List α}
    {gs : List β} (c : Cov C l gs) : l = h₀ :: h :: h₁ :: tl → Cov C (h₀ :: h₁ :: tl) gs :=
  proof_drop_of_le_left hle c

/-- A part with less room than the part after it can be dropped. -/
theorem drop_of_le_right {h₀ h h₁ : α} (hle : ∀ g, C h g → C h₁ g) {tl : List α} {l : List α}
    {gs : List β} (c : Cov C l gs) : l = h₀ :: h :: h₁ :: tl → Cov C (h₀ :: h₁ :: tl) gs :=
  proof_drop_of_le_right hle c

/-- A part with more room than the part before it can be inserted. -/
theorem insert_of_ge_left {h₀ h h₁ : α} (hge : ∀ g, C h₀ g → C h g) {tl : List α}
    {l : List α} {gs : List β} (c : Cov C l gs) :
    l = h₀ :: h₁ :: tl → Cov C (h₀ :: h :: h₁ :: tl) gs :=
  proof_insert_of_ge_left hge c

/-- A part with more room than the part after it can be inserted. -/
theorem insert_of_ge_right {h₀ h h₁ : α} (hge : ∀ g, C h₁ g → C h g) {tl : List α}
    {l : List α} {gs : List β} (c : Cov C l gs) :
    l = h₀ :: h₁ :: tl → Cov C (h₀ :: h :: h₁ :: tl) gs :=
  proof_insert_of_ge_right hge c

/-- par 7.5, both lines, after any prefix: a part whose room is that of a neighbour is not
seen. -/
theorem merge_left {h₀ h h₁ : α} (heq : ∀ g, C h g ↔ C h₀ g) (pre tl : List α) (gs : List β) :
    Cov C (pre ++ h₀ :: h :: h₁ :: tl) gs ↔ Cov C (pre ++ h₀ :: h₁ :: tl) gs :=
  ⟨congr (fun _ c => c.drop_of_le_left (fun g => (heq g).1) rfl) pre gs,
    congr (fun _ c => c.insert_of_ge_left (fun g => (heq g).2) rfl) pre gs⟩

end Cov

end SSA
