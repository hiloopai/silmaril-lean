module

public import Silmaril.SSA.Krishnaswami.Model.RAStep.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.RAStep

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAStep.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace RA

section Local

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {B : Type u}
  [Nominal 𝔸 B]

theorem relStep_ne_none {R : W → B → W → Prop} {w : W} :
    relStep (𝔸 := 𝔸) R w ≠ none ↔ ∃ b w', R w b w' :=
  proof_relStep_ne_none

/-- An outcome of such a step. -/
theorem relStep_mem {R : W → B → W → Prop} {w w' : W} {O : Set (Res 𝔸 (B × W))}
    {Bs : Finset 𝔸} {b : B} (h : relStep R w = some O) (hmem : Res.mk Bs (b, w') ∈ O)
    (hsub : Bs ⊆ supp (b, w')) : Bs = ∅ ∧ R w b w' :=
  proof_relStep_mem h hmem hsub

/-- Such a step is never blocked. -/
theorem relStep_ne_empty {R : W → B → W → Prop} {w : W} : relStep (𝔸 := 𝔸) R w ≠ some ∅ :=
  proof_relStep_ne_empty

/-- A relation that goes up to a larger state, and down to the part, gives a local step. -/
theorem relStep_local {R : W → B → W → Prop} {sa : Finset 𝔸}
    (L1 : ∀ {h g w : W} {b : B} {h' : W}, R h b h' → Join h g w → ∃ w', Join h' g w' ∧ R w b w')
    (L2 : ∀ {h g w : W} {b : B} {w' : W} {b₀ : B} {h₀ : W}, R h b₀ h₀ → Join h g w → R w b w' →
      ∃ h', Join h' g w' ∧ R h b h') : LocalStep (𝔸 := 𝔸) (relStep R) sa :=
  proof_relStep_local L1 L2

/-- Two relations that a permutation takes to each other give steps that it takes to each
other. -/
theorem relStep_smul {R R' : W → B → W → Prop} (π : FinPerm 𝔸)
    (h₁ : ∀ w b w', R w b w' → R' (π • w) (π • b) (π • w'))
    (h₂ : ∀ w b w', R' w b w' → R (π⁻¹ • w) (π⁻¹ • b) (π⁻¹ • w')) (w : W) :
    relStep (𝔸 := 𝔸) R' (π • w) = (relStep (𝔸 := 𝔸) R w).map fun O => (fun x => π • x) '' O :=
  proof_relStep_smul π h₁ h₂ w

/-- The names of an outcome of such a step. -/
theorem relStep_supp {R : W → B → W → Prop} {s : Finset 𝔸} {w : W}
    (hR : ∀ b w', R w b w' → Supports (↑s : Set 𝔸) (b, w')) {O : Set (Res 𝔸 (B × W))}
    (h : relStep R w = some O) {o : Res 𝔸 (B × W)} (ho : o ∈ O) : supp o ⊆ s :=
  proof_relStep_supp hR h ho

end Local

section Store

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍] {B : Type} [Nominal 𝔸 B]

omit [Nominal 𝔸 B] in
/-- An outcome from a part is one from the whole. -/
theorem Out.up {k₁ k₂ : 𝔸} {F : Upd 𝔸 𝕍 B} {h g w h' : Store 𝔸 𝕍} {b : B}
    (hR : Out k₁ k₂ F h b h') (hj : Join h g w) : ∃ w', Join h' g w' ∧ Out k₁ k₂ F w b w' :=
  Out.proof_up hR hj

omit [Nominal 𝔸 B] in
/-- An outcome from the whole is one from a part that has the two cells. -/
theorem Out.down {k₁ k₂ : 𝔸} {F : Upd 𝔸 𝕍 B} {h g w w' h₀ : Store 𝔸 𝕍} {b b₀ : B}
    (hR : Out k₁ k₂ F h b₀ h₀) (hj : Join h g w) (hw : Out k₁ k₂ F w b w') :
    ∃ h', Join h' g w' ∧ Out k₁ k₂ F h b h' :=
  Out.proof_down hR hj hw

/-- A permutation of an outcome. -/
theorem Out.smul {k₁ k₂ : 𝔸} {F F' : Upd 𝔸 𝕍 B} {w w' : Store 𝔸 𝕍} {b : B} (π : FinPerm 𝔸)
    (hF : ∀ c₁ c₂ b c₁' o₂, F c₁ c₂ b c₁' o₂ → F' (π • c₁) (π • c₂) (π • b) (π • c₁') (π • o₂))
    (h : Out k₁ k₂ F w b w') : Out (π k₁) (π k₂) F' (π • w) (π • b) (π • w') :=
  Out.proof_smul π hF h

variable [Infinite 𝔸]

/-- A step on two cells is local. -/
theorem out_local (k₁ k₂ : 𝔸) (F : Upd 𝔸 𝕍 B) (sa : Finset 𝔸) :
    LocalStep (𝔸 := 𝔸) (relStep (Out k₁ k₂ F)) sa :=
  relStep_local (fun hR hj => hR.up hj) (fun hR hj hw => hR.down hj hw)

/-- A step on two cells is equivariant, if what it does to the cells is. -/
theorem relStep_out_smul (π : FinPerm 𝔸) {F F' : Upd 𝔸 𝕍 B}
    (hF : ∀ c₁ c₂ b c₁' o₂, F c₁ c₂ b c₁' o₂ → F' (π • c₁) (π • c₂) (π • b) (π • c₁') (π • o₂))
    (hF' : ∀ c₁ c₂ b c₁' o₂, F' c₁ c₂ b c₁' o₂ →
      F (π⁻¹ • c₁) (π⁻¹ • c₂) (π⁻¹ • b) (π⁻¹ • c₁') (π⁻¹ • o₂))
    (k₁ k₂ : 𝔸) (w : Store 𝔸 𝕍) :
    relStep (𝔸 := 𝔸) (Out (π k₁) (π k₂) F') (π • w) =
      (relStep (𝔸 := 𝔸) (Out k₁ k₂ F) w).map fun O => (fun x => π • x) '' O :=
  relStep_smul π (fun _ _ _ h => h.smul π hF) (fun _ _ _ h => by
    have h' := h.smul π⁻¹ hF'
    rwa [FinPerm.inv_apply_self, FinPerm.inv_apply_self] at h') w

/-- A step on two cells invents no name, if the result and the cells after are fixed by the
permutations that fix the cells before and the names `sa`. -/
theorem out_supp {k₁ k₂ : 𝔸} {F : Upd 𝔸 𝕍 B} {sa : Finset 𝔸}
    (hF : ∀ π : FinPerm 𝔸, (∀ n ∈ sa, π n = n) → ∀ c₁ c₂ b c₁' o₂, F c₁ c₂ b c₁' o₂ →
      π • c₁ = c₁ → π • c₂ = c₂ → π • b = b ∧ π • c₁' = c₁' ∧ π • o₂ = o₂)
    {w : Store 𝔸 𝕍} {O : Set (Res 𝔸 (B × Store 𝔸 𝕍))} (h : relStep (Out k₁ k₂ F) w = some O)
    {o : Res 𝔸 (B × Store 𝔸 𝕍)} (ho : o ∈ O) : supp o ⊆ sa ∪ supp w :=
  proof_out_supp hF h ho

theorem newStep_some {k : 𝔸} {s : Finset 𝔸} {f : Cell 𝔸 𝕍 → Option (Cell 𝔸 𝕍)}
    {w : Store 𝔸 𝕍} {c c' : Cell 𝔸 𝕍} (e : w.val k = some c) (e' : f c = some c') :
    newStep k s f w =
      some {o | ∃ l, l ∉ supp (𝔸 := 𝔸) w ∧ l ∉ s ∧ o = Res.mk {l} (l, w.put l (some c'))} :=
  proof_newStep_some e e'

theorem newStep_ne_none {k : 𝔸} {s : Finset 𝔸} {f : Cell 𝔸 𝕍 → Option (Cell 𝔸 𝕍)}
    {w : Store 𝔸 𝕍} : newStep k s f w ≠ none ↔ ∃ c c', w.val k = some c ∧ f c = some c' :=
  proof_newStep_ne_none

/-- An outcome of such a step: the name it binds is its result, and it is new. -/
theorem newStep_mem {k : 𝔸} {s : Finset 𝔸} {f : Cell 𝔸 𝕍 → Option (Cell 𝔸 𝕍)}
    (hf : ∀ c c' (π : FinPerm 𝔸), f c = some c' → π • c = c → (∀ n ∈ s, π n = n) → π • c' = c')
    {w w' : Store 𝔸 𝕍} {O : Set (Res 𝔸 (𝔸 × Store 𝔸 𝕍))} {Bs : Finset 𝔸} {b : 𝔸}
    (hstep : newStep k s f w = some O) (hmem : Res.mk Bs (b, w') ∈ O)
    (hsub : Bs ⊆ supp (b, w')) (hdw : Disjoint Bs (supp w)) (hds : Disjoint Bs s) :
    ∃ c c', w.val k = some c ∧ f c = some c' ∧ Bs = {b} ∧ b ∉ supp (𝔸 := 𝔸) w ∧ b ∉ s ∧
      w' = w.put b (some c') :=
  proof_newStep_mem hf hstep hmem hsub hdw hds

/-- A step that adds a cell is local. -/
theorem newStep_local {k : 𝔸} {s : Finset 𝔸} {f : Cell 𝔸 𝕍 → Option (Cell 𝔸 𝕍)}
    (hf : ∀ c c' (π : FinPerm 𝔸), f c = some c' → π • c = c → (∀ n ∈ s, π n = n) → π • c' = c')
    {sa : Finset 𝔸} (hs : s ⊆ sa) : LocalStep (𝔸 := 𝔸) (newStep k s f) sa :=
  proof_newStep_local hf hs

/-- A step that adds a cell is equivariant, if the cell it adds is. -/
theorem newStep_smul (π : FinPerm 𝔸) {f f' : Cell 𝔸 𝕍 → Option (Cell 𝔸 𝕍)}
    (hf : ∀ c, f' (π • c) = π • f c) (k : 𝔸) (s : Finset 𝔸) (w : Store 𝔸 𝕍) :
    newStep (π k) (s.map π.toEmbedding) f' (π • w) =
      (newStep k s f w).map fun O => (fun x => π • x) '' O :=
  proof_newStep_smul π hf k s w

/-- A step that adds a cell invents no name. -/
theorem newStep_supp {k : 𝔸} {s : Finset 𝔸} {f : Cell 𝔸 𝕍 → Option (Cell 𝔸 𝕍)}
    (hf : ∀ c c' (π : FinPerm 𝔸), f c = some c' → π • c = c → (∀ n ∈ s, π n = n) → π • c' = c')
    {sa : Finset 𝔸} (hs : s ⊆ sa) {w : Store 𝔸 𝕍} {O : Set (Res 𝔸 (𝔸 × Store 𝔸 𝕍))}
    (hstep : newStep k s f w = some O) {o : Res 𝔸 (𝔸 × Store 𝔸 𝕍)} (ho : o ∈ O) :
    supp o ⊆ sa ∪ supp w :=
  proof_newStep_supp hf hs hstep ho

/-- A step that adds a cell is never blocked. -/
theorem newStep_ne_empty {k : 𝔸} {s : Finset 𝔸} {f : Cell 𝔸 𝕍 → Option (Cell 𝔸 𝕍)}
    {w : Store 𝔸 𝕍} : newStep k s f w ≠ some ∅ :=
  proof_newStep_ne_empty

end Store

end RA

end SSA
