module

public import Silmaril.SSA.Krishnaswami.Run.Rounds.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Run.Rounds

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Rounds.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

theorem fixes_inv {𝔸 : Type*} {s : Set 𝔸} {π : FinPerm 𝔸} (h : ∀ a ∈ s, π a = a) :
    ∀ a ∈ s, π⁻¹ a = a :=
  proof_fixes_inv h

section Dagger

variable {𝔸 : Type*} {S : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] {X Y : Type u} [MulAction (FinPerm 𝔸) X]
  [MulAction (FinPerm 𝔸) Y]

theorem FunSupports.dagger_le {s : Set 𝔸} {c : X → Tree S.R (Y ⊕ X)} (hc : FunSupports s c)
    {π : FinPerm 𝔸} (hπ : ∀ a ∈ s, π a = a) (x : X) :
    π • Tree.dagger c x ≤ Tree.dagger c (π • x) :=
  FunSupports.proof_dagger_le hc hπ x

/-- `†` preserves supports. -/
theorem FunSupports.dagger {s : Set 𝔸} {c : X → Tree S.R (Y ⊕ X)} (hc : FunSupports s c) :
    FunSupports s (Tree.dagger c) :=
  FunSupports.proof_dagger hc

theorem FunSupports.resume {s : Set 𝔸} {c : X → Tree S.R (Y ⊕ X)} (hc : FunSupports s c) :
    FunSupports s (Sum.elim Tree.ret (Tree.dagger c)) :=
  FunSupports.proof_resume hc

end Dagger

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M} {c : X → Tree S.R (Y ⊕ X)} {sc D : Finset 𝔸}

local notation "res" e:max => Tree.bind e (Sum.elim Tree.ret (Tree.dagger c))

theorem Exits.inv {Z : Type u} [Nominal 𝔸 Z] {e : Tree S.R Z} {w w' : W} {B : Finset 𝔸} {z : Z}
    (h : M.Exits e w B z w') : (e = Tree.ret z ∧ B = ∅ ∧ w' = w) ∨
      ∃ B₀ e₁ w₁ B₁, M.Step e w B₀ e₁ w₁ ∧ M.Exits e₁ w₁ B₁ z w' ∧ B = B₀ ∪ B₁ :=
  Exits.proof_inv h

/-! ### Silent rounds -/

theorem silent_supp (hcs : FunSupports (↑sc : Set 𝔸) c) {x x' : X} (hs : Tree.Silent c x x')
    (hx : supp x ⊆ D) (hD : sc ⊆ D) : supp x' ⊆ D :=
  proof_silent_supp hcs hs hx hD

/-- To prove `G e` for every `e` with `t = res e`, where `t ≠ ⊥`, it is enough to prove it for the
`e` that are not `ret (inr _)`. -/
theorem res_normal (hcs : FunSupports (↑sc : Set 𝔸) c) (hD : sc ⊆ D) {t : Tree S.R Y}
    (hne : t ≠ ⊥) {G : Tree S.R (Y ⊕ X) → Prop}
    (hG : ∀ x' x'', Tree.Silent c x' x'' → G (c x'') → G (Tree.ret (Sum.inr x')))
    (hcore : ∀ (e : Tree S.R (Y ⊕ X)) (s : Finset 𝔸), t = res e → Supports (↑s : Set 𝔸) e →
      s ⊆ D → (∀ x', e ≠ Tree.ret (Sum.inr x')) → G e)
    (e : Tree S.R (Y ⊕ X)) (s : Finset 𝔸) (he : t = res e) (hs : Supports (↑s : Set 𝔸) e)
    (hsD : s ⊆ D) : G e :=
  proof_res_normal hcs hD hne hG hcore e s he hs hsD

/-! ### Runs that exit -/

theorem RExits.mono {D' : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y}
    (h : M.RExits c D e w B y w') (hD : D' ⊆ D) : M.RExits c D' e w B y w' := by
  induction h with
  | done h hB => exact .done h (hB.mono_right hD)
  | next h hB _ ih => exact .next h (hB.mono_right hD) ih

theorem RExits.step {e e₁ : Tree S.R (Y ⊕ X)} {w w₁ w' : W} {B₀ B : Finset 𝔸} {y : Y}
    (hs : M.Step e w B₀ e₁ w₁) (hB₀ : Disjoint B₀ D) (h : M.RExits c D e₁ w₁ B y w') :
    M.RExits c D e w (B₀ ∪ B) y w' :=
  RExits.proof_step hs hB₀ h

theorem RExits.ret_inr {x' : X} {w w' : W} {B : Finset 𝔸} {y : Y}
    (h : M.RExits c D (c x') w B y w') : M.RExits c D (Tree.ret (Sum.inr x')) w B y w' := by
  have := RExits.next (Exits.ret (Sum.inr x') w) (Finset.disjoint_empty_left D) h
  rwa [Finset.empty_union] at this

theorem RExits.silent {x x' : X} {w w' : W} {B : Finset 𝔸} {y : Y} (hs : Tree.Silent c x x')
    (h : M.RExits c D (c x') w B y w') : M.RExits c D (c x) w B y w' := by
  induction hs with
  | refl => exact h
  | step h1 _ ih => rw [h1]; exact (ih h).ret_inr

theorem RExitsG.mono {D D' : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y}
    (h : M.RExitsG c D e w B y w') (hD : D' ⊆ D) : M.RExitsG c D' e w B y w' :=
  RExitsG.proof_mono h hD

theorem RExitsG.weaken {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y}
    (h : M.RExitsG c D e w B y w') : M.RExits c D e w B y w' := by
  induction h with
  | done h hB => exact .done h hB
  | next h hB _ ih => exact .next h hB (ih.mono Finset.subset_union_left)

theorem RExitsG.disjoint {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸}
    {y : Y} (h : M.RExitsG c D e w B y w') : Disjoint B D :=
  RExitsG.proof_disjoint h

theorem RExitsG.step {D : Finset 𝔸} {e e₁ : Tree S.R (Y ⊕ X)} {w w₁ w' : W}
    {B₀ B : Finset 𝔸} {y : Y} (hs : M.Step e w B₀ e₁ w₁) (hB₀ : Disjoint B₀ D)
    (h : M.RExitsG c (D ∪ B₀) e₁ w₁ B y w') : M.RExitsG c D e w (B₀ ∪ B) y w' :=
  RExitsG.proof_step hs hB₀ h

theorem RExitsG.ret_inr {D : Finset 𝔸} {x' : X} {w w' : W} {B : Finset 𝔸} {y : Y}
    (h : M.RExitsG c D (c x') w B y w') : M.RExitsG c D (Tree.ret (Sum.inr x')) w B y w' :=
  RExitsG.proof_ret_inr h

theorem RExitsG.silent {D : Finset 𝔸} {x x' : X} {w w' : W} {B : Finset 𝔸} {y : Y}
    (hs : Tree.Silent c x x') (h : M.RExitsG c D (c x') w B y w') :
    M.RExitsG c D (c x) w B y w' :=
  RExitsG.proof_silent hs h

theorem ExitsAv.rounds (hcs : FunSupports (↑sc : Set 𝔸) c)
    {D : Finset 𝔸} {t : Tree S.R Y} {w w' : W} {B : Finset 𝔸} {y : Y}
    (h : M.ExitsAv D t w B y w') :
    ∀ (e : Tree S.R (Y ⊕ X)) (s : Finset 𝔸), sc ⊆ D → t = res e → Supports (↑s : Set 𝔸) e →
      s ⊆ D → M.RExitsG c D e w B y w' :=
  ExitsAv.proof_rounds hcs h

/-- A run of `c† x` that exits is a run of rounds, up to the choice of names. -/
theorem Exits.rounds (hE : M.Equivariant) (hcs : FunSupports (↑sc : Set 𝔸) c)
    {x : X} {w w' : W} {B : Finset 𝔸} {y : Y} (h : M.Exits (Tree.dagger c x) w B y w')
    (hD : sc ∪ supp x ⊆ D) :
    ∃ B₁ y₁ w₁, M.RExits c D (c x) w B₁ y₁ w₁ ∧ Res.mk B (y, w') = Res.mk B₁ (y₁, w₁) := by
  obtain ⟨B₁, y₁, w₁, hav, heq⟩ := h.avoiding hE D
  exact ⟨B₁, y₁, w₁, (hav.rounds hcs (c x) (sc ∪ supp x) (Finset.subset_union_left.trans hD)
    (Tree.dagger_fix c x) (hcs.apply x) hD).weaken, heq⟩

/-- As `Exits.rounds`, with the names of each round avoiding those of the rounds before. -/
theorem Exits.roundsG (hE : M.Equivariant)
    (hcs : FunSupports (↑sc : Set 𝔸) c)
    {x : X} {w w' : W} {B : Finset 𝔸} {y : Y} (h : M.Exits (Tree.dagger c x) w B y w')
    (hD : sc ∪ supp x ⊆ D) :
    ∃ B₁ y₁ w₁, M.RExitsG c D (c x) w B₁ y₁ w₁ ∧ Res.mk B (y, w') = Res.mk B₁ (y₁, w₁) := by
  obtain ⟨B₁, y₁, w₁, hav, heq⟩ := h.avoiding hE D
  exact ⟨B₁, y₁, w₁, hav.rounds hcs (c x) (sc ∪ supp x) (Finset.subset_union_left.trans hD)
    (Tree.dagger_fix c x) (hcs.apply x) hD, heq⟩

/-- A run of rounds that exits is a run of `res e`, up to the choice of names. -/
theorem RExits.exits (hcs : FunSupports (↑sc : Set 𝔸) c)
    (hD : sc ⊆ D) {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y}
    (h : M.RExits c D e w B y w') :
    ∃ Bs ys ws, M.Exits (res e) w Bs ys ws ∧ Res.mk B (y, w') = Res.mk Bs (ys, ws) :=
  RExits.proof_exits hcs hD h

/-! ### Runs that reach a node -/

variable {P : S.Act → W → Prop}

theorem RHalts.mono {D' : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {w : W}
    (h : M.RHalts P c D e w) (hD : D' ⊆ D) : M.RHalts P c D' e w :=
  RHalts.proof_mono h hD

theorem RHalts.step {e e₁ : Tree S.R (Y ⊕ X)} {w w₁ : W} {B₀ : Finset 𝔸}
    (hs : M.Step e w B₀ e₁ w₁) (hB₀ : Disjoint B₀ D) (h : M.RHalts P c D e₁ w₁) :
    M.RHalts P c D e w :=
  RHalts.proof_step hs hB₀ h

theorem RHalts.ret_inr {x' : X} {w : W} (h : M.RHalts P c D (c x') w) :
    M.RHalts P c D (Tree.ret (Sum.inr x')) w :=
  RHalts.proof_ret_inr h

theorem RHalts.silent {x x' : X} {w : W} (hs : Tree.Silent c x x')
    (h : M.RHalts P c D (c x') w) : M.RHalts P c D (c x) w :=
  RHalts.proof_silent hs h

theorem ReachesAv.rounds (hcs : FunSupports (↑sc : Set 𝔸) c)
    {D : Finset 𝔸} {t t'' : Tree S.R Y} {w w'' : W} {a : S.Act} {κ'' : S.R a → Tree S.R Y}
    (h : M.ReachesAv D t w t'' w'') (ht'' : t'' = Tree.node a κ'') (hP : P a w'') :
    ∀ (e : Tree S.R (Y ⊕ X)) (s : Finset 𝔸), sc ⊆ D → t = res e → Supports (↑s : Set 𝔸) e →
      s ⊆ D → M.RHalts P c D e w :=
  ReachesAv.proof_rounds hcs h ht'' hP

theorem Halts.rounds (hE : M.Equivariant)
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w))
    (hcs : FunSupports (↑sc : Set 𝔸) c) {x : X} {w : W} (h : M.Halts P (Tree.dagger c x) w)
    (hD : sc ∪ supp x ⊆ D) : M.RHalts P c D (c x) w := by
  obtain ⟨t'', w'', a, κ'', hav, ht'', hPa⟩ := h.avoiding hE hP D
  exact hav.rounds hcs ht'' hPa (c x) (sc ∪ supp x) (Finset.subset_union_left.trans hD)
    (Tree.dagger_fix c x) (hcs.apply x) hD

theorem RHalts.halts (hE : M.Equivariant)
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w))
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hD : sc ⊆ D) {e : Tree S.R (Y ⊕ X)} {w : W}
    (h : M.RHalts P c D e w) : M.Halts P (res e) w :=
  RHalts.proof_halts hE hP hcs hD h

/-! ### Runs that diverge -/

theorem LoopDiverges.unfold {x : X} {w : W} (h : M.LoopDiverges c D x w) :
    M.RDiverges c D (c x) w :=
  LoopDiverges.proof_unfold h

/-- A run of `c† x` that diverges is a run of rounds that diverges. -/
theorem Diverges.rounds (hE : M.Equivariant)
    (hcs : FunSupports (↑sc : Set 𝔸) c) {x : X} {w : W} (h : M.Diverges (Tree.dagger c x) w)
    (D : Finset 𝔸) : M.LoopDiverges c D x w :=
  Diverges.proof_rounds hE hcs h D

theorem RDiverges.of_ret_inr {x' : X} {w : W}
    (h : M.RDiverges c D (Tree.ret (Sum.inr x')) w) : M.LoopDiverges c D x' w :=
  RDiverges.proof_of_ret_inr h

theorem LoopDiverges.silent {x x' : X} {w : W} (hs : Tree.Silent c x x')
    (h : M.LoopDiverges c D x w) : M.LoopDiverges c D x' w :=
  LoopDiverges.proof_silent hs h

theorem RDiverges.progress (hE : M.Equivariant) (hcs : FunSupports (↑sc : Set 𝔸) c)
    (hD : sc ⊆ D) {e : Tree S.R (Y ⊕ X)} {w : W} (h : M.RDiverges c D e w)
    (hterm : ∀ x', e ≠ Tree.ret (Sum.inr x')) :
    res e = ⊥ ∨ ∃ B e' w', M.Step (res e) w B (res e') w' ∧ M.RDiverges c D e' w' :=
  RDiverges.proof_progress hE hcs hD h hterm

/-- A run of rounds that diverges is a run of `c† x` that diverges. -/
theorem LoopDiverges.diverges (hE : M.Equivariant) (hcs : FunSupports (↑sc : Set 𝔸) c)
    (hD : sc ⊆ D) {x : X} {w : W} (h : M.LoopDiverges c D x w) :
    M.Diverges (Tree.dagger c x) w :=
  LoopDiverges.proof_diverges hE hcs hD h

end Machine

end SSA
