module

public import Silmaril.SSA.Krishnaswami.Par.Race.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.Race

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Race.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {U Z : Type u} [Nominal 𝔸 U] [Nominal 𝔸 Z]

section SideStep

variable {X Y V : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 V] {f : X → Y → V}
  {k : Tree S.R X → Tree S.R Y → Tree S.R V} {D : Finset 𝔸} {c₁ : Tree S.R X}
  {c₂ : Tree S.R Y} {w w' : W} {B : Finset 𝔸}

theorem Step.side_inv (h₁ : Supports (↑D : Set 𝔸) c₁) (h₂ : Supports (↑D : Set 𝔸) c₂)
    (hBD : Disjoint B D) {t : Tree S.R V} (h : M.Step (Tree.side f k c₁ c₂) w B t w') :
    (∃ c₁', M.Step c₁ w B c₁' w' ∧ t = k c₁' c₂) ∨
      ∃ x c₂', c₁ = Tree.ret x ∧ M.Step c₂ w B c₂' w' ∧ t = Tree.side f k (Tree.ret x) c₂' :=
  Step.proof_side_inv h₁ h₂ hBD h

end SideStep

namespace Sched

variable (𝒮 : M.Sched)

omit [Nominal 𝔸 Z] in
theorem race_ret (t : Tree S.R U) (z : Z) :
    𝒮.race t (Tree.ret z) = Tree.ret (z, Tree.fs 𝔸 t) :=
  proof_race_ret 𝒮 t z

omit [Nominal 𝔸 Z] in
/-- The thread has ended: the main tree runs to its end. -/
theorem race_ret_left (u : U) (d : Tree S.R Z) :
    𝒮.race (Tree.ret u) d = d.bind fun z => Tree.ret (z, Tree.fs 𝔸 (Tree.ret u)) :=
  proof_race_ret_left 𝒮 u d

omit [Nominal 𝔸 Z] in
open Classical in
/-- The unfolding of `race`, for two trees that have not ended. -/
theorem race_eq {t : Tree S.R U} (ht : ∀ u, t ≠ Tree.ret u) {d : Tree S.R Z}
    (hd : ∀ z, d ≠ Tree.ret z) :
    𝒮.race t d = Tree.node 𝒮.ch fun b => if b = 𝒮.l then 𝒮.raceL t d else 𝒮.raceR t d :=
  proof_race_eq 𝒮 ht hd

omit [Nominal 𝔸 Z] in
/-- A race whose thread has ended is its first branch. -/
theorem race_eq_raceL (u : U) (d : Tree S.R Z) :
    𝒮.race (Tree.ret u) d = 𝒮.raceL (Tree.ret u) d :=
  proof_race_eq_raceL 𝒮 u d

omit [Nominal 𝔸 Z] in
theorem raceL_ret_ret (u : U) (z : Z) :
    𝒮.raceL (Tree.ret u) (Tree.ret z) = 𝒮.race (Tree.ret u) (Tree.ret z) :=
  proof_raceL_ret_ret 𝒮 u z

/-! ## Supports -/

open Classical in
theorem smul_raceN (π : FinPerm 𝔸) (p : Tree S.R U × Tree S.R Z) :
    π • 𝒮.raceN p = 𝒮.raceN (π • p) :=
  proof_smul_raceN 𝒮 π p

theorem smul_raceBody (π : FinPerm 𝔸) (p : Tree S.R U × Tree S.R Z) :
    π • 𝒮.raceBody p = 𝒮.raceBody (π • p) :=
  proof_smul_raceBody 𝒮 π p

theorem smul_race (π : FinPerm 𝔸) (t : Tree S.R U) (d : Tree S.R Z) :
    π • 𝒮.race t d = 𝒮.race (π • t) (π • d) :=
  proof_smul_race 𝒮 π t d

theorem smul_raceL (π : FinPerm 𝔸) (t : Tree S.R U) (d : Tree S.R Z) :
    π • 𝒮.raceL t d = 𝒮.raceL (π • t) (π • d) :=
  proof_smul_raceL 𝒮 π t d

theorem smul_raceR (π : FinPerm 𝔸) (t : Tree S.R U) (d : Tree S.R Z) :
    π • 𝒮.raceR t d = 𝒮.raceR (π • t) (π • d) :=
  proof_smul_raceR 𝒮 π t d

end Sched

namespace Known

variable {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w : W}

theorem race (g : Known D t d w) (𝒮 : M.Sched) : Supports (↑D : Set 𝔸) (𝒮.race t d) :=
  proof_race g 𝒮

theorem raceL (g : Known D t d w) (𝒮 : M.Sched) : Supports (↑D : Set 𝔸) (𝒮.raceL t d) :=
  proof_raceL g 𝒮

theorem raceR (g : Known D t d w) (𝒮 : M.Sched) : Supports (↑D : Set 𝔸) (𝒮.raceR t d) :=
  proof_raceR g 𝒮

end Known

theorem PDivUntil.unfold {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w : W}
    (h : M.PDivUntil D t d w) : (∀ z, d ≠ Tree.ret z) ∧ (t = ⊥ ∨ d = ⊥ ∨
      ∃ B t' d' w', M.PStep t d w B t' d' w' ∧ Disjoint B D ∧ M.PDivUntil (D ∪ B) t' d' w') :=
  PDivUntil.proof_unfold h

namespace Sched

variable (𝒮 : M.Sched) {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w : W}

omit [Nominal 𝔸 Z] in
/-- The trees of a run of `race`: the end, a race of two trees that have not ended, or one of
its branches. -/
theorem race_form_norm {T : Tree S.R (Z × FsTree 𝔸 S U)}
    (h : T = 𝒮.race t d ∨ (T = 𝒮.raceL t d ∧ ∀ z, d ≠ Tree.ret z) ∨
      (T = 𝒮.raceR t d ∧ ∀ z, d ≠ Tree.ret z)) :
    (∃ z, d = Tree.ret z ∧ T = Tree.ret (z, Tree.fs 𝔸 t)) ∨
      (T = 𝒮.race t d ∧ (∀ u, t ≠ Tree.ret u) ∧ ∀ z, d ≠ Tree.ret z) ∨
      (T = 𝒮.raceL t d ∧ ∀ z, d ≠ Tree.ret z) ∨ (T = 𝒮.raceR t d ∧ ∀ z, d ≠ Tree.ret z) :=
  proof_race_form_norm 𝒮 h

/-- A step of the main tree beside a thread that has ended. -/
theorem race_step_ret_left {u : U} (g : Known D (Tree.ret u : Tree S.R U) d w) {B : Finset 𝔸}
    {d' : Tree S.R Z} {w' : W} (hs : M.Step d w B d' w') (hd : Disjoint B D) :
    M.Step (𝒮.race (Tree.ret u) d) w B (𝒮.race (Tree.ret u) d') w' :=
  proof_race_step_ret_left 𝒮 g hs hd

theorem race_step_left (ht : ∀ u, t ≠ Tree.ret u) (hd : ∀ z, d ≠ Tree.ret z)
    (hs : Supports (↑D : Set 𝔸) (𝒮.race t d))
    (w : W) : M.Step (𝒮.race t d) w ∅ (𝒮.raceL t d) w :=
  proof_race_step_left 𝒮 ht hd hs w

theorem race_step_right (ht : ∀ u, t ≠ Tree.ret u) (hd : ∀ z, d ≠ Tree.ret z)
    (hs : Supports (↑D : Set 𝔸) (𝒮.race t d))
    (w : W) : M.Step (𝒮.race t d) w ∅ (𝒮.raceR t d) w :=
  proof_race_step_right 𝒮 ht hd hs w

theorem race_step_inv (ht : ∀ u, t ≠ Tree.ret u) (hd : ∀ z, d ≠ Tree.ret z) {B : Finset 𝔸}
    {T : Tree S.R (Z × FsTree 𝔸 S U)} {w' : W} (h : M.Step (𝒮.race t d) w B T w') :
    B = ∅ ∧ w' = w ∧ (T = 𝒮.raceL t d ∨ T = 𝒮.raceR t d) :=
  proof_race_step_inv 𝒮 ht hd h

/-- A run of `race t d` that exits is a run of the pool up to the end of `d`. -/
theorem pUntil_of_exitsD (hI : M.NoInvent) {D : Finset 𝔸} {T : Tree S.R (Z × FsTree 𝔸 S U)}
    {w w' : W} {B : Finset 𝔸} {p : Z × FsTree 𝔸 S U} (h : M.ExitsD D T w B p w') :
    ∀ (t : Tree S.R U) (d : Tree S.R Z), Known D t d w →
      (T = 𝒮.race t d ∨ (T = 𝒮.raceL t d ∧ ∀ z, d ≠ Tree.ret z) ∨
        (T = 𝒮.raceR t d ∧ ∀ z, d ≠ Tree.ret z)) →
      ∃ t', p.2 = Tree.fs 𝔸 t' ∧ M.PUntil D t d w B t' p.1 w' :=
  proof_pUntil_of_exitsD 𝒮 hI h

/-- A run of the pool up to the end of `d` is a run of `race t d` that exits. -/
theorem exitsD_of_pUntil (hI : M.NoInvent) {D : Finset 𝔸} {t t' : Tree S.R U} {d : Tree S.R Z}
    {w w' : W} {B : Finset 𝔸} {z : Z} (h : M.PUntil D t d w B t' z w') :
    Known D t d w → M.ExitsD D (𝒮.race t d) w B (z, Tree.fs 𝔸 t') w' :=
  proof_exitsD_of_pUntil 𝒮 hI h

/-- The runs of `race t d` that exit: the runs of the pool up to the end of `d`. -/
theorem exitsD_race_iff (hI : M.NoInvent) (g : Known D t d w) {B : Finset 𝔸} {z : Z}
    {r : FsTree 𝔸 S U} {w' : W} :
    M.ExitsD D (𝒮.race t d) w B (z, r) w' ↔
      ∃ t', r = Tree.fs 𝔸 t' ∧ M.PUntil D t d w B t' z w' :=
  proof_exitsD_race_iff 𝒮 hI g

/-! ## Runs that diverge -/

/-- A pool that diverges before `d` ends: `race t d` diverges. -/
theorem divD_of_pDivUntil (hI : M.NoInvent) (h : M.PDivUntil D t d w) (g : Known D t d w) :
    M.DivD D (𝒮.race t d) w :=
  proof_divD_of_pDivUntil 𝒮 hI h g

/-- `race t d` diverges: the pool diverges before `d` ends. -/
theorem pDivUntil_of_divD (hI : M.NoInvent) (h : M.DivD D (𝒮.race t d) w) (g : Known D t d w) :
    M.PDivUntil D t d w :=
  proof_pDivUntil_of_divD 𝒮 hI h g

/-- `race t d` diverges exactly when the pool diverges before `d` ends. -/
theorem divD_race_iff (hI : M.NoInvent) (g : Known D t d w) :
    M.DivD D (𝒮.race t d) w ↔ M.PDivUntil D t d w :=
  proof_divD_race_iff 𝒮 hI g

/-- The same, for a run whose names need not be apart. -/
theorem diverges_race_iff (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D t d w) :
    M.Diverges (𝒮.race t d) w ↔ M.PDivUntil D t d w :=
  ⟨fun h => (𝒮.divD_race_iff hI g).1 (h.divD hE hI (g.race 𝒮) D),
    fun h => ((𝒮.divD_race_iff hI g).2 h).diverges⟩

/-! ## Faults -/

/-- A configuration that `race t d` reaches is one of a configuration that the pool
reaches. -/
theorem pReaches_of_reachesAv_race (hI : M.NoInvent) {D : Finset 𝔸}
    {T T' : Tree S.R (Z × FsTree 𝔸 S U)} {w w' : W} (h : M.ReachesAv D T w T' w') :
    ∀ (t : Tree S.R U) (d : Tree S.R Z), Known D t d w →
      (T = 𝒮.race t d ∨ (T = 𝒮.raceL t d ∧ ∀ z, d ≠ Tree.ret z) ∨
        (T = 𝒮.raceR t d ∧ ∀ z, d ≠ Tree.ret z)) →
      ∃ e₁ e₂, M.PReaches D t d w e₁ e₂ w' ∧
        (T' = 𝒮.race e₁ e₂ ∨ (T' = 𝒮.raceL e₁ e₂ ∧ ∀ z, e₂ ≠ Tree.ret z) ∨
          (T' = 𝒮.raceR e₁ e₂ ∧ ∀ z, e₂ ≠ Tree.ret z)) :=
  proof_pReaches_of_reachesAv_race 𝒮 hI h

/-- `race t d` does not fault, if no thread of the pool faults before `d` ends. -/
theorem not_faults_race (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D t d w)
    (hsafe : ∀ e₁ e₂ w', M.PReaches D t d w e₁ e₂ w' → (∀ z, e₂ ≠ Tree.ret z) →
      (∀ a κ, e₁ = Tree.node a κ → M.step a w' ≠ none) ∧
      (∀ a κ, e₂ = Tree.node a κ → M.step a w' ≠ none)) :
    ¬ M.Faults (𝒮.race t d) w :=
  proof_not_faults_race 𝒮 hE hI g hsafe

end Sched

/-! ## A run of the pool: up to the end of the main tree, and then the rest -/

/-- A run of a pool whose second thread has ended is a run of the first. -/
theorem PExits.of_ret_right {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w w' : W}
    {B : Finset 𝔸} {u : U} {y : Z} (h : M.PExits D t d w B u y w') :
    ∀ z, d = Tree.ret z → y = z ∧ M.ExitsD D t w B u w' :=
  PExits.proof_of_ret_right h

theorem PExits.until {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w w' : W}
    {B : Finset 𝔸} {u : U} {z : Z} (h : M.PExits D t d w B u z w') :
    ∃ B₁ B₂ t' w₁, M.PUntil D t d w B₁ t' z w₁ ∧ M.ExitsD (D ∪ B₁) t' w₁ B₂ u w' ∧
      B = B₁ ∪ B₂ :=
  PExits.proof_until h

theorem PUntil.pExits {D : Finset 𝔸} {t t' : Tree S.R U} {d : Tree S.R Z} {w w₁ : W}
    {B₁ : Finset 𝔸} {z : Z} (h : M.PUntil D t d w B₁ t' z w₁) :
    ∀ {B₂ : Finset 𝔸} {u : U} {w' : W}, M.ExitsD (D ∪ B₁) t' w₁ B₂ u w' →
      M.PExits D t d w (B₁ ∪ B₂) u z w' :=
  @PUntil.proof_pExits 𝔸 _ _ S W _ _ _ M U Z _ _ D t t' d w w₁ B₁ z h

/-- What is left of the thread has a finite support. -/
theorem PUntil.supports (hI : M.NoInvent) {D : Finset 𝔸} {t t' : Tree S.R U} {d : Tree S.R Z}
    {w w₁ : W} {B₁ : Finset 𝔸} {z : Z} (h : M.PUntil D t d w B₁ t' z w₁) :
    Known D t d w → Supports (↑(D ∪ B₁) : Set 𝔸) t' :=
  PUntil.proof_supports hI h

/-- A run of the pool that exits: a run up to the end of the main tree, and then a run of
what is left of the thread. -/
theorem pExits_iff_until {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w w' : W}
    {B : Finset 𝔸} {u : U} {z : Z} :
    M.PExits D t d w B u z w' ↔
      ∃ B₁ B₂ t' w₁, M.PUntil D t d w B₁ t' z w₁ ∧ M.ExitsD (D ∪ B₁) t' w₁ B₂ u w' ∧
        B = B₁ ∪ B₂ :=
  proof_pExits_iff_until

/-- The region `race t d`, and then the thread it returns, run to its end: the runs of the
pool of `t` and `d`. -/
theorem Sched.race_then_iff (𝒮 : M.Sched) (hI : M.NoInvent) {D : Finset 𝔸} {t : Tree S.R U}
    {d : Tree S.R Z} {w w' : W} (g : Known D t d w) {B : Finset 𝔸} {u : U} {z : Z} :
    (∃ B₁ B₂ r w₁, M.ExitsD D (𝒮.race t d) w B₁ (z, r) w₁ ∧
        M.ExitsD (D ∪ B₁) r.1 w₁ B₂ u w' ∧ B = B₁ ∪ B₂) ↔
      M.PExits D t d w B u z w' :=
  Sched.proof_race_then_iff 𝒮 hI g

/-! ## A pool that diverges: before the main tree ends, or after -/

/-- A pool whose second thread has ended diverges as the first does. -/
theorem PDiv.of_ret_right {D : Finset 𝔸} {t : Tree S.R U} {z : Z} {w : W}
    (h : M.PDiv D t (Tree.ret z : Tree S.R Z) w) : M.DivD D t w :=
  PDiv.proof_of_ret_right h

theorem PDivUntil.pDiv {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w : W}
    (h : M.PDivUntil D t d w) : M.PDiv D t d w :=
  PDivUntil.proof_pDiv h

/-- A run up to the end of the main tree, and then what is left of the thread diverges. -/
theorem PUntil.pDiv {D : Finset 𝔸} {t t' : Tree S.R U} {d : Tree S.R Z} {w w₁ : W}
    {B₁ : Finset 𝔸} {z : Z} (h : M.PUntil D t d w B₁ t' z w₁) :
    M.DivD (D ∪ B₁) t' w₁ → M.PDiv D t d w :=
  PUntil.proof_pDiv h

theorem PDiv.until {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w : W}
    (h : M.PDiv D t d w) : M.PDivUntil D t d w ∨
      ∃ B₁ t' z w₁, M.PUntil D t d w B₁ t' z w₁ ∧ M.DivD (D ∪ B₁) t' w₁ :=
  PDiv.proof_until h

/-- A pool diverges: before the main tree ends, or the main tree ends and what is left of
the thread diverges. -/
theorem pDiv_iff_until {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w : W} :
    M.PDiv D t d w ↔ M.PDivUntil D t d w ∨
      ∃ B₁ t' z w₁, M.PUntil D t d w B₁ t' z w₁ ∧ M.DivD (D ∪ B₁) t' w₁ :=
  proof_pDiv_iff_until

/-- The region `race t d` diverges, or it ends and the thread it returns diverges: the pool
of `t` and `d` diverges. -/
theorem Sched.race_then_div_iff (𝒮 : M.Sched) (hI : M.NoInvent) {D : Finset 𝔸}
    {t : Tree S.R U} {d : Tree S.R Z} {w : W} (g : Known D t d w) :
    (M.DivD D (𝒮.race t d) w ∨ ∃ B₁ z r w₁, M.ExitsD D (𝒮.race t d) w B₁ (z, r) w₁ ∧
        M.DivD (D ∪ B₁) r.1 w₁) ↔ M.PDiv D t d w :=
  Sched.proof_race_then_div_iff 𝒮 hI g

/-- A configuration that the pool reaches after the main tree has ended is one that it
reaches. -/
theorem PUntil.pReaches {D : Finset 𝔸} {t t' : Tree S.R U} {d : Tree S.R Z} {w w₁ : W}
    {B₁ : Finset 𝔸} {z : Z} (h : M.PUntil D t d w B₁ t' z w₁) :
    ∀ {e₁ : Tree S.R U} {e₂ : Tree S.R Z} {w' : W},
      M.PReaches (D ∪ B₁) t' (Tree.ret z) w₁ e₁ e₂ w' → M.PReaches D t d w e₁ e₂ w' :=
  @PUntil.proof_pReaches 𝔸 _ _ S W _ _ _ M U Z _ _ D t t' d w w₁ B₁ z h

/-- Beside a thread that has ended, the result of that thread does not matter. -/
theorem PReaches.ret_right {V : Type u} [Nominal 𝔸 V] {D : Finset 𝔸} {t e₁ : Tree S.R U}
    {e₂ : Tree S.R Z} {d : Tree S.R Z} {w w' : W} (h : M.PReaches D t d w e₁ e₂ w') :
    ∀ z, d = Tree.ret z → ∀ v : V, e₂ = Tree.ret z ∧
      M.PReaches D t (Tree.ret v : Tree S.R V) w e₁ (Tree.ret v) w' :=
  PReaches.proof_ret_right h

end Machine

end SSA
