module

public import Silmaril.SSA.Krishnaswami.Thread.Pool.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.Pool

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Pool.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

section Rounds

variable (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M} {c : X → Tree S.R (Y ⊕ X)} {sc : Finset 𝔸}

local notation "res" e:max => Tree.bind e (Sum.elim Tree.ret (Tree.dagger c))

theorem RExitsS.step {D D₁ : Finset 𝔸} {e e₁ : Tree S.R (Y ⊕ X)} {w w₁ w' : W}
    {B₀ B : Finset 𝔸} {y : Y} (hs : M.Step e w B₀ e₁ w₁) (hB₀ : Disjoint B₀ D) (hD : D ⊆ D₁)
    (h : M.RExitsS c D₁ e₁ w₁ B y w') : M.RExitsS c D e w (B₀ ∪ B) y w' :=
  RExitsS.proof_step hs hB₀ hD h

theorem RExitsS.ret_inr {D : Finset 𝔸} {x' : X} {w w' : W} {B : Finset 𝔸} {y : Y}
    (hx : supp x' ⊆ D) (h : M.RExitsS c D (c x') w B y w') :
    M.RExitsS c D (Tree.ret (Sum.inr x')) w B y w' :=
  RExitsS.proof_ret_inr hx h

theorem RExitsS.silent (hcs : FunSupports (↑sc : Set 𝔸) c) {D : Finset 𝔸} (hD : sc ⊆ D)
    {x x' : X} {w w' : W} {B : Finset 𝔸} {y : Y} (hs : Tree.Silent c x x') (hx : supp x ⊆ D)
    (h : M.RExitsS c D (c x') w B y w') : M.RExitsS c D (c x) w B y w' :=
  RExitsS.proof_silent hcs hD hs hx h

theorem ExitsAv.roundsS (hcs : FunSupports (↑sc : Set 𝔸) c)
    {D : Finset 𝔸} {t : Tree S.R Y} {w w' : W} {B : Finset 𝔸} {y : Y}
    (h : M.ExitsAv D t w B y w') :
    ∀ (e : Tree S.R (Y ⊕ X)) (s : Finset 𝔸), sc ⊆ D → t = res e → Supports (↑s : Set 𝔸) e →
      s ⊆ D → M.RExitsS c D e w B y w' :=
  ExitsAv.proof_roundsS hcs h

theorem RHaltsS.step {P : S.Act → W → Prop} {D D₁ : Finset 𝔸} {e e₁ : Tree S.R (Y ⊕ X)}
    {w w₁ : W} {B₀ : Finset 𝔸} (hs : M.Step e w B₀ e₁ w₁) (hB₀ : Disjoint B₀ D) (hD : D ⊆ D₁)
    (h : M.RHaltsS P c D₁ e₁ w₁) : M.RHaltsS P c D e w :=
  RHaltsS.proof_step hs hB₀ hD h

theorem RHaltsS.ret_inr {P : S.Act → W → Prop} {D : Finset 𝔸} {x' : X} {w : W}
    (hx : supp x' ⊆ D) (h : M.RHaltsS P c D (c x') w) :
    M.RHaltsS P c D (Tree.ret (Sum.inr x')) w :=
  RHaltsS.proof_ret_inr hx h

theorem RHaltsS.silent {P : S.Act → W → Prop} (hcs : FunSupports (↑sc : Set 𝔸) c)
    {D : Finset 𝔸} (hD : sc ⊆ D) {x x' : X} {w : W} (hs : Tree.Silent c x x')
    (hx : supp x ⊆ D) (h : M.RHaltsS P c D (c x') w) : M.RHaltsS P c D (c x) w :=
  RHaltsS.proof_silent hcs hD hs hx h

theorem ReachesAv.roundsS {P : S.Act → W → Prop} (hcs : FunSupports (↑sc : Set 𝔸) c)
    {D : Finset 𝔸} {t t'' : Tree S.R Y} {w w'' : W} {a : S.Act} {κ'' : S.R a → Tree S.R Y}
    (h : M.ReachesAv D t w t'' w'') (ht'' : t'' = Tree.node a κ'') (hP : P a w'') :
    ∀ (e : Tree S.R (Y ⊕ X)) (s : Finset 𝔸), sc ⊆ D → t = res e → Supports (↑s : Set 𝔸) e →
      s ⊆ D → M.RHaltsS P c D e w :=
  ReachesAv.proof_roundsS hcs h ht'' hP

/-- A run of `c† x` that reaches a node with `P` is a run of rounds, the names of each of which
avoid the names of the state it starts from. -/
theorem Halts.roundsS (hE : M.Equivariant) {P : S.Act → W → Prop}
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w))
    (hcs : FunSupports (↑sc : Set 𝔸) c) {D : Finset 𝔸} {x : X} {w : W}
    (h : M.Halts P (Tree.dagger c x) w) (hD : sc ∪ supp x ⊆ D) : M.RHaltsS P c D (c x) w := by
  obtain ⟨t'', w'', a, κ'', hav, ht'', hPa⟩ := h.avoiding hE hP D
  exact hav.roundsS hcs ht'' hPa (c x) (sc ∪ supp x) (Finset.subset_union_left.trans hD)
    (Tree.dagger_fix c x) (hcs.apply x) hD

end Rounds

/-! ## Runs of a node -/

section Node

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

/-- A step of a node is a step of its action, with names that avoid the node. -/
theorem step_node_iff {a : S.Act} {κ : S.R a → Tree S.R X} {w w' : W} {B : Finset 𝔸}
    {c' : Tree S.R X} :
    M.Step (Tree.node a κ) w B c' w' ↔
      ∃ b, M.ActStep a w B b w' ∧ Avoids B (Tree.node a κ) ∧ c' = κ b :=
  proof_step_node_iff

theorem exits_node_iff {a : S.Act} {κ : S.R a → Tree S.R X} {w w' : W} {B : Finset 𝔸} {z : X} :
    M.Exits (Tree.node a κ) w B z w' ↔
      ∃ B₀ b w₁ B₁, M.ActStep a w B₀ b w₁ ∧ Avoids B₀ (Tree.node a κ) ∧
        M.Exits (κ b) w₁ B₁ z w' ∧ B = B₀ ∪ B₁ :=
  proof_exits_node_iff

theorem halts_node_iff {P : S.Act → W → Prop} {a : S.Act} {κ : S.R a → Tree S.R X} {w : W} :
    M.Halts P (Tree.node a κ) w ↔
      P a w ∨ ∃ B b w', M.ActStep a w B b w' ∧ Avoids B (Tree.node a κ) ∧ M.Halts P (κ b) w' :=
  proof_halts_node_iff

theorem diverges_node_iff {a : S.Act} {κ : S.R a → Tree S.R X} {w : W} :
    M.Diverges (Tree.node a κ) w ↔
      ∃ B b w', M.ActStep a w B b w' ∧ Avoids B (Tree.node a κ) ∧ M.Diverges (κ b) w' :=
  proof_diverges_node_iff

/-- A tree that is not a node reaches no node. -/
theorem not_halts_of_not_node {P : S.Act → W → Prop} {c : Tree S.R X} {w : W}
    (hn : ∀ a κ, c ≠ Tree.node a κ) : ¬ M.Halts P c w :=
  proof_not_halts_of_not_node hn

theorem not_halts_ret {P : S.Act → W → Prop} {x : X} {w : W} :
    ¬ M.Halts P (Tree.ret x : Tree S.R X) w :=
  proof_not_halts_ret

theorem not_halts_bot {P : S.Act → W → Prop} {w : W} : ¬ M.Halts P (⊥ : Tree S.R X) w :=
  proof_not_halts_bot

/-- The runs that exit of a node all of whose subtrees are `ret`. -/
theorem exits_node_ret {Z : Type u} [Nominal 𝔸 Z] {a : S.Act} {f : S.R a → Z} {w w' : W}
    {B : Finset 𝔸} {z : Z} :
    M.Exits (Tree.node a fun b => Tree.ret (f b)) w B z w' ↔
      ∃ b, M.ActStep a w B b w' ∧
        Avoids B (Tree.node a fun b => (Tree.ret (f b) : Tree S.R Z)) ∧ z = f b :=
  proof_exits_node_ret

/-- A node all of whose subtrees are `ret` reaches no other node. -/
theorem halts_node_ret {Z : Type u} [Nominal 𝔸 Z] {P : S.Act → W → Prop} {a : S.Act}
    {f : S.R a → Z} {w : W} :
    M.Halts P (Tree.node a fun b => (Tree.ret (f b) : Tree S.R Z)) w ↔ P a w :=
  proof_halts_node_ret

theorem faults_node_ret {Z : Type u} [Nominal 𝔸 Z] {a : S.Act} {f : S.R a → Z} {w : W} :
    M.Faults (Tree.node a fun b => (Tree.ret (f b) : Tree S.R Z)) w ↔ M.step a w = none :=
  proof_faults_node_ret

theorem blocked_node_ret {Z : Type u} [Nominal 𝔸 Z] {a : S.Act} {f : S.R a → Z} {w : W} :
    M.Blocked (Tree.node a fun b => (Tree.ret (f b) : Tree S.R Z)) w ↔ M.step a w = some ∅ :=
  proof_blocked_node_ret

theorem not_diverges_node_ret {Z : Type u} [Nominal 𝔸 Z] {a : S.Act} {f : S.R a → Z} {w : W} :
    ¬ M.Diverges (Tree.node a fun b => (Tree.ret (f b) : Tree S.R Z)) w :=
  proof_not_diverges_node_ret

end Node

/-! ## The steps of the scheduler -/

section Sched

variable {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- A step of `pick E`: a thread of `E`, no private name, and the state as it was. -/
theorem pick_step {E : ThrSet 𝔸} {w w' : W} {B : Finset 𝔸} {i : Thr 𝔸} :
    M.withSched.ActStep ⟨.inr .pick, E⟩ w B i w' ↔ i ∈ E.set ∧ B = ∅ ∧ w' = w :=
  proof_pick_step

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- `fresh` gives each name that is new for the state. -/
theorem fresh_act {w : W} {b : 𝔸} (hb : b ∉ supp w) :
    M.withSched.ActStep ⟨.inr .fresh, PUnit.unit⟩ w {b} b w :=
  proof_fresh_act hb

end Sched

end Machine

section Turn

variable {X : Type u} [Nominal 𝔸 X]

omit [Infinite 𝔸] in
theorem body_turn {σ : St 𝔸 S X} (h : ¬ ∃ x, σ.Done x) :
    body σ = Tree.node (⟨.inr .pick, ⟨σ.enabled⟩⟩ : (schedSig 𝔸 S).Act) fun i => turn σ i :=
  proof_body_turn h

omit [Infinite 𝔸] in
theorem turn_bot {σ : St 𝔸 S X} {i : Thr 𝔸} (ht : σ.tree i = some ⊥) : turn σ i = ⊥ :=
  proof_turn_bot ht

omit [Infinite 𝔸] in
theorem turn_base {σ : St 𝔸 S X} {i : Thr 𝔸} {k : S.Kind} {v : S.Arg k}
    {κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ)) :
    turn σ i = Tree.node ⟨.inl k, v⟩ fun b => Tree.ret (Sum.inr (σ.setTree i (κ b))) :=
  proof_turn_base ht

omit [Infinite 𝔸] in
theorem turn_fork {σ : St 𝔸 S X} {i : Thr 𝔸}
    {κ : (thrSig 𝔸 S).R ⟨.inr .fork, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .fork, PUnit.unit⟩ κ)) :
    turn σ i = Tree.node ⟨.inr .fresh, PUnit.unit⟩ fun a =>
      Tree.ret (Sum.inr ((σ.setTree i (κ (Sum.inl a))).addThr a (κ (Sum.inr PUnit.unit)))) :=
  proof_turn_fork ht

omit [Infinite 𝔸] in
theorem turn_newlock {σ : St 𝔸 S X} {i : Thr 𝔸}
    {κ : (thrSig 𝔸 S).R ⟨.inr .newlock, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .newlock, PUnit.unit⟩ κ)) :
    turn σ i = Tree.node ⟨.inr .fresh, PUnit.unit⟩ fun ℓ =>
      Tree.ret (Sum.inr ((σ.setTree i (κ ℓ)).setLock ℓ LockSt.free)) :=
  proof_turn_newlock ht

omit [Infinite 𝔸] in
/-- The turn at a node with a check that holds. -/
theorem turn_of_pos {σ σ₁ : St 𝔸 S X} {i : Thr 𝔸} {a : (thrSig 𝔸 S).Act}
    {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X} {p : Prop}
    (ht : σ.tree i = some (Tree.node a κ)) (hs : stepNode σ i a κ = retIf p σ₁) (hp : p) :
    turn σ i = Tree.ret (Sum.inr σ₁) :=
  proof_turn_of_pos ht hs hp

omit [Infinite 𝔸] in
/-- The turn at a node with a check that fails. -/
theorem turn_of_neg {σ σ₁ : St 𝔸 S X} {i : Thr 𝔸} {a : (thrSig 𝔸 S).Act}
    {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X} {p : Prop}
    (ht : σ.tree i = some (Tree.node a κ)) (hs : stepNode σ i a κ = retIf p σ₁) (hp : ¬ p) :
    ∃ g, turn σ i = Tree.node ⟨.inr .abort, PUnit.unit⟩ g :=
  proof_turn_of_neg ht hs hp

/-- The names of a state support the turn of each of its threads. -/
theorem turn_supports {σ : St 𝔸 S X} {i : Thr 𝔸} (hi : i ∈ σ.threads) :
    Supports ((supp σ : Finset 𝔸) : Set 𝔸) (turn σ i) :=
  proof_turn_supports hi

theorem avoids_turn {σ : St 𝔸 S X} {i : Thr 𝔸} {t : Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some t) {B : Finset 𝔸} (hB : Disjoint B (supp σ)) : Avoids B (turn σ i) :=
  proof_avoids_turn ht hB

omit [Infinite 𝔸] in
theorem body_fs :
    FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (body (𝔸 := 𝔸) (S := S) (X := X)) :=
  proof_body_fs

omit [Infinite 𝔸] in
theorem resume_fs : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
    (Sum.elim Tree.ret run : X ⊕ St 𝔸 S X → Tree (schedSig 𝔸 S).R X) :=
  proof_resume_fs

theorem avoids_body (σ : St 𝔸 S X) : Avoids (∅ : Finset 𝔸) (body σ) :=
  proof_avoids_body σ

omit [Infinite 𝔸] in
theorem St.not_done_of_enabled {σ : St 𝔸 S X} {i : Thr 𝔸} (h : σ.Enabled i) :
    ¬ ∃ x, σ.Done x :=
  St.proof_not_done_of_enabled h

omit [Infinite 𝔸] in
theorem St.JoinReady.joinable {σ : St 𝔸 S X} {a : 𝔸} (h : σ.JoinReady a) : σ.Joinable a :=
  St.JoinReady.proof_joinable h

omit [Infinite 𝔸] in
theorem St.JoinWait.joinable {σ : St 𝔸 S X} {a : 𝔸} (h : σ.JoinWait a) : σ.Joinable a :=
  St.JoinWait.proof_joinable h

omit [Infinite 𝔸] in
theorem St.JoinReady.not_joinWait {σ : St 𝔸 S X} {a : 𝔸} (h : σ.JoinReady a) :
    ¬ σ.JoinWait a :=
  St.JoinReady.proof_not_joinWait h

end Turn

namespace Machine

section TurnRuns

variable {X : Type u} [Nominal 𝔸 X] {M : Machine 𝔸 S W} {σ σ' : St 𝔸 S X} {i : Thr 𝔸}
  {t : Tree (thrSig 𝔸 S).R X} {w w' : W} {B : Finset 𝔸}

/-- The five shapes of the turn of an enabled thread: `⊥`; an action of the model; `fresh`, and then
a step of the pool for each new name; a step of the pool; a fault. -/
theorem turn_cases (M : Machine 𝔸 S W) (w : W) (ht : σ.tree i = some t) (hen : σ.EnabledT t) :
    (t = ⊥ ∧ turn σ i = ⊥) ∨
    (∃ (k : S.Kind) (v : S.Arg k) (κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X),
      t = Tree.node ⟨.inl k, v⟩ κ ∧
      turn σ i = Tree.node ⟨.inl k, v⟩ fun b => Tree.ret (Sum.inr (σ.setTree i (κ b)))) ∨
    (∃ f : 𝔸 → St 𝔸 S X,
      turn σ i = Tree.node ⟨.inr .fresh, PUnit.unit⟩ (fun a => Tree.ret (Sum.inr (f a))) ∧
      ∀ a, a ∉ supp σ → a ∉ supp w → PoolStep M σ w {a} (f a) w) ∨
    (∃ σ₁, turn σ i = Tree.ret (Sum.inr σ₁) ∧ PoolStep M σ w ∅ σ₁ w) ∨
    ((∃ g, turn σ i = Tree.node ⟨.inr .abort, PUnit.unit⟩ g) ∧ PoolFault M σ w) :=
  proof_turn_cases M w ht hen

/-- A turn that exits is a step of the pool, if its names avoid the state of the pool. -/
theorem turn_exits (ht : σ.tree i = some t) (hen : σ.EnabledT t) {z : X ⊕ St 𝔸 S X}
    (h : M.withSched.Exits (turn σ i) w B z w') :
    ∃ σ₁, z = Sum.inr σ₁ ∧ (Disjoint B (supp σ) → PoolStep M σ w B σ₁ w') :=
  proof_turn_exits ht hen h

/-- A turn that faults is a fault of the pool. -/
theorem turn_faults (ht : σ.tree i = some t) (hen : σ.EnabledT t)
    (h : M.withSched.Faults (turn σ i) w) : PoolFault M σ w :=
  proof_turn_faults ht hen h

/-- A turn that is blocked is at an action of the model that has no outcome. -/
theorem turn_blocked (ht : σ.tree i = some t) (hen : σ.EnabledT t)
    (h : M.withSched.Blocked (turn σ i) w) :
    ∃ (k : S.Kind) (v : S.Arg k) (κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X),
      t = Tree.node ⟨.inl k, v⟩ κ ∧ M.step ⟨k, v⟩ w = some ∅ :=
  proof_turn_blocked ht hen h

/-- A turn that diverges is the turn of a thread at `⊥`. -/
theorem turn_diverges (ht : σ.tree i = some t) (hen : σ.EnabledT t)
    (h : M.withSched.Diverges (turn σ i) w) : t = ⊥ :=
  proof_turn_diverges ht hen h

/-- A step of the pool is the turn of an enabled thread. -/
theorem PoolStep.turn (h : PoolStep M σ w B σ' w') :
    ∃ i, σ.Enabled i ∧ M.withSched.Exits (turn σ i) w B (Sum.inr σ') w' :=
  PoolStep.proof_turn h

theorem faults_abort {Y : Type u} [Nominal 𝔸 Y]
    {g : (schedSig 𝔸 S).R ⟨.inr .abort, PUnit.unit⟩ → Tree (schedSig 𝔸 S).R Y} :
    M.withSched.Faults (Tree.node ⟨.inr .abort, PUnit.unit⟩ g) w :=
  proof_faults_abort

/-- A fault of the pool is a fault of the turn of an enabled thread. -/
theorem PoolFault.turn (h : PoolFault M σ w) :
    ∃ i, σ.Enabled i ∧ M.withSched.Faults (turn σ i) w :=
  PoolFault.proof_turn h

/-- A step of the pool is the step of an enabled thread. -/
theorem PoolStep.enabled (h : PoolStep M σ w B σ' w') : ∃ i, σ.Enabled i := by
  obtain ⟨i, hi, -⟩ := h.turn
  exact ⟨i, hi⟩

/-- A fault of the pool is a fault of an enabled thread. -/
theorem PoolFault.enabled (h : PoolFault M σ w) : ∃ i, σ.Enabled i := by
  obtain ⟨i, hi, -⟩ := h.turn
  exact ⟨i, hi⟩

end TurnRuns

/-! ## One turn of the loop -/

section Body

variable {X : Type u} [Nominal 𝔸 X] {M : Machine 𝔸 S W} {σ σ' : St 𝔸 S X} {w w' : W}
  {B : Finset 𝔸}

/-- A step of `pick` in a state of the pool: an enabled thread. -/
theorem pick_enabled {i : Thr 𝔸} {w₁ : W} {B₀ : Finset 𝔸}
    (h : M.withSched.ActStep ⟨.inr .pick, ⟨σ.enabled⟩⟩ w B₀ i w₁) :
    B₀ = ∅ ∧ w₁ = w ∧ ∃ t, σ.tree i = some t ∧ σ.EnabledT t :=
  proof_pick_enabled h

/-- The turn of an enabled thread, after `pick`. -/
theorem act_pick {i : Thr 𝔸} (hi : σ.Enabled i) :
    M.withSched.ActStep ⟨.inr .pick, ⟨σ.enabled⟩⟩ w ∅ i w ∧
      Avoids (∅ : Finset 𝔸)
        (Tree.node (⟨.inr .pick, ⟨σ.enabled⟩⟩ : (schedSig 𝔸 S).Act) fun i => turn σ i) :=
  proof_act_pick hi

/-- A turn of the loop exits the loop exactly when the pool is done. -/
theorem body_exits_inl {x : X} :
    M.withSched.Exits (body σ) w B (Sum.inl x) w' ↔ σ.Done x ∧ B = ∅ ∧ w' = w :=
  proof_body_exits_inl

/-- A turn of the loop that goes on, with names that avoid the state of the pool, is a step of the
pool. -/
theorem body_exits_inr (h : M.withSched.Exits (body σ) w B (Sum.inr σ') w')
    (hB : Disjoint B (supp σ)) : PoolStep M σ w B σ' w' :=
  proof_body_exits_inr h hB

/-- A step of the pool is a turn of the loop, with the same names. -/
theorem PoolStep.exits_body (h : PoolStep M σ w B σ' w') :
    M.withSched.Exits (body σ) w B (Sum.inr σ') w' :=
  PoolStep.proof_exits_body h

/-- A turn of the loop faults exactly when the pool faults at once. -/
theorem body_faults_iff : M.withSched.Faults (body σ) w ↔ PoolFault M σ w :=
  proof_body_faults_iff

/-- A turn of the loop is blocked exactly when the pool is stuck. -/
theorem body_blocked_iff : M.withSched.Blocked (body σ) w ↔ PoolStuck M σ w :=
  proof_body_blocked_iff

/-- A turn of the loop diverges exactly when a thread is at `⊥`. -/
theorem body_diverges_iff : M.withSched.Diverges (body σ) w ↔ ∃ i, σ.tree i = some ⊥ :=
  proof_body_diverges_iff

end Body

/-! ## Adequacy -/

section Adequacy

variable {X : Type u} [Nominal 𝔸 X] {M : Machine 𝔸 S W} {σ σ' : St 𝔸 S X} {w w' : W}
  {B : Finset 𝔸} {x : X}

/-! ### Runs that exit -/

/-- A run of the pool that exits is a run of `run σ` that exits, with the same names. -/
theorem exits_of_poolExits (h : PoolExits M σ w B x w') : M.withSched.Exits (run σ) w B x w' :=
  proof_exits_of_poolExits h

theorem poolExits_of_rounds {D : Finset 𝔸} {e : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X)}
    (h : M.withSched.RExitsS body D e w B x w') :
    ∀ σ : St 𝔸 S X, e = body σ → supp σ ⊆ D → PoolExits M σ w B x w' :=
  proof_poolExits_of_rounds h

/-- A run of `run σ` that exits, in which the names of each step avoid the names of `σ` and the
names shown earlier, is a run of the pool, with the same names. -/
theorem poolExits_of_exitsAv {D : Finset 𝔸} (h : M.withSched.ExitsAv D (run σ) w B x w')
    (hD : supp σ ⊆ D) : PoolExits M σ w B x w' :=
  proof_poolExits_of_exitsAv h hD

/-- A run of `run σ` that exits has the outcome of a run of the pool. -/
theorem poolExits_of_exits (hE : M.Equivariant) (h : M.withSched.Exits (run σ) w B x w') :
    ∃ B₁ x₁ w₁, PoolExits M σ w B₁ x₁ w₁ ∧ Res.mk B (x, w') = Res.mk B₁ (x₁, w₁) :=
  proof_poolExits_of_exits hE h

/-- The outcomes of the runs of `run σ` that exit are those of the runs of the pool that exit. -/
theorem exitsTo_run_iff (hE : M.Equivariant) {o : Res 𝔸 (X × W)} :
    M.withSched.ExitsTo (run σ) w o ↔ ∃ B x w', PoolExits M σ w B x w' ∧ o = Res.mk B (x, w') :=
  proof_exitsTo_run_iff hE

/-! ### Runs that reach a node -/

theorem poolReaches_of_rounds {P : (schedSig 𝔸 S).Act → W → Prop} {D : Finset 𝔸}
    {e : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X)} (h : M.withSched.RHaltsS P body D e w) :
    ∀ σ : St 𝔸 S X, e = body σ → supp σ ⊆ D →
      ∃ σ' w', PoolReaches M σ w σ' w' ∧ M.withSched.Halts P (body σ') w' :=
  proof_poolReaches_of_rounds h

/-- A run of `run σ` that reaches a node with `P` is a run of the pool, and then a turn of the loop
that reaches such a node. -/
theorem poolReaches_of_halts (hE : M.Equivariant) {P : (schedSig 𝔸 S).Act → W → Prop}
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w))
    (h : M.withSched.Halts P (run σ) w) :
    ∃ σ' w', PoolReaches M σ w σ' w' ∧ M.withSched.Halts P (body σ') w' :=
  poolReaches_of_rounds
    (Halts.roundsS (withSched_equivariant hE) hP body_fs h
      (by rw [Finset.empty_union])) σ rfl (Finset.Subset.refl _)

/-- A run of the pool, and then a turn of the loop that reaches a node with `P`, is a run of
`run σ` that reaches such a node. -/
theorem halts_of_poolReaches (hE : M.Equivariant) {P : (schedSig 𝔸 S).Act → W → Prop}
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w))
    (hr : PoolReaches M σ w σ' w') (h : M.withSched.Halts P (body σ') w') :
    M.withSched.Halts P (run σ) w :=
  proof_halts_of_poolReaches hE hP hr h

/-! ### Runs that fault -/

/-- A run of `run σ` that faults is a run of the pool that faults. -/
theorem poolFaults_of_faults (hE : M.Equivariant) (h : M.withSched.Faults (run σ) w) :
    PoolFaults M σ w := by
  obtain ⟨σ', w', hr, hf⟩ := poolReaches_of_halts hE (withSched_equivariant hE).fault h
  exact ⟨σ', w', hr, body_faults_iff.1 hf⟩

/-- A run of the pool that faults is a run of `run σ` that faults. -/
theorem faults_of_poolFaults (hE : M.Equivariant) (h : PoolFaults M σ w) :
    M.withSched.Faults (run σ) w := by
  obtain ⟨σ', w', hr, hf⟩ := h
  exact halts_of_poolReaches hE (withSched_equivariant hE).fault hr (body_faults_iff.2 hf)

/-- `run σ` faults exactly when the pool does. -/
theorem faults_run_iff (hE : M.Equivariant) : M.withSched.Faults (run σ) w ↔ PoolFaults M σ w :=
  ⟨poolFaults_of_faults hE, faults_of_poolFaults hE⟩

/-! ### Runs that are blocked -/

/-- A run of `run σ` that is blocked is a run of the pool that ends in a deadlock. -/
theorem poolDeadlocks_of_blocked (hE : M.Equivariant) (h : M.withSched.Blocked (run σ) w) :
    PoolDeadlocks M σ w := by
  obtain ⟨σ', w', hr, hb⟩ := poolReaches_of_halts hE (withSched_equivariant hE).block h
  exact ⟨σ', w', hr, body_blocked_iff.1 hb⟩

/-- A run of the pool that ends in a deadlock is a run of `run σ` that is blocked. -/
theorem blocked_of_poolDeadlocks (hE : M.Equivariant) (h : PoolDeadlocks M σ w) :
    M.withSched.Blocked (run σ) w := by
  obtain ⟨σ', w', hr, hb⟩ := h
  exact halts_of_poolReaches hE (withSched_equivariant hE).block hr (body_blocked_iff.2 hb)

/-- `run σ` is blocked exactly when the pool ends in a deadlock. -/
theorem blocked_run_iff (hE : M.Equivariant) :
    M.withSched.Blocked (run σ) w ↔ PoolDeadlocks M σ w :=
  ⟨poolDeadlocks_of_blocked hE, blocked_of_poolDeadlocks hE⟩

/-! ### Runs that diverge -/

/-- A run of `run σ` that diverges is a run of the pool that diverges. -/
theorem poolDiverges_of_diverges (hE : M.Equivariant) (h : M.withSched.Diverges (run σ) w) :
    PoolDiverges M σ w :=
  proof_poolDiverges_of_diverges hE h

/-- A run of the pool that diverges is a run of `run σ` that diverges. -/
theorem diverges_of_poolDiverges (hE : M.Equivariant) (h : PoolDiverges M σ w) :
    M.withSched.Diverges (run σ) w :=
  proof_diverges_of_poolDiverges hE h

/-- `run σ` diverges exactly when the pool does. -/
theorem diverges_run_iff (hE : M.Equivariant) :
    M.withSched.Diverges (run σ) w ↔ PoolDiverges M σ w :=
  ⟨poolDiverges_of_diverges hE, diverges_of_poolDiverges hE⟩

end Adequacy

end Machine

end SSA
