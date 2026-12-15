module

public import Silmaril.SSA.Krishnaswami.Par.GhostMoves.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.GhostMoves

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostMoves.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

section Env

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]

variable {E : Env 𝔸 W} {h : W} {D : Finset 𝔸} {q q' : E.Q} {N : Finset 𝔸}

namespace Env.Moves

theorem disjoint (m : E.Moves h D q N q') : Disjoint N D :=
  proof_disjoint m

theorem disjoint_part (m : E.Moves h D q N q') : Disjoint N (supp h) :=
  proof_disjoint_part m

/-- Fitting is kept by the moves. -/
theorem fits (m : E.Moves h D q N q') (hf : E.Fits h q) : E.Fits h q' := by
  induction m with
  | refl => exact hf
  | move _ hj _ _ _ ih => exact ih ⟨_, hj⟩

/-- The moves do not depend on the names known, but for their being apart from the names made. -/
theorem change (m : E.Moves h D q N q') :
    ∀ {D' : Finset 𝔸}, Disjoint N D' → E.Moves h D' q N q' :=
  @proof_change 𝔸 _ _ W _ E h D q q' N m

/-- Fewer names known. -/
theorem anti (m : E.Moves h D q N q') {D' : Finset 𝔸} (hD : D' ⊆ D) : E.Moves h D' q N q' :=
  proof_anti m hD

/-- Moves beside `h` are moves beside a part with more room, whose names they avoid. -/
theorem part {h₂ : W} (m : E.Moves h D q N q')
    (hroom : ∀ g, (∃ w, Join h g w) → ∃ w, Join h₂ g w) :
    Disjoint N (supp h₂) → E.Moves h₂ D q N q' :=
  proof_part m hroom

theorem trans (m : E.Moves h D q N q') :
    ∀ {N' : Finset 𝔸} {q'' : E.Q}, E.Moves h (D ∪ N) q' N' q'' → E.Moves h D q (N ∪ N') q'' :=
  @proof_trans 𝔸 _ _ W _ E h D q q' N m

/-- The state that the moves come to has the names known and those made. -/
theorem state_supports [MulAction (FinPerm 𝔸) E.Q] (m : E.Moves h D q N q') :
    ∀ {G : Finset 𝔸}, E.Named G → Supports (↑G : Set 𝔸) q → Supports (↑(G ∪ N) : Set 𝔸) q' :=
  @proof_state_supports 𝔸 _ _ W _ E h D q q' N _ m

/-- As `part`, for a part that has room beside the frames whose names are apart from `B`.  The
frames of the environment are such, when `B` is apart from the names that the environment
knows and avoids `B` in the names that it makes. -/
theorem part_apart [MulAction (FinPerm 𝔸) E.Q] {h₂ : W} {B : Finset 𝔸}
    (m : E.Moves h D q N q')
    (hroom : ∀ g, Disjoint B (supp g) → (∃ w, Join h g w) → ∃ w, Join h₂ g w) :
    ∀ {G : Finset 𝔸}, E.Named G → Supports (↑G : Set 𝔸) q → Disjoint B (G ∪ N) →
      Disjoint N (supp h₂) → E.Moves h₂ D q N q' :=
  @proof_part_apart 𝔸 _ _ W _ E h D q q' N _ h₂ B m hroom

end Env.Moves

namespace Env.Inf

theorem unfold (hi : E.Inf h D q) :
    ∃ N q₁ N₀ q₂ w, E.Moves h D q N q₁ ∧ E.move q₁ N₀ true q₂ ∧ Join h (E.frame q₂) w ∧
      Disjoint N₀ (D ∪ N) ∧ Disjoint N₀ (supp h) ∧ E.Inf h (D ∪ N ∪ N₀) q₂ :=
  proof_unfold hi

/-- Fewer names known. -/
theorem anti {D' : Finset 𝔸} (hD : D' ⊆ D) (hi : E.Inf h D q) : E.Inf h D' q :=
  proof_anti hD hi

/-- The environment that has infinitely many marked moves beside `h` has them beside a part with
more room, whose names are known or are names of `h`. -/
theorem part {h₂ : W} (hroom : ∀ g, (∃ w, Join h g w) → ∃ w, Join h₂ g w)
    (hs : supp h₂ ⊆ D ∪ supp h) (hi : E.Inf h D q) : E.Inf h₂ D q :=
  proof_part hroom hs hi

/-- As `part`, for a part that has room beside the frames whose names are apart from `B`. -/
theorem part_apart [MulAction (FinPerm 𝔸) E.Q] {h₂ : W} {B G : Finset 𝔸}
    (hroom : ∀ g, Disjoint B (supp g) → (∃ w, Join h g w) → ∃ w, Join h₂ g w)
    (hs : supp h₂ ⊆ D ∪ supp h) (hG : E.Named G) (hq : Supports (↑G : Set 𝔸) q)
    (hBG : Disjoint B G) (hBD : B ⊆ D) (hi : E.Inf h D q) : E.Inf h₂ D q :=
  proof_part_apart hroom hs hG hq hBG hBD hi

end Env.Inf

/-- Moves of the environment, and then infinitely many marked moves. -/
theorem Env.Moves.inf {N₀ : Finset 𝔸} {q₀ : E.Q} (m : E.Moves h D q N₀ q₀)
    (hi : E.Inf h (D ∪ N₀) q₀) : E.Inf h D q :=
  Env.Moves.proof_inf m hi

namespace Env.Idle

variable {X : Type*} {ob : AOb 𝔸 W E.Q X}

/-- What the environment shows alone has no names of the thread. -/
theorem pre (hid : E.Idle h D q ob) (B₀ N₀ : Finset 𝔸) : ob.pre B₀ N₀ = ob :=
  proof_pre hid B₀ N₀

/-- Fewer names known. -/
theorem anti {D' : Finset 𝔸} (hD : D' ⊆ D) (hid : E.Idle h D q ob) : E.Idle h D' q ob :=
  proof_anti hD hid

/-- What the environment shows alone beside `h`, it shows beside a part with more room, whose
names are known or are names of `h`. -/
theorem part {h₂ : W} (hroom : ∀ g, (∃ w, Join h g w) → ∃ w, Join h₂ g w)
    (hs : supp h₂ ⊆ D ∪ supp h) (hid : E.Idle h D q ob) : E.Idle h₂ D q ob :=
  proof_part hroom hs hid

/-- As `part`, for a part that has room beside the frames whose names are apart from `B`. -/
theorem part_apart [MulAction (FinPerm 𝔸) E.Q] {h₂ : W} {B G : Finset 𝔸}
    (hroom : ∀ g, Disjoint B (supp g) → (∃ w, Join h g w) → ∃ w, Join h₂ g w)
    (hs : supp h₂ ⊆ D ∪ supp h) (hG : E.Named G) (hq : Supports (↑G : Set 𝔸) q)
    (hBG : Disjoint B G) (hBD : B ⊆ D) (hid : E.Idle h D q ob) : E.Idle h₂ D q ob :=
  proof_part_apart hroom hs hG hq hBG hBD hid

end Env.Idle

/-- Moves of the environment, and then what it shows alone. -/
theorem Env.Moves.idle {X : Type*} {ob : AOb 𝔸 W E.Q X} {N₀ : Finset 𝔸} {q₀ : E.Q}
    (m : E.Moves h D q N₀ q₀) (hid : E.Idle h (D ∪ N₀) q₀ ob) : E.Idle h D q ob :=
  Env.Moves.proof_idle m hid

end Env

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W}

/-! ## Moves, before a run -/

/-- Moves of the environment, and then a run. -/
theorem _root_.SSA.Env.Moves.pre_runs {h : W} {D : Finset 𝔸} {q q' : E.Q} {N : Finset 𝔸}
    (m : E.Moves h D q N q') {c c' : Tree S.R X} :
    ∀ {B N' : Finset 𝔸} {h' : W} {q'' : E.Q}, M.ARuns E (D ∪ N) c h q' B N' c' h' q'' →
      M.ARuns E D c h q B (N ∪ N') c' h' q'' :=
  @_root_.SSA.Env.Moves.proof_pre_runs 𝔸 _ _ S W _ _ _ M X _ E h D q q' N m c c'

/-- Moves of the environment are a run of every tree, which does not step. -/
theorem _root_.SSA.Env.Moves.runs {h : W} {D : Finset 𝔸} {q q' : E.Q} {N : Finset 𝔸}
    (m : E.Moves h D q N q') (c : Tree S.R X) : M.ARuns E D c h q ∅ N c h q' :=
  _root_.SSA.Env.Moves.proof_runs m c

/-- Moves of the environment, and then a run to an exit. -/
theorem _root_.SSA.Env.Moves.exits {h : W} {D : Finset 𝔸} {q q' : E.Q} {N : Finset 𝔸}
    (m : E.Moves h D q N q') {c : Tree S.R X} {B N' : Finset 𝔸} {x : X} {h' : W} {q'' : E.Q}
    (e : M.AExits E (D ∪ N) c h q' B N' x h' q'') : M.AExits E D c h q B (N ∪ N') x h' q'' :=
  (m.pre_runs e.runs).exits rfl

/-- The moves keep the names known, with those they make. -/
theorem _root_.SSA.Env.Moves.known [MulAction (FinPerm 𝔸) E.Q] {h : W} {D : Finset 𝔸}
    {q q' : E.Q} {N : Finset 𝔸} (m : E.Moves h D q N q') {c : Tree S.R X} :
    ∀ {G : Finset 𝔸}, AKnown E G c h q → AKnown E (G ∪ N) c h q' :=
  @_root_.SSA.Env.Moves.proof_known 𝔸 _ _ S W _ _ _ X _ E _ h D q q' N m c

/-- Moves of the environment are a run of `ret x`. -/
theorem _root_.SSA.Env.Moves.ret {h : W} {D : Finset 𝔸} {q q' : E.Q} {N : Finset 𝔸}
    (m : E.Moves h D q N q') (x : X) :
    M.AExits E D (Tree.ret x : Tree S.R X) h q ∅ N x h q' :=
  (m.runs (M := M) (Tree.ret x)).exits rfl

/-- A run of `ret z` is moves of the environment. -/
theorem ARuns.moves_of_ret {D : Finset 𝔸} {h h' : W} {q q' : E.Q} {B N : Finset 𝔸} {z : X}
    {c' : Tree S.R X} (r : M.ARuns E D (Tree.ret z : Tree S.R X) h q B N c' h' q') :
    B = ∅ ∧ c' = Tree.ret z ∧ h' = h ∧ E.Moves h D q N q' :=
  ARuns.proof_moves_of_ret r

/-- A run of `ret z` that exits is moves of the environment. -/
theorem AExits.moves_of_ret {D : Finset 𝔸} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸} {z x : X}
    (e : M.AExits E D (Tree.ret z : Tree S.R X) h q B N x h' q'') : E.Moves h D q N q'' :=
  AExits.proof_moves_of_ret e

/-- The environment that has infinitely many marked moves alone: beside it every tree has an
infinite run. -/
theorem _root_.SSA.Env.Inf.ainfs {h : W} {D : Finset 𝔸} {q : E.Q} (c : Tree S.R X)
    (hi : E.Inf h D q) : M.AInfs E D c h q :=
  _root_.SSA.Env.Inf.proof_ainfs c hi

/-- An infinite run of `ret z`: the environment has infinitely many marked moves alone. -/
theorem AInfs.ret_inf {D : Finset 𝔸} {h : W} {q : E.Q} {z : X}
    (hi : M.AInfs E D (Tree.ret z : Tree S.R X) h q) : E.Inf h D q :=
  AInfs.proof_ret_inf hi

/-- The infinitely many marked moves of the environment alone do not depend on the names known,
above those of the environment and of the part. -/
theorem _root_.SSA.Env.Inf.change (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] {h : W} {G D D' : Finset 𝔸} {q : E.Q}
    (hG : E.Named G) (hh : supp h ⊆ G) (hq : Supports (↑G : Set 𝔸) q) (h1 : G ⊆ D)
    (h2 : G ⊆ D') (hi : E.Inf h D q) : E.Inf h D' q :=
  _root_.SSA.Env.Inf.proof_change hE hI hW hG hh hq h1 h2 hi

/-- What the environment shows alone beside `h`, it shows beside a part that has room beside the
frames whose names are apart from `B`, with the names `B` known: for all `B` apart from the names
known and from a finite set. -/
theorem _root_.SSA.Env.Idle.fresh {X : Type*} (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] {h : W} {D : Finset 𝔸} {q : E.Q}
    {ob : AOb 𝔸 W E.Q X} (hD : E.Named D) (hh : supp h ⊆ D) (hq : Supports (↑D : Set 𝔸) q)
    (hid : E.Idle h D q ob) :
    ∃ A : Finset 𝔸, ∀ (B : Finset 𝔸) (h₂ : W), Disjoint B D → Disjoint B A →
      (∀ g, Disjoint B (supp g) → (∃ w, Join h g w) → ∃ w, Join h₂ g w) → supp h₂ ⊆ D ∪ B →
      E.Idle h₂ (D ∪ B) q ob :=
  _root_.SSA.Env.Idle.proof_fresh hE hI hW hD hh hq hid

/-- `⊑_∥`, from what the trees show: what the first shows, the second shows, with the names of
the thread bound. -/
theorem refNom_of_show {s : Finset 𝔸} {c c' : Tree S.R X} {h : W}
    (H : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
      E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q → ∀ ob, M.AShow E D c h q ob →
        ∃ ob', M.AShow E D c' h q ob' ∧ ob'.out = ob.out) :
    M.RefNom s c c' h :=
  proof_refNom_of_show H

/-- What the first of two trees in `⊑_∥` shows, the second shows. -/
theorem RefNom.show {s : Finset 𝔸} {c c' : Tree S.R X} {h : W} (href : M.RefNom s c c' h)
    {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {q : E.Q} (hsD : s ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) {ob : AOb 𝔸 W E.Q X}
    (hs : M.AShow E D c h q ob) : ∃ ob', M.AShow E D c' h q ob' ∧ ob'.out = ob.out :=
  RefNom.proof_show href hsD hN hq hf hs

/-- A run, and then what the configuration it comes to shows. -/
theorem ARuns.show {D : Finset 𝔸} {c c₁ : Tree S.R X} {h h₁ : W} {q q₁ : E.Q}
    {B₀ N₀ : Finset 𝔸} (r : M.ARuns E D c h q B₀ N₀ c₁ h₁ q₁) {ob : AOb 𝔸 W E.Q X}
    (hs : M.AShow E (D ∪ B₀ ∪ N₀) c₁ h₁ q₁ ob) : M.AShow E D c h q (ob.pre B₀ N₀) :=
  ARuns.proof_show r hs

/-- Moves of the environment, and then what the tree shows. -/
theorem _root_.SSA.Env.Moves.show {h : W} {D : Finset 𝔸} {q q₀ : E.Q} {N₀ : Finset 𝔸}
    (m : E.Moves h D q N₀ q₀) {c : Tree S.R X} {ob : AOb 𝔸 W E.Q X}
    (hs : M.AShow E (D ∪ N₀) c h q₀ ob) : M.AShow E D c h q (ob.pre ∅ N₀) :=
  (m.runs c).show (by rwa [Finset.union_empty])

/-- What the environment shows alone, every tree shows: it need not step. -/
theorem _root_.SSA.Env.Idle.show {h : W} {D : Finset 𝔸} {q : E.Q} (c : Tree S.R X)
    {ob : AOb 𝔸 W E.Q X} (hid : E.Idle h D q ob) : M.AShow E D c h q ob :=
  _root_.SSA.Env.Idle.proof_show c hid

/-- What `ret z` shows: it exits where the moves of the environment come to, or the environment
shows it alone. -/
theorem AShow.of_ret {D : Finset 𝔸} {h : W} {q : E.Q} {z : X} {ob : AOb 𝔸 W E.Q X}
    (hs : M.AShow E D (Tree.ret z : Tree S.R X) h q ob) :
    (∃ N q'', ob = .exit ∅ N z h q'' ∧ E.Moves h D q N q'') ∨ E.Idle h D q ob :=
  AShow.proof_of_ret hs

/-! ## The step of `a ▹ k` -/

/-- A step of `a ▹ k` is a step of `a`. -/
theorem Step.of_op_bind {a : S.Act} {k : S.R a → Tree S.R X} {w w' : W} {B : Finset 𝔸}
    {c' : Tree S.R X} (hs : M.Step (Tree.bind (Tree.op a) k) w B c' w') :
    ∃ x, c' = k x ∧ M.Step (Tree.op a) w B (Tree.ret x) w' :=
  Step.proof_of_op_bind hs

/-- A step of `a` whose names avoid `k` is a step of `a ▹ k`. -/
theorem Step.op_bind {sd : Finset 𝔸} {a : S.Act} {k : S.R a → Tree S.R X}
    (hk : FunSupports (↑sd : Set 𝔸) k) {w w' : W} {B : Finset 𝔸} {x : S.R a}
    (hs : M.Step (Tree.op a) w B (Tree.ret x) w') (hB : Disjoint B sd) :
    M.Step (Tree.bind (Tree.op a) k) w B (k x) w' := by
  have := hs.bind hk hB
  rwa [Tree.ret_bind] at this

/-! ## The runs of `a ▹ k` -/

/-- A run of `a ▹ k`: the action is not done, and the environment has moved beside the first
part; or moves of the environment, the step of `a`, and a run of the continuation. -/
theorem ARuns.of_op_bind {a : S.Act} {k : S.R a → Tree S.R X} {D : Finset 𝔸}
    {c c' : Tree S.R X} {h h' : W} {q q' : E.Q} {B N : Finset 𝔸}
    (r : M.ARuns E D c h q B N c' h' q') : c = Tree.bind (Tree.op a) k →
    (c' = Tree.bind (Tree.op a) k ∧ h' = h ∧ B = ∅ ∧ E.Moves h D q N q') ∨
    ∃ N₀ q₀ w w' B₁ x h₁ B₂ N₂, E.Moves h D q N₀ q₀ ∧ Join h (E.frame q₀) w ∧
      M.Step (Tree.op a) w B₁ (Tree.ret x) w' ∧ Join h₁ (E.frame q₀) w' ∧ Disjoint B₁ (D ∪ N₀) ∧
      M.ARuns E (D ∪ N₀ ∪ B₁) (k x) h₁ q₀ B₂ N₂ c' h' q' ∧ B = B₁ ∪ B₂ ∧ N = N₀ ∪ N₂ :=
  ARuns.proof_of_op_bind r

/-- Moves of the environment and a step of `a` are a run of `a ▹ k` to the continuation. -/
theorem ARuns.op_bind {sd : Finset 𝔸} {a : S.Act} {k : S.R a → Tree S.R X}
    (hk : FunSupports (↑sd : Set 𝔸) k) {D N₀ : Finset 𝔸} {h h₁ w w' : W} {q q₀ : E.Q}
    {B₁ : Finset 𝔸} {x : S.R a} (m : E.Moves h D q N₀ q₀) (hj : Join h (E.frame q₀) w)
    (hs : M.Step (Tree.op a) w B₁ (Tree.ret x) w') (hj' : Join h₁ (E.frame q₀) w')
    (hB : Disjoint B₁ (D ∪ N₀)) (hsd : Disjoint B₁ sd) :
    M.ARuns E D (Tree.bind (Tree.op a) k) h q B₁ N₀ (k x) h₁ q₀ := by
  have r := m.pre_runs (ARuns.step hj (hs.op_bind hk hsd) hj' hB (ARuns.refl _ _ _ _))
  rwa [Finset.union_empty, Finset.union_empty] at r

/-- A run of `a ▹ k` that exits: moves of the environment, the step of `a`, and a run of the
continuation. -/
theorem AExits.of_op_bind {a : S.Act} {k : S.R a → Tree S.R X} {D : Finset 𝔸} {c : Tree S.R X}
    {h h₂ : W} {q q₂ : E.Q} {B N : Finset 𝔸} {z : X} (e : M.AExits E D c h q B N z h₂ q₂) :
    c = Tree.bind (Tree.op a) k →
    ∃ N₀ q₀ w w' B₁ x h₁ B₂ N₂, E.Moves h D q N₀ q₀ ∧ Join h (E.frame q₀) w ∧
      M.Step (Tree.op a) w B₁ (Tree.ret x) w' ∧ Join h₁ (E.frame q₀) w' ∧ Disjoint B₁ (D ∪ N₀) ∧
      M.AExits E (D ∪ N₀ ∪ B₁) (k x) h₁ q₀ B₂ N₂ z h₂ q₂ ∧ B = B₁ ∪ B₂ ∧ N = N₀ ∪ N₂ :=
  AExits.proof_of_op_bind e

/-- Moves of the environment, a step of `a`, and a run of the continuation that exits, are a run
of `a ▹ k`. -/
theorem AExits.op_bind {sd : Finset 𝔸} {a : S.Act} {k : S.R a → Tree S.R X}
    (hk : FunSupports (↑sd : Set 𝔸) k) {D N₀ : Finset 𝔸} {h h₁ h₂ w w' : W} {q q₀ q₂ : E.Q}
    {B₁ B₂ N₂ : Finset 𝔸} {x : S.R a} {z : X} (m : E.Moves h D q N₀ q₀)
    (hj : Join h (E.frame q₀) w) (hs : M.Step (Tree.op a) w B₁ (Tree.ret x) w')
    (hj' : Join h₁ (E.frame q₀) w') (hB : Disjoint B₁ (D ∪ N₀)) (hsd : Disjoint B₁ sd)
    (e : M.AExits E (D ∪ N₀ ∪ B₁) (k x) h₁ q₀ B₂ N₂ z h₂ q₂) :
    M.AExits E D (Tree.bind (Tree.op a) k) h q (B₁ ∪ B₂) (N₀ ∪ N₂) z h₂ q₂ :=
  m.exits (AExits.step hj (hs.op_bind hk hsd) hj' hB e)

/-! ## What `a ▹ k` shows -/

/-- What `a ▹ k` shows: the environment shows it alone, beside the first part, and the action is
not done; or moves of the environment, the step of `a`, and what the continuation shows. -/
theorem AShow.of_op_bind {a : S.Act} {k : S.R a → Tree S.R X} {D : Finset 𝔸} {h : W} {q : E.Q}
    {ob : AOb 𝔸 W E.Q X} (hs : M.AShow E D (Tree.bind (Tree.op a) k) h q ob) :
    E.Idle h D q ob ∨ ∃ N₀ q₀ w w' B₁ x h₁ ob', E.Moves h D q N₀ q₀ ∧ Join h (E.frame q₀) w ∧
      M.Step (Tree.op a) w B₁ (Tree.ret x) w' ∧ Join h₁ (E.frame q₀) w' ∧ Disjoint B₁ (D ∪ N₀) ∧
      M.AShow E (D ∪ N₀ ∪ B₁) (k x) h₁ q₀ ob' ∧ ob = ob'.pre B₁ N₀ :=
  AShow.proof_of_op_bind hs

/-- Moves of the environment, a step of `a`, and what the continuation shows: `a ▹ k` shows it. -/
theorem AShow.op_bind {sd : Finset 𝔸} {a : S.Act} {k : S.R a → Tree S.R X}
    (hk : FunSupports (↑sd : Set 𝔸) k) {D N₀ : Finset 𝔸} {h h₁ w w' : W} {q q₀ : E.Q}
    {B₁ : Finset 𝔸} {x : S.R a} (m : E.Moves h D q N₀ q₀) (hj : Join h (E.frame q₀) w)
    (hs : M.Step (Tree.op a) w B₁ (Tree.ret x) w') (hj' : Join h₁ (E.frame q₀) w')
    (hB : Disjoint B₁ (D ∪ N₀)) (hsd : Disjoint B₁ sd) {ob : AOb 𝔸 W E.Q X}
    (hs' : M.AShow E (D ∪ N₀ ∪ B₁) (k x) h₁ q₀ ob) :
    M.AShow E D (Tree.bind (Tree.op a) k) h q (ob.pre B₁ N₀) := by
  refine (ARuns.op_bind hk m hj hs hj' hB hsd).show ?_
  rwa [Finset.union_right_comm]

end Machine

end SSA
