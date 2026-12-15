module

public import Silmaril.SSA.Krishnaswami.Par.ChSim.Thms
public import Silmaril.SSA.Krishnaswami.Par.Safe.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.ChSound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/ChSound.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The simulation up to choices is sound (lab-assertions-par.md 10.10)

`Sched.Le ρ c c'` says that `c'` simulates `c` up to the choices of the scheduler.  Here it is
related to the machine.

* `ChStep.stepN`: a choice is a step of the machine.  It makes no name, keeps the state, and
  shows no name that the state does not have.
* `Le.exitsAv`: a run of `c` that exits is matched by a run of `c'` from the same state, with
  the same names, to the same state, with a related result.  `Le.exits` is the same for runs
  whose names need not be apart, in an equivariant machine.
* `Le.faults`: if `c` faults, so does `c'`.
* `Le.safe`: if `c'` is safe, so is `c`.  `Safe.reach`: a safe tree is safe after its choices,
  with a part that may have changed.
* `Le.triple`: a triple of `c'` is a triple of `c`, for results related by equality.

A choice of `c` is matched by choices of `c'` (`Le.reach_left`).  An action of `c` is at a head
of `c`; `c'` makes the choices that lead to the matching head, and takes the same action.

Nothing is said about divergence.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X']

namespace Sched

variable {𝒮 : M.Sched}

/-! ## A choice is a step -/

/-- A support of a tree supports what a choice leads to. -/
theorem ChStep.supports {s : Set 𝔸} {t t' : Tree S.R X} (hs : Supports s t)
    (h : 𝒮.ChStep t t') : Supports s t' :=
  ChStep.proof_supports hs h

theorem Reach.supports {s : Set 𝔸} {t t' : Tree S.R X} (hr : 𝒮.Reach t t')
    (hs : Supports s t) : Supports s t' :=
  Reach.proof_supports hr hs

/-- A result of the choice has no name. -/
theorem supp_res_subset (𝒮 : M.Sched) (b : S.Ret 𝒮.ch.kind) (w : W) :
    supp (𝔸 := 𝔸) (b, w) ⊆ supp w :=
  proof_supp_res_subset 𝒮 b w

/-- A choice is a step of the machine: it makes no name, keeps the state, and shows only
names of the state. -/
theorem ChStep.stepN {s : Finset 𝔸} {t t' : Tree S.R X} (hs : Supports (↑s : Set 𝔸) t)
    (h : 𝒮.ChStep t t') (w : W) : ∃ N, M.StepN t w ∅ N t' w ∧ N ⊆ supp w :=
  ChStep.proof_stepN hs h w

omit [Nominal 𝔸 X] in
/-- A step of a choice node is a choice. -/
theorem chStep_of_mem {κ : S.R 𝒮.ch → Tree S.R X} {w w' : W}
    {O : Set (Res 𝔸 (S.Ret 𝒮.ch.kind × W))} {B : Finset 𝔸} {b : S.Ret 𝒮.ch.kind}
    (hstep : M.step 𝒮.ch w = some O) (hmem : Res.mk B (b, w') ∈ O) (hsub : B ⊆ supp (b, w')) :
    B = ∅ ∧ w' = w ∧ 𝒮.ChStep (Tree.node 𝒮.ch κ) (κ b) :=
  proof_chStep_of_mem hstep hmem hsub

end Sched

/-! ## Runs that exit -/

/-- The run of a tree after its choices is a run of the tree. -/
theorem ExitsAv.of_reach {𝒮 : M.Sched} {t t' : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (hr : 𝒮.Reach t t') : ∀ {D : Finset 𝔸}, Supports (↑D : Set 𝔸) t →
      M.ExitsAv (D ∪ supp w) t' w B x w' → M.ExitsAv D t w B x w' :=
  @ExitsAv.proof_of_reach 𝔸 _ _ S W _ _ _ M X _ 𝒮 t t' w w' B x hr

namespace Sched

variable {𝒮 : M.Sched} {ρ : X → X' → Prop}

/-- A run of `c` that exits is matched by a run of what simulates `c`: from the same state,
with the same names, to the same state, with a related result. -/
theorem Le.exitsAv {D : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsAv D c w B x w') : ∀ {c' : Tree S.R X'}, 𝒮.Le ρ c c' →
      Supports (↑D : Set 𝔸) c' → ∃ x', ρ x x' ∧ M.ExitsAv D c' w B x' w' :=
  @Le.proof_exitsAv 𝔸 _ _ S W _ _ _ M X X' _ _ 𝒮 ρ D c w w' B x h

/-- The same, for a run whose names need not be apart: the outcome is the same, up to the
names of the run. -/
theorem Le.exits (hE : M.Equivariant) {D : Finset 𝔸} {c : Tree S.R X} {c' : Tree S.R X'}
    (hsup : Supports (↑D : Set 𝔸) c') (hle : 𝒮.Le ρ c c') {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.Exits c w B x w') :
    ∃ B₁ x₁ w₁ x₁', Res.mk B (x, w') = Res.mk B₁ (x₁, w₁) ∧ ρ x₁ x₁' ∧
      M.Exits c' w B₁ x₁' w₁ :=
  Le.proof_exits hE hsup hle h

end Sched

/-! ## Faults -/

theorem ReachesAv.mono {D D' : Finset 𝔸} {c c' : Tree S.R X} {w w' : W}
    (h : M.ReachesAv D c w c' w') (hD : D' ⊆ D) : M.ReachesAv D' c w c' w' :=
  ReachesAv.proof_mono h hD

/-- A run of a tree after its choices is a run of the tree. -/
theorem ReachesAv.of_reach {𝒮 : M.Sched} {t t' c₂ : Tree S.R X} {w w₂ : W}
    (hr : 𝒮.Reach t t') : ∀ {D : Finset 𝔸}, Supports (↑D : Set 𝔸) t →
      M.ReachesAv (D ∪ supp w) t' w c₂ w₂ → M.ReachesAv D t w c₂ w₂ :=
  @ReachesAv.proof_of_reach 𝔸 _ _ S W _ _ _ M X _ 𝒮 t t' c₂ w w₂ hr

namespace Sched

variable {𝒮 : M.Sched} {ρ : X → X' → Prop}

/-- A run of `c` to a node of an action of a thread is matched by a run of what simulates `c`,
to a node of the same action, in the same state. -/
theorem Le.reachesAv_node {D : Finset 𝔸} {c c₂ : Tree S.R X} {w w₂ : W}
    (h : M.ReachesAv D c w c₂ w₂) : ∀ {c' : Tree S.R X'}, 𝒮.Le ρ c c' →
      Supports (↑D : Set 𝔸) c' → ∀ {a : S.Act} {κ : S.R a → Tree S.R X}, c₂ = Tree.node a κ →
        a ≠ 𝒮.ch → ∃ κ' : S.R a → Tree S.R X', M.ReachesAv D c' w (Tree.node a κ') w₂ :=
  @Le.proof_reachesAv_node 𝔸 _ _ S W _ _ _ M X X' _ _ 𝒮 ρ D c c₂ w w₂ h

/-- If `c` faults, so does what simulates it. -/
theorem Le.faults (hE : M.Equivariant) {D : Finset 𝔸} {c : Tree S.R X} {c' : Tree S.R X'}
    (hsup : Supports (↑D : Set 𝔸) c') (hle : 𝒮.Le ρ c c') {w : W} (hf : M.Faults c w) :
    M.Faults c' w :=
  Le.proof_faults hE hsup hle hf

end Sched

/-! ## Safety -/

section Safe

variable {𝒮 : M.Sched} {I : Set W} {Q : Finset 𝔸 → Set (X × W)} {Q' : Finset 𝔸 → Set (X' × W)}

/-- A safe tree is safe after its choices.  The part may have changed: a choice is a step. -/
theorem Safe.reach_aux (hQ : Monotone Q) {c c'' : Tree S.R X} (hr : 𝒮.Reach c c'') :
    ∀ {D : Finset 𝔸} {h s hs g w : W}, M.Safe I D c h Q → s ∈ I → Join h s hs → Join hs g w →
      ∃ h' s' hs', s' ∈ I ∧ Join h' s' hs' ∧ Join hs' g w ∧
        M.Safe I (D ∪ supp w) c'' h' Q :=
  @Safe.proof_reach_aux 𝔸 _ _ S W _ _ _ M X _ 𝒮 I Q hQ c c'' hr

/-- A safe tree is safe after its choices, in a state `w` that its part and the shared part
are in.  The part may have changed: a choice is a step, and a step may move resources between
the part and the shared part. -/
theorem Safe.reach {D : Finset 𝔸} {c c'' : Tree S.R X} {h s hs g w : W}
    (hsafe : M.Safe I D c h Q) (hQ : Monotone Q) (hsI : s ∈ I) (hj : Join h s hs)
    (hg : Join hs g w) (hr : 𝒮.Reach c c'') :
    ∃ h' s' hs', s' ∈ I ∧ Join h' s' hs' ∧ Join hs' g w ∧ M.Safe I (D ∪ supp w) c'' h' Q :=
  Safe.proof_reach hsafe hQ hsI hj hg hr

namespace Sched

variable {ρ : X → X' → Prop}

/-- If what simulates `c` is safe, so is `c`. -/
theorem Le.safe (hQ' : Monotone Q')
    (hQ : ∀ (D : Finset 𝔸) x x' h, Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X) → ρ x x' →
      (x', h) ∈ Q' D → (x, h) ∈ Q D) {D : Finset 𝔸}
    {c : Tree S.R X} {c' : Tree S.R X'} {h : W} (hsup : Supports (↑D : Set 𝔸) c)
    (hle : 𝒮.Le ρ c c') (hs : M.Safe I D c' h Q') : M.Safe I D c h Q :=
  Le.proof_safe hQ' hQ hsup hle hs

end Sched

end Safe

/-! ## Triples -/

namespace Sched

variable {𝒮 : M.Sched}

/-- A triple of what simulates `c`, with equal results, is a triple of `c`. -/
theorem Le.triple (hE : M.Equivariant) {D : Finset 𝔸} {c c' : Tree S.R X}
    (hsup : Supports (↑D : Set 𝔸) c') (hle : 𝒮.Le Eq c c') {P : Set W} {Q : Set (X × W)}
    (ht : M.Triple c' P Q) : M.Triple c P Q :=
  Le.proof_triple hE hsup hle ht

end Sched

end Machine

end SSA
