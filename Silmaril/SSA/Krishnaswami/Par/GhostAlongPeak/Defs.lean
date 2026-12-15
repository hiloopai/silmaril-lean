module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongComm.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlongPeak.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Steps that come back, along frames (notes/concurrent/theorems.md (A5))

A tree that takes some steps and comes back to the part it began with, with never more room on
the way than at the start, is compared with `ret u`.

* `Machine.Returns h u n c h_c`: at the part `h_c`, every run of `c` beside a frame takes `n`
  steps and ends with `u` at the part `h`; the parts on the way have no more room than `h`.
* `Machine.FrameRun g D c h B x h'`: a run of `c` from the part `h` to `x` at `h'`, with all its
  steps beside the one frame `g`.

`Returns.refNom`: the moves of the environment between the steps are moves beside `h`, so what
the tree shows, `ret u` shows (`Returns.show`).  `refNom_ret_of_frameRun`: a run of `ret u` is
moves of the environment; the steps are all taken in the first frame.

With one step before: `refNom_op_returns`, `refNom_op_frameRun`.

The laws of `equations.md` 4.8 that are instances: `agreeNom_inhale_exhale`,
`agreeNom_new_inhale_exhale`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

section General

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

variable (M) in
/-- At the part `h_c`, every run of `c` beside a frame takes `n` steps and ends with `u` at the
part `h`, and the parts on the way have no more room than `h`. -/
inductive Returns (h : W) (u : X) : ℕ → Tree S.R X → W → Prop
  | ret : Returns h u 0 (Tree.ret u) h
  | op {n : ℕ} {a : S.Act} {k : S.R a → Tree S.R X} {h_c : W} :
      (∀ g, (∃ w, Join h_c g w) → ∃ w, Join h g w) →
      (∀ g w B x w' h', Join h_c g w → M.Step (Tree.op a) w B (Tree.ret x) w' → Join h' g w' →
        Returns h u n (k x) h') →
      Returns h u (n + 1) (Tree.bind (Tree.op a) k) h_c

omit [Nominal 𝔸 X] in
theorem Returns.room {h h_c : W} {u : X} {n : ℕ} {c : Tree S.R X} (r : M.Returns h u n c h_c) :
    ∀ g, (∃ w, Join h_c g w) → ∃ w, Join h g w := by
  cases r with
  | ret => exact fun _ => id
  | op hr _ => exact hr

variable (M) in
/-- A run of `c` from the part `h` to `x` at the part `h'`, all of whose steps are beside the
frame `g`.  It makes the names `B`, apart from `D`. -/
inductive FrameRun (g : W) : Finset 𝔸 → Tree S.R X → W → Finset 𝔸 → X → W → Prop
  | ret (D : Finset 𝔸) (x : X) (h : W) : FrameRun g D (Tree.ret x) h ∅ x h
  | step {D B B' : Finset 𝔸} {c c' : Tree S.R X} {h h' h'' w w' : W} {x : X} :
      Join h g w → M.Step c w B c' w' → Join h' g w' → Disjoint B D →
      FrameRun g (D ∪ B) c' h' B' x h'' → FrameRun g D c h (B ∪ B') x h''

end General

end Machine

end SSA
