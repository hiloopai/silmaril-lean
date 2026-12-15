module

public import Silmaril.SSA.Krishnaswami.Par.Local.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Div.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A pool that diverges (lab-assertions-par.md 6.4)

Let the first thread `c₁` of a pool have `PersInv` and the second, `c₂`, have `LocalInv`, on
separate parts.

* `PDiv.split`: if the pool diverges, then `c₂` diverges beside `c₁`, which has not started; or
  `c₂` runs for a while beside it, and from the state it reaches `c₁` diverges.
* `PDiv.congr`: so the pool with `c₁'` in the place of `c₁` diverges, for any `c₁'` that diverges
  from every state `h₁ · g` from which `c₁` does.

The proof.  In a run of the pool that diverges, either the second thread takes
infinitely many steps, or from some point on only the first does.  The steps of the
second thread can be taken with the first thread still at its start, because they are
local.  If they are finitely many, the steps of the first thread can all be taken after
them, in the frame that the second thread has then reached: this is `Hist.move`, and it
is here that `PersInv.move` is used.  So `c₁` diverges from a state `h₁ · g`, and `c₁'` does too.

`Hist` is a finite run of the first thread in a frame, with the parts it owned on the
way.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- A finite run of a thread in the frame `g`: from the tree `c` with the part `h` to `c'` with
`h'`, with the names `N`.  Every part after the first has its support within `E`. -/
inductive Hist (J : Tree S.R X → W → Prop) (g : W) (E : Finset 𝔸) (c : Tree S.R X) (h : W) :
    Finset 𝔸 → Tree S.R X → W → Prop
  | refl : Hist J g E c h ∅ c h
  | snoc {c' c'' : Tree S.R X} {h' h'' w' w'' : W} {N B : Finset 𝔸} :
      Hist J g E c h N c' h' → J c' h' → Join h' g w' → M.Step c' w' B c'' w'' → Join h'' g w'' →
      supp (𝔸 := 𝔸) h'' ⊆ E → Hist J g E c h (N ∪ B) c'' h''

variable {M}

theorem Reaches.tail {c c' c'' : Tree S.R X} {w w' w'' : W} {B : Finset 𝔸}
    (h : M.Reaches c w c' w') (hs : M.Step c' w' B c'' w'') : M.Reaches c w c'' w'' := by
  induction h with
  | refl c w => exact Reaches.step hs (Reaches.refl _ _)
  | step hs' _ ih => exact Reaches.step hs' (ih hs)

variable (M)

/-- The invariant of the proof of `PDiv.split`.  The pool `ci`, `e₂` with the state `w` is a
configuration of the given run; `e₂` with the state `v` is the same thread beside a first
thread that has not started.  `Dt` and `Do` are the names to avoid in the two. -/
structure CongrInv (J : Tree S.R X → W → Prop) (L : Tree S.R Y → W → Prop) (c₁ : Tree S.R X)
    (h₁ u : W) (Dt : Finset 𝔸) (e₂ : Tree S.R Y) (v h₂ r₁ : W) (s₂ Do : Finset 𝔸)
    (ci : Tree S.R X) (hi w : W) (N si : Finset 𝔸) : Prop where
  sub : Dt ⊆ Do
  div : M.PDiv Do ci e₂ w
  jc : J ci hi
  lc : L e₂ h₂
  ju : Join h₂ u r₁
  jw : Join hi r₁ w
  jv : Join h₁ r₁ v
  hist : M.Hist J r₁ Do c₁ h₁ N ci hi
  nsub : N ⊆ Do
  ndis : Disjoint N Dt
  sis : Supports (↑si : Set 𝔸) ci
  sisub : si ⊆ Do
  wsub : supp (𝔸 := 𝔸) w ⊆ Do
  s₂s : Supports (↑s₂ : Set 𝔸) e₂
  s₂sub : s₂ ⊆ Dt
  vsub : supp (𝔸 := 𝔸) v ⊆ Dt

end Machine

end SSA
