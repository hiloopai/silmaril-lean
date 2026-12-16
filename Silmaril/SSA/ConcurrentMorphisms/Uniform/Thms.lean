module

public import Silmaril.SSA.ConcurrentMorphisms.Uniform.Defs
import Silmaril.Proofs.SSA.ConcurrentMorphisms.Uniform

/-! Check the primitive transitions once to obtain both sequential and concurrent replacement. -/

public section

namespace SSA.ConcurrentMorphisms

open Nom SepAlg Machine Ref.ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig} {W X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X] {M : Machine 𝔸 S W} {N : Machine 𝔸 T W}
  {s : Finset 𝔸} {a : S.Act} {b : T.Act} {h u g w v : W} {y : S.R a}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- Uniform success preserves compatibility with every old frame. -/
theorem Updates.room (e : Updates M a h y u) : Room h u :=
  Proofs.room e

theorem Updates.framed (e : Updates M a h y u) (fit : ∃ w, Join h g w) : Framed M a h g ∅ y u :=
  Proofs.framed e fit

theorem Updates.unique (e : Updates M a h y u) {B : Finset 𝔸} {z : S.R a}
    (st : Framed M a h g B z v) : B = ∅ ∧ z = y ∧ v = u :=
  Proofs.unique e st

/-- Uniform success from every nonfaulting part implies the full
frame and step movement laws. -/
theorem Updates.localAct (H : ∀ h, M.step a h ≠ none → ∃ x u, Updates M a h x u) :
    M.LocalAct a :=
  Proofs.localAct H

/-- Use a primitive directly as a one-step path. -/
theorem Updates.path (e : Updates M a h y u) (known : supp h ⊆ s) :
    Path M s (Tree.op a) h y u := by
  rw [← Tree.bind_ret (Tree.op a)]
  exact .last known (fun π _ x => Tree.smul_ret π x) e rfl

/-- One deterministic step in the sequential H4 computation. -/
theorem collapse_node {k : S.R a → Tree S.R X} (support : FunSupports (↑s : Set 𝔸) k)
    (raw : M.step a w = some {Res.mk ∅ (y, v)}) {O : Set (Res 𝔸 (X × W))}
    (tail : collapse M (k y) v = some O) : collapse M (Tree.node a k) w = some O :=
  Proofs.collapse_node support raw tail

/-- The path computes the same singleton in every fixed frame. -/
theorem Path.collapse {c : Tree S.R X} {x : X} (p : Path M s c h x u) (j : Join h g w) :
    ∃ v, Join u g v ∧ Ref.ImplementationMaps.collapse M c w = some {Res.mk ∅ (x, v)} :=
  Proofs.collapse_path p j

open scoped Pointwise in
/-- The path witnesses total correctness, including absence of blocked branches. -/
theorem Path.tripleTotal {c : Tree S.R X} {P : Set W} {Q : Set (X × W)}
    (post : Supports (↑s : Set 𝔸) Q)
    (run : ∀ h ∈ P, ∃ t x u, Path M t c h x u ∧ (x, u) ∈ Q) : M.TripleTotal c P Q :=
  Proofs.tripleTotal post run

/-- Every frame that fits the entry also fits the exit. This applies to
every suffix of the path. -/
theorem Path.room {c : Tree S.R X} {x : X} (p : Path M s c h x u) : Room h u :=
  Proofs.path_room p

/-- Match the atomic step now or delay it while the initial part has
room. In reverse, replay the prefix and match the last step. Both
directions hold even if the two signatures differ. -/
theorem Path.atomic {c : Tree S.R (T.R b)} {x : T.R b} (p : Path M s c h x u)
    (e : Updates N b h x u) :
    Reduces M N s c h (Tree.op b) h ∧ Reduces N M s (Tree.op b) h c h :=
  Proofs.atomic p e

variable {C : Code T S} {x : T.R b}

omit [∀ k, Nominal 𝔸 (T.Arg k)] in
/-- No separate proof about the atomic pullback is needed. -/
theorem Path.pull_updates (p : Path M s (C b) h x u) : Updates (pull M C) b h x u :=
  fun _ _ j => p.collapse j

/-- Concurrent H4 for one instruction. An arbitrary environment sees the
same four observations with the same names on the expanded and atomic sides. -/
theorem Path.pull_iff (p : Path M s (C b) h x u)
    {E : Env 𝔸 W} {D : Finset 𝔸} {q : E.Q} (inc : s ⊆ D) (fit : E.Fits h q)
    (ob : AOb 𝔸 W E.Q (T.R b)) :
    M.AShow E D (C b) h q ob ↔ (pull M C).AShow E D (Tree.op b) h q ob :=
  let r := p.atomic p.pull_updates
  ⟨r.1.replay inc fit, r.2.replay inc fit⟩

end SSA.ConcurrentMorphisms
