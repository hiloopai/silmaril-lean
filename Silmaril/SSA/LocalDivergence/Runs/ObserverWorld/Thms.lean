module

public import Silmaril.SSA.LocalDivergence.Runs.ObserverWorld.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ObserverWorld.Equation

/-!
# The standard-heap feedback law and fresh-name observer tests

Independent work on **Neel Krishnaswami**, *ssa-v2*, concurrent refinement
§4.15 (O-env) at `8f748f171b5da6d8445bcfbf3fd90d1a9a075193`,
and (E1) at `6c4d10a5469c7167da77163bcb62081540d55578`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ObserverWorld

open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated.Ref.RunLimit
open Nom Pool SepAlg
open Pool.UniformSwap.Contact
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {Q : Set (Y × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml)} {J : Set (X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml)}
  {J' : Set (Z × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml)} {sc D : Finset 𝔸}
  {c : X → (thr 𝔸).Tr (Y ⊕ X)} {c' : Z → (thr 𝔸).Tr (Y ⊕ Z)} {τ : X → Z}
  {x y : X} {p : Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml}
  {E : Pool.Env 𝔸 (Heap 𝔸) (thr 𝔸).Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {σ : Cfg 𝔸 (model 𝔸).sig (Heap 𝔸) (thr 𝔸).Fml Y} {t : 𝔸} {q z : E.Q}

variable (sq : Square (poolEqRuns 𝔸) Q J J' sc c c' τ)
  (base : sc ⊆ D) (sx : supp x ⊆ D) (sy : supp y ⊆ D)
  (mx : (x, p) ∈ J) (my : (y, p) ∈ J) (image : τ x = τ y)
  (ht : σ.pool.val t = some (Tree.dagger c x, p))
  (hk : Known E D σ q) (hs : Sound (model 𝔸).Mt (thr 𝔸).sem E (D, σ, q))

include sq base sx in
/-- §4.15 (E1) at any permutation fixing the permanent parameters,
the projected input and the owned part. Both spellings are known.
This is the projected round with the original postcondition. -/
theorem projected (π : FinPerm 𝔸) (fix : ∀ i ∈ sc, π i = i) (img : π • τ x = τ x)
    (own : π • p = p) (sub : supp (π • x) ⊆ D) (mem : (x, p) ∈ Machine.namesPost J D) :
    (poolEqRuns 𝔸).Rel (fun V => sumPost (Machine.namesPost Q V) (Machine.namesPost J' V))
      (fun _ => ∅) D (Tree.bind (c x) (Tree.rmap τ)) (Tree.bind (c (π • x)) (Tree.rmap τ)) p :=
  Proofs.projected sq base sx π fix img own sub mem

include sq base sx in
/-- Failure at a supported entry forces a fitting source-only test
that rejects every probe outside its reservation. The test may
start at a different entry of the same invariant. -/
theorem alternative (mem : (x, p) ∈ Machine.namesPost J D) :
    (poolEqRuns 𝔸).Rel (Machine.namesPost Q) (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger c' (τ x)) p ∨
      Obstruction J sc c τ :=
  Proofs.alternative sq base sx mem

include sq base sx sy mx my image ht hk hs in
/-- §4.15 (O) for the marked clause assuming no such source test.
Any number of peers can remain live, including unjoined children. -/
theorem infs_same_image (no : ¬ Obstruction J sc c τ) :
    Infs (model 𝔸).Mt (thr 𝔸).sem E D σ q ↔
      Infs (model 𝔸).Mt (thr 𝔸).sem E D (σ.setThr t (Tree.dagger c y) p) q :=
  Proofs.infs_same_image sq base sx sy mx my image ht hk hs no

include sq in
/-- Renaming the world leaves a known, sound start. In particular
the tested failure cannot be caused by an incompatible product. -/
theorem legal (s : Test sc c τ x p) {j : 𝔸} (hj : j ∉ s.names) (mx : (x, p) ∈ J) :
    letI := s.action
    let π := FinPerm.swap s.atom j
    let σ := Cfg.one (π • s.table) s.root (Tree.dagger c x) p s.token
    Known s.env (insert j s.names) σ (π • s.state) ∧
      Sound (model 𝔸).Mt (thr 𝔸).sem s.env (insert j s.names, σ, π • s.state) :=
  Proofs.legal sq s hj mx

include sq in
/-- Trying any one atom fresh for the entire start is enough. -/
theorem probe_iff (s : Test sc c τ x p) {j k : 𝔸} (hj : j ∉ s.names) (hk : k ∉ s.names) :
    s.moved (model 𝔸).Mt j ↔ s.moved (model 𝔸).Mt k :=
  Proofs.probe_iff sq s hj hk

variable (s : Test sc c τ x p) {j : 𝔸} (hj : j ∉ s.names)

include sq mx hj in
/-- One failing fresh probe refutes the forward loop order
at the very entry of the test. -/
theorem moved_of_le (le : LeRet (model 𝔸).Mt (thr 𝔸).sem s.names (Tree.dagger c x) (Tree.dagger c' (τ x)) p)
    (yes : s.marked (model 𝔸).Mt) : s.moved (model 𝔸).Mt j :=
  Proofs.moved_of_le sq mx s hj le yes

include sq mx hj in
/-- Corrected (O-env) for endpoint divergence. No hypothesis
on marks. Both spellings are reserved on both sides, and the
permutation acts on the observer endpoint as well. -/
theorem endpoint (z : s.env.Q) :
    letI := s.action
    let π := FinPerm.swap s.atom j
    DivAt (model 𝔸).Mt (thr 𝔸).sem s.env (insert j s.names) (Cfg.one s.table s.root (Tree.dagger c x) p s.token)
      s.state z ↔
    DivAt (model 𝔸).Mt (thr 𝔸).sem s.env (insert j s.names) (Cfg.one (π • s.table) s.root (Tree.dagger c x) p s.token)
      (π • s.state) (π • z) :=
  Proofs.endpoint sq mx s hj z

/-- The original unrestricted law at the standard heap. It suffices
to exclude the one-way, one-fresh-name obstruction for each square. -/
theorem criterion :
    (poolEqRuns 𝔸).Unif ↔
      ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
        {Q J J' sc} {c : X → (thr 𝔸).Tr (Y ⊕ X)} {d : Z → (thr 𝔸).Tr (Y ⊕ Z)} {τ : X → Z},
        Square (poolEqRuns 𝔸) Q J J' sc c d τ → ¬ Obstruction J sc c τ :=
  Proofs.criterion (𝔸 := 𝔸)

end SSA.Designated.SC.Std.ObserverWorld
