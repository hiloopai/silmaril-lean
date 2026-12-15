module

public import Silmaril.SSA.Krishnaswami.Par.AlongNom.Thms
public import Silmaril.SSA.Krishnaswami.Seg.NamesWait.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegEnv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# An environment with names, as the segments need it (model 5.8, "Segments with names")

The instance of `Seg.NEnv` from an environment `E` of `SSA/Par/Along.lean` with `E.Named G`.

* `Env.FsQ E`: the states of `E` with a finite support, a nominal set.
* A position is `(h, q)`: a part, and a state with a finite support.  The names known are not in
  the position.  The positions whose state does not fit the part are positions too: the
  permutations that do not fix `G` do not keep the fitting.
* `Env.posMove E G`: a move between positions: a move of `E` to a state whose frame fits the
  part, making names apart from `G`, the part and the state.
* The dead ends are `E.FsQ ⊕ E.FsQ`: `inl q`, the state `q` is covered; `inr q`, a run diverges
  at `q`.
* `Env.nenv E hN : Seg.NEnv 𝔸 (W × E.FsQ) (E.FsQ ⊕ E.FsQ)`.
-/

@[expose] public section

universe u a

namespace SSA

open Nom SepAlg

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]

namespace Env

/-- The states of `E` with a finite support. -/
def FsQ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] : Type u :=
  {q : E.Q // ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) q}

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q]

instance : Nominal 𝔸 E.FsQ where
  smul π q := ⟨π • q.1, by
    obtain ⟨s, hs⟩ := q.2
    exact ⟨s.map π.toEmbedding, by rw [Finset.coe_map]; exact hs.smul π⟩⟩
  one_smul q := Subtype.ext (one_smul _ q.1)
  mul_smul π σ q := Subtype.ext (mul_smul π σ q.1)
  exists_supports q := by
    obtain ⟨s, hs⟩ := q.2
    exact ⟨s, fun π hπ => Subtype.ext (hs π hπ)⟩

omit [NomSepAlg 𝔸 W] in
theorem FsQ.supports (q : E.FsQ) : Supports (↑(supp (𝔸 := 𝔸) q) : Set 𝔸) q.1 :=
  fun π hπ => congrArg Subtype.val (supp_supports q π hπ)

omit [NomSepAlg 𝔸 W] in
theorem FsQ.supp_subset {q : E.FsQ} {t : Finset 𝔸} (h : Supports (↑t : Set 𝔸) q.1) :
    supp q ⊆ t :=
  Nom.supp_subset fun π hπ => Subtype.ext (h π hπ)

/-- A move between positions: a move of `E` to a state whose frame fits the part, making names
apart from `G`, the part and the state. -/
def posMove (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (p : W × E.FsQ)
    (N : Finset 𝔸) (b : Bool) (p' : W × E.FsQ) : Prop :=
  p'.1 = p.1 ∧ E.move p.2.1 N b p'.2.1 ∧ (∃ w, Join p.1 (E.frame p'.2.1) w) ∧
    Disjoint N (G ∪ supp p)

end Env

end SSA
