module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyMerge.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyNames.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The pool with exchanges: names, and more names for the threads

The runs of the pool with exchanges beside an environment with names, under a renaming, as those
of the pool (`Thread/PoolForget.lean`).

* `Env.Marks E F G`: what is asked of the states `F` of `E` at which the steps of the threads may
  be marked: the permutations that fix `G` keep `F`, the moves of `E` keep `F`, and a move of `E`
  from a state of `F` may be marked.
* `gfewer_sim`: a run is a run from fewer names known.
* `gmore_sim`: a run is, renamed, a run with more names known.  `gcatch_inf`: so a state of a run,
  renamed, has an infinite run if the state has, whatever the names known.
* `greserve`: a finite run is a run with the names `J` known from the start, if the names known at
  its end are apart from `J`.
* `kle_sim`: a run is a run with more names for the threads.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- The states `F` of `E`, at which the steps of the threads may be marked: the permutations that
fix `G` keep `F`, the moves of `E` keep `F`, and a move of `E` from a state of `F` may be
marked. -/
structure Env.Marks (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop)
    (G : Finset 𝔸) : Prop where
  /-- the permutations that fix `G` keep `F` -/
  smul : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)
  /-- the moves keep `F` -/
  move : ∀ q B N l acc q', F q → E.move q B N l acc q' → F q'
  /-- a move from a state of `F` may be marked -/
  mark : ∀ q B N l acc q', F q → E.move q B N l acc q' → E.move q B N l true q'

section Names

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem Env.Marks.smul_iff {G : Finset 𝔸} (h : E.Marks F G) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ G, π a = a) (q : E.Q) : F (π • q) ↔ F q := by
  refine ⟨fun hq => ?_, h.smul π hπ q⟩
  have := h.smul π⁻¹ (fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)) _ hq
  rwa [inv_smul_smul] at this

variable (M sem) in
/-- A state of a run of the pool with exchanges, and the state of the run renamed in which the
names `s` are known besides.  The renaming fixes `D₀`, the names known at the start. -/
def GMore (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₀ s : Finset 𝔸)
    (u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q) : Prop :=
  D₀ ⊆ u.1 ∧ GInv M sem E u ∧
    ∃ π : FinPerm 𝔸, (∀ a ∈ D₀, π a = a) ∧
      v = (u.1.map π.toEmbedding ∪ s, π • u.2.1, π • u.2.2)

variable (E) in
/-- The same state, with more names for the threads. -/
def KLe (y x : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q) : Prop :=
  x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧ x.2.2.2.2 = y.2.2.2.2 ∧
    ∀ t, y.2.2.2.1.get t ⊆ x.2.2.2.1.get t

end Names

end Pool

end SSA
