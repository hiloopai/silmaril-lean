module

public import Silmaril.SSA.KrishnaswamiTokNamed.Thread.PoolTokNamed.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolEnv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSides.lean
   Revision efc4d371f26243b144b542219110dfae3b6fc4c4. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

/-- Keys of handles, lock cells and run tokens. Formula contents do not contribute. -/
def tk (p : Part 𝔸 W Fml) : Finset 𝔸 := p.2.1.dom ∪ p.2.2.1.dom ∪ p.2.2.2.dom

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
@[simp] theorem tk_hdl (a : 𝔸) (Q : Fml) : tk (hdl W a Q) = {a} := by
  simp [tk, hdl]

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
@[simp] theorem tk_cell (ℓ : 𝔸) (c : LCell Fml) : tk (cell W ℓ c) = {ℓ} := by
  simp [tk, cell]

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
@[simp] theorem tk_runTok (a : 𝔸) (Q : Fml) : tk (runTok W a Q) = {a} := by
  simp [tk, runTok]

@[simp] theorem tk_emp : tk (emp : Part 𝔸 W Fml) = ∅ := by
  rw [part_emp]
  simp [tk]

/-- A lock or thread entry carries this formula. -/
def Tbl.Has (T : Tbl 𝔸 W Fml) (n : 𝔸) (φ : Fml) : Prop :=
  (∃ e, T.lk.val n = some (φ, e)) ∨ (∃ e, T.th.val n = some (φ, e))

/-- A free lock or stopped thread stores this part. -/
def Tbl.Keeps (T : Tbl 𝔸 W Fml) (n : 𝔸) (φ : Fml) (r : Part 𝔸 W Fml) : Prop :=
  T.lk.val n = some (φ, .free r) ∨ T.th.val n = some (φ, .stopped r)

end SC.Pool

namespace Pool.Tbl
export _root_.SSA.SC.Pool.Tbl (Has Keeps)
end Pool.Tbl

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

/-- Bound old formulas and keep opposite-side token keys out of stored payloads. -/
structure TblSides (D₀ N₁ N₂ : Finset 𝔸) (T : Tbl 𝔸 W Fml) : Prop where
  /-- the formula of an entry that neither side made -/
  old : ∀ n φ, T.Has n φ → n ∉ N₁ → n ∉ N₂ → supp φ ⊆ D₀
  /-- what an entry that is not of `N₁` keeps -/
  keep₁ : ∀ n φ r, T.Keeps n φ r → n ∉ N₁ → Disjoint (tk r) N₁
  /-- what an entry that is not of `N₂` keeps -/
  keep₂ : ∀ n φ r, T.Keeps n φ r → n ∉ N₂ → Disjoint (tk r) N₂

/-- (F⁺) Parts satisfying a common formula have equal token key sets. -/
def TokSame (sem : Fml → Set (Part 𝔸 W Fml)) : Prop :=
  ∀ (φ : Fml) (p p' : Part 𝔸 W Fml), p ∈ sem φ → p' ∈ sem φ → tk p = tk p'

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- Invariant of (X-sym). The outbox and environment are on the side opposite `A`. -/
structure Sides (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₀ A NA NB : Finset 𝔸)
    (s : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop where
  /-- the names of the state are known -/
  known : Known E s.1 s.2.1 s.2.2
  /-- the names that were known at the start are known -/
  d₀ : D₀ ⊆ s.1
  /-- the ids of the side are known -/
  a : A ⊆ s.1
  /-- the entries that the side made are known -/
  na : NA ⊆ s.1
  /-- the entries that the other side made are known -/
  nb : NB ⊆ s.1
  /-- the entries that the side made were not known at the start -/
  naD : Disjoint NA D₀
  /-- the entries that the other side made were not known at the start -/
  nbD : Disjoint NB D₀
  /-- the side has no id that the other side made -/
  aNB : Disjoint A NB
  /-- a thread of the pool with an id that the side made is of the side -/
  poolNA : ∀ t ∈ s.2.1.pool.dom, t ∈ NA → t ∈ A
  /-- the table -/
  tbl : TblSides D₀ NA NB s.2.1.toTbl
  /-- a thread of the side has no token of an entry that the other side made -/
  thrA : ∀ t c p, s.2.1.pool.val t = some (c, p) → t ∈ A → Disjoint (tk p) NB
  /-- another thread has no token of an entry that the side made -/
  thrB : ∀ t c p, s.2.1.pool.val t = some (c, p) → t ∉ A → Disjoint (tk p) NA
  /-- the environment has no token of an entry that the side made -/
  env : Disjoint (tk (E.part s.2.2)) NA
  /-- a result in the outbox is not of a thread that the side made, and has no token of an entry
  that the side made -/
  out : ∀ t x r, s.2.1.out.val t = some (x, r) → t ∉ NA ∧ Disjoint (tk r) NA

end SC.Pool

end SSA
