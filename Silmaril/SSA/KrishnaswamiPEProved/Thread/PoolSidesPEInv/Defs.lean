module

public import Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEGiven.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEInv.lean
   Revision 2d0080c609ab86c94ceec0991a2a93b69b488fdf. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V2d0080c6.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.Veacde6ef.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

omit [Infinite 𝔸] in
/-- The map `m` at the names of `P`, and `π • m` at the others, with no entry at a name `a` with
`π⁻¹ a ∈ P`. -/
def mixMap {β : Type u} [SMul (FinPerm 𝔸) β] (P : Finset 𝔸) (π : FinPerm 𝔸) (m : FMap 𝔸 β) :
    FMap 𝔸 β where
  dom := (m.dom.filter (· ∈ P)) ∪ ((π • m).dom.filter fun a => a ∉ P ∧ π⁻¹ a ∉ P)
  val a := if a ∈ P then m.val a else if π⁻¹ a ∈ P then none else (π • m).val a
  hdom a := by
    simp only [Finset.mem_union, Finset.mem_filter, m.hdom, (π • m).hdom]
    by_cases h1 : a ∈ P
    · simp [h1]
    · by_cases h2 : π⁻¹ a ∈ P
      · simp [h1, h2]
      · simp [h1, h2]

omit [Infinite 𝔸] in
theorem mixMap_val {β : Type u} [SMul (FinPerm 𝔸) β] (P : Finset 𝔸) (π : FinPerm 𝔸)
    (m : FMap 𝔸 β) (a : 𝔸) :
    (mixMap P π m).val a = if a ∈ P then m.val a else if π⁻¹ a ∈ P then none else (π • m).val a :=
  rfl

/-- The table `T` at the entries of `PL` and `PT`, and renamed by `π` at the others. -/
def mixTbl (π : FinPerm 𝔸) (PL PT : Finset 𝔸) (T : Tbl 𝔸 W Fml) : Tbl 𝔸 W Fml :=
  ⟨mixMap PL π T.lk, mixMap PT π T.th⟩

/-- The pool `σ` with its table mixed. -/
def mixCfg (π : FinPerm 𝔸) (PL PT : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) : Cfg 𝔸 S W Fml X :=
  σ.withTbl (mixTbl π PL PT σ.toTbl)

theorem mixTbl_lk
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml]
    (π : FinPerm 𝔸) (PL PT : Finset 𝔸) (T : Tbl 𝔸 W Fml) (ℓ : 𝔸) :
    (mixTbl π PL PT T).lk.val ℓ =
      if ℓ ∈ PL then T.lk.val ℓ else if π⁻¹ ℓ ∈ PL then none else (π • T).lk.val ℓ :=
  rfl

theorem mixTbl_th
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml]
    (π : FinPerm 𝔸) (PL PT : Finset 𝔸) (T : Tbl 𝔸 W Fml) (a : 𝔸) :
    (mixTbl π PL PT T).th.val a =
      if a ∈ PT then T.th.val a else if π⁻¹ a ∈ PT then none else (π • T).th.val a :=
  rfl

/-- The slots of the side of the pool: the threads, the run tokens, the outbox, the rest, and the
entries of `PL` and `PT`. -/
def Slot.PoolSide (PL PT : Finset 𝔸) : Slot 𝔸 → Prop
  | .lock ℓ => ℓ ∈ PL
  | .ent a => a ∈ PT
  | .env => False
  | _ => True

instance Slot.PoolSide.decidable (PL PT : Finset 𝔸) (s : Slot 𝔸) : Decidable (Slot.PoolSide PL PT s) := by
  cases s <;> unfold Slot.PoolSide <;> infer_instance

/-- A token of the part `p`, of the side of the pool, whose entry is not of the side of the pool, is not
of `u` and has its formula fixed by `π`. -/
structure PTokOk (π : FinPerm 𝔸) (u : 𝔸) (PL PT : Finset 𝔸) (p : Part 𝔸 W Fml) : Prop where
  /-- the handles -/
  hdl : ∀ a (Q : Excl Fml), p.2.1.val a = some Q → a ∉ PT → a ≠ u ∧ π • Q.val = Q.val
  /-- the cells -/
  cell : ∀ ℓ (c : LCell Fml), p.2.2.1.val ℓ = some c → ℓ ∉ PL → ℓ ≠ u ∧ π • c.fml = c.fml
  /-- the run tokens -/
  run : ∀ a (Q : Excl Fml), p.2.2.2.val a = some Q → a ∉ PT → a ≠ u ∧ π • Q.val = Q.val

/-- A token of the part `p`, of the side of the environment, whose entry is of the side of the pool,
has its formula fixed by `π`. -/
structure ETokOk (π : FinPerm 𝔸) (PL PT : Finset 𝔸) (p : Part 𝔸 W Fml) : Prop where
  /-- the handles -/
  hdl : ∀ a (Q : Excl Fml), p.2.1.val a = some Q → a ∈ PT → π • Q.val = Q.val
  /-- the cells -/
  cell : ∀ ℓ (c : LCell Fml), p.2.2.1.val ℓ = some c → ℓ ∈ PL → π • c.fml = c.fml
  /-- the run tokens -/
  run : ∀ a (Q : Excl Fml), p.2.2.2.val a = some Q → a ∈ PT → π • Q.val = Q.val

/-- **The invariant of the tokens.**  `u` and `u'` are not of an entry of the side of the pool; the parts of the
slots of the side of the pool are `PTokOk`, the others `ETokOk`. -/
structure PEInv (π : FinPerm 𝔸) (u u' : 𝔸) (PL PT : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X)
    (g : Part 𝔸 W Fml) : Prop where
  /-- `u` is not a lock of the side of the pool -/
  uL : u ∉ PL
  /-- `u` is not a thread entry of the side of the pool -/
  uT : u ∉ PT
  /-- `u'` is not a lock of the side of the pool -/
  u'L : u' ∉ PL
  /-- `u'` is not a thread entry of the side of the pool -/
  u'T : u' ∉ PT
  /-- the side of the pool -/
  pool : ∀ s ∈ σ.slots, Slot.PoolSide PL PT s → PTokOk π u PL PT (σ.part g s)
  /-- the side of the environment -/
  env : ∀ s ∈ σ.slots, ¬ Slot.PoolSide PL PT s → ETokOk π PL PT (σ.part g s)

/-- The names at a state of the run: `π` swaps `u` with `u'`; `u` is known and `u'` is not; the names
known support the pool and have the names of the part of the environment. -/
structure PENames (π : FinPerm 𝔸) (u u' : 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X)
    (g : Part 𝔸 W Fml) : Prop where
  /-- the swap -/
  perm : π = FinPerm.swap u u'
  /-- `u` is known -/
  uD : u ∈ D
  /-- `u'` is not -/
  u'D : u' ∉ D
  /-- the names of the pool -/
  sup : Supports (↑D : Set 𝔸) σ
  /-- the names of the part of the environment -/
  env : supp (𝔸 := 𝔸) g ⊆ D

end SSA.V2d0080c6.SC.Pool
