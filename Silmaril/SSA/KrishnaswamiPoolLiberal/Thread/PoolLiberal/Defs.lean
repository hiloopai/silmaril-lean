module

public import Silmaril.SSA.Krishnaswami.Thread.PoolNomBeside.Thms
public import Silmaril.SSA.KrishnaswamiPoolScript.Thread.PoolNamesMade.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLiberal.lean
   Revision c93ed2c83d55637022dc372f55ffaeef75a74928. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

/-- The map without the names of `P`. -/
def FMap.without {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸] (m : FMap 𝔸 β) (P : Finset 𝔸) :
    FMap 𝔸 β :=
  ⟨m.dom \ P, fun a => if a ∈ P then none else m.val a, fun a => by
    by_cases h : a ∈ P <;> simp [h, m.hdom]⟩

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- The part without the tokens at the names of `P`: the handles, the cells and the run tokens. -/
def stripTok (P : Finset 𝔸) (g : Part 𝔸 W Fml) : Part 𝔸 W Fml :=
  (g.1, g.2.1.without P, g.2.2.1.without P, g.2.2.2.without P)

/-- A state of the liberal environment. -/
structure LibSt (𝔸 : Type u) (S : ActSig.{u}) (W Fml X Q : Type u) : Type u where
  /-- the pool beside `E`; its table is the table of the entries that its threads have made -/
  pool : Cfg 𝔸 S W Fml X
  /-- the product of the parts of the pool with the part of `E` -/
  prod : Part 𝔸 W Fml
  /-- the state of `E` -/
  env : Q
  /-- the stand-ins that are not made yet -/
  free : Finset 𝔸
  /-- the names of the entries that the threads of the pool have made -/
  priv : Finset 𝔸

namespace LibSt

variable {Q : Type u}

instance [MulAction (FinPerm 𝔸) Q] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 X] : SMul (FinPerm 𝔸) (LibSt 𝔸 S W Fml X Q) where
  smul π x := ⟨π • x.pool, π • x.prod, π • x.env, x.free.map π.toEmbedding,
    x.priv.map π.toEmbedding⟩

/-- The state with no thread beside `E`, no entry and no stand-in. -/
def start (S : ActSig.{u}) (X : Type u) (g : Part 𝔸 W Fml) (q : Q) : LibSt 𝔸 S W Fml X Q :=
  ⟨⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩, g, q, ∅, ∅⟩

end LibSt

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

omit [Infinite 𝔸] in
theorem LibSt.smul_def {Q : Type u} [MulAction (FinPerm 𝔸) Q] (π : FinPerm 𝔸)
    (x : LibSt 𝔸 S W Fml X Q) :
    π • x = ⟨π • x.pool, π • x.prod, π • x.env, x.free.map π.toEmbedding,
      x.priv.map π.toEmbedding⟩ :=
  rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem FinPerm.map_one_lib (B : Finset 𝔸) : B.map (1 : FinPerm 𝔸).toEmbedding = B :=
  FinPerm.map_eq_of_fixes fun _ _ => rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem FinPerm.map_mul_lib (π ρ : FinPerm 𝔸) (B : Finset 𝔸) :
    B.map (π * ρ).toEmbedding = (B.map ρ.toEmbedding).map π.toEmbedding := by
  rw [Finset.map_map]
  rfl

instance LibSt.instMulAction {Q : Type u} [MulAction (FinPerm 𝔸) Q] :
    MulAction (FinPerm 𝔸) (LibSt 𝔸 S W Fml X Q) where
  one_smul x := by
    rw [LibSt.smul_def, FinPerm.map_one_lib, FinPerm.map_one_lib, one_smul, one_smul, one_smul]
  mul_smul π ρ x := by
    rw [LibSt.smul_def, LibSt.smul_def, LibSt.smul_def, FinPerm.map_mul_lib, FinPerm.map_mul_lib,
      mul_smul, mul_smul, mul_smul]

variable {M : Machine 𝔸 S W}

/-- **A step of a thread of the pool of the liberal environment**, as a move.  The names that the step
makes and that are stand-ins not made yet leave `free`, and are not named as made.  Such a name is new
to the pool and to `E`: some support of the two has it not. -/
inductive LbThr (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] :
    LibSt 𝔸 S W Fml X E.Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X →
      LibSt 𝔸 S W Fml X E.Q → Prop
  /-- a step that acts on the table of the pool that the environment is beside, or on no table: its
  label makes no entry -/
  | out {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {g₁ g₁' : Part 𝔸 W Fml} {q : E.Q} {s : 𝔸} {B N V P : Finset 𝔸}
      {l : MvLbl 𝔸 W Fml X} :
      BStep M sem σ₂ s B N l σ₂' → l.made = ∅ →
      (∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) σ₂ ∧ Supports (↑s₀ : Set 𝔸) q ∧
        Disjoint (B ∩ V) s₀) →
      BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₁' →
      LbThr M sem E ⟨σ₂, g₁, q, V, P⟩ (B \ V) N l ⟨σ₂', g₁', q, V \ B, P⟩
  /-- a step in the table of its own, which is not an action of the model: a quiet move.  The
  names that it makes are names of entries of that table -/
  | own {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {g₁ g₁' : Part 𝔸 W Fml} {q : E.Q} {s : 𝔸} {B N V P : Finset 𝔸} :
      Step M sem σ₂ (E.part q) s B N σ₂' →
      (∀ (k : S.Kind) (v : S.Arg k)
        (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
        σ₂.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p)) →
      (∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) σ₂ ∧ Supports (↑s₀ : Set 𝔸) q ∧
        Disjoint (B ∩ V) s₀) →
      BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₁' →
      LbThr M sem E ⟨σ₂, g₁, q, V, P⟩ (B \ V) N .quiet ⟨σ₂', g₁', q, V \ B, P ∪ B⟩

/-- **The liberal environment**: `E` with a pool beside it whose threads may make a stand-in, and make
their entries in a table of its own.  A step of the pool is a move, which may be marked at the states
of `E` in `F`.  The moves of `E` are those of `E` with a pool beside it (`BsEnv`).  The part that it shows is
the product of the parts without the tokens of the entries of its own table. -/
def Env.liberal (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) : SSA.Pool.Env 𝔸 W Fml X where
  Q := LibSt 𝔸 S W Fml X E.Q
  part x := stripTok x.priv x.prod
  move x B N l acc x' := (LbThr M sem E x B N l x' ∧ (acc = true → F x.env)) ∨
    (BsEnv sem E (x.pool, x.prod, x.env) B N l acc (x'.pool, x'.prod, x'.env) ∧
      x'.free = x.free ∧ x'.priv = x.priv)

instance Env.liberalMulAction (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) :
    MulAction (FinPerm 𝔸) (Env.liberal M sem E F).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (LibSt 𝔸 S W Fml X E.Q))

end SC.Pool

end SSA
