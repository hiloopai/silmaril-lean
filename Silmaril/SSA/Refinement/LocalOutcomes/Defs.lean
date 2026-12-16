module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSafe.Thms
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms

/-! # Local faults of a thread

Independent Silmaril definitions for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.11 and `invariant-safety.md` §3.2,
revision `a2ebf544f396e3308a97fe978015623e04822480`.
The underlying pools are Krishnaswami's. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

universe u

namespace SSA.Pool.LocalOutcomes

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Ret k)]

/-- Failure of the action clause of `SafeDF.base`, before checking the continuation.
The witness may use any compatible frame. `D` is the set of already known names. -/
def ActionFault (M : Machine 𝔸 S W) (D : Finset 𝔸) (a : S.Act) (h : W) : Prop :=
  ∃ g w, Join h g w ∧ (M.step a w = none ∨
    ∃ B b v, M.ActStep a w B b v ∧ Disjoint B D ∧ ¬ ∃ h', Join h' g v)

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

/-- The resource check at a single node. Only stop consults the thread's
run token. No table status, continuation or peer's resources are tested. -/
def Permitted (D : Finset 𝔸) (o : Option Fml) (p : Part 𝔸 W Fml) :
    (thrSigF 𝔸 Fml S).Act → Prop
  | ⟨.inl k, v⟩ => ¬ ActionFault M D ⟨k, v⟩ p.1
  | ⟨.inr .stop, _⟩ => ∃ Q, o = some Q ∧ p ∈ sem Q
  | ⟨.inr .fork, (P, _)⟩ => Precise sem P ∧ ∃ pc pp, pc ∈ sem P ∧ Join pc pp p
  | ⟨.inr .join, a⟩ => ∃ Q p₀, Join p₀ (hdl (𝔸 := 𝔸) W a Q) p
  | ⟨.inr .detach, a⟩ => ∃ Q p₀, Join p₀ (hdl (𝔸 := 𝔸) W a Q) p ∧ ∀ q ∈ sem Q, q = emp
  | ⟨.inr .newlock, R⟩ => Precise sem R ∧ ∃ r p₀, r ∈ sem R ∧ Join r p₀ p
  | ⟨.inr .acquire, ℓ⟩ => ∃ cl p₀, cl.held = false ∧ Join p₀ (cell (𝔸 := 𝔸) W ℓ cl) p
  | ⟨.inr .release, ℓ⟩ => ∃ cl p₀ r p₁, cl.held = true ∧
      Join p₀ (cell (𝔸 := 𝔸) W ℓ cl) p ∧ r ∈ sem cl.fml ∧ Join r p₁ p₀
  | ⟨.inr .destroy, ℓ⟩ => ∃ R p₀, Join p₀ (cell (𝔸 := 𝔸) W ℓ (LCell.full false R)) p

/-- A local fault requires an action node. Bottom and return cannot fault. -/
def ThreadFault (D : Finset 𝔸) (o : Option Fml) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) : Prop :=
  ∃ a κ, c = Tree.node a κ ∧ ¬ Permitted M sem D o p a

/-- A fault needs one live thread. The actual environment part plays no role. -/
def LocalFault (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) : Prop :=
  ∃ t c p, σ.pool.val t = some (c, p) ∧ ThreadFault M sem D (σ.tok.val t) c p

/-- The three ways a permitted node can wait. The action is tested on the whole. -/
def NodeWaits (σ : Cfg 𝔸 S W Fml X) (w : W) : (thrSigF 𝔸 Fml S).Act → Prop
  | ⟨.inl k, v⟩ => M.step ⟨k, v⟩ w = some ∅
  | ⟨.inr .acquire, ℓ⟩ => ∃ R, σ.lk.val ℓ = some (R, .held)
  | ⟨.inr .join, a⟩ => ∃ Q, σ.th.val a = some (Q, .running)
  | _ => False

/-- Waiting at this instant. The environment or another thread may still move. -/
def Waits (σ : Cfg 𝔸 S W Fml X) (w : W) (c : Tree (thrSigF 𝔸 Fml S).R X) : Prop :=
  ∃ a κ, c = Tree.node a κ ∧ NodeWaits M σ w a

/-- An actual pool step with new names outside a given finite set. -/
def CanStep (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (g : Part 𝔸 W Fml) (t : 𝔸) : Prop :=
  ∃ B N σ', Step M sem σ g t B N σ' ∧ Disjoint B D

end SSA.Pool.LocalOutcomes
