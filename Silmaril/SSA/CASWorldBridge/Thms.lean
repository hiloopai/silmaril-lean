module

public import Silmaril.SSA.CASWorldBridge.Defs
import Silmaril.Proofs.SSA.CASWorldBridge.Product
import Silmaril.Proofs.SSA.CASWorldBridge.World

public section
namespace SSA.CASWorldBridge

open Nom SepAlg RAV Pool
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W B F X : Type} [NomSepAlg A W] [NomSepAlg A B] [Nominal A F] [Nominal A X]
  {M : Machine A S W} {R : Over M B}
  {sem : F → Set (Part A W F)} {t : A} {g : Part A W F} {D E : Finset A}
  {s : St A S X} {V : Views A} {m : B} {σ : Cfg A S W F X} {τ : Tok A F}

/-- Lift the finite product inside the given memory, retaining every token. -/
theorem split_product {I : Type} [DecidableEq I] (R : Over M B)
    {u : Finset I} {f : I → Part A W F} {z : Part A B F}
    (h : BigJoin f u (R.eraseP z)) :
    ∃ p : I → Part A B F, BigJoin p u z ∧ ∀ i ∈ u, R.eraseP (p i) = f i :=
  Proofs.split_product R h

/-- Reindex the SC pool and lift it to the native slots, without safety or name bounds. -/
theorem decompose (hc : Corr t D s σ) (hf : FitsAt sem σ g (R.erase m, τ)) :
    ∃ p, Decomposition R t g s σ (m, τ) p :=
  Proofs.decompose hc hf

/-- A specified environment part with the right erasure is preserved exactly. -/
theorem Decomposition.frame_eq {p : WSlot A → Part A B F} (hp : Decomposition R t g s σ (m, τ) p)
    {G : Part A B F} (hs : Sub G.1 m) (he : R.eraseP G = g) : p .env = G :=
  Proofs.frame_eq hp hs he

variable {p : WSlot A → Part A B F} {f : F}
  {Q : Set (X × Part A W F)} {Sp : Set (Part A W F)}

/-- No extra hypothesis about the main thread is needed for unrestricted SC posts. -/
theorem main_univ (h : RInv R sem t g D (s, V) m σ) :
    MainPost M sem Set.univ Set.univ t D σ :=
  Proofs.main_univ h

/-- Exact criterion at the original names (`E = D`) or any enlargement.
Necessity of the detached-child condition is for this slot correspondence. -/
theorem world_iff (h : RInv R sem t g D (s, V) m σ) (hf : FitsAt sem σ g (R.erase m, τ))
    (hp : Decomposition R t g s σ (m, τ) p) (hm : MainPost M sem Q Sp t D σ) (hD : D ⊆ E) :
    World R sem Q Sp (p .env) E s V m (data t σ f p) (m, τ) ↔
      supp V ⊆ E ∧ supp (m, τ) ⊆ E ∧ Detached sem f s σ :=
  Proofs.world_iff h hf hp hm hD

/-- Construct the native world at the least enlargement containing both supports.
The scheduler, views, memory and tokens are unchanged. -/
theorem good (h : RInv R sem t g D (s, V) m σ) (hm : MainPost M sem Q Sp t D σ)
    (hd : Detached sem f s σ) :
    ∃ τ p, FitsAt sem σ g (R.erase m, τ) ∧ Decomposition R t g s σ (m, τ) p ∧
      World R sem Q Sp (p .env) (D ∪ supp V ∪ supp (m, τ)) s V m (data t σ f p) (m, τ) :=
  Proofs.good h hm hd

end SSA.CASWorldBridge
