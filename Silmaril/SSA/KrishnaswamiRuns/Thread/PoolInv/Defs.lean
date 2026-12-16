module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolEnv.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolFault.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Run.Always.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolInv.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

/-!
# The invariant of the simulations: no state that is reached has a fault (refinement.md 4.11, (O1))

The simulations of the order carry an invariant of the pool beside its environment.  It was
`Good`: each thread is safe with its part.  That is thread by thread, and a triple that is valid
on runs (`ValidRuns`, `PoolValid.lean`) does not give it.  What the simulations use of it is less:
that the pool fits, that no thread faults (`LFault`, `PoolFault.lean`), and that the names known
support the trees.  Here is the invariant that says that of each state that is reached.  The
transitions keep it by its definition, and a good pool has it.

* `Ok M sem E u`: the state `u` of the pool beside `E` is in order.
* `Sound M sem E u`: **the invariant.**  Each state that the pool beside `E` reaches from `u` is in
  order.  `Sound.here`, `Sound.tr`, `Sound.reach`, `Sound.thread`.
* `Good.ok`, `Good.sound`: a good pool has it.
* `Sound.of_known`: no fault along the runs, from a state that fits and whose names are known.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- The state `u` of the pool beside `E` is in order: the pool fits, no thread of it faults knowing
the names known, and they support the tree of each thread. -/
structure Ok (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop where
  /-- the pool fits -/
  fits : Fits sem u.2.1 (E.part u.2.2)
  /-- no thread faults -/
  nofault : ¬ LFault M sem u.1 u.2.1
  /-- the names known support the trees -/
  sup : ∀ t c p, u.2.1.pool.val t = some (c, p) → Supports (↑u.1 : Set 𝔸) c

/-- **The invariant of the simulations.**  Each state that the pool beside `E` reaches from `u` is in
order: none has a fault. -/
def Sound (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop :=
  (sys M sem E).Always (Ok M sem E) u

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml X}
  {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

namespace Sound

theorem here (h : Sound M sem E u) : Ok M sem E u := Sys.Always.here h

theorem reach (h : Sound M sem E u) (hr : (sys M sem E).Reach u u') : Sound M sem E u' :=
  Sys.Always.reach h hr

theorem tr (h : Sound M sem E u) (ht : (sys M sem E).tr u u') : Sound M sem E u' :=
  Sys.Always.tr h ht

theorem step (h : Sound M sem E u) (hs : (sys M sem E).step u u') : Sound M sem E u' :=
  Sys.Always.step h hs

theorem move {b : Bool} (h : Sound M sem E u) (hm : (sys M sem E).move u b u') :
    Sound M sem E u' :=
  Sys.Always.move h hm

/-- A thread of a state that has the invariant does not fault, and the names known support its
tree. -/
theorem thread {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (h : Sound M sem E (D, σ, q))
    {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (c, p)) :
    ¬ ThrFault M sem D c p (σ.tok.val t) ∧ Supports (↑D : Set 𝔸) c :=
  ⟨fun hf => h.here.nofault ⟨t, c, p, ht, hf⟩, h.here.sup t c p ht⟩

end Sound

/-- A good pool is in order. -/
theorem GoodRev.ok (hG : GoodRev M sem u.1 u.2.1 (E.part u.2.2)) : Ok M sem E u :=
  ⟨hG.fits, GoodQRev.not_lfault hG, fun t c p ht => (hG.safe t c p ht).unfold.sup⟩

/-- **A good pool has the invariant.** -/
theorem GoodRev.sound (hG : GoodRev M sem u.1 u.2.1 (E.part u.2.2)) : Sound M sem E u :=
  fun _ hr => GoodRev.ok (GoodRev.reach hr hG)

end Pool

end SSA
