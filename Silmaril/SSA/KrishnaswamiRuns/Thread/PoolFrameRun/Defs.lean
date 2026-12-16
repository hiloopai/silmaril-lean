module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolInv.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolTrich.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolUnframe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolFrameRun.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-- A state of a pool beside `E`, and the state beside `E` with `f`: `f` is in the part of the thread
`t`, or in the part of the result of `t`, or the environment has taken that result.  While `t` is a
thread, the invariant `I` holds of the state without `f` and of the tree and the part of `t`. -/
inductive FrRelOf (E : Env 𝔸 W Fml X) (t : 𝔸) (f : Part 𝔸 W Fml)
    (I : Finset 𝔸 → Cfg 𝔸 S W Fml X → E.Q × Option (Part 𝔸 W Fml) →
      Tree (thrSigF 𝔸 Fml S).R X → Part 𝔸 W Fml → Prop) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q →
      Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml)) → Prop
  | thr {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {c : Tree (thrSigF 𝔸 Fml S).R X}
      {p pf gf : Part 𝔸 W Fml} :
      σ.pool.val t = some (c, p) → Join p f pf → Join (E.part q) f gf →
      I D σ (q, some gf) c p →
      FrRelOf E t f I (D, σ.setThr t c pf, q) (D, σ, (q, some gf))
  | out {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {x : X} {p pf gf : Part 𝔸 W Fml} :
      σ.out.val t = some (x, p) → Join p f pf → Join (E.part q) f gf →
      FrRelOf E t f I (D, σ.putOut t x pf, q) (D, σ, (q, some gf))
  | done {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} :
      FrRelOf E t f I (D, σ, q) (D, σ, (q, none))

/-- `FrRelOf`, for a thread `t` that is safe without `f` and does not stop. -/
abbrev FrRelSafe (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    (t : 𝔸) (f : Part 𝔸 W Fml) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q →
      Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml)) → Prop :=
  FrRelOf E t f fun D _ _ c p => SafeRetRev M sem D c p

/-- **What the frame asks of the invariant** that its relation carries for the thread `t`.  With the
pool that fits, it gives one unfolding of safety of `t` with its part, with nothing asked after
the step, and nothing allowed at `stop`.  A step of `t`, a step of another thread and a move
beside `E` with `f` keep it. -/
structure FrInv (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    (t : 𝔸) (f : Part 𝔸 W Fml)
    (I : Finset 𝔸 → Cfg 𝔸 S W Fml X → E.Q × Option (Part 𝔸 W Fml) →
      Tree (thrSigF 𝔸 Fml S).R X → Part 𝔸 W Fml → Prop) : Prop where
  /-- one unfolding of safety, of the part -/
  unfold : ∀ {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {gf z : Part 𝔸 W Fml}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}, I D σ (q, some gf) c p →
    FitsAt sem σ gf z → σ.pool.val t = some (c, p) →
    M.SafeDFRev sem (fun _ _ _ _ _ => True) (fun _ => Set.univ) (fun _ => ∅) D c p
  /-- a step of `t` -/
  self : ∀ {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} {gf z : Part 𝔸 W Fml}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml} {B N : Finset 𝔸},
    I D σ (q, some gf) c p → FitsAt sem σ gf z → σ.pool.val t = some (c, p) →
    Step M sem σ gf t B N σ' → Disjoint B (D ∪ supp z.1) → (∀ x, c ≠ Tree.ret x) →
    σ'.pool.val t = some (c', p') → I (D ∪ N ∪ supp z.1) σ' (q, some gf) c' p'
  /-- a step beside `E` with `f` -/
  step : ∀ {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {x x' : E.Q × Option (Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}, I D σ x c p →
    (sys M sem (E.framed sem t f)).step (D, σ, x) (D', σ', x') → I D' σ' x' c p
  /-- a move beside `E` with `f` -/
  move : ∀ {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {x x' : E.Q × Option (Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {acc : Bool}, I D σ x c p →
    (sys M sem (E.framed sem t f)).move (D, σ, x) acc (D', σ', x') → I D' σ' x' c p

section Sims

variable {E : Env 𝔸 W Fml X} {t : 𝔸} {f : Part 𝔸 W Fml}

variable {I : Finset 𝔸 → Cfg 𝔸 S W Fml X → E.Q × Option (Part 𝔸 W Fml) →
  Tree (thrSigF 𝔸 Fml S).R X → Part 𝔸 W Fml → Prop}

/-- **The invariant of the frame, on runs.**  Beside `E` with `f`, each state that the pool reaches is
in order, and `t` is not at `stop` in it. -/
def FrSound (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t : 𝔸)
    (f : Part 𝔸 W Fml) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X)
    (x : E.Q × Option (Part 𝔸 W Fml)) : Prop :=
  (sys M sem (E.framed sem t f)).Always (fun v => Ok M sem (E.framed sem t f) v ∧
    ∀ κ p, v.2.1.pool.val t ≠ some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) (D, σ, x)

end Sims

end Pool

end SSA
