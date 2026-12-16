module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Safe.Thms
public import Silmaril.SSA.Krishnaswami599.RA.SafeLaws.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Sched.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Run.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/World.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

/-!
# The world of the RA pool, natively (notes/concurrent/ra/cas.md 4.1)

The invariant of the RA pool, stated with RA parts and RA-safety with clauses, for any family of
clauses.  Nothing here erases a configuration, and nothing here is about a `cas`.

The pool runs a machine `MR₀` on a memory `Mem₀`.  The parts are over an algebra `Mem`, on which
RA-safety has a machine `MR`.  The two are related by `Beside MR₀ MR`: the whole of the parts has a
memory of the pool, where `MR₀` does not fault if `MR` does not, and each step of `MR₀` is a step of
`MR`.  For step 1 the two are the same; for the atomic locations `Mem` has the cells beside the
memory.

* `WSlot`, `WData`, `WData.part`, `wslots`: the places where a part is: the threads, the locks,
  the extension, the environment; and what the world chooses: for each thread a tree with its
  formulas and a part, for each child the formula of its handle, for each lock its formula and the
  part that it keeps, and the part of the extension.
* `WExt MB E`: an extension of the world for the family `E`: an invariant of the part of the
  extension and the memory of the whole, that an action with no clause keeps; and, for each clause
  of `E`, its case of (RA-K): the action does not fault, and each step has a way to go on.
* `Good`: the world.  (G1) the trees of the scheduler are those of the world with the formulas
  forgotten; (G2) the whole is the product of the parts, and its memory is that of the pool;
  (G3) the handles and the cells of the locks of the whole are those of the scheduler; (G4) what a
  free lock keeps is in its formula at the view of the lock; (G5) each thread is RA-safe at its view
  with its part; (G6) the invariant of the extension; (G7) the names known.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-- The lock is held, as a Boolean. -/
def LockSt.heldB : LockSt → Bool
  | .free => false
  | .held => true

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The places where a part is. -/
inductive WSlot (𝔸 : Type) : Type
  | thr (i : Thr 𝔸)
  | lock (ℓ : 𝔸)
  | ext
  | env
  deriving DecidableEq

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem₀ Mem : Type} [NomSepAlg 𝔸 Mem₀] [NomSepAlg 𝔸 Mem] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X]

/-- What the world chooses. -/
structure WData (𝔸 : Type) [DecidableEq 𝔸] (S : ActSig.{0}) (Mem Fml X : Type) where
  /-- the tree of each thread, with its formulas -/
  ct : Thr 𝔸 → Tree (thrSigF 𝔸 Fml S).R X
  /-- the part of each thread -/
  pt : Thr 𝔸 → Part 𝔸 Mem Fml
  /-- the formula of the handle of each child -/
  qf : 𝔸 → Fml
  /-- the formula of each lock -/
  lf : 𝔸 → Fml
  /-- the part that each lock keeps -/
  lp : 𝔸 → Part 𝔸 Mem Fml
  /-- the part of the extension -/
  x : Part 𝔸 Mem Fml

namespace WData

variable (d : WData 𝔸 S Mem Fml X)

/-- The part at each slot.  The environment has `g`. -/
def part (g : Part 𝔸 Mem Fml) : WSlot 𝔸 → Part 𝔸 Mem Fml
  | .thr i => d.pt i
  | .lock ℓ => d.lp ℓ
  | .ext => d.x
  | .env => g

/-- The postcondition at `stop` of each thread: `Spm` for the main thread, and the formula of its
handle for a child. -/
def postS (semR : RSem 𝔸 Mem Fml) (Spm : RPostS 𝔸 Mem Fml) : Thr 𝔸 → RPostS 𝔸 Mem Fml
  | .inl a => stopPost semR (d.qf a)
  | .inr _ => Spm

/-- The thread `i` has the tree `c` and the part `p`. -/
def setThr (i : Thr 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 Mem Fml) :
    WData 𝔸 S Mem Fml X :=
  { d with ct := Function.update d.ct i c, pt := Function.update d.pt i p }

/-- The lock `ℓ` keeps the part `r`. -/
def setLp (ℓ : 𝔸) (r : Part 𝔸 Mem Fml) : WData 𝔸 S Mem Fml X :=
  { d with lp := Function.update d.lp ℓ r }

/-- The lock `ℓ` has the formula `R`. -/
def setLf (ℓ : 𝔸) (R : Fml) : WData 𝔸 S Mem Fml X := { d with lf := Function.update d.lf ℓ R }

/-- The extension has the part `x`. -/
def setX (x : Part 𝔸 Mem Fml) : WData 𝔸 S Mem Fml X := { d with x := x }

end WData

/-- The postcondition at `ret` of each thread: `Qm` for the main thread, and none for a child. -/
def wpostQ (Qm : RPostQ 𝔸 Mem Fml X) : Thr 𝔸 → RPostQ 𝔸 Mem Fml X
  | .inl _ => fun _ => ∅
  | .inr _ => Qm

/-- The slots of a state of the scheduler. -/
def wslots (σ : St 𝔸 S X) : Finset (WSlot 𝔸) :=
  insert .ext (insert .env (σ.threads.image .thr ∪ σ.lk.dom.image .lock))

/-! ## The machine of the pool and the machine of the parts -/

/-- The machine `MR₀` of the pool, beside the machine `MR` of the parts.  The whole of the parts has
a memory of the pool.  Where `MR` does not fault, `MR₀` does not; and a step of `MR₀` whose names
are new to the whole is a step of `MR`. -/
structure Beside (MR₀ : Machine 𝔸 (S.withView 𝔸) Mem₀) (MR : Machine 𝔸 (S.withView 𝔸) Mem) where
  /-- the memory of the pool, of the memory of the whole -/
  mem : Mem → Mem₀
  /-- no fault -/
  fault : ∀ {a : (S.withView 𝔸).Act} {zm : Mem}, MR.step a zm ≠ none → MR₀.step a (mem zm) ≠ none
  /-- a step of the pool is a step of the whole -/
  step : ∀ {a : (S.withView 𝔸).Act} {zm : Mem} {B : Finset 𝔸} {b : (S.withView 𝔸).Ret a.kind}
    {m' : Mem₀}, MR₀.ActStep a (mem zm) B b m' → Disjoint B (supp zm) →
      ∃ zm', MR.ActStep a zm B b zm' ∧ mem zm' = m'

/-- A machine is beside itself. -/
def Beside.refl (MR : Machine 𝔸 (S.withView 𝔸) Mem) : Beside MR MR where
  mem := id
  fault h := h
  step h _ := ⟨_, h, rfl⟩

variable {MR₀ : Machine 𝔸 (S.withView 𝔸) Mem₀} {MR : Machine 𝔸 (S.withView 𝔸) Mem}

/-- **An extension of the world**, for a family of clauses.  An invariant of the part of the
extension and of the memory of the whole.  An action with no clause keeps it.  For each clause, its
case of (RA-K): if the clause holds of the part `p` of a thread, the names of the argument, of the
view and of the whole are known, and the whole is the product of `p`, the part `x` of the extension
and a rest, then the action does not fault in the pool; and for
each step of the pool whose names are new there are more names known, a part of the thread and a
part of the extension with which what follows holds, the invariant holds, and the whole is the
product with the same rest.  The tokens of the whole do not change. -/
structure WExt (MB : Beside MR₀ MR) (E : XFam 𝔸 S Mem Fml) where
  /-- the invariant: of the part of the extension, and the memory of the whole -/
  Inv : Part 𝔸 Mem Fml → Mem → Prop
  /-- an action with no clause keeps the invariant -/
  base : ∀ {k : S.Kind} {v : S.Arg k} {V : RA.View 𝔸} {x : Part 𝔸 Mem Fml} {zm zm' : Mem}
    {B : Finset 𝔸} {b : S.Ret k × RA.View 𝔸}, E k = none → Inv x zm →
      MR.ActStep (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) zm B b zm' → Inv x zm'
  /-- the case of a clause -/
  extra : ∀ {k : S.Kind} {C : XCl 𝔸 S Mem Fml k}, E k = some C →
    ∀ {v : S.Arg k} {D : Finset 𝔸} {V : RA.View 𝔸} {p x G Gx z : Part 𝔸 Mem Fml}
      {K : XCont 𝔸 Mem Fml (S.Ret k)},
      Inv x z.1 → Join x G Gx → Join p Gx z → supp (𝔸 := 𝔸) z ⊆ D → supp (𝔸 := 𝔸) V ⊆ D →
      supp (𝔸 := 𝔸) v ⊆ D → C.holds v D V p K →
      MR₀.step (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) (MB.mem z.1) ≠ none ∧
        ∀ (B : Finset 𝔸) (b : S.Ret k) (V' : RA.View 𝔸) (m' : Mem₀),
          MR₀.ActStep (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) (MB.mem z.1) B (b, V') m' →
          Disjoint B D →
          ∃ (D' : Finset 𝔸) (p' x' Gx' : Part 𝔸 Mem Fml) (zm' : Mem), D ⊆ D' ∧ K D' V' b p' ∧
            Join x' G Gx' ∧ Join p' Gx' (zm', z.2) ∧ MB.mem zm' = m' ∧ Inv x' zm' ∧
            supp (𝔸 := 𝔸) zm' ⊆ D' ∧ supp (𝔸 := 𝔸) V' ⊆ D'

/-- The extension with nothing, for the family with no clause. -/
def WExt.none (MB : Beside MR₀ MR) : WExt MB (fun _ => Option.none : XFam 𝔸 S Mem Fml) where
  Inv _ _ := True
  base _ _ _ := trivial
  extra h := by cases h

/-! ## The world -/

variable (MB : Beside MR₀ MR) (semR : RSem 𝔸 Mem Fml) {E : XFam 𝔸 S Mem Fml} (W : WExt MB E)
  (Qm : RPostQ 𝔸 Mem Fml X) (Spm : RPostS 𝔸 Mem Fml)

/-- **The world.**  The configuration `(σ, 𝒱, m)` of the RA pool is good beside the part `g` of the
environment, knowing `D`, with the choices `d` and the whole `z`. -/
structure Good (g : Part 𝔸 Mem Fml) (D : Finset 𝔸) (σ : St 𝔸 S X) (𝒱 : Views 𝔸) (m : Mem₀)
    (d : WData 𝔸 S Mem Fml X) (z : Part 𝔸 Mem Fml) : Prop where
  /-- (G2) the whole is the product of the parts -/
  prod : BigJoin (d.part g) (wslots σ) z
  /-- (G2) the memory of the pool is that of the whole -/
  mem : MB.mem z.1 = m
  /-- (G6) the invariant of the extension -/
  ext : W.Inv d.x z.1
  /-- (G1) the trees of the scheduler are those of the world, with the formulas forgotten -/
  tree : ∀ i tr, σ.tree i = some tr → tr = Tree.forget (d.ct i)
  /-- (G5) each thread is RA-safe at its view with its part -/
  safe : ∀ i ∈ σ.threads,
    RSafeX MR semR E (wpostQ Qm i) (d.postS semR Spm i) D (𝒱.view i) (d.ct i) (d.pt i)
  /-- (G3) the handles of the whole are those of the joinable children -/
  hdls : ∀ a, z.2.1.val a =
    if σ.mode a = some ThrMode.joinable then some (⟨d.qf a⟩ : Excl Fml) else Option.none
  /-- (G3) the cells of the whole are the whole cells of the locks -/
  cells : ∀ ℓ, z.2.2.1.val ℓ = (σ.lk.val ℓ).map fun s => LCell.full s.heldB (d.lf ℓ)
  /-- (G4) what a free lock keeps is in its formula, at the view of the lock -/
  free : ∀ ℓ, σ.lk.val ℓ = some LockSt.free → d.lp ℓ ∈ semR (d.lf ℓ) (𝒱.lock ℓ)
  /-- a held lock keeps nothing -/
  held : ∀ ℓ, σ.lk.val ℓ = some LockSt.held → d.lp ℓ = emp
  /-- (G7) the ids of the children are known -/
  thrD : σ.thr.dom ⊆ D
  /-- (G7) the names of the whole are known -/
  zD : supp (𝔸 := 𝔸) z ⊆ D
  /-- (G7) the names of the views are known -/
  vD : supp (𝔸 := 𝔸) 𝒱 ⊆ D

end RAV

end SSA
