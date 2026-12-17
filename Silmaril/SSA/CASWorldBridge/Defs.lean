module

public import Silmaril.SSA.Krishnaswami599.RA.Atomic.WorldStep.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Cons.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Forward.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEq.Thms

/-!
# From the erased pool to the native RA world

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/ra/cas.md` §4.5.
Silmaril's correspondence for his two step-one invariants.
-/

@[expose] public section
namespace SSA.CASWorldBridge

open Nom SepAlg RAV Pool
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W B F X : Type} [NomSepAlg A W] [NomSepAlg A B] [Nominal A F] [Nominal A X]
  {M : Machine A S W} {R : Over M B}
  {sem : F → Set (Part A W F)} {t : A} {g : Part A W F} {D E : Finset A}
  {s : St A S X} {V : Views A} {m : B} {σ : Cfg A S W F X} {τ : Tok A F}

/-- Where a native slot gets its SC part. A child that has left the pool
uses its table entry. A missing entry denotes the unit. The extension
aggregates the remaining slots, so its index here is unused. -/
noncomputable def source (t : A) (σ : Cfg A S W F X) : WSlot A → Slot A
  | .thr i => if tid t i ∈ σ.pool.dom then .thr (tid t i) else .ent (tid t i)
  | .lock l => .lock l
  | .env => .env
  | .ext => .rest

/-- The SC slots that have no separate native slot, including the run tokens. -/
noncomputable def residual (t : A) (s : St A S X) (σ : Cfg A S W F X) : Finset (Slot A) :=
  σ.slots \ ((wslots s).erase .ext).image (source t σ)

/-- Read annotations from the old pool. A detached child still in the pool
uses its run formula. After it has left, its empty slot uses `fallback`. -/
noncomputable def data (t : A) (σ : Cfg A S W F X) (fallback : F)
    (p : WSlot A → Part A B F) : WData A S B F X where
  ct i := ((σ.pool.val (tid t i)).map Prod.fst).getD
    (((σ.out.val (tid t i)).map fun e => Tree.ret e.1).getD (Machine.stopTree A F S X))
  pt i := p (.thr i)
  qf a := ((σ.th.val a).map Prod.fst).getD
    (if a ∈ σ.pool.dom then (σ.tok.val a).getD fallback else fallback)
  lf l := ((σ.lk.val l).map Prod.fst).getD fallback
  lp l := p (.lock l)
  x := p .ext

/-- A slotwise decomposition of the *given* RA memory with the SC tokens
unchanged. In particular, the environment erases to `g`. -/
structure Decomposition (R : Over M B) (t : A) (g : Part A W F)
    (s : St A S X) (σ : Cfg A S W F X) (z : Part A B F)
    (p : WSlot A → Part A B F) : Prop where
  prod : BigJoin p (wslots s) z
  slot : ∀ j ∈ wslots s, j ≠ .ext → R.eraseP (p j) = σ.part g (source t σ j)
  rest : BigJoin (σ.part g) (residual t s σ) (R.eraseP (p .ext))

/-- The family with no action clauses on the machine beside itself.
Both main posts are lifted, so a returned or stopped part must be current. -/
abbrev World (R : Over M B) (sem : F → Set (Part A W F))
    (Q : Set (X × Part A W F)) (Sp : Set (Part A W F)) :=
  Good (Beside.refl R.MR) (R.semUp sem) (WExt.none (Beside.refl R.MR))
    (R.upQ fun _ => Q) (R.upS fun _ => Sp)

/-- A detached child still represented by the scheduler, but absent from
both the pool and the handle table, needs a stop formula for its empty slot. -/
def Detached (sem : F → Set (Part A W F)) (f : F) (s : St A S X) (σ : Cfg A S W F X) : Prop :=
  ∀ a ∈ s.thr.dom, a ∉ σ.pool.dom → a ∉ σ.th.dom → emp ∈ sem f

/-- A stronger main post can be supplied for the live thread. If it has
left, its outbox stays in the residual and it is assigned the empty part. -/
structure MainPost (M : Machine A S W) (sem : F → Set (Part A W F))
    (Q : Set (X × Part A W F)) (Sp : Set (Part A W F))
    (t : A) (D : Finset A) (σ : Cfg A S W F X) : Prop where
  live : ∀ c p, σ.pool.val t = some (c, p) →
    M.SafeDRev sem (fun _ => Q) (fun _ => Sp) D c p
  returned : ∀ x p, t ∉ σ.pool.dom → σ.out.val t = some (x, p) → (x, emp) ∈ Q
  stopped : t ∉ σ.pool.dom → t ∉ σ.out.dom → emp ∈ Sp

end SSA.CASWorldBridge
