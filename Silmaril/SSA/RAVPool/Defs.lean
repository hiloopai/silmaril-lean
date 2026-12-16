module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Cons.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolEnv.Thms

/-!
# A pool with release/acquire histories and an open environment

Neel Krishnaswami's *ssa-v2*, `notes/concurrent/ra/proofs.md` at b387723,
poses RA-O. This extension keeps his control and token rules and adds
history and view transfers to his open pool. See the accompanying README.
-/

@[expose] public section

namespace SSA.RAV.OpenPool

open Pool Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W U F X : Type} [NomSepAlg A W] [NomSepAlg A U] [Nominal A F] [Nominal A X]
  {M : Machine A S W}

/-- A memory and a view at each ownership slot, including the environment.
Only occupied slots enter the product. -/
abbrev Store (A U : Type) := Slot A → U × RA.View A

/-- The SC memory coordinate in each slot. -/
def footprint (s : Cfg A S W F X) (g : Part A W F) (i : Slot A) : W :=
  (s.part g i).1

/-- Each history is over the specified memory, current at its *own*
view, and uses only known names. -/
structure Current (H : Over M U) (D : Finset A) (w : W) (x : U × RA.View A) : Prop where
  erase : H.erase x.1 = w
  cur : H.Cur x.2 x.1
  mem : supp (𝔸 := A) x.1 ⊆ D
  view : supp (𝔸 := A) x.2 ⊆ D

/-- Pointwise consistency of a store. -/
def Aligned (H : Over M U) (D : Finset A) (f : Slot A → W) (r : Store A U) : Prop :=
  ∀ i, Current H D (f i) (r i)

/-- Direction of transfer at a synchronization boundary. -/
inductive Flow (A : Type) where
  | idle
  | send (src dst : Slot A)
  | take (dst src : Slot A)
  | quiet

/-- Split the actual history and copy its view, or join two histories
and take the supremum of their views. Only a quiet environment move
can replace a history. Uninvolved slots stay unchanged. -/
inductive Transfer : Flow A → Store A U → Store A U → Prop where
  | idle (r) : Transfer .idle r r
  | send {r i j x y} : i ≠ j → (r j).1 = emp → Join x y (r i).1 →
      Transfer (.send i j) r
        (Function.update (Function.update r j (y, (r i).2)) i (x, (r i).2))
  | take {r i j x} : i ≠ j → Join (r i).1 (r j).1 x →
      Transfer (.take i j) r
        (Function.update (Function.update r j (emp, RA.View.zero)) i (x, (r i).2 ⊔ (r j).2))
  | quiet {r x V} : (r .env).2 ≤ V → Transfer .quiet r (Function.update r .env (x, V))

/-- Which two slots synchronize at a thread node? The fresh name
is determined by the singleton binder of a fork or a new lock. -/
def nodeFlow (s : Cfg A S W F X) (t : A) (B : Finset A) (f : Flow A) :
    (k : ThrKind.{0}) → ThrKind.ArgF A F k → Prop
  | .fork, _ => ∃ a, B = {a} ∧ f = .send (.thr t) (.thr a)
  | .stop, _ => f = if t ∈ s.th.dom then .send (.thr t) (.ent t) else .take .rest (.thr t)
  | .join, a => f = .take (.thr t) (.ent a)
  | .detach, _ => f = .idle
  | .newlock, _ => ∃ a, B = {a} ∧ f = .send (.thr t) (.lock a)
  | .acquire, a => f = .take (.thr t) (.lock a)
  | .release, a => f = .send (.thr t) (.lock a)
  | .destroy, a => f = .take (.thr t) (.lock a)

/-- Only returns and synchronization nodes have a control transfer. -/
inductive Control (s : Cfg A S W F X) (t : A) (B : Finset A) : Flow A → Prop where
  | ret {x p} : s.pool.val t = some (Tree.ret x, p) → Control s t B (.send (.thr t) (.out t))
  | node {k v κ p f} : s.pool.val t = some (Tree.node ⟨.inr k, v⟩ κ, p) →
      nodeFlow s t B f k v → Control s t B f

/-- Transfers between the actor and the table. Fork creates only a
running entry here. A pool fork also splits off a child's part. -/
def tableFlow (T : Tbl A W F) (i : Slot A) : Pool.Lbl A W F → Flow A
  | .fork .. | .detach .. => .idle
  | .stop a _ => if a ∈ T.th.dom then .send i (.ent a) else .idle
  | .join a _ => .take i (.ent a)
  | .acquire l _ | .destroy l _ => .take i (.lock l)
  | .newlock l .. | .release l _ => .send i (.lock l)

/-- The environment has a single aggregate part. Its node moves
synchronize with the same table entries as thread moves. -/
def envFlow (s : Cfg A S W F X) : MvLbl A W F X → Flow A
  | .quiet => .quiet
  | .cont t _ _ _ => .take .env (.out t)
  | .node l => tableFlow s.toTbl .env l

/-- An open RA thread step. Control uses the original table and token
checks. A base action runs on the *actual* product with the other
slots, and must leave that same frame behind. -/
inductive Next (H : Over M U) (sem : F → Set (Part A W F)) (s : Cfg A S W F X)
    (g : Part A W F) (t : A) (r : Store A U) :
    Finset A → Finset A → Cfg A S W F X → Store A U → Prop where
  | control {B N s' f r'} : Step M sem s g t B N s' → Control s t B f → Transfer f r r' →
      Next H sem s g t r B N s' r'
  | base {k : S.Kind} {v : S.Arg k}
      {κ : (thrSigF A F S).R ⟨.inl k, v⟩ → Tree (thrSigF A F S).R X}
      {p e z : Part A W F} {n m m' x : U} {B : Finset A} {b : S.Ret k} {V : RA.View A} :
      s.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p) →
      BigJoin (s.part g) (s.slots.erase (.thr t)) e → Join p e z →
      BigJoin (fun i => (r i).1) (s.slots.erase (.thr t)) n → Join (r (.thr t)).1 n m →
      H.erase n = e.1 → H.erase m = z.1 →
      H.MR.ActStep ⟨k, (v, (r (.thr t)).2)⟩ m B (b, V) m' → Join x n m' →
      Next H sem s g t r B (supp z.1 ∪ supp (b, H.erase m'))
        (s.setThr t (κ b) (H.erase x, p.2)) (Function.update r (.thr t) (x, V))

/-- Public control, tables, environment state and *unerased* data. -/
abbrev State (S : ActSig.{0}) (E : Pool.Env A W F X) (U : Type) :=
  (Finset A × Cfg A S W F X × E.Q) × Store A U

/-- The unerased part at a thread, table entry, outbox or other slot.
Only the memory coordinate changes representation. -/
def partAt (E : Pool.Env A W F X) (x : State S E U) (i : Slot A) : Part A U F :=
  ((x.2 i).1, (x.1.2.1.part (E.part x.1.2.2) i).2)

/-- Validity of all memory and view coordinates. -/
def Valid (H : Over M U) (E : Pool.Env A W F X) (x : State S E U) : Prop :=
  Aligned H x.1.1 (footprint x.1.2.1 (E.part x.1.2.2)) x.2

/-- The same name accounting as `Pool.EStep`. Known names cover
hidden memory and view support through `Valid`. -/
inductive ThreadStep (H : Over M U) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X) :
    State S E U → State S E U → Prop where
  | mk {D s q r z t B N s' r'} :
      FitsAt sem s (E.part q) z → Next H sem s (E.part q) t r B N s' r' →
      Disjoint B (D ∪ supp z.1) →
      ThreadStep H sem E ((D, s, q), r) ((D ∪ N ∪ supp z.1, s', q), r')

/-- The environment chooses a public move and may realize it with
any matching current history transfer. -/
inductive EnvStep (sem : F → Set (Part A W F)) (E : Pool.Env A W F X) :
    State S E U → Bool → State S E U → Prop where
  | mk {D s q r z B N l b s' q' r'} :
      FitsAt sem s (E.part q) z → E.move q B N l b q' →
      Move sem s (E.part q) l s' (E.part q') → Fits sem s' (E.part q') →
      Disjoint B (D ∪ supp z.1) → Transfer (envFlow s l) r r' →
      EnvStep sem E ((D, s, q), r) b ((D ∪ N ∪ supp z.1, s', q'), r')

/-- Krishnaswami's four observations can now be evaluated on a
system whose transitions run before erasure. -/
def system (H : Over M U) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X) :
    Sys (State S E U) where
  step x y := Valid H E x ∧ ThreadStep H sem E x y ∧ Valid H E y
  move x b y := Valid H E x ∧ EnvStep sem E x b y ∧ Valid H E y
  bot x := x.1.2.1.AtBot

/-- Open configurations in which lifting is sound. The pool fits and
each thread is safe on its own part. Names are known on both sides. -/
structure Calibrated (H : Over M U) (sem : F → Set (Part A W F))
    (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] (x : State S E U) : Prop where
  valid : Valid H E x
  good : GoodRev M sem x.1.1 x.1.2.1 (E.part x.1.2.2)
  known : Known E x.1.1 x.1.2.1 x.1.2.2

/-- The four observations in Krishnaswami's open pool order. -/
inductive Report (S : ActSig.{0}) (E : Pool.Env A W F X) where
  | ends (s : Cfg A S W F X) (q : E.Q)
  | covers (q : E.Q)
  | divAt (q : E.Q)
  | infs

/-- Runs use histories. An end records the entire public configuration
(including the final table, tokens, outbox and rest) and environment. -/
def shows (H : Over M U) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (x : State S E U) : Report S E → Prop
  | .ends s q => s.pool.dom = ∅ ∧ ∃ D r, (system H sem E).Reach x ((D, s, q), r)
  | .covers q => ∃ D s r, (system H sem E).Reach x ((D, s, q), r)
  | .divAt q => ∃ D s r, (system H sem E).Reach x ((D, s, q), r) ∧
      (system H sem E).Div ((D, s, q), r)
  | .infs => (system H sem E).Inf x

/-- The corresponding observations of the source SC system. -/
def scShows (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Pool.Env A W F X)
    (x : Finset A × Cfg A S W F X × E.Q) : Report S E → Prop
  | .ends s q => Ends M sem E x.1 x.2.1 x.2.2 s q
  | .covers q => Covers M sem E x.1 x.2.1 x.2.2 q
  | .divAt q => DivAt M sem E x.1 x.2.1 x.2.2 q
  | .infs => Infs M sem E x.1 x.2.1 x.2.2

/-- Direct RA refinement at a fixed part and view. Quantifies over
every named public policy, every fitting table and every aligned
initial store extending the given history, with the same data on both
sides. The stop postcondition permits child as well as root uses. -/
structure Refines (H : Over M U) (sem : F → Set (Part A W F))
    (Sp : Finset A → Set (Part A W F)) (D : Finset A) (V : RA.View A)
    (c d : Tree (thrSigF A F S).R X) (p : Part A U F) : Prop where
  safe : RSafeD H.MR (H.semUp sem) (H.upQ fun _ => Set.univ) (H.upS Sp) D V c p
  safe' : RSafeD H.MR (H.semUp sem) (H.upQ fun _ => Set.univ) (H.upS Sp) D V d p
  compare : ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] K q t T o r,
    D ⊆ K → Start E K T t (H.eraseP p) o q → StopOk sem Sp o →
    Fits sem (Cfg.one T t c (H.eraseP p) o) (E.part q) →
    Valid H E ((K, Cfg.one T t c (H.eraseP p) o, q), r) → r (.thr t) = (p.1, V) →
    ∀ a, shows H sem E ((K, Cfg.one T t c (H.eraseP p) o, q), r) a →
      shows H sem E ((K, Cfg.one T t d (H.eraseP p) o, q), r) a

/-- Mutual refinement of the open RA pools. -/
def Related (H : Over M U) (sem : F → Set (Part A W F))
    (Sp : Finset A → Set (Part A W F)) (D : Finset A) (V : RA.View A)
    (c d : Tree (thrSigF A F S).R X) (p : Part A U F) : Prop :=
  Refines H sem Sp D V c d p ∧ Refines H sem Sp D V d c p

end SSA.RAV.OpenPool
