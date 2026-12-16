module

public import Silmaril.SSA.LocalDivergence.Relay.Nominal.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoop.Thms

/-!
# A relay in Neel Krishnaswami's pool calculus

The parent requires increasing levels from the first worker. Each worker
issues level zero, then takes level n from its successor before issuing
level n + 1. The successor announces its credential id before it receives
the predecessor's private key. All communication uses one shared lock.
-/

@[expose] public section
namespace SSA.LocalDivergence.Relay

def seed : ℤ := 0
def wire : ℤ := 1
def params : Finset ℤ := {seed, wire}

abbrev Tag := ℕ × ℤ
abbrev Entry := Tag × ℤ
def project : Entry → Tag := Prod.fst

structure Worker where
  id : ℤ
  key : ℤ
  credit : Credit
  deriving DecidableEq

inductive Task where
  | start (root : Bool)
  | awaitKey
  | awaitId (prev : ℤ)
  | check (prev next : ℤ) (level : ℕ)
  deriving DecidableEq

inductive Phase where
  | take (a : Task)
  | look (a : Task)
  | make (prev : ℤ) (level : ℕ) (next : Task)
  | collect (prev : ℤ) (level : ℕ) (next : Task) (cert : ℤ)
  | write (msg : Msg) (next : Task)
  | give (msg : Msg) (next : Task)
  | blocked
  deriving DecidableEq

def issue (w : Worker) (a : ℤ) (n : ℕ) (next : Task) : Phase :=
  if (match w.credit with | .inl k => decide (n < k) | .inr x => decide (x = a))
  then .make a n next else .blocked

def respond (w : Worker) : Task → Msg → Phase
  | .start true, _ => issue w seed 0 (.awaitId seed)
  | .start false, _ => .write (.hello w.id) .awaitKey
  | .awaitKey, .key a => issue w a 0 (.awaitId a)
  | .awaitId a, .hello y => .write (.key w.key) (.check a y 0)
  | .check a y n, .proof _ z x j =>
      if z = y ∧ x = w.key ∧ j = n then issue w a (n+1) (.check a y (n+1)) else .blocked
  | _, _ => .blocked

variable {X : Type}

noncomputable def blocked : Code X :=
  Tree.node ⟨.inl .wait, ()⟩ fun e : PEmpty => e.elim

noncomputable def acquire (l : ℤ) (c : Code X) : Code X :=
  Tree.node ⟨.inr .acquire, l⟩ fun _ => c

noncomputable def release (c : Code X) : Code X :=
  Tree.node ⟨.inr .release, wire⟩ fun _ => c

noncomputable def newLock (r : Formula) (f : ℤ → Code X) : Code X :=
  Tree.node ⟨.inr .newlock, r⟩ f

noncomputable def readMsg (f : Msg → Code X) : Code X :=
  Tree.node ⟨.inl .read, ()⟩ f

noncomputable def writeMsg (m : Msg) (c : Code X) : Code X :=
  Tree.node ⟨.inl .write, m⟩ fun _ => c

noncomputable def spawn (r : Formula) (child parent : Code X) : Code X :=
  Tree.node ⟨.inr .fork, (r, .done)⟩ (Sum.elim (fun _ => parent) (fun _ => child))

noncomputable def chooseKey (f : ℤ × ℕ → Code X) : Code X :=
  Tree.node ⟨.inl .pick, ()⟩ f

noncomputable def workerStep (w : Worker) (f : Phase → Code X) : Phase → Code X
  | .take a => acquire wire (f (.look a))
  | .look a => readMsg fun m => f (respond w a m)
  | .make a n task => newLock (.sign w.id a n) fun l => f (.collect a n task l)
  | .collect a n task l => acquire l (f (.write (.proof l w.id a n) task))
  | .write m task => writeMsg m (f (.give m task))
  | .give _ task => release (f (.take task))
  | .blocked => blocked

noncomputable def work (w : Worker) : Phase → Code X :=
  Tree.dagger (workerStep w (fun k => Tree.ret (Sum.inr k)))

/-- The first credential id stays public. All later rounds test this same id. -/
def updated (a : Tag) (y : ℤ) : Tag := (a.1, if a.1 = 0 then y else a.2)
def advance (a : Tag) : Tag := (a.1 + 1, a.2)

def accepts (a : Tag) : Msg → Bool
  | .proof _ y x n => decide (y = a.2 ∧ x = seed ∧ n = a.1)
  | _ => false

/-- A zero choice requests a link when the input supplies a name.
All finite capacities remain available in both modes. -/
def select (prev : Option ℤ) (n : ℕ) : Credit :=
  match prev, n with
  | some x, 0 => .inr x
  | some _, k + 1 => .inl k
  | none, k => .inl k

inductive Parent where
  | pick (a : Tag) (prev : Option ℤ)
  | mint (a : Tag) (x : ℤ) (c : Credit)
  | fork (a : Tag) (w : Worker)
  | take (a : Tag) (x : ℤ)
  | look (a : Tag) (x : ℤ)
  | give (a : Tag) (x : ℤ)
  | finish (a : Tag) (x : ℤ)
  | blocked
  deriving DecidableEq

noncomputable def parent (f : Tag → ℤ → Code X) (p : Parent) : Code X :=
  let give a x := release (f (advance a) x)
  let look a x := readMsg fun m => if accepts a m then give a x else blocked
  let take a x := acquire wire (look a x)
  let fork (a : Tag) (w : Worker) := spawn (.send wire w.id w.credit (a.1 + 1))
    (work w (.take (.start (decide (a.1 = 0))))) (take (updated a w.id) w.key)
  let mint a x c := newLock (.credential c) fun y => fork a ⟨y, x, c⟩
  match p with
  | .pick a b => chooseKey fun t => mint a t.1 (select b t.2)
  | .mint a x c => mint a x c
  | .fork a w => fork a w
  | .take a x => take a x
  | .look a x => look a x
  | .give a x => give a x
  | .finish a x => f a x
  | .blocked => blocked

noncomputable def mapped (a : Tag) (_ : ℤ) : Code (Unit ⊕ Tag) := Tree.ret (.inr a)

noncomputable def source (e : Entry) : Code (Unit ⊕ Entry) :=
  parent (fun a x => Tree.ret (.inr (a, x))) (.pick e.1 (some e.2))

noncomputable def target (a : Tag) : Code (Unit ⊕ Tag) :=
  parent mapped (.pick a none)

noncomputable def loopS (a : Tag) (x : ℤ) : Code Unit := Tree.dagger source (a, x)

noncomputable def loopT (a : Tag) (_ : ℤ) : Code Unit := Tree.dagger target a

end SSA.LocalDivergence.Relay
