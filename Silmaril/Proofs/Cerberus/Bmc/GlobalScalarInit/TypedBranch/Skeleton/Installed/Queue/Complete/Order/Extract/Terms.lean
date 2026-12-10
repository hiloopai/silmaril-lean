module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

theorem allRanks (p : Rank → Prop) (h : ∀ a : Event, p (rank a)) : ∀ i, p i := by
  have inv : ∀ i, rank (symbol i) = i := by decide +kernel
  intro i
  exact inv i ▸ h (symbol i)

/-- Typed forms after simultaneous let substitution. Calls still
contain the symbolic bodies supplied by the interpretation. -/
def e (i : Rank) : Term .event := .lit (symbol i)
abbrev T := Term .bool
def live (s : Bodies) (i : Rank) : T := .call₁ s.active (e i)
def rel (t : T) (i j : Rank) : T := .call₂ t (e i) (e j)
def roleT (s : Bodies) (a : Action) (x : Term .event) : T :=
  let k := Term.call₁ s.kind x
  .disj (.eq k (.lit a)) (.eq k (.lit .rmw))
def rfT (s : Bodies) (i j : Rank) : T :=
  .conj (roleT s .load (e j)) (.eq (.call₁ s.inv (e j)) (e i))
def guardT (s : Bodies) (i j : Rank) (p : T) : T :=
  .conj (.conj p (live s i)) (live s j)

def ecoT (s : Bodies) (i j : Rank) : T :=
  let via := fun t => (Cat.vertices 7).map fun z =>
    Term.conj (.conj (live s z) (rel t i z)) (rfT s z j)
  let p := (via s.mo ++ via s.fr).foldl Term.disj
    (.disj (.disj (rfT s i j) (rel s.mo i j)) (rel s.fr i j))
  .eq (rel s.eco i j) (guardT s i j p)

def rfRoot (s : Bodies) (i : Rank) (v : T) : T :=
  let w := Term.call₁ s.inv (e i)
  .disj (.neg (live s i)) (.conj (.conj (.conj (roleT s .store w)
    (.call₂ s.loc (e i) w)) v) (.call₁ s.active w))

def writer (i : Rank) := writers.contains (symbol i)
def reader (i : Rank) := readers.contains (symbol i)
def init (i : Rank) := i.val == 0
def tick (s : Bodies) (i : Rank) : Term .int := .call₁ s.clock (e i)

def tidT (s : Bodies) (i : Rank) : T :=
  .eq (.call₁ s.tid (e i)) (if init i then .minus (.lit 1) else .lit 0)

def kindT (s : Bodies) (i : Rank) : T :=
  .eq (.call₁ s.kind (e i)) (.lit (if reader i then .load else .store))

def signT (s : Bodies) (i : Rank) : T :=
  if init i then .eq (tick s i) (.lit 0) else .lt (.lit 0) (tick s i)

def tieT (s : Bodies) (i j : Rank) : T :=
  let premise := Term.conj (.conj (.conj (live s i) (live s j))
    (.neg (.eq (e i) (e j)))) (rel s.loc i j)
  .disj (.neg premise) (.neg (.eq (tick s i) (tick s j)))

def sbT (s : Bodies) (i j : Rank) : T :=
  .eq (rel s.sb i j) (guardT s i j (.disj (rel s.po i j) (.lit (init i && !init j))))

def stepT (s : Bodies) (i j : Rank) := Term.disj (rel s.sb i j) (rel s.sw i j)

def pathT (s : Bodies) (f g : Rank → Rank → T) (i j : Rank) :=
  (Cat.vertices 7).map fun k => Term.conj (.conj (live s k) (f i k)) (g k j)

def hbT (s : Bodies) (i j : Rank) : T :=
  let paths := pathT s (stepT s) (rel s.hb) i j
  .eq (rel s.hb i j) (guardT s i j (paths.foldl Term.disj (stepT s i j)))

def moT (s : Bodies) (i j : Rank) : T :=
  let p := Term.conj (.conj (.conj (.lt (tick s i) (tick s j))
    (roleT s .store (e i))) (roleT s .store (e j))) (rel s.loc i j)
  .eq (rel s.mo i j) (if writer i && writer j then guardT s i j p else .lit false)

def anyT : List T → T
  | [] => .lit false
  | x :: xs => xs.foldl Term.disj x

def frT (s : Bodies) (i j : Rank) : T :=
  let paths := (Cat.vertices 7).map fun k =>
    Term.conj (.conj (.conj (live s k) (roleT s .load (e i)))
      (.eq (.call₁ s.inv (e i)) (e k))) (rel s.mo k j)
  let p := Term.conj (anyT paths) (.neg (.eq (e i) (e j)))
  .eq (rel s.fr i j) (if reader i then guardT s i j p else .lit false)

def diagT (s : Bodies) (i : Rank) : T :=
  .neg (.conj (live s i) (anyT (pathT s (rel s.hb) (rel s.eco) i i)))

/-- Full typed payload condition of a!21 after simultaneous let
substitution. The writer index is used only in the non-base branch. -/
def condition (u v : Term .payload) (idx lower upper : Term .int) : T :=
  let base := fun x => Term.unary .toBase x
  let arr := fun x => Term.unary .toArray x
  let intVal := fun x => Term.unary .toInt (base x)
  let ptrVal := fun x => Term.unary .toPtr (base x)
  let isInt := fun x => Term.conj (.unary .isBase x) (.unary .isInt (base x))
  let isPtr := fun x => Term.conj (.unary .isBase x) (.unary .isPtr (base x))
  let atIndex := Term.ite (.unary .isBase v) v
    (.unary .base (.select (.unary .arrayValue (arr v)) idx))
  let missing := fun x => Term.ite (isInt x) (.unary .unspecifiedInt (intVal x))
    (.ite (isPtr x) (.unary .unspecifiedPtr (ptrVal x)) (.unary .unspecifiedArray (arr x)))
  let spec := Term.ite (isInt u) (.unary .specifiedInt (intVal u))
    (.ite (isPtr u) (.unary .specifiedPtr (ptrVal u)) (.unary .specifiedArray (arr u)))
  let n := Term.unary .intValue (intVal u)
  .ite (.disj (missing atIndex) (missing v))
    (.conj (.conj spec (.le lower n)) (.le n upper)) (.eq u atIndex)

def payloadT (s : Bodies) (i : Rank) : T :=
  let w := Term.call₁ s.inv (e i)
  let ptr := Term.call₀ (if i.val == 3 then s.ptr3 else s.ptr6)
  let idx := Term.add (.index (.get ptr)) (.minus (.index (.call₁ s.addr w)))
  condition (.call₁ s.rval (e i)) (.call₁ s.wval w) idx (.call₀ s.lower) (.call₀ s.upper)

/-- Positions within a family. Only the grouped grids place all
candidates before the explicit false complement. -/
def pos (i j : Rank) := 7*(6-i.val)+(6-j.val)
def groupedPos (xs : List Pair) (i j : Rank) :=
  (xs ++ grid.filter (!xs.contains ·)).idxOf (symbol i,symbol j)

def atF (s : Bodies) (rs : Rows) (k : Nat) : Option T :=
  rs[k]?.bind fun r => formula s.table r.2

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
