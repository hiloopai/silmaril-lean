module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed2.Thms

/-!
# Fair scheduling for Neel Krishnaswami's growing thread pools

Stage 9 of *ssa-v2*, `notes/lab-assertions-fork.md` §§4, 7.
The deadlines below are a new variant of Olderog and Apt's priority
scheduler. See `docs/ssa/guides/ssa-fair-pools.md` for the distinction.
-/

@[expose] public section

namespace SSA.FairPools

variable {ι : Type*}

/-- A predicate holds arbitrarily far along a run. -/
def Often (p : ℕ → Prop) : Prop := ∀ n, ∃ k, n ≤ k ∧ p k

/-- A continuously enabled thread eventually gets a turn. -/
def Weak (E : ℕ → ι → Prop) (pick : ℕ → ι) : Prop :=
  ∀ i n, (∀ k, n ≤ k → E k i) → ∃ k, n ≤ k ∧ pick k = i

/-- A thread enabled infinitely often gets infinitely many turns. -/
def Strong (E : ℕ → ι → Prop) (pick : ℕ → ι) : Prop :=
  ∀ i, Often (fun k => E k i) → Often (fun k => pick k = i)

/-- How long to remember a waiting thread's priority. -/
inductive Mode where
  | weak
  | strong
  deriving DecidableEq

def Mode.fair (mode : Mode) (E : ℕ → ι → Prop) (pick : ℕ → ι) : Prop :=
  match mode with
  | .weak => Weak E pick
  | .strong => Strong E pick

/-- While an obligation remains pending its rank cannot increase.
Changing the responsible thread or scheduling it consumes rank.
Discharging the obligation imposes no constraint on later obligations. -/
def Obligation (pending : ℕ → Prop) (owner pick : ℕ → ι) (rank : ℕ → ℕ) : Prop :=
  ∀ n, pending n → pending (n+1) → rank (n+1) ≤ rank n ∧
    (owner (n+1) ≠ owner n ∨ pick n = owner n → rank (n+1) < rank n)

variable [DecidableEq ι]

/-- In strong mode, keep an id even across gaps in eligibility.
Only finitely many ids need storage after any finite prefix. -/
def tracked (mode : Mode) (E : ℕ → Finset ι) (n : ℕ) : Finset ι :=
  match mode with
  | .weak => E n
  | .strong => (Finset.range (n + 1)).biUnion E

/-- Pick any enabled id with minimal deadline. -/
def Least (s : Finset ι) (d : ι → ℕ) (a : ι) : Prop :=
  a ∈ s ∧ ∀ i ∈ s, d a ≤ d i

/-- Keep outstanding deadlines and sample a natural delay for each reset.
Values for unseen ids can be sampled on first use. -/
def update (live : Finset ι) (n : ℕ) (d : ι → ℕ) (a : ι) (delay : ι → ℕ) (i : ι) : ℕ :=
  if i ∈ live ∧ i ≠ a then d i else n + 1 + delay i

/-- An operational schedule with arbitrary initial delays and resets.
The witness records absolute deadlines. No liveness test is part of the rule. -/
def Scheduled (mode : Mode) (E : ℕ → Finset ι) (pick : ℕ → ι) : Prop :=
  ∃ d : ℕ → ι → ℕ, ∀ n, Least (E n) (d n) (pick n) ∧
    ∃ delay, d (n + 1) = update (tracked mode E n) n (d n) (pick n) delay

/-- The enabled-only integer ageing rule in §4.2. New and selected
threads start with nonnegative priorities. Dormant priorities do not age. -/
def Ageing (P E : ℕ → Finset ι) (pick : ℕ → ι) (z : ℕ → ι → ℤ) : Prop :=
  (∀ i ∈ P 0, 0 ≤ z 0 i) ∧
  ∀ n, E n ⊆ P n ∧ pick n ∈ E n ∧ (∀ i ∈ E n, z n (pick n) ≤ z n i) ∧
    ∀ i ∈ P (n + 1), if i ∉ P n ∨ i = pick n then 0 ≤ z (n + 1) i
      else z (n + 1) i = if i ∈ E n then z n i - 1 else z n i

/-- Thread zero is enabled on even turns. The other threads remain
enabled and one more is added on each turn. -/
def growing (n : ℕ) : Finset ℕ :=
  if n % 2 = 0 then Finset.range (n + 2) else (Finset.range (n + 2)).erase 0

/-! ## Finite prefixes and the operational pool handler -/

/-- Extend the finite priority table before choosing the next id. -/
def Mode.remember (m : Mode) (seen enabled : Finset ι) : Finset ι :=
  match m with
  | .weak => enabled
  | .strong => seen ∪ enabled

/-- Each recorded choice uses the same local rule as `Scheduled`. -/
def Permits (mode : Mode) (seen : Finset ι) (t : ℕ) (d : ι → ℕ) :
    List (Finset ι × ι) → Prop
  | [] => True
  | (s, i) :: xs =>
    let keep := mode.remember seen s
    Least s d i ∧ ∃ delay, Permits mode keep (t+1) (update keep t d i delay) xs

/-- A possible finite record of the scheduler, with arbitrary initial deadlines. -/
def Allowed (mode : Mode) (xs : List (Finset ι × ι)) : Prop :=
  ∃ d, Permits mode ∅ 0 d xs

open Nom
universe u

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  (M : Machine A S W)

/-- One original scheduler turn, retaining the chosen thread and fresh names. -/
def Round (c : St A S X × W) (i : Thr A) (B : Finset A) (c' : St A S X × W) : Prop :=
  i ∈ c.1.enabled ∧ Disjoint B (supp c.1) ∧
    M.withSched.Exits (turn c.1 i) c.2 B (Sum.inr c'.1) c'.2

/-- Completed turns with their availability and choice history, endpoint and bound names. -/
inductive History : St A S X × W → List (Finset (Thr A) × Thr A) →
    Finset A → St A S X × W → Prop
  | nil (c) : History c [] ∅ c
  | cons {c d e i B K xs} : Round M c i B d → History d xs K e →
      History c ((c.1.enabled, i) :: xs) (B ∪ K) e

/-- Infinitely many completed turns of the source pool. -/
def Path (c : St A S X × W) (p : ℕ → St A S X × W) (a : ℕ → Thr A) : Prop :=
  p 0 = c ∧ ∀ n, ∃ B, Round M (p n) (a n) B (p (n+1))

def FairPath (m : Mode) (c : St A S X × W) : Prop :=
  ∃ p a, Path M c p a ∧ m.fair (fun n i => i ∈ (p n).1.enabled) a

/-- A finite outcome after legal deadline choices. -/
def Exits (m : Mode) (c : St A S X × W) (B : Finset A) (x : X) (w : W) : Prop :=
  ∃ xs s, History M c xs B (s, w) ∧ Allowed m xs ∧ s.Done x

/-- Include the last, non-returning choice in the priority check. -/
def Selects (m : Mode) (c : St A S X × W) (s : St A S X) (w : W) (i : Thr A) : Prop :=
  ∃ xs B, History M c xs B (s, w) ∧ Allowed m (xs ++ [(s.enabled, i)])

def Faults (m : Mode) (c : St A S X × W) : Prop :=
  ∃ s w i, Selects M m c s w i ∧ M.withSched.Faults (turn s i) w

/-- A reachable divergent turn, independent of a schedule policy. -/
def ReachesBottom (c : St A S X × W) : Prop :=
  ∃ s w i, M.PoolReaches c.1 c.2 s w ∧ s.tree i = some ⊥

/-- Divergence of the operational handler. A turn itself can diverge
before another scheduling decision is made. -/
def Diverges (m : Mode) (c : St A S X × W) : Prop :=
  (∃ s w i, Selects M m c s w i ∧ M.withSched.Diverges (turn s i) w) ∨
    ∃ p a, Path M c p a ∧ Scheduled m (fun n => (p n).1.enabled) a

open Classical in
/-- Outcome semantics of the deadline handler. Uses the same two option
layers as Krishnaswami's `Machine.out`. Delay choice is nondeterministic. -/
noncomputable def runFair (m : Mode) (s : St A S X) (w : W) :
    Option (Set (Option (Res A (X × W)))) :=
  if Faults M m (s, w) then none
  else some {v | (∃ B x w', Exits M m (s, w) B x w' ∧ v = some (Res.mk B (x, w'))) ∨
    (Diverges M m (s, w) ∧ v = none)}

/-- A maximal execution can finish without any further completed turn. -/
def CanStop (c : St A S X × W) : Prop :=
  (∃ x, c.1.Done x) ∨ M.PoolFault c.1 c.2 ∨ M.PoolStuck c.1 c.2 ∨ ∃ i, c.1.tree i = some ⊥

end SSA.FairPools
