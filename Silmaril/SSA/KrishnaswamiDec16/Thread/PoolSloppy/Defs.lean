module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeFin.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolBridgeTEq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppy.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The pool with exchanges

For the infinite clauses of (P7) a thread at a thread node may exchange its tree for one that is
`≈_T` to it, before its step.  A run of the pool with exchanges is then turned into a run of the
pool, one exchange at a time.

* `Sys.mark`: a system with its steps as moves, marked at the states of `F`; a state at `⊥` has a
  move to itself.  `Sys.mark_inf_cases`: an infinite run of it is an infinite run of the system,
  or comes to a state of `F` at which the system diverges.
* `KMap`: for each thread, the names that it may use in an exchange.  A step of the thread adds
  the names that the step makes.
* `Chain`, `Exch`: an exchange of the tree of a thread at a thread node, along a chain of `≈_T`,
  for a tree that is safe knowing the names of the thread.
* `Env.ghost`: the environment `E` with a budget and the names of the threads.  The budget is the
  number of steps at thread nodes that are left before the next marked move of `E`, if it is
  bounded.
* `gsys`: the pool with exchanges beside `E`.  It has moves only: a step of a thread, after an
  exchange, marked at the states of `F`; a move of a thread at `⊥`; and a move of `E`.
* `mark_le_gsys`: a run of the pool is a run of the pool with exchanges.
* `GInv`, `GInv.move`: the names of a state are known and its pool is good; a move keeps this.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-! ## A system with its steps as moves -/

namespace Sys

variable {St : Type*}

/-- The system `S` with its steps as moves, which may be marked at the states of `F`.  A state at
`⊥` has a move to itself, which may be marked at the states of `F`. -/
def mark (S : Sys St) (F : St → Prop) : Sys St where
  step _ _ := False
  move s acc s' := S.move s acc s' ∨ (S.step s s' ∧ (acc = true → F s)) ∨
    (S.bot s ∧ s' = s ∧ (acc = true → F s))
  bot _ := False

end Sys

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-! ## The names of the threads -/

/-- A finite set of names, as a nominal set. -/
structure NSet (𝔸 : Type u) where
  /-- the names -/
  val : Finset 𝔸

omit [Infinite 𝔸] in
instance : Nominal 𝔸 (NSet 𝔸) where
  smul π s := ⟨s.val.map π.toEmbedding⟩
  one_smul _ := congrArg NSet.mk (FinPerm.map_eq_of_fixes fun _ _ => rfl)
  mul_smul π ρ s := congrArg NSet.mk (map_mul_perm π ρ s.val)
  exists_supports s := ⟨s.val, fun _ hπ =>
    congrArg NSet.mk (FinPerm.map_eq_of_fixes fun a ha => hπ a (Finset.mem_coe.2 ha))⟩

/-- For each thread, the names that it may use in an exchange. -/
abbrev KMap (𝔸 : Type u) [DecidableEq 𝔸] := FMap 𝔸 (NSet 𝔸)

namespace KMap

variable {K : KMap 𝔸} {t s : 𝔸} {B : Finset 𝔸}

/-- The names of the thread `t`: none, if the map has no entry. -/
def get (K : KMap 𝔸) (t : 𝔸) : Finset 𝔸 :=
  match K.val t with
  | some s => s.val
  | none => ∅

/-- The map with the names `B` added to those of `t`. -/
def add (K : KMap 𝔸) (t : 𝔸) (B : Finset 𝔸) : KMap 𝔸 := K.insert t ⟨K.get t ∪ B⟩

end KMap

/-! ## Exchanges -/

/-- The tree is at a thread node. -/
def IsThr (c : Tree (thrSigF 𝔸 Fml S).R X) : Prop :=
  ∃ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
    (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X),
    c = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

/-- A chain of `≈_T`, at the part `p`, between trees at thread nodes that the names `Ks`
support.  The names known in each link are any. -/
inductive Chain (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (Ks : Finset 𝔸) (p : Part 𝔸 W Fml) :
    Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop
  | refl (c : Tree (thrSigF 𝔸 Fml S).R X) : Chain Sp Ks p c c
  | cons {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} {I : Finset 𝔸} :
      M.TEqRev sem (fun _ => Set.univ) Sp I c c' p → IsThr c' → Supports (↑Ks : Set 𝔸) c' →
      Chain Sp Ks p c' c'' → Chain Sp Ks p c c''

/-- An exchange for the thread `t`: none, or its tree at a thread node for the tree at the end of
a chain, which is safe with the part of `t`, knowing the names of `t`. -/
inductive Exch (K : KMap 𝔸) (t : 𝔸) (σ : Cfg 𝔸 S W Fml X) : Cfg 𝔸 S W Fml X → Prop
  | same : Exch K t σ σ
  | swap {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} :
      σ.pool.val t = some (c, p) → IsThr c → Chain M sem (σ.stopPost sem t) (K.get t) p c c' →
      M.SafeDRev sem (fun _ => Set.univ) (σ.stopPost sem t) (K.get t) c' p →
      Exch K t σ (σ.setThr t c' p)

variable {M sem}

/-! ## The budget -/

/-- The thread `t` is at a thread node. -/
def AtThr (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) : Prop :=
  ∃ (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml), σ.pool.val t = some (c, p) ∧ IsThr c

/-- A step and the budget: a step that costs takes one from a bounded budget. -/
inductive BudStep (cost : Prop) : Option ℕ → Option ℕ → Prop
  | free {b : Option ℕ} : ¬ cost → BudStep cost b b
  | unb : BudStep cost none none
  | dec {k : ℕ} : cost → BudStep cost (some (k + 1)) (some k)

/-! ## The environment with a budget and the names of the threads -/

/-- The environment `E` with a budget and the names of the threads.  A marked move makes the
budget unbounded. -/
def Env.ghost (E : Env 𝔸 W Fml X) : Env 𝔸 W Fml X where
  Q := Option ℕ × KMap 𝔸 × E.Q
  part x := E.part x.2.2
  move x B N l acc x' := E.move x.2.2 B N l acc x'.2.2 ∧ x'.2.1 = x.2.1 ∧
    x'.1 = if acc = true then none else x.1

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The permutations act on the states of `E.ghost`, and keep the budget. -/
instance Env.ghostAction (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] :
    MulAction (FinPerm 𝔸) E.ghost.Q where
  smul π x := (x.1, π • x.2.1, π • x.2.2)
  one_smul x := Prod.ext rfl (Prod.ext (one_smul _ x.2.1) (one_smul _ x.2.2))
  mul_smul π ρ x := Prod.ext rfl (Prod.ext (mul_smul π ρ x.2.1) (mul_smul π ρ x.2.2))

/-! ## The pool with exchanges -/

variable (M sem) in
/-- A step of a thread of the pool with exchanges, as a move: the thread exchanges its tree, or
not, and steps.  The names that the step makes are added to those of the thread.  At a state of
`E` in `F` the move may be marked; at another state a step at a thread node takes one from the
budget.  A thread at `⊥` has a move to the same state. -/
inductive GThr (E : Env 𝔸 W Fml X) (F : E.Q → Prop) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q → Bool →
      Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q → Prop
  | mk {D : Finset 𝔸} {σ σ₀ σ' : Cfg 𝔸 S W Fml X} {b b' : Option ℕ} {K : KMap 𝔸} {q : E.Q}
      {t : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml} {acc : Bool} :
      Exch M sem K t σ σ₀ → FitsAt sem σ₀ (E.part q) z → Step M sem σ₀ (E.part q) t B N σ' →
      Disjoint B (D ∪ supp z.1) → BudStep (AtThr σ t ∧ ¬ F q) b b' → (acc = true → F q) →
      GThr E F (D, σ, (b, K, q)) acc (D ∪ N ∪ supp z.1, σ', (b', K.add t B, q))
  | bot {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {x : E.ghost.Q} {t : 𝔸} {p : Part 𝔸 W Fml}
      {acc : Bool} :
      σ.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p) → (acc = true → F x.2.2) →
      GThr E F (D, σ, x) acc (D, σ, x)

variable (M sem) in
/-- **The pool with exchanges beside `E`.**  It has moves only: the steps of the threads, each
after an exchange, and the moves of `E`. -/
def gsys (E : Env 𝔸 W Fml X) (F : E.Q → Prop) :
    Sys (Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q) where
  step _ _ := False
  move u acc u' := GThr M sem E F u acc u' ∨ (sys M sem E.ghost).move u acc u'
  bot _ := False

/-! ## The names and the safety of a state -/

variable (M sem) in
/-- The names of a state of the pool with exchanges are known, and its pool is good. -/
structure GInv (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q]
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q) : Prop where
  /-- `E` has names, which are known -/
  env : E.Named u.1
  /-- the names are known -/
  known : Known E.ghost u.1 u.2.1 u.2.2
  /-- the pool is good -/
  good : GoodRev M sem u.1 u.2.1 (E.part u.2.2.2.2)

end Pool

end SSA
