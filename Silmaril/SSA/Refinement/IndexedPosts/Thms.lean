module

public import Silmaril.SSA.Refinement.IndexedPosts.Defs
public import Silmaril.SSA.Refinement.Outbox.N5
public import Silmaril.SSA.Refinement.Observations.Examples.Thms
import Silmaril.Proofs.SSA.Refinement.IndexedPosts

/-! Knowledge-indexed posts in Neel Krishnaswami's *ssa-v2*,
concurrent/invariant-safety.md §4, (H2) and (H3).
The last test also includes the joint stuck observation. -/

public section
namespace SSA.Refinement.IndexedPosts

open Nom SepAlg Pool Machine
open scoped ProdAlg
universe u

section General
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q Q' : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}
  {D : Finset A} {c : Tree (thrSigF A F S).R X} {p : Part A W F}

/-- Change the return post on supersets of the initial names only.
At a fork the child's own posts are unchanged. -/
theorem above (hs : M.SafeDRev sem Q Sp D c p)
    (hQ : ∀ d, D ⊆ d → Q d ⊆ Q' d) : M.SafeDRev sem Q' Sp D c p :=
  Proofs.above hs hQ

/-- A fresh child contributes a known name to the parent's continuation,
even when the handle is later consumed. -/
theorem fork_count {P R : F}
    {κ : (thrSigF A F S).R ⟨.inr .fork, (P, R)⟩ → Tree (thrSigF A F S).R X}
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .fork, (P, R)⟩ κ) p) :
    M.SafeDRev sem (atLeast (D.card + 1)) Sp D (Tree.node ⟨.inr .fork, (P, R)⟩ κ) p :=
  Proofs.fork_count hs

/-- A fresh lock also contributes a name, independent of its lifetime. -/
theorem lock_count {R : F}
    {κ : (thrSigF A F S).R ⟨.inr .newlock, R⟩ → Tree (thrSigF A F S).R X}
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .newlock, R⟩ κ) p) :
    M.SafeDRev sem (atLeast (D.card + 1)) Sp D (Tree.node ⟨.inr .newlock, R⟩ κ) p :=
  Proofs.lock_count hs

omit [∀ k, Nominal A (S.Arg k)] in
/-- If an admissible start already knows the whole heap's names,
the immediate return puts a result in the outbox at exactly that index. -/
theorem ret_at {x : X} (h : Outbox.Returns M sem Q Sp D (Tree.ret x) p)
    {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {D₀ : Finset A}
    {q : E.Q} {t : A} {T : Tbl A W F} {o : Option F} {z : Part A W F}
    (hd : D ⊆ D₀) (start : Start E D₀ T t p o q) (stop : StopOk sem Sp o)
    (hf : FitsAt sem (Cfg.one T t (Tree.ret x : Tree (thrSigF A F S).R X) p o) (E.part q) z)
    (hw : supp (𝔸 := A) z.1 ⊆ D₀) : (x, p) ∈ Q D₀ :=
  Proofs.ret_at h hd start stop hf hw

end General

/-- Counting names is monotone. -/
theorem atLeast_mono {A Y : Type u} {n : ℕ} :
    Monotone (atLeast (A := A) (Y := Y) n) :=
  Proofs.atLeast_mono

/-- Renaming both the known names and the result preserves the test. -/
theorem count_rename {A Y : Type u} [SMul (FinPerm A) Y]
    (π : FinPerm A) (n : ℕ) (D : Finset A) (x : Y) :
    π • x ∈ atLeast n (D.map π.toEmbedding) ↔ x ∈ atLeast n D :=
  Proofs.count_rename π n D x

section Posts
variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X] {D : Finset A}
  {Q : Finset A → Set (X × Part A W F)}

/-- For a monotone post the independence test in H3 only needs
to compare each set of known names with the smallest visible set. -/
theorem independent_iff (hm : Monotone Q) :
    Outbox.Independent D Q ↔
      ∀ K z, D ∪ supp z ⊆ K → z ∈ Q K → z ∈ Q (D ∪ supp z) :=
  ⟨fun h K z hz => h K _ z hz (Finset.Subset.refl _),
    fun h K _ z hk hl hz => hm hl (h K z hk hz)⟩

/-- A lower bound on the number of names is independent exactly when
the initial names and each result's support already meet the bound. -/
theorem atLeast_independent_iff {n : ℕ} :
    Outbox.Independent D (atLeast (Y := X × Part A W F) n) ↔
      ∀ z : X × Part A W F, n ≤ (D ∪ supp z).card :=
  Proofs.atLeast_independent_iff

end Posts

section Heap
open Outbox.N5

local notation "sem" => Std.Fml.sem

variable {A : Type} [DecidableEq A] [Infinite A] {l : A} {D : Finset A}
  {Q : Finset A → Set (PUnit.{1} × Resources A)}

/-- With no environment moves the immediate return learns no new
names. The start can already know any superset of the original ones. -/
theorem ret_requires (hl : l ∈ D)
    (h : Outbox.Returns (Std.modelD16 A).Mt sem Q (fun _ => ∅) D (Tree.ret .unit) (part l (.num 0))) :
    ∀ D₀, D ⊆ D₀ → (.unit, part l (.num 0)) ∈ Q D₀ :=
  Proofs.ret_requires hl h

/-- Literal (H2) fails even on a return if the post can reject
a larger initial reservation. -/
theorem fixed_count (hl : l ∈ D) :
    let Q := fun (d : Finset A) => {_x : PUnit.{1} × Resources A | d.card = D.card}
    (Std.modelD16 A).Mt.SafeDRev sem Q (fun _ => ∅) D (Tree.ret .unit) (part l (.num 0)) ∧
      ¬ Outbox.Returns (Std.modelD16 A).Mt sem Q (fun _ => ∅) D (Tree.ret .unit) (part l (.num 0)) :=
  Proofs.fixed_count hl

/-- Even the full run guarantee on N5 does not transfer the return
clause of (H3) for a monotone post. The fork
must introduce an extra name even when its handle is consumed. The
observationally equal immediate return can stay at the initial count. -/
theorem hidden_count (hl : l ∈ D) :
    let M := (Std.modelD16 A).Mt
    let Q := atLeast (D.card + 1)
    EquivSRev M sem (fun _ => ∅) D (Tree.ret .unit) (wide l) (part l (.num 0)) ∧
      M.SafeDRev sem Q (fun _ => ∅) D (wide l) (part l (.num 0)) ∧
      Outbox.Valid M sem Q (fun _ => ∅) D (wide l) (part l (.num 0)) ∧
      ¬ Outbox.Returns M sem Q (fun _ => ∅) D (Tree.ret .unit) (part l (.num 0)) :=
  Proofs.hidden_count hl

/-- Any run validity satisfying the outbox clause and (H2) for this
monotone post must fail (H3), even on these two equivalent programs.
This statement leaves the fault and stop clauses entirely open. -/
theorem incompatible (hl : l ∈ D) (R : Code A → Prop)
    (out : ∀ c, R c → Outbox.Returns (Std.modelD16 A).Mt sem (atLeast (D.card + 1))
      (fun _ => ∅) D c (part l (.num 0)))
    (includeSafe : ∀ c, (Std.modelD16 A).Mt.SafeDRev sem (atLeast (D.card + 1))
      (fun _ => ∅) D c (part l (.num 0)) → R c) :
    ¬ (∀ c c', LeSRev (Std.modelD16 A).Mt sem (fun _ => ∅) D c c' (part l (.num 0)) →
      R c' → R c) :=
  Proofs.incompatible hl R out includeSafe

end Heap

section Temporary
open Observations Observations.Examples Machine.DetCounter

/-- Even adding the joint stuck observation cannot recover hidden names.
Creating and destroying a private lock agrees with return in both
directions, yet the known set at its return has at least three names. -/
theorem stuck_count :
    let D : Finset ℕ := {0, 1}
    let r : Program := Tree.ret PUnit.unit
    Order (mach ℕ) sem {dead} (fun _ => ∅) D r temporary owned ∧
      Order (mach ℕ) sem {dead} (fun _ => ∅) D temporary r owned ∧
      (mach ℕ).SafeDRev sem (atLeast 3) (fun _ => ∅) D temporary owned ∧
      Outbox.Valid (mach ℕ) sem (atLeast 3) (fun _ => ∅) D temporary owned ∧
      ¬ Outbox.Returns (mach ℕ) sem (atLeast 3) (fun _ => ∅) D r owned :=
  Proofs.stuck_count

end Temporary

end SSA.Refinement.IndexedPosts
