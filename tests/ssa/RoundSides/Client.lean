module

public import Silmaril.SSA.RoundSides.Thms

/-! Clients of the independent proofs of Neel Krishnaswami's round conditions. -/

public section

namespace SSA.Pool.RoundSides.Client

open Nom
open scoped Pointwise ProdAlg

universe u

section Generic

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Env A W F X} [MulAction (FinPerm A) E.Q]
  {D ids : Finset A} {σ : Cfg A S W F X} {q : E.Q} {s : State S E}
  {es : List (Event A W F X × State S E)}

/-- Before a selected return the observer cannot have acquired a selected key. -/
theorem observer_before_return (hW : NomSepAlg.W1 A W) (named : TokNamed sem)
    (known : Known E D σ q) (sub : ids ⊆ D) (path : Path M sem E (D, σ, q) es s)
    (guard : Admissible sem true (Sides.start ids) (D, σ, q) es) :
    Disjoint (keys (E.part s.2.2)) (track (Sides.start ids) es).inside :=
  observer_keys (SC.Pool.RoundSides.symmetric hW named (init known sub) path guard).2.separated

/-- With equivariance, fixed keys and safe receipts, descendants and their
separate run tokens continue to exclude fresh outside keys. -/
theorem selected_after_receipts (hW : NomSepAlg.W1 A W) (fixed : FixedKeys sem)
    (equiv : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (known : Known E D σ q) (sub : ids ⊆ D) (path : Path M sem E (D, σ, q) es s)
    (guard : Admissible sem false (Sides.start ids) (D, σ, q) es)
    {b c p} (hb : b ∈ (track (Sides.start ids) es).ids) (hit : s.2.1.pool.val b = some (c, p)) :
    Disjoint (keys p ∪ keys (s.2.1.tokPart b)) (track (Sides.start ids) es).outside :=
  selected_keys (one_way hW fixed equiv (initial known sub) path guard).2.separated hb hit

end Generic

section Heap
open Designated.SC.Std

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X] {S : ActSig}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] {M : Machine A S (Heap A)}
  {E : Env A (Heap A) (Std.Fml A) X} [MulAction (FinPerm A) E.Q]
  {D₀ D : Finset A} {T : Tbl A (Heap A) (Std.Fml A)} {a : A} {q : E.Q}
  {c : Tree (thrSigF A (Std.Fml A) S).R X} {p : Part A (Heap A) (Std.Fml A)} {o : Option (Std.Fml A)}
  {Post : Finset A → Set (X × Part A (Heap A) (Std.Fml A))}
  {Sp : Finset A → Set (Part A (Heap A) (Std.Fml A))}

/-- Even without a receipt premise, every accessible free lock keeps a
payload with no outside key. The conclusion concerns the actual recorded path. -/
theorem accessible_lock (valid : ValidRuns M (thr A).sem Post Sp D₀ c p)
    (sub : D₀ ⊆ D) (st : Start E D T a p o q) (stop : StopOk (thr A).sem Sp o)
    (fit : Fits (thr A).sem (Cfg.one T a c p o) (E.part q))
    {es t} (path : Path M (thr A).sem E (D, Cfg.one T a c p o, q) es t)
    {b Q r} (hit : t.2.1.lk.val b = some (Q, .free r)) (hb : b ∉ (track (Sides.start {a}) es).outside) :
    Disjoint (keys r) (track (Sides.start {a}) es).outside := by
  have inv := SC.Pool.RoundSides.standard_round valid sub st stop fit path
  exact (inv.separated.table.lock _ _ _ hit).no_outside hb

end Heap

open Transfer

/-- A fitting, supported start and (F⁺) do not alone imply unrestricted (X-one). -/
theorem unguarded_fails :
    FixedKeys (Designated.SC.Std.thr Nat).sem ∧
    Known (script.test cut) cut start (script.atPos cut 0) ∧ Fits Std.Fml.sem start (script.frame 0) ∧
    ∃ es t, Path machine Std.Fml.sem (script.test cut) (cut, start, script.atPos cut 0) es t ∧
      ¬ Invariant Std.Fml.sem (script.test cut) cut false (track (Sides.start {0}) es) t := by
  obtain ⟨es, t, path, sides, live, key⟩ := SC.Pool.RoundSides.Transfer.transfer
  refine ⟨standard_fixedKeys Nat, Transfer.known, fits, es, t, path, ?_⟩
  rw [sides]
  intro h
  have no := selected_keys h.separated (t := 0) (by decide) live
  exact Finset.disjoint_left.mp no (Finset.mem_union_left _ key) (by decide)

end SSA.Pool.RoundSides.Client
