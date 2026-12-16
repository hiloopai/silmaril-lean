module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Thms

/-!
# The old join and detach experiment in Neel Krishnaswami's concurrent SSA

Theorem L2 describes a removed absence test. This new reconstruction
specifies the complete transition fragment used by the test. The subject
owns both handles, the observer owns nothing, and there are no locks,
stored resources or run tokens. Only the observer's finite coverage
matters. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.ContextsComparison.Historical

open Nom SepAlg Pool
open scoped ProdAlg

variable {𝔸 W F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
  {S : ActSig}

inductive Cmd (𝔸 : Type)
  | join (a : 𝔸)
  | detach (a : 𝔸)

/-- Choose detach when the flag is set, join otherwise. -/
def command (d : Bool) (a : 𝔸) : Cmd 𝔸 := if d then .detach a else .join a

/-- The subjects are also ordinary pinned thread trees. -/
noncomputable def code : List (Cmd 𝔸) → Tree (thrSigF 𝔸 F S).R Unit
  | [] => Tree.ret ()
  | .join a :: xs => joinN a (code xs)
  | .detach a :: xs => detachN a (code xs)

/-- In this fragment the handle map is the whole resource. A stopped
entry has to own the empty part and satisfy its formula. -/
structure Fits (sem : F → Set (Part 𝔸 W F)) (t : Tbl 𝔸 W F) (p : Part 𝔸 W F) : Prop where
  heap : p.1 = emp
  locks : t.lk = FMap.empty ∧ p.2.2.1 = FMap.empty
  tokens : p.2.2.2 = FMap.empty
  handles : ∀ i, p.2.1.val i = (t.th.val i).map fun e => (⟨e.1⟩ : Excl F)
  stopped : ∀ i q x, t.th.val i = some (q, .stopped x) → x = emp ∧ x ∈ sem q

/-- Can the observer reach its marked state? Its sole move is a stop
on the absent entry, leaving the table and empty part unchanged.
Subject turns use the pinned table operations. The observer never
finishes a running child. Returning from the list cannot change the table. -/
inductive Sees (sem : F → Set (Part 𝔸 W F)) (a : 𝔸) :
    Tbl 𝔸 W F → Part 𝔸 W F → List (Cmd 𝔸) → Prop
  | gone {t p xs} : Fits sem t p → t.th.val a = none → Sees sem a t p xs
  | join {t p xs b q t' p'} : Fits sem t p → TAct sem t p (.join b q) t' p' →
      Sees sem a t' p' xs → Sees sem a t p (.join b :: xs)
  | detach {t p xs b t' p'} : Fits sem t p → TAct sem t p (.detach b) t' p' →
      Sees sem a t' p' xs → Sees sem a t p (.detach b :: xs)

/-- The first child has stopped, the second is running outside the subject. -/
def table (W : Type) [NomSepAlg 𝔸 W] (q : F) (a b : 𝔸) : Tbl 𝔸 W F :=
  ⟨FMap.empty, (FMap.single b (q, .running)).insert a (q, .stopped emp)⟩

def owned (W : Type) [NomSepAlg 𝔸 W] (q : F) (a b : 𝔸) : Part 𝔸 W F :=
  (emp, (FMap.single b ⟨q⟩).insert a ⟨q⟩, emp)

end SSA.ContextsComparison.Historical
