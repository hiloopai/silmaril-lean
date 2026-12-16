module

public import Silmaril.SSA.TypedCompleteness.Thms

/-!
# C2 on existing heap cells

New definitions over Neel Krishnaswami's *ssa-v2*, §6.4 of
`notes/lab-assertions.md`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.TypedCompleteness.Existing

open Ref SSA.Std SepAlg
open Silmaril.SSA.AssertionCompleteness (realize fragment)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {p : sig.CTy}

/-- Finite control, with read, write and free. Check internal label bodies too. -/
def existing (t : LTm sig Γ l p) : Prop :=
  fragment False (fun f => f ≠ SEOp.ch ∧ f ≠ SEOp.alloc) t

/-- Syntactic bound on the number of action nodes traversed. At a stoup
let execution passes first through the body and then through the label. -/
def visits : {Γ : Ctx sig} → {l : sig.LTy} → {p : sig.CTy} → LTm sig Γ l p → ℕ
  | _, _, _, .stoup | _, _, _, .top | _, _, _, .abort _ => 0
  | _, _, _, .fst t | _, _, _, .snd t | _, _, _, .app t _ => visits t
  | _, _, _, .lam r | _, _, _, .let_ _ r | _, _, _, .letpair _ r => visits r
  | _, _, _, .pair s t | _, _, _, .case _ s t => max (visits s) (visits t)
  | _, _, _, .slet s t => visits s + visits t
  | _, _, _, .op _ _ r => visits r + 1
  | _, _, _, .fix _ _ => 0

/-- A successful unframed exit, with no private names, satisfying the post. -/
def Returns (L : LTyR (model N) Γ l) (γ : (model N).env Γ)
    (c : (model N).T ((model N).lab l)) (w : Heap N) : Prop :=
  ∃ a u, (model N).M.Exits c w ∅ a u ∧ u ∈ L.at γ a

/-- Removing any frame that avoids these addresses preserves the
concrete result and removes that very frame from the output. -/
def Replays {X : Type} [Nom.Nominal N X] (c : (model N).T X) (w : Heap N)
    (D : Finset N) (a : X) (u : Heap N) : Prop :=
  ∀ h g, Join h g w → Disjoint D g.dom → ∃ q, (model N).M.Exits c h ∅ a q ∧ Join q g u

/-- Existence of one common concrete exit on each owned input, with that
exit's postcondition. No requirement is made on any other run or frame. -/
def Common (L : LTyR (model N) Γ l) (r s : Reg sig Γ l) (P : Assn (model N) Γ) : Prop :=
  ∀ γ w, w ∈ P.sat γ → ∃ a u, (model N).M.Exits ((realize (model N) r).den γ) w ∅ a u ∧
    (model N).M.Exits ((realize (model N) s).den γ) w ∅ a u ∧ u ∈ L.at γ a

end SSA.TypedCompleteness.Existing
