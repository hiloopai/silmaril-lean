module

public import Silmaril.SSA.RoundDisclosure.Chain.Defs
import Silmaril.SSA.RoundNames.Access.Thms

namespace SSA.Pool.RoundDisclosure.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt
open scoped Pointwise ProdAlg

variable {A F : Type} [DecidableEq A] [Infinite A] [Nominal A F]
  {sem : F → Set (Part A (Heap A) F)} {T U : Tbl A (Heap A) F}
  {r g g' : Part A (Heap A) F} {w : A} {keys : Set (Slot A)} {i : Slot A}

public theorem access_iff : Access sem w T g ↔ ∃ i r, Takes sem T g i r ∧ w ∈ supp r := by
  constructor
  · intro h
    induction h with
    | hit port act hw => exact ⟨_, _, .last port act, hw⟩
    | more port act _ ih =>
      obtain ⟨j, p, h, hw⟩ := ih
      exact ⟨j, p, .more port act h, hw⟩
  · rintro ⟨_, _, h, hw⟩
    induction h with
    | last port act => exact .hit port act hw
    | more port act _ ih => exact .more port act (ih hw)

private theorem toks {p q z : Part A (Heap A) F} (j : Join p q z) :
    supp (𝔸 := A) z.2 = supp p.2 ∪ supp q.2 :=
  prodAlg_W1 FMap.w1 (prodAlg_W1 FMap.w1 FMap.w1) _ _ _ j.2

private theorem token_support {p : Part A (Heap A) F} (h : p.1 = emp) : supp (𝔸 := A) p.2 = supp p := by
  rw [supp_prod p.1 p.2, h, NomSepAlg.supp_emp, Finset.empty_union]

private theorem hold (a : A) (cl : LCell F) :
    supp (𝔸 := A) (cell (Heap A) a cl).2 = insert a (supp cl.fml) :=
  (token_support rfl).trans (supp_cell (W := Heap A) a cl)

private theorem handle (a : A) (Q : F) :
    supp (𝔸 := A) (hdl (Heap A) a Q).2 = insert a (supp Q) :=
  (token_support rfl).trans (supp_hdl (W := Heap A) a Q)

private theorem one {port : Port} {a : A} (named : TokNamed sem) (good : T.Good sem)
    (act : TAct sem T g (port.take a r) U g') :
    supp (𝔸 := A) r.2 ⊆ supp g.2 ∧ supp (𝔸 := A) g'.2 ⊆ supp g.2 := by
  cases port with
  | thread =>
    obtain ⟨Q, _, key, here, add, _⟩ := act.join_inv
    rw [toks key, toks add, handle]
    have sub := (named.stopped good here).trans (Finset.subset_insert a _)
    exact ⟨sub.trans Finset.subset_union_right, Finset.union_subset_union_right sub⟩
  | lock =>
    obtain ⟨cl, _, _, _, key, here, flip, add, _⟩ := act.acquire_inv
    rw [toks key, toks add, toks flip, hold, hold]
    have sub := (named.free good here).trans (Finset.subset_insert a _)
    exact ⟨sub.trans Finset.subset_union_right, Finset.union_subset (Finset.Subset.refl _)
      (sub.trans Finset.subset_union_right)⟩

public theorem tokens (read : Takes sem T g i r) (named : TokNamed sem) (good : T.Good sem) :
    supp (𝔸 := A) r.2 ⊆ supp g.2 := by
  induction read with
  | last port act => exact (one named good act).1
  | more port act _ ih => exact (ih (act.good good)).trans (one named good act).2

end SSA.Pool.RoundDisclosure.Proofs
