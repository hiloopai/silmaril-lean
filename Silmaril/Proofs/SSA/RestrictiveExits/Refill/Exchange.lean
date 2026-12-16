module

public import Silmaril.Proofs.SSA.RestrictiveExits.Refill.Cells

/-! # Disjoint primitives also commute on the snapshot stacks -/

@[expose] public section
namespace SSA.HeapTest.Refill

open Ref SSA.Std Nom SepAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
local notation "I" => model 𝔸
variable {o q : SEOp} {a : (model 𝔸).ty (sig.esrc o)} {b : (model 𝔸).ty (sig.esrc q)}
  {v w : Heap 𝔸} {e : (model 𝔸).ty ((specs 𝔸).sp o).G}

private theorem commute {B C : Finset 𝔸} {x : (I).ty (sig.etrg o)} {y : (I).ty (sig.etrg q)}
    {h g t : Heap 𝔸} (m : Record 𝔸) (f : HeapTest.act o a B h x g)
    (k : HeapTest.act q b C h y t) (n : Disjoint B C) (p : Disjoint (B ∪ C) h.dom) :
    change q b y (change o a x m) = change o a x (change q b y m) := by
  cases o <;> cases q <;> try rfl
  · exact Record.pushes _ _ _ _ _ (by rwa [f.1, k.1] at n)
  · apply Record.exchange
    rw [← f.1]
    exact (p.mono_left Finset.subset_union_left).mono_right (Finset.singleton_subset_iff.mpr k.2.1)
  · symm
    apply Record.exchange
    rw [← k.1]
    exact (p.mono_left Finset.subset_union_right).mono_right (Finset.singleton_subset_iff.mpr f.2.1)
  · exact Record.pops ..

theorem exchange {s : State 𝔸} {d : (I).ty ((specs 𝔸).sp q).G} {t g : Heap 𝔸}
    (h : s.1.Knows s.2.heap) (p : v ∈ ((specs 𝔸).sp o).pre a e) (r : w ∈ ((specs 𝔸).sp q).pre b d)
    (j : Join v w t) (l : Join t g s.2.heap) : CanSwap s (act o a) (act q b) := by
  rintro B C x y H G dis n ⟨f, u⟩ ⟨k, z⟩
  obtain ⟨W, i, m⟩ := HeapTest.exchange (s := base s) h p r j l B C x y _ _ dis n f k
  refine ⟨⟨W, change q b y s.2.log⟩, ⟨i, rfl⟩, m, ?_⟩
  dsimp at u z ⊢
  rw [z, u]
  exact commute _ f i dis (Finset.disjoint_left.mpr (fun _ a b => n _ a (known_dom h b)))

end SSA.HeapTest.Refill
