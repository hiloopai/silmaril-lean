module

public import Silmaril.Proofs.SSA.ContextsComparison.Opaque.Path

/-! # Returning paths with an inaccessible frame -/

public section

noncomputable section

namespace SSA.ContextsComparison.Opaque.Proofs

open Nom Ref SepAlg
open scoped ProdAlg

abbrev Snap := Finset ℤ × World
abbrev SigF := thrSigF ℤ threads.Fml I.sig

inductive Base : Snap → (a : SigF.Act) → SigF.R a → Snap → Prop where
  | mk {D B : Finset ℤ} {w w' : World} {k : I.sig.Kind} {v : I.sig.Arg k} {b : I.sig.Ret k} :
      I.Mt.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
      Base (D, w) ⟨.inl k, v⟩ b (D ∪ supp w ∪ supp (b, w'), w')

abbrev Trace {X : Type} := @Path _ _ _ X Base
abbrev Has := Pool.Fill.Has I.Mt threads.sem contract ∅

local instance pieces : SepAlg Piece := (inferInstance : NomSepAlg ℤ Piece).toSepAlg

variable {X : Type} [Nominal ℤ X] {Q : Finset ℤ → Set (X × Piece)}
  {Sp : Finset ℤ → Set Piece} {p : Piece} {D : Finset ℤ}
  {Φ : Fills → threads.Tr X} {r r' : Fills}

theorem post {n} {s t : Snap} {c : threads.Tr X} {x : X} (h : Trace n s c t x) {g : World}
    (j : Join p.1 g s.2) (hc : I.Mt.SafeD threads.sem Q Sp s.1 c p) :
    s.1 ⊆ t.1 ∧ Supports (↑t.1 : Set ℤ) (Tree.ret x : threads.Tr X) ∧
    ∃ v, Join v g t.2 ∧ (x, (v, p.2)) ∈ Q t.1 := by
  induction h generalizing p with
  | ret => exact ⟨Finset.Subset.refl _, hc.supports, _, j, hc.unfold.ret _ rfl⟩
  | node st _ ih =>
    cases st with
    | mk step dis =>
      obtain ⟨v, hj, hs⟩ := (hc.unfold.base _ _ _ rfl _ _ j).2 _ _ _ step dis
      obtain ⟨le, hx, hh⟩ := ih (p := (v, p.2)) hj hs
      exact ⟨Finset.subset_union_left.trans (Finset.subset_union_left.trans le), hx, hh⟩

/-- Every legal call uses a resource disjoint from the fixed external frame. -/
theorem replay (hr : Has r) {g : World}
    (agree : ∀ i z v, v ∈ contract.pre i z → (∃ w, Join v.1 g w) → r i z = r' i z)
    (hc : Pool.Holed I.Mt threads.sem contract Φ Q Sp D p) :
    ∀ {n w t x}, Join p.1 g w → Trace n (D, w) (Φ r) t x → Trace n (D, w) (Φ r') t x := by
  induction hc with
  | tree => exact fun _ h => h
  | hole hj hm _ _ _ =>
    intro n w t x j h
    obtain ⟨v, hv, _⟩ := join_xchg hj.1 j
    dsimp only
    rwa [← agree _ _ _ hm ⟨v, hv⟩]
  | conseq _ _ _ ih => exact ih
  | fork =>
    intro n w t x j h
    dsimp only at h
    generalize he : Tree.node _ _ = c at h
    cases h with
    | ret => exact (Tree.ret_ne_node _ _ _ he.symm).elim
    | node st _ => cases st; cases congrArg ActSig.Act.kind (Tree.node_act_inj he)
  | bind _ _ _ _ hc _ ih ih' =>
    intro n w t x j h
    obtain ⟨i, k, u, z, rfl, h₁, h₂⟩ := h.split rfl
    obtain ⟨le, hz, v, hv, hm⟩ := post h₁ j (hc.safe hr (Finset.empty_subset _))
    exact (ih j h₁).bind (ih' u.1 z _ le hz hm hv h₂)
  | @loop Y A _ _ Q D p C J sC a _ hD _ hc ha hm ih =>
    intro n w t x j h
    have steps := Rounds.of_path h
    clear h
    generalize he : (D, w) = s at steps
    dsimp only
    induction steps generalizing D w p with
    | done h =>
      subst_vars
      rw [Tree.dagger_fix]
      simpa only [Nat.zero_add] using (ih D _ _ hD ha hm j h).bind
        (d := Sum.elim Tree.ret (Tree.dagger fun a => C a r')) (.ret _ _)
    | more h _ next =>
      subst_vars
      obtain ⟨le, hz, v, hv, hj⟩ := post h j ((hc D _ _ hD ha hm).safe hr (Finset.empty_subset _))
      rw [Tree.dagger_fix]
      exact (ih D _ _ hD ha hm j h).bind
        (next (hD.trans le) (Machine.supports_ret_inr.mp hz) hj hv rfl)

end SSA.ContextsComparison.Opaque.Proofs
