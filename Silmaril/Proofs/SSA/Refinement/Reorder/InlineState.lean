module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkJoin.Thms
public import Silmaril.Proofs.SSA.Refinement.Reorder.Ready

/-! Adapted from Neel Krishnaswami’s SC `PoolLawForkJoin`. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Reorder.Proofs.Inline

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable {Z : Type u} {t a : 𝔸} {Q : Fml} {x : Tree (thrSigF 𝔸 Fml S).R Z}
  {r : Tree (thrSigF 𝔸 Fml S).R X} {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ →
    Tree (thrSigF 𝔸 Fml S).R X}
  {σ τ : Cfg 𝔸 S W Fml X} {pp pp' px ps : Part 𝔸 W Fml}

variable [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {q : E.Q}
  {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

/-- Give the serial side the extra known id. Both directions now take
one step for one step until the body returns. -/
inductive Aligned (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (Q : Fml)
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    (Z : Type u) (r : Tree (thrSigF 𝔸 Fml S).R X) (returned : Prop) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  | mk {D σ τ q a pp pp' px ps : _} {x : Tree (thrSigF 𝔸 Fml S).R Z} :
      a ∈ D → FJMid a t Q κs r pp pp' x px ps σ τ → Tree.ChildStops x →
      Ready M sem E t (D, σ, q) → Ready M sem E t (D, τ, q) → Fits sem τ (E.part q) →
      (returned ↔ ∃ b, x = Tree.ret b) → Aligned M sem E t Q κs Z r returned (D, σ, q) (D, τ, q)

local notation "Pair" => Aligned M sem E t Q κs Z r

theorem split_return (id : a ∈ D) (h : FJMid a t Q κs r pp pp' x px ps σ τ)
    (children : Tree.ChildStops x) (l : Ready M sem E t (D, σ, q))
    (v : Ready M sem E t (D, τ, q)) (fit : Fits sem τ (E.part q)) :
    Pair False (D, σ, q) (D, τ, q) ∨ Pair True (D, σ, q) (D, τ, q) := by
  by_cases ret : ∃ b, x = Tree.ret b
  · exact .inr (.mk id h children l v fit (iff_of_true trivial ret))
  · exact .inl (.mk id h children l v fit (iff_of_false (fun e => e) ret))

theorem no_stop (h : FJMid a t Q κs r pp pp' x px ps σ τ) (l : Ready M sem E t (D, σ, q)) :
    ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ := by
  intro κ eq
  have ent := h.thr_s
  rw [eq, Tree.bind_node] at ent
  exact l.noStop _ (.refl _) _ _ ent

theorem atBot (rel : Pair False u v) : (sys M sem E).bot u ↔ (sys M sem E).bot v := by
  cases rel with
  | @mk D σ τ q a pp pp' px ps x _ h _ _ _ _ nr =>
    have eq : (x.bind fun _ => r) = ⊥ ↔ (x.bind fun _ => stopN κs) = ⊥ := by
      rcases Tree.cases x with rfl | ⟨b, rfl⟩ | ⟨α, κ, rfl⟩
      · rw [Tree.bot_bind, Tree.bot_bind]
      · exact (nr.mpr ⟨b, rfl⟩).elim
      · rw [Tree.bind_node, Tree.bind_node]
        exact iff_of_false (Ne.symm (Tree.bot_ne_node _ _)) (Ne.symm (Tree.bot_ne_node _ _))
    constructor
    · rintro ⟨i, p, ent⟩
      by_cases it : i = t
      · rw [it, h.thr_s] at ent
        exact ⟨a, px, by rw [h.thr_a, eq.mp (Prod.mk.inj (Option.some.inj ent)).1]⟩
      have ia : i ≠ a := fun e => by rw [e, h.fj.no_a] at ent; cases ent
      exact ⟨i, p, (h.fj.thr i it ia).trans ent⟩
    · rintro ⟨i, p, ent⟩
      by_cases ia : i = a
      · rw [ia, h.thr_a] at ent
        exact ⟨t, ps, by rw [h.thr_s, eq.mpr (Prod.mk.inj (Option.some.inj ent)).1]⟩
      have it : i ≠ t := fun e => by
        rw [e, h.thr_t] at ent
        exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj ent)).1.symm
      exact ⟨i, p, (h.fj.thr i it ia).symm.trans ent⟩

end SSA.Refinement.Reorder.Proofs.Inline
