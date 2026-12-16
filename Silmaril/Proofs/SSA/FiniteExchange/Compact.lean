module

public import Silmaril.Proofs.SSA.FiniteExchange.Observations
public import Silmaril.SSA.FiniteExchange.Defs
import Mathlib.Data.Finset.Lattice.Fold

/-! Compactness for finitely many nominal outcomes, without bounding fresh representatives. -/

@[expose] public section
namespace SSA.FiniteExchange

open Nom Machine SepAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {D B : Finset 𝔸} {w v : W} {c d : Tree S.R X} {a : S.Act} {f : S.R a → Tree S.R X}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem node_fun (s : Supports (↑D : Set 𝔸) (Tree.node a f)) : FunSupports (↑D : Set 𝔸) f := by
  intro π h x
  have j := Tree.supports_node_act s π h
  have i := Tree.smul_sub π (Tree.node a f) a x
  cases a with
  | mk k v =>
    have q : π • v = v := eq_of_heq (ActSig.Act.mk.inj j).2
    rw [s π h] at i
    change π • (Tree.node _ f).sub _ _ = (Tree.node _ f).sub ⟨k, π • v⟩ _ at i
    have r := congrArg (fun v' : S.Arg k => (Tree.node (R := S.R) ⟨k, v⟩ f).sub ⟨k, v'⟩ (π • x)) q
    simpa only [Tree.node_sub] using i.trans r

theorem FiniteAt.step (h : FiniteAt M c w) (i : M.Step c w B d v) : FiniteAt M d v :=
  fun a f u O j => h a f u O (.step i j)

theorem shorter (e : M.Equivariant) (s : Supports (↑D : Set 𝔸) c) {n m : ℕ}
    (h : n ≤ m) (j : M.Diverges (cut m c) w) : M.Diverges (cut n c) w := by
  induction n generalizing c w D m with
  | zero => exact M.diverges_bot
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, f, rfl⟩
      · rw [cut_bot]; exact M.diverges_bot
      · rw [cut_ret] at j ⊢; exact j
      have t := cut_support s (m + 1)
      rw [cut_node] at j t
      obtain ⟨_, _, _, p, k⟩ := (div_node e t).mp j
      obtain ⟨_, u⟩ := (p.step s).fs s
      exact (ih u (Nat.le_of_succ_le_succ h) k).step (step_cut (p.step s) n)

private theorem choose_all {A : Type} {O : Set A} (fin : O.Finite) {p : ℕ → A → Prop}
    (down : ∀ {n m a}, n ≤ m → p m a → p n a) (h : ∀ n, ∃ a ∈ O, p n a) :
    ∃ a ∈ O, ∀ n, p n a := by
  classical
  by_contra! no
  have b : ∀ a, ∃ n, a ∈ O → ¬ p n a := by
    intro a
    by_cases j : a ∈ O
    · obtain ⟨n, k⟩ := no a j; exact ⟨n, fun _ => k⟩
    · exact ⟨0, fun i => (j i).elim⟩
  choose k l using b
  obtain ⟨a, i, j⟩ := h (fin.toFinset.sup k)
  exact l a i (down (Finset.le_sup (fin.mem_toFinset.mpr i)) j)

theorem div_real (e : M.Equivariant) (s : Supports (↑D : Set 𝔸) c) (t : FiniteAt M c w)
    (j : ∀ n, M.Diverges (cut n c) w) : M.Diverges c w := by
  refine ⟨fun c w => ∃ D : Finset 𝔸, Supports (↑D : Set 𝔸) c ∧ FiniteAt M c w ∧
    ∀ n, M.Diverges (cut n c) w, ⟨D, s, t, j⟩, ?_⟩
  rintro c w ⟨D, s, t, j⟩
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, f, rfl⟩
  · exact .inl rfl
  · have k := j 1
    rw [cut_ret] at k
    exact (M.not_diverges_ret k).elim
  right
  have g (n) : ∃ B x v, Branch M a w D B x v ∧ M.Diverges (cut n (f x)) v := by
    have u := cut_support s (n + 1)
    have i := j (n + 1)
    rw [cut_node] at u i
    exact (div_node e u).mp i
  obtain ⟨_, _, _, ⟨O, i, _⟩, _⟩ := g 0
  let p := fun n o => ∃ B x v, Branch M a w D B x v ∧ Res.mk B (x, v) = o ∧ M.Diverges (cut n (f x)) v
  have all : ∀ n, ∃ o ∈ O, p n o := by
    intro n
    obtain ⟨B, x, v, b, k⟩ := g n
    obtain ⟨_, l, m, q⟩ := b
    exact ⟨_, Option.some.inj (l.symm.trans i) ▸ m, B, x, v, ⟨_, l, m, q⟩, rfl, k⟩
  obtain ⟨o, _, z⟩ := choose_all (t _ _ _ _ (.refl ..) i) (p := p) (by
    rintro n m a h ⟨B, x, v, b, r, k⟩
    obtain ⟨_, u⟩ := (b.step s).fs s
    exact ⟨B, x, v, b, r, shorter e u h k⟩) all
  obtain ⟨B, x, v, b, r, _⟩ := z 0
  obtain ⟨U, u⟩ := (b.step s).fs s
  refine ⟨_, _, _, b.step s, U, u, t.step (b.step s), fun n => ?_⟩
  obtain ⟨C, y, v', b', r', k⟩ := z n
  have f' : FunSupports (↑D : Set 𝔸) (fun x => cut n (f x)) := by
    intro π h x; rw [cut_smul, node_fun s π h]
  exact k.transport e f' (r'.trans r.symm) b'.choose_spec.2.2.2.2 b.choose_spec.2.2.2.2

end SSA.FiniteExchange
