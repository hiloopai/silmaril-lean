module

public import Silmaril.Proofs.SSA.FiniteExchange.Exchange

/-! Pass from finite observations to the full, divergence-sensitive outcome. -/

@[expose] public section
namespace SSA.FiniteExchange

open Nom Machine SepAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {D U : Finset 𝔸} {c d : Tree S.R X} {w : W}

private theorem faults_of_cuts (e : M.Equivariant) (s : Supports (↑D : Set 𝔸) d)
    (q : ∀ n, M.out (cut n c) w = M.out (cut n d) w) (j : M.Faults c w) : M.Faults d w := by
  obtain ⟨n, i⟩ := fault_cut j
  exact fault_real e s n ((out_eq_iff.mp (q n)).1.mp i)

private theorem exits_of_cuts (e : M.Equivariant) (s : Supports (↑D : Set 𝔸) c)
    (t : Supports (↑U : Set 𝔸) d) (q : ∀ n, M.out (cut n c) w = M.out (cut n d) w)
    (j : ¬ M.Faults c w) {o} (k : M.ExitsTo c w o) : M.ExitsTo d w o := by
  obtain ⟨B, x, v, l, r⟩ := k
  obtain ⟨n, i⟩ := exit_cut l
  exact exit_real e t n (((out_eq_iff.mp (q n)).2 (j ∘ fault_real e s n)).1 o |>.mp ⟨B, x, v, i, r⟩)

private theorem limit (e : M.Equivariant) (s : Supports (↑D : Set 𝔸) c)
    (t : Supports (↑U : Set 𝔸) d) (q : ∀ n, M.out (cut n c) w = M.out (cut n d) w)
    (h : (¬ M.Diverges c w ∧ ¬ M.Diverges d w) ∨ (FiniteAt M c w ∧ FiniteAt M d w)) :
    M.out c w = M.out d w := by
  have q' := fun n => (q n).symm
  rw [out_eq_iff]
  refine ⟨⟨faults_of_cuts e t q, faults_of_cuts e s q'⟩, fun j => ?_⟩
  refine ⟨fun _ => ⟨exits_of_cuts e s t q j, exits_of_cuts e t s q' (j ∘ faults_of_cuts e s q')⟩, ?_⟩
  rcases h with ⟨u, v⟩ | ⟨u, v⟩
  · exact iff_of_false u v
  have a := fun n => ((out_eq_iff.mp (q n)).2 (j ∘ fault_real e s n)).2
  exact ⟨fun b => div_real e t v fun n => (a n).mp (div_cut n b),
    fun b => div_real e s u fun n => (a n).mpr (div_cut n b)⟩

variable {R : Tree S.R X → Tree S.R Y → W → Prop} {u : Tree S.R X} {v : Tree S.R Y}

theorem Proofs.exchange (e : M.Equivariant) (i : M.NoInvent) (g : Guard M R) (a : R u v w)
    (h : (¬ M.Diverges (order u v Prod.mk) w ∧ ¬ M.Diverges (order v u (fun y x => (x, y))) w) ∨
      (FiniteAt M (order u v Prod.mk) w ∧ FiniteAt M (order v u (fun y x => (x, y))) w))
    {k : X × Y → Tree S.R Z} (t : FunSupports (↑D : Set 𝔸) k) :
    M.out (u.bind fun x => v.bind fun y => k (x, y)) w =
      M.out (v.bind fun y => u.bind fun x => k (x, y)) w := by
  have m : Equi 𝔸 (Prod.mk : X → Y → X × Y) := fun _ _ _ => rfl
  have n : Equi 𝔸 (fun (y : Y) (x : X) => (x, y)) := fun _ _ _ => rfl
  obtain ⟨_, l, r, _⟩ := g.next _ _ _ a
  have b := support m l r
  have c := support n r l
  have j := limit e b c (fun z => cut_exchange e i m g z a) h
  simpa only [order, Tree.bind_assoc, Tree.ret_bind] using out_bind_congr e i b c t j

end SSA.FiniteExchange
