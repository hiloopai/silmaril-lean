module

public import Silmaril.SSA.ExecutionComparison.Names.Defs
import Silmaril.Proofs.SSA.ExecutionComparison.Names
import Silmaril.Proofs.SSA.ExecutionComparison.History

/-! New execution lemmas for Neel Krishnaswami’s λ_lab. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ExecutionComparison.Names

universe u

open Nom Machine SepAlg
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {F B C : Finset 𝔸} {x y : X}

/-- Theory §2.1(c). Each member must obey the support bound. -/
theorem sets {f : X → Set (Res 𝔸 Y)}
    (hf : FunSupports (↑F : Set 𝔸) f) (hn : ∀ u o, o ∈ f u → supp o ⊆ supp u ∪ F)
    (e : Res.mk B x = Res.mk C y) (b : Disjoint B F) (c : Disjoint C F) :
    Res.nu B '' f x = Res.nu C '' f y :=
  Proofs.sets hf hn e b c

/-- Theory §2.1(b). The induced map has the same support bound. -/
theorem lift {f : X → Y} (hf : FunSupports (↑F : Set 𝔸) f) :
    ∃! g : Res 𝔸 X → Res 𝔸 Y, FunSupports (↑F : Set 𝔸) g ∧
      ∀ B x, Disjoint B F → g (Res.mk B x) = Res.mk B (f x) :=
  Proofs.lift hf

/-- Theory §3.6(a). Keep the frame and postcondition across fresh representatives. -/
theorem frame_rep {Q : Set (X × W)} {g h w v : W}
    (e : Res.mk B (x,w) = Res.mk C (y,v)) (hb : Avoids B Q) (hc : Avoids C Q)
    (bg : Disjoint B (supp g)) (cg : Disjoint C (supp g))
    (j : Join h g w) (hq : (x,h) ∈ Q) : ∃ t, Join t g v ∧ (y,t) ∈ Q :=
  Proofs.frame_rep e hb hc bg cg j hq

/-- Change one step consistently with every exit of the suffix. -/
theorem fresh (he : M.Equivariant) (hi : M.NoInvent)
    {c d : Tree S.R X} {w v : W} {B : Finset 𝔸}
    (hs : M.Step c w B d v) (π : FinPerm 𝔸) (D : Finset 𝔸) :
    ∃ (ρ : FinPerm 𝔸) (C : Finset 𝔸), M.Step (π • c) (π • w) C (ρ • d) (ρ • v) ∧
      Disjoint C D ∧ ∀ o, M.ExitsTo d v o → Res.nu C (ρ • o) = π • Res.nu B o :=
  Proofs.fresh he hi hs π D

variable (r : Run 𝔸 S X W)

/-- Theory §3.3. Rename a whole path against a policy on the constructed history. -/
theorem history (he : M.Equivariant) (hi : M.NoInvent)
    (D : List (Tree S.R X × W × Finset 𝔸) → Tree S.R X → W → Finset 𝔸) :
    ∃ (s : Run 𝔸 S X W) (π : ℕ → FinPerm 𝔸), π 0 = 1 ∧
      (∀ i, s.tree i = π i • r.tree i ∧ s.state i = π i • r.state i) ∧
      ∀ i, r.step M i → s.step M i ∧ Disjoint (s.bound i) (D (s.history i) (s.tree i) (s.state i)) ∧
        (∀ j, j < i → r.step M j → Avoids (s.bound i) (s.tree j) ∧
          Disjoint (s.bound i) (supp (s.state j) ∪ s.bound j)) ∧
        ∀ o, M.ExitsTo (r.tree (i+1)) (r.state (i+1)) o →
          Res.nu (s.bound i) (π (i+1) • o) = π i • Res.nu (r.bound i) o :=
  Proofs.history r he hi D

/-- At index zero with initial identity, the two closed exit outcomes coincide. -/
theorem close (s : Run 𝔸 S X W) (π : ℕ → FinPerm 𝔸)
    (hr : ∀ i, r.step M i → ∀ o, M.ExitsTo (r.tree (i+1)) (r.state (i+1)) o →
      Res.nu (s.bound i) (π (i+1) • o) = π i • Res.nu (r.bound i) o)
    (i n : ℕ) (hs : ∀ j, i ≤ j → j < i+n → r.step M j)
    {o : Res 𝔸 (X × W)} (ho : M.ExitsTo (r.tree (i+n)) (r.state (i+n)) o) :
    M.ExitsTo (r.tree i) (r.state i) (r.close i n o) ∧
      s.close i n (π (i+n) • o) = π i • r.close i n o :=
  Proofs.close r s π hr i n hs ho

/-- Theory §3.6. For a prescribed finite run and suffix result no (I8) is required. -/
theorem finiteHistory (he : M.Equivariant) (n : ℕ) (o : Res 𝔸 (X × W))
    (hs : ∀ i, i < n → r.step M i)
    (D : List (Tree S.R X × W × Finset 𝔸) → Tree S.R X → W → Finset 𝔸) :
    ∃ (s : Run 𝔸 S X W) (π : ℕ → FinPerm 𝔸), π 0 = 1 ∧
      (∀ i, s.tree i = π i • r.tree i ∧ s.state i = π i • r.state i) ∧
      (∀ i, r.step M i → s.step M i ∧ Disjoint (s.bound i) (D (s.history i) (s.tree i) (s.state i)) ∧
        (∀ j, j < i → r.step M j → Avoids (s.bound i) (s.tree j) ∧
          Disjoint (s.bound i) (supp (s.state j) ∪ s.bound j))) ∧
      s.close 0 n (π n • o) = r.close 0 n o :=
  Proofs.finiteHistory r he n o hs D

end SSA.ExecutionComparison.Names
