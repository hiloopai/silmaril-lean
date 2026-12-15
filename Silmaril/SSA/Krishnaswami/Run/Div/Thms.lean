module

public import Silmaril.SSA.Krishnaswami.Run.Div.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Run.Div

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Div.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem DivOnly.of_out_eq {c : Tree S.R X} {c' : Tree S.R X} {w w' : W} (h' : M.DivOnly c' w')
    (h : M.out c w = M.out c' w') : M.DivOnly c w :=
  DivOnly.proof_of_out_eq h' h

/-- A continuation is not reached. -/
theorem DivOnly.bind (hE : M.Equivariant) {c : Tree S.R X}
    {d : X → Tree S.R Y} {s sd : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c)
    (hd : FunSupports (↑sd : Set 𝔸) d) {w : W} (h : M.DivOnly c w) :
    M.DivOnly (Tree.bind c d) w :=
  DivOnly.proof_bind hE hs hd h

/-- The two cases of a read-only tree. -/
theorem RoOut.cases {c : Tree S.R X} {w : W} (h : M.RoOut c w) :
    M.DivOnly c w ∨ ∃ x, ¬ M.Faults c w ∧ ¬ M.Diverges c w ∧ M.ExitsTo c w (Res.mk ∅ (x, w)) ∧
      ∀ o', M.ExitsTo c w o' → o' = Res.mk ∅ (x, w) :=
  RoOut.proof_cases h

section Ro

variable {Z : Type u} [Nominal 𝔸 Z]

/-- discard: a read-only tree that does not diverge, whose result is not used. -/
theorem RoOut.out_discard (hE : M.Equivariant) (hI : M.NoInvent) {c : Tree S.R X}
    {e : Tree S.R Y} {s sd : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c)
    (hd : FunSupports (↑sd : Set 𝔸) fun _ : X => e) {w : W} (h : M.RoOut c w)
    (hnd : ¬ M.Diverges c w) : M.out (Tree.bind c fun _ => e) w = M.out e w := by
  rcases h.cases with hdiv | ⟨x, hnf, hnd, hex, huniq⟩
  · exact absurd hdiv.2.1 hnd
  · exact out_bind_uniq hE hI hs hd hnf hnd hex huniq

/-- duplicate: a read-only tree returns the same result when it is run again. -/
theorem RoOut.out_dup (hE : M.Equivariant) (hI : M.NoInvent) {c : Tree S.R X}
    {k : X → X → Tree S.R Y} {s sd sd' : Finset 𝔸} {sk : X → Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hk : ∀ x, FunSupports (↑(sk x) : Set 𝔸) (k x))
    (hd : FunSupports (↑sd : Set 𝔸) fun x => Tree.bind c (k x))
    (hd' : FunSupports (↑sd' : Set 𝔸) fun x => k x x) {w : W} (h : M.RoOut c w) :
    M.out (Tree.bind c fun x => Tree.bind c (k x)) w = M.out (Tree.bind c fun x => k x x) w :=
  RoOut.proof_out_dup hE hI hs hk hd hd' h

/-- commute-ro: two read-only trees do not disturb each other. -/
theorem RoOut.out_comm (hE : M.Equivariant) (hI : M.NoInvent) {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} {k : X → Y → Tree S.R Z} {s₁ s₂ sd sd' : Finset 𝔸} {sk : X → Finset 𝔸}
    {sk' : Y → Finset 𝔸} (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (hk : ∀ x, FunSupports (↑(sk x) : Set 𝔸) (k x))
    (hk' : ∀ y, FunSupports (↑(sk' y) : Set 𝔸) fun x => k x y)
    (hd : FunSupports (↑sd : Set 𝔸) fun x => Tree.bind c₂ (k x))
    (hd' : FunSupports (↑sd' : Set 𝔸) fun y => Tree.bind c₁ fun x => k x y) {w : W}
    (h₁ : M.RoOut c₁ w) (h₂ : M.RoOut c₂ w) :
    M.out (Tree.bind c₁ fun x => Tree.bind c₂ (k x)) w =
      M.out (Tree.bind c₂ fun y => Tree.bind c₁ fun x => k x y) w :=
  RoOut.proof_out_comm hE hI hs₁ hs₂ hk hk' hd hd' h₁ h₂

/-- det: a tree with an outcome, all of whose outcomes are outcomes of a tree with one
outcome, has the `out` of that tree. -/
theorem out_eq_of_refines {c c' : Tree S.R X} {w : W} (hnf : ¬ M.Faults c w)
    (hnb : M.Diverges c w ∨ ∃ o, M.ExitsTo c w o) (h' : M.OneOut c' w)
    (hex : ∀ o, M.ExitsTo c w o → M.ExitsTo c' w o) (hdiv : M.Diverges c w → M.Diverges c' w) :
    M.out c w = M.out c' w :=
  proof_out_eq_of_refines hnf hnb h' hex hdiv

end Ro

end Machine

end SSA
