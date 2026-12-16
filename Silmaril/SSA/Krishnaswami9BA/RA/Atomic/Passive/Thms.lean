module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Passive.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.Atomic.Passive

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Passive.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

universe u

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W C : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 C]

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- A step of the machine is a step beside any component that the new names avoid. -/
theorem ActStep.passive {M : Machine 𝔸 S W} {a : S.Act} {w w' : W} {B : Finset 𝔸}
    {b : S.Ret a.kind} (h : M.ActStep a w B b w') (c : C) (hd : Disjoint B (supp c)) :
    (M.passive C).ActStep a (w, c) B b (w', c) :=
  ActStep.proof_passive h c hd

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- An outcome beside `c`: the component is `c`, and the rest is an outcome. -/
theorem besideOut_mem {A : Type u} [Nominal 𝔸 A] {c c' : C}
    {O : Set (Res 𝔸 (A × W))} {B : Finset 𝔸} {b : A} {w' : W}
    (hmem : Res.mk B (b, (w', c')) ∈ besideOut c O) :
    c' = c ∧ Res.mk B (b, w') ∈ O :=
  proof_besideOut_mem hmem

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- A step beside a component is a step of the machine, and the component is as it was. -/
theorem ActStep.of_passive {M : Machine 𝔸 S W} {a : S.Act} {w w' : W} {c c' : C}
    {B : Finset 𝔸} {b : S.Ret a.kind} (h : (M.passive C).ActStep a (w, c) B b (w', c')) :
    c' = c ∧ M.ActStep a w B b w' :=
  ActStep.proof_of_passive h

/-! ## What the machine beside `C` keeps -/

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 C] in
theorem disjoint_map_supp {X : Type u} [Nominal 𝔸 X] (π : FinPerm 𝔸) {B : Finset 𝔸} {x : X}
    (h : Disjoint B (supp x)) : Disjoint (B.map π.toEmbedding) (supp (π • x)) :=
  proof_disjoint_map_supp π h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem besideOut_smul {A : Type u} [Nominal 𝔸 A] (π : FinPerm 𝔸)
    (c : C) (O : Set (Res 𝔸 (A × W))) :
    besideOut (π • c) ((fun x => π • x) '' O) = (fun x => π • x) '' besideOut c O :=
  proof_besideOut_smul π c O

/-- The machine beside `C` is equivariant when `M` is. -/
theorem passive_equivariant {M : Machine 𝔸 S W} (hM : M.Equivariant) :
    (M.passive C).Equivariant :=
  proof_passive_equivariant hM

/-- The machine beside `C` invents no name when `M` invents none. -/
theorem passive_noInvent {M : Machine 𝔸 S W} (hM : M.NoInvent) : (M.passive C).NoInvent :=
  proof_passive_noInvent hM

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- No action of the machine beside `C` blocks, when none of `M` does. -/
theorem passive_not_blocked {M : Machine 𝔸 S W} (hM : ∀ a w, M.step a w ≠ some ∅) (a : S.Act)
    (w : W × C) : (M.passive C).step a w ≠ some ∅ :=
  proof_passive_not_blocked hM a w

/-- An action that is local for `M` is local for the machine beside `C`.  Uses (W1) of `C`. -/
theorem passive_localAct {M : Machine 𝔸 S W} (hC : NomSepAlg.W1 𝔸 C) {a : S.Act}
    (ha : M.LocalAct a) : (M.passive C).LocalAct a :=
  proof_passive_localAct hC ha

end Machine

/-! ## At views -/

/-- The machine beside `C` does not lower the view, when `M` does not. -/
theorem passive_viewGrows {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem C : Type} [NomSepAlg 𝔸 Mem]
    [NomSepAlg 𝔸 C] {MR : Machine 𝔸 (S.withView 𝔸) Mem} (h : RAV.ViewGrows MR) :
    RAV.ViewGrows (MR.passive C) := fun k v V m B b V' m' hs =>
  h k v V m.1 B b V' m'.1 (Machine.ActStep.of_passive (c := m.2) (c' := m'.2) hs).2

end SSA
