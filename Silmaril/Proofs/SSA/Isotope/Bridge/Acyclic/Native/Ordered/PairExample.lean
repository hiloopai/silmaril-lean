module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.PairExample.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Replay.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Prefix.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.NormExample.Defs

/-! # Proofs: a pair whose second component is a request, under a request -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.PairExample

open LetCase.LocallyNameless (Derivation Refinement)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa rtrg)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeNormExample (s)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TEff tTheory TArgs TFree dAbs prefix_iff)

set_option backward.isDefEq.respectTransparency false

local notation "Q" => LetCase.Ordered.caseTheory (tTheory (G := Unit)
  (gsrc := fun _ => N) (gtrg := fun _ => LetCase.Structural.Finite.Stop.PureAtom.PreProd.PTy.atom ())
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()))
local notation "Ref" => Refinement TEff.pure Γ₀ Q

private theorem atom₂ : LetCase.Structural.Finite.Stop.Atomic (Δa.snoc N) :=
  fun i => ⟨(), by fin_cases i <;> rfl⟩

/-- Two request prefixes (`prefix_iff`), after the left-to-right A-normal form
of both pairs. -/
theorem pair_refine_iff_proof (l l' m m' : Lv) :
    Ref Δa (pairT l m) (pairT l' m') (.product N N) ↔ m ≤ m' ∧ l ≤ l' := by
  have e₁ := LetCase.Structural.Finite.Stop.PureAtom.EExpr.pair_seq (Φ := Sig) (pe := TEff.pure)
    (.op (f := s m) (.bv (ι := 0)) : LetCase.LocallyNameless.HasType Sig Γ₀ Δa _ N)
    (.op (f := s l) (.bv (ι := 0)) : LetCase.LocallyNameless.HasType Sig Γ₀ Δa _ N)
  have e₂ := LetCase.Structural.Finite.Stop.PureAtom.EExpr.pair_seq (Φ := Sig) (pe := TEff.pure)
    (.op (f := s m') (.bv (ι := 0)) : LetCase.LocallyNameless.HasType Sig Γ₀ Δa _ N)
    (.op (f := s l') (.bv (ι := 0)) : LetCase.LocallyNameless.HasType Sig Γ₀ Δa _ N)
  have anf : Ref Δa (pairT l m) (pairT l' m') (.product N N) ↔ Ref Δa _ _ (.product N N) :=
    ⟨fun h => (Refinement.equiv e₁.symm).trans (h.trans (.equiv e₂)),
      fun h => (Refinement.equiv e₁).trans (h.trans (.equiv e₂.symm))⟩
  have first := prefix_iff LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeNormExample.Δa_atom
    false m m' 0 rfl rfl [] List.nodup_nil (by simp)
    (b := .let₁ (LetCase.LocallyNameless.Tm.lift (.op (s l) (.bv 0))) (.pair (.bv 1) (.bv 0)))
    (c := .let₁ (LetCase.LocallyNameless.Tm.lift (.op (s l') (.bv 0))) (.pair (.bv 1) (.bv 0)))
    (by trivial) (by trivial)
    (.let₁ (.op (f := s l) (.bv (ι := 1))) (.pair (.bv (ι := 1)) (.bv (ι := 0))))
    (.let₁ (.op (f := s l') (.bv (ι := 1))) (.pair (.bv (ι := 1)) (.bv (ι := 0))))
  have second := prefix_iff atom₂ false l l' 1 rfl rfl [] List.nodup_nil (by simp)
    (b := (.pair (.bv 1) (.bv 0) : LetCase.LocallyNameless.Tm Empty Sig 3))
    (c := (.pair (.bv 1) (.bv 0) : LetCase.LocallyNameless.Tm Empty Sig 3))
    (by simp [TArgs, TFree, dAbs]) (by simp [TArgs, TFree, dAbs])
    (.pair (.bv (ι := 1)) (.bv (ι := 0))) (.pair (.bv (ι := 1)) (.bv (ι := 0)))
  exact anf.trans (first.trans (and_congr_right fun _ => second.trans
    (and_iff_left (Refinement.refl (.pair (.bv (ι := 1)) (.bv (ι := 0)))))))

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.PairExample
