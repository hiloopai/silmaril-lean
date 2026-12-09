module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreGen.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreGen.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Example

/-! # Proofs: a free atom inside a nested pure application, below a binder

The rejection direction closes the free name `x` to a bound atom (`closeSubst`),
then runs the closed program in #8185's ordered code model at `x ↦ input 0`.
The operand of `l` there is the code `Code.app (gen m) (Code.pair (input 0) c)`,
which determines `m` and `c`.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreGenExample

open Silmaril.Isotope.LetCase.LocallyNameless (Derivation Refinement HasType AbortSequence Tm)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Structural.Finite.Stop.PureAtom
open Structural.Finite.Stop.PureAtom.PreGen (GSig genTheory ocodeModel ocrun)
open Structural.Finite.Stop.PureAtom.PreGenExample (Lit Mix Gen Lv Sig N Δx vLit ρx litCode)
open Structural.Finite.Stop.PureAtom.PreProdProofs (mem_oeval oeval_error)
open Structural.Finite.Stop.PureAtom.MixedProofs (mem_pending)
open OpenPreGen (openGenTheory)

set_option backward.isDefEq.respectTransparency false

local notation "Qo" => openGenTheory (G := Gen) (gsrc := Gen.src) (gty := fun _ => ())
  (K := Unit) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => Ty.unit) (ν := String)
local notation "Qc" => Ordered.caseTheory (genTheory (G := Gen) (gsrc := Gen.src)
  (gty := fun _ => ()) (K := Unit) (P := fun _ => Lv) (src := fun _ => N)
  (trg := fun _ => Ty.unit))

theorem nameResolved_Γx : NameResolved Γx := ⟨rfl, trivial⟩

/-- `l(c()) ⊑ l'(c()')` below the binder: the direct open axiom at a nested
pure argument over the free atom. -/
theorem body_mono_proof {l l' : Lv} (hl : l ≤ l') (m : Mix) (c : Lit) :
    Refinement false Γx (fun γ x y B => Qo γ x y B ∨ AbortSequence Γx γ x y B) .nil
      (body l m c) (body l' m c) Ty.unit :=
  .let₁ (Refinement.refl (HasType.op (f := (GSig.gen (.lit c) : Sig)) .unit))
    (.primitive (Or.inl ⟨(), l, l', _, hl, rfl, rfl⟩)
      (HasType.op (f := (GSig.prim () l : Sig)) (HasType.op (f := (GSig.gen (.mix m) : Sig))
        (.pair (.fv (A := N) rfl) (.bv (ι := 0)))))
      (HasType.op (f := (GSig.prim () l' : Sig)) (HasType.op (f := (GSig.gen (.mix m) : Sig))
        (.pair (.fv (A := N) rfl) (.bv (ι := 0))))))

/-- Close the free atom `x` to the bound atom of `Δx`. -/
theorem closeSubst :
    PureEnvSubst false Γx (Ctx.nil : Ctx Empty (Ty Unit)) (BoundCtx.nil : BoundCtx (Ty Unit) 0)
      Δx (fun _ => (.bv 0 : Tm Empty Sig 1)) Fin.elim0 where
  free_typed {x B} h := by
    by_cases hx : x = "x"
    · subst hx
      simp [Ctx.lookup] at h
      subst h
      exact .bv
    · simp [Ctx.lookup, hx] at h
  free_pure _ := .bv
  bound_typed i := i.elim0
  bound_pure i := i.elim0

/-- `y : ()` in the closed context after `x`. -/
abbrev Δxy : BoundCtx (Ty Unit) 2 := Δx.snoc N

/-- The nested pure value `m(x, y)` after closing. -/
abbrev vMix (m : Mix) : Free Sig false Δxy N :=
  .app (GSig.gen (.mix m) : Sig) rfl (prodTy_base ()) () (.here ())
    (.pair (.var 1 () rfl) (.var 0 () rfl))

/-- The closed program `let y = c() in l(m(x, y))` at `x : ()`. -/
abbrev cbody (l : Lv) (m : Mix) (c : Lit) : Tm Empty Sig 1 :=
  .let₁ (.op (.gen (.lit c)) .unit) (.op (.prim () l) (vMix m).term)

abbrev dC (l : Lv) (m : Mix) (c : Lit) : Derivation Sig (Ctx.nil : Ctx Empty (Ty Unit)) Δx
    (cbody l m c) Ty.unit :=
  .let₁ (vLit c).derivation (.op (f := (GSig.prim () l : Sig)) (vMix m).derivation)

/-- The operand code of `l` in the closed program at `x ↦ input 0`. -/
abbrev opCode (m : Mix) (c : Lit) : Code Sig :=
  Code.app (GSig.gen (.mix m) : Sig) (.pair (.input 0) (litCode c))

theorem cbody_run (l : Lv) (m : Mix) (c : Lit) :
    ocrun (dC l m c) ρx = Isotope.Semantics.InstructionModel.eval
      (ocodeModel (G := Gen) (gsrc := Gen.src) (gty := fun _ => ()) (K := Unit) (P := fun _ => Lv)
        (src := fun _ => N) (trg := fun _ => Ty.unit)) (.prim () l : Sig) (opCode m c) := by
  change (ocrun (vLit c).derivation ρx >>= fun y =>
    ocrun (.op (f := (GSig.prim () l : Sig)) (vMix m).derivation) (ρx.snoc y)) = _
  rw [PreGen.ocrun_free, pure_bind]
  change (ocrun (vMix m).derivation (ρx.snoc (litCode c)) >>= Isotope.Semantics.InstructionModel.eval
      (ocodeModel (G := Gen) (gsrc := Gen.src) (gty := fun _ => ()) (K := Unit) (P := fun _ => Lv)
        (src := fun _ => N) (trg := fun _ => Ty.unit)) (.prim () l : Sig)) = _
  rw [PreGen.ocrun_free, pure_bind]
  rfl

theorem opCode_inj {m m' : Mix} {c c' : Lit} (h : opCode m c = opCode m' c') : m = m' ∧ c = c' := by
  obtain ⟨hg, hx⟩ := Code.app.inj h
  obtain ⟨-, hl⟩ := Code.pair.inj hx
  obtain ⟨hc, -⟩ := Code.app.inj hl
  exact ⟨Gen.mix.inj (PreProd.PrSig.gen.inj hg), Gen.lit.inj (PreProd.PrSig.gen.inj hc)⟩

/-- A request of the left program left pending on the right forces `l ≤ l'`,
`m = m'` and `c = c'`. -/
theorem body_tag {l l' : Lv} {m m' : Mix} {c c' : Lit}
    (h : Refinement false Γx (fun γ x y B => Qo γ x y B ∨ AbortSequence Γx γ x y B) .nil
      (body l m c) (body l' m' c') Ty.unit) :
    Lv.leb l l' = true ∧ m = m' ∧ c = c' := by
  have hc := OpenPreGen.refinement_substAll h closeSubst
  have hc' : Refinement false (Ctx.nil : Ctx Empty (Ty Unit)) Qc Δx
      (cbody l m c) (cbody l' m' c') Ty.unit := hc
  have sub := PreGen.ocrun_le_of_refinement (dC l m c) (dC l' m' c') hc' ρx
  have tag : (Except.error ⟨(.prim () l : Sig), show CVal Unit Sig N from opCode m c⟩,
      (1 : FreeMonoid (CEvent Unit Sig))) ∈ Tagged.outcomes (ocrun (dC l m c) ρx) := by
    rw [cbody_run]
    exact mem_oeval.mpr ⟨l, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩
  have hm := sub tag
  rw [cbody_run] at hm
  obtain ⟨_, p, hp, hcall⟩ := oeval_error hm
  obtain ⟨hf, hx⟩ := CCall.mk.inj hcall
  obtain ⟨-, hlp⟩ := PreProd.PrSig.prim.inj hf
  obtain rfl := eq_of_heq hlp
  exact ⟨hp, opCode_inj (eq_of_heq hx)⟩

end Silmaril.Isotope.LetCase.Syntactic.OpenPreGenExample
