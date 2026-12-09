module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Reflect

/-! # Proofs: a pure generator fed a pair with a variable

At the input code `x ↦ Code.input 0`, the operand of `l` in `call l m i` is the
nested application code `Code.app (gen m) (Code.pair …)`. It records the
generator, the order of the pair and the inner constant.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGenExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreGen (GSig ocodeModel ocrun genTheory)
open PreProdProofs (mem_oeval oeval_error)
open MixedProofs (mem_pending)

set_option backward.isDefEq.respectTransparency false

local notation "Q" => Ordered.caseTheory (genTheory (G := Gen) (gsrc := Gen.src)
  (gty := fun _ => ()) (K := Unit) (P := fun _ => Lv) (src := fun _ => N)
  (trg := fun _ => Ty.unit))

/-- The input code `x ↦ Code.input 0`. -/
abbrev ρx : BoundEnv (CVal Unit Sig) Δx :=
  Isotope.Semantics.BoundEnv.snoc
    (fun i => i.elim0 : BoundEnv (CVal Unit Sig) (BoundCtx.nil : BoundCtx (Ty Unit) 0))
    (show CVal Unit Sig N from (Code.input 0 : Code Sig))

/-- The code of `c()`. -/
abbrev litCode (c : Lit) : Code Sig := Code.app (GSig.gen (.lit c) : Sig) Code.unit

/-- The code of an input. -/
def inpCode : Inp → Code Sig
  | .xc c => .pair (.input 0) (litCode c)
  | .cx c => .pair (litCode c) (.input 0)

/-- The code of `m(i)`. -/
abbrev appCode (m : Mix) (i : Inp) : Code Sig := Code.app (GSig.gen (.mix m) : Sig) (inpCode i)

theorem app_eval (m : Mix) (i : Inp) : (vApp m i).eval ρx = appCode m i := by
  cases i <;> rfl

/-- **Nested codes are injective**: the code of `m(i)` determines `m` and `i`. -/
theorem appCode_inj {m m' : Mix} {i i' : Inp} (h : appCode m i = appCode m' i') :
    m = m' ∧ i = i' := by
  obtain ⟨hg, hi⟩ := Code.app.inj h
  refine ⟨Gen.mix.inj (PreProd.PrSig.gen.inj hg), ?_⟩
  cases i <;> cases i' <;> simp_all [inpCode, litCode]

theorem call_run (l : Lv) (m : Mix) (i : Inp) :
    ocrun (dCall l m i) ρx = Isotope.Semantics.InstructionModel.eval
      (ocodeModel (G := Gen) (gsrc := Gen.src) (gty := fun _ => ()) (K := Unit) (P := fun _ => Lv)
        (src := fun _ => N) (trg := fun _ => Ty.unit)) (.prim () l : Sig) (appCode m i) := by
  change (ocrun (vApp m i).derivation ρx >>= Isotope.Semantics.InstructionModel.eval
      (ocodeModel (G := Gen) (gsrc := Gen.src) (gty := fun _ => ()) (K := Unit) (P := fun _ => Lv)
        (src := fun _ => N) (trg := fun _ => Ty.unit)) (.prim () l : Sig)) = _
  rw [PreGen.ocrun_free, pure_bind, app_eval]

theorem tag_mem (l : Lv) (m : Mix) (i : Inp) :
    (Except.error ⟨(.prim () l : Sig), show CVal Unit Sig N from appCode m i⟩,
      (1 : FreeMonoid (CEvent Unit Sig))) ∈ Tagged.outcomes (ocrun (dCall l m i) ρx) := by
  rw [call_run]
  exact mem_oeval.mpr ⟨l, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩

/-- A request in `l(m(i))` left pending in `l'(m'(i'))` forces `l ≤ l'`, `m = m'`
and `i = i'`. -/
theorem call_tag {l l' : Lv} {m m' : Mix} {i i' : Inp}
    (h : Refinement false Γ₀ Q Δx (call l m i) (call l' m' i') Ty.unit) :
    Lv.leb l l' = true ∧ m = m' ∧ i = i' := by
  have sub := PreGen.ocrun_le_of_refinement (dCall l m i) (dCall l' m' i') h ρx
  have hm := sub (tag_mem l m i)
  rw [call_run] at hm
  obtain ⟨_, p, hp, hcall⟩ := oeval_error hm
  obtain ⟨hf, hx⟩ := CCall.mk.inj hcall
  obtain ⟨-, hlp⟩ := PreProd.PrSig.prim.inj hf
  obtain rfl := eq_of_heq hlp
  exact ⟨hp, appCode_inj (eq_of_heq hx)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGenExample
