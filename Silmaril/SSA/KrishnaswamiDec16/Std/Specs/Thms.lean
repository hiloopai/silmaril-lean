module

public import Silmaril.SSA.KrishnaswamiDec16.Std.Specs.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Std.Specs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Specs.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Heap

open scoped Pointwise

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## They are valid -/

theorem readSpec_validD16 : (readSpecD16 (𝔸 := 𝔸)).Valid False :=
  proof_readSpec_validD16

theorem writeSpec_validD16 : (writeSpecD16 (𝔸 := 𝔸)).Valid False :=
  proof_writeSpec_validD16

theorem allocSpec_validD16 : (allocSpecD16 (𝔸 := 𝔸)).Valid True :=
  proof_allocSpec_validD16

theorem freeSpec_validD16 : (freeSpecD16 (𝔸 := 𝔸)).Valid False :=
  proof_freeSpec_validD16

theorem flipSpec_valid : (flipSpec (𝔸 := 𝔸)).Valid False :=
  proof_flipSpec_valid

/-- A specification that is valid is valid with a weaker claim on the names of the result. -/
theorem valid_impD16 {f : SEOpD16} {sp : Ref.SpecD16 (modelD16 𝔸) f} {fr fr' : Prop} (h : sp.Valid fr)
    (hfr : fr' → fr) : sp.Valid fr' :=
  proof_valid_impD16 h hfr

/-- Each action of the standard model has its specification. -/
theorem specs_validD16 : ∀ f, ((specsD16 𝔸).sp f).Valid ((specsD16 𝔸).fresh f) :=
  proof_specs_validD16

/-! ## The attributes of the actions: (I6) and (I7) -/

/-- (I6): `read` is read-only. -/
theorem readOnly_readD16 : (modelD16 𝔸).ReadOnly SEOpD16.read :=
  proof_readOnly_readD16

/-- (I7): `read` is deterministic. -/
theorem deterministic_readD16 : (modelD16 𝔸).Deterministic SEOpD16.read := fun a w O hstep => by
  obtain ⟨b, rfl⟩ := readOnly_readD16 a w O hstep
  exact proof_det_of_singletonD16 rfl

/-- (I7): `write` is deterministic. -/
theorem deterministic_writeD16 : (modelD16 𝔸).Deterministic SEOpD16.write :=
  proof_deterministic_writeD16

/-- (I7): `free` is deterministic. -/
theorem deterministic_freeD16 : (modelD16 𝔸).Deterministic SEOpD16.free :=
  proof_deterministic_freeD16

/-- (I7): `alloc` is deterministic.  Its outcomes differ only in the name that is made, which is
bound in the outcome. -/
theorem deterministic_allocD16 : (modelD16 𝔸).Deterministic SEOpD16.alloc :=
  proof_deterministic_allocD16

/-- `alloc` is not read-only: it changes the heap. -/
theorem not_readOnly_allocD16 : ¬ (modelD16 𝔸).ReadOnly SEOpD16.alloc :=
  proof_not_readOnly_allocD16

/-- The action `flip` is not deterministic. -/
theorem not_deterministic_flip : ¬ (modelD16 𝔸).Deterministic SEOpD16.flip :=
  proof_not_deterministic_flip

section Assn

variable {Γ : Ctx sigD16}

/-- `l ↦ v` entails `l ↦ −`. -/
theorem pt_entails_ptAnyD16 (l : Tm sigD16 .pure Γ (.base .loc)) (v : Tm sigD16 .pure Γ (.base .val)) :
    (ptD16 (𝔸 := 𝔸) l v).Entails (ptAnyD16 l) := fun _ _ hh => ⟨_, hh⟩

/-- The precondition of `read` is `l ↦ v`. -/
theorem read_preAtD16 (l : Tm sigD16 .pure Γ (.base .loc)) (v : Tm sigD16 .pure Γ (.base .val)) :
    ((specsD16 𝔸).sp SEOpD16.read).preAt l v = ptD16 l v := rfl

/-- The postcondition of `read` is `x = v ∧ l ↦ v`. -/
theorem read_postAtD16 (l : Tm sigD16 .pure Γ (.base .loc)) (v : Tm sigD16 .pure Γ (.base .val)) :
    ((specsD16 𝔸).sp SEOpD16.read).postAt l v = (Ref.AssnD16.eqTop v).and (ptD16 l v).wk :=
  Ref.AssnD16.ext fun _ => Set.ext fun _ => Iff.rfl

end Assn

end Std

end SSA
