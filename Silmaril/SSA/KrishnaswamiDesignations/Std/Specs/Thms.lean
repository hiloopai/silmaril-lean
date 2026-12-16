module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.Specs.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Std.Specs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Specs.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg Heap

open scoped Pointwise

namespace SC.Std

open _root_.SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## They are valid -/

theorem readSpec_valid : (readSpec (𝔸 := 𝔸)).Valid False :=
  proof_readSpec_valid

theorem writeSpec_valid : (writeSpec (𝔸 := 𝔸)).Valid False :=
  proof_writeSpec_valid

theorem allocSpec_valid : (allocSpec (𝔸 := 𝔸)).Valid True :=
  proof_allocSpec_valid

theorem freeSpec_valid : (freeSpec (𝔸 := 𝔸)).Valid False :=
  proof_freeSpec_valid

theorem flipSpec_valid : (flipSpec (𝔸 := 𝔸)).Valid False :=
  proof_flipSpec_valid

/-- A specification that is valid is valid with a weaker claim on the names of the result. -/
theorem valid_imp {f : SEOpD16} {sp : Ref.Spec (model 𝔸).toInterpretation f} {fr fr' : Prop}
    (h : sp.Valid fr)
    (hfr : fr' → fr) : sp.Valid fr' :=
  proof_valid_imp h hfr

/-- Each action of the standard model has its specification. -/
theorem specs_valid : ∀ f, ((specs 𝔸).sp f).Valid ((specs 𝔸).fresh f) :=
  proof_specs_valid

/-! ## The attributes of the actions: (I6) and (I7) -/

/-- (I6): `read` is read-only. -/
theorem readOnly_read : (model 𝔸).ReadOnly SEOpD16.read :=
  proof_readOnly_read

/-- (I7): `read` is deterministic. -/
theorem deterministic_read : (model 𝔸).Deterministic SEOpD16.read :=
  proof_deterministic_read

/-- (I7): `write` is deterministic. -/
theorem deterministic_write : (model 𝔸).Deterministic SEOpD16.write :=
  proof_deterministic_write

/-- (I7): `free` is deterministic. -/
theorem deterministic_free : (model 𝔸).Deterministic SEOpD16.free :=
  proof_deterministic_free

/-- (I7): `alloc` is deterministic.  Its outcomes differ only in the name that is made, which is
bound in the outcome. -/
theorem deterministic_alloc : (model 𝔸).Deterministic SEOpD16.alloc :=
  proof_deterministic_alloc

/-- `alloc` is not read-only: it changes the heap. -/
theorem not_readOnly_alloc : ¬ (model 𝔸).ReadOnly SEOpD16.alloc :=
  proof_not_readOnly_alloc

/-- The action `flip` is not deterministic. -/
theorem not_deterministic_flip : ¬ (model 𝔸).Deterministic SEOpD16.flip :=
  proof_not_deterministic_flip

section Assn

variable {Γ : Ctx sigD16}

/-- `l ↦ v` entails `l ↦ −`. -/
theorem pt_entails_ptAny (l : Tm sigD16 .pure Γ (.base .loc)) (v : Tm sigD16 .pure Γ (.base .val)) :
    (pt (𝔸 := 𝔸) l v).Entails (ptAny l) := fun _ _ hh => ⟨_, hh⟩

/-- The precondition of `read` is `l ↦ v`. -/
theorem read_preAt (l : Tm sigD16 .pure Γ (.base .loc)) (v : Tm sigD16 .pure Γ (.base .val)) :
    ((specs 𝔸).sp SEOpD16.read).preAt l v = pt l v := rfl

/-- The postcondition of `read` is `x = v ∧ l ↦ v`. -/
theorem read_postAt (l : Tm sigD16 .pure Γ (.base .loc)) (v : Tm sigD16 .pure Γ (.base .val)) :
    ((specs 𝔸).sp SEOpD16.read).postAt l v = (Ref.Assn.eqTop v).and (pt l v).wk :=
  Ref.Assn.ext fun _ => Set.ext fun _ => Iff.rfl

end Assn

end SC.Std

end SSA.Designated
