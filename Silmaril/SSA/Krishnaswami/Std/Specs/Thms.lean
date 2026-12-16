module

public import Silmaril.SSA.Krishnaswami.Std.Specs.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Std.Specs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Specs.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg Heap

open scoped Pointwise

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
theorem set_single (l : 𝔸) (v v' : Val 𝔸) : (Heap.single l v').set l v = Heap.single l v :=
  proof_set_single l v v'

omit [Infinite 𝔸] in
theorem erase_single (l : 𝔸) (v : Val 𝔸) : (Heap.single l v).erase l = (emp : Heap 𝔸) :=
  proof_erase_single l v

omit [Infinite 𝔸] in
theorem mem_dom_single (l : 𝔸) (v : Val 𝔸) : l ∈ (Heap.single l v).dom :=
  proof_mem_dom_single l v

omit [Infinite 𝔸] in
/-- A heap with one cell determines its location and its value. -/
theorem single_inj {l l' : 𝔸} {v v' : Val 𝔸} (e : Heap.single l v = Heap.single l' v') :
    l = l' ∧ v = v' :=
  proof_single_inj e

/-! ## They are valid -/

theorem readSpec_valid : (readSpec (𝔸 := 𝔸)).Valid False :=
  proof_readSpec_valid

theorem writeSpec_valid : (writeSpec (𝔸 := 𝔸)).Valid False :=
  proof_writeSpec_valid

theorem allocSpec_valid : (allocSpec (𝔸 := 𝔸)).Valid True :=
  proof_allocSpec_valid

theorem freeSpec_valid : (freeSpec (𝔸 := 𝔸)).Valid False :=
  proof_freeSpec_valid

theorem chSpec_valid : (chSpec (𝔸 := 𝔸)).Valid False :=
  proof_chSpec_valid

/-- A specification that is valid is valid with a weaker claim on the names of the result. -/
theorem valid_imp {f : SEOp} {sp : Ref.Spec (model 𝔸) f} {fr fr' : Prop} (h : sp.Valid fr)
    (hfr : fr' → fr) : sp.Valid fr' :=
  proof_valid_imp h hfr

/-- Each action of the standard model has its specification. -/
theorem specs_valid : ∀ f, ((specs 𝔸).sp f).Valid ((specs 𝔸).fresh f) :=
  proof_specs_valid

/-! ## The attributes of the actions: (I6) and (I7) -/

/-- (I6): `read` is read-only. -/
theorem readOnly_read : (model 𝔸).ReadOnly SEOp.read :=
  proof_readOnly_read

/-- (I7): `read` is deterministic. -/
theorem deterministic_read : (model 𝔸).Deterministic SEOp.read :=
  proof_deterministic_read

/-- (I7): `write` is deterministic. -/
theorem deterministic_write : (model 𝔸).Deterministic SEOp.write :=
  proof_deterministic_write

/-- (I7): `free` is deterministic. -/
theorem deterministic_free : (model 𝔸).Deterministic SEOp.free :=
  proof_deterministic_free

/-- Two outcomes of `alloc` are one: the name that is made is bound. -/
theorem alloc_outcome_eq (v : Val 𝔸) (w : Heap 𝔸) {l l' : 𝔸} (hlw : l ∉ supp (𝔸 := 𝔸) w)
    (hlv : l ∉ supp (𝔸 := 𝔸) v) (hlw' : l' ∉ supp (𝔸 := 𝔸) w) (hlv' : l' ∉ supp (𝔸 := 𝔸) v) :
    (Res.mk {l} (l, w.set l v) : Res 𝔸 (𝔸 × Heap 𝔸)) = Res.mk {l'} (l', w.set l' v) :=
  proof_alloc_outcome_eq v w hlw hlv hlw' hlv'

/-- (I7): `alloc` is deterministic.  Its outcomes differ only in the name that is made, which is
bound in the outcome. -/
theorem deterministic_alloc : (model 𝔸).Deterministic SEOp.alloc :=
  proof_deterministic_alloc

/-- `alloc` is not read-only: it changes the heap. -/
theorem not_readOnly_alloc : ¬ (model 𝔸).ReadOnly SEOp.alloc :=
  proof_not_readOnly_alloc

/-- The choice of the scheduler is not deterministic. -/
theorem not_deterministic_ch : ¬ (model 𝔸).Deterministic SEOp.ch :=
  proof_not_deterministic_ch

section Assn

variable {Γ : Ctx sig}

/-- `l ↦ v` entails `l ↦ −`. -/
theorem pt_entails_ptAny (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val)) :
    (pt (𝔸 := 𝔸) l v).Entails (ptAny l) := fun _ _ hh => ⟨_, hh⟩

/-- The precondition of `read` is `l ↦ v`. -/
theorem read_preAt (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val)) :
    ((specs 𝔸).sp SEOp.read).preAt l v = pt l v := rfl

/-- The postcondition of `read` is `x = v ∧ l ↦ v`. -/
theorem read_postAt (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val)) :
    ((specs 𝔸).sp SEOp.read).postAt l v = (Ref.Assn.eqTop v).and (pt l v).wk :=
  Ref.Assn.ext fun _ => Set.ext fun _ => Iff.rfl

end Assn

end Std

end SSA
