module

public import Silmaril.Machine.RegisterFrame.Defs
import Silmaril.Proofs.Machine.RegisterFrame.Basic

/-!
# Laws of register frames

* **Category laws.** `RegisterFrame.id_comp`, `comp_id`, `comp_assoc` hold by definition.
* **Untouched rest.** `equiv_apply`, `equiv_symm_apply`; `untouched_put`: putting registers
  keeps the untouched part; for an explicit split, `ofEquiv_put_snd`.
* **Total lifts.** `get_lift`, `untouched_lift`, `ofEquiv_lift_snd` (the untouched component
  of `S ≃ R × U` is preserved), `lift_id`, `lift_comp` (composition of maps),
  `comp_lift` (composition of frames).
* **Effectful lifts.** For a lawful functor `M`: `liftM_id_frame`, `comp_liftM`,
  `liftM_comp_map`; `untouched_liftM` and `ofEquiv_liftM_snd` say every outcome keeps the
  untouched part; `liftM_eq_lift` for `M = Id`.
* **Register files.** `subset_get`, `subset_put_of_mem`, `subset_put_of_not_mem`;
  `fileSubset_lift_write`: writing a register of the subset through the frame is
  `RegisterFile.write` on the whole file.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterFrame

universe u v w x y

variable {S : Type u} {T : Type w} {Q : Type y} {R : Type v}

/-! ## Category laws -/

@[simp] theorem id_comp (L : RegisterFrame S R) : (RegisterFrame.id S).comp L = L := rfl
@[simp] theorem comp_id (L : RegisterFrame S R) : L.comp (RegisterFrame.id R) = L := rfl
theorem comp_assoc (a : RegisterFrame S T) (b : RegisterFrame T Q) (c : RegisterFrame Q R) :
    (a.comp b).comp c = a.comp (b.comp c) := rfl

@[simp] theorem comp_get (a : RegisterFrame S T) (b : RegisterFrame T R) (s : S) :
    (a.comp b).get s = b.get (a.get s) := rfl
@[simp] theorem comp_put (a : RegisterFrame S T) (b : RegisterFrame T R) (s : S) (r : R) :
    (a.comp b).put s r = a.put s (b.put (a.get s) r) := rfl

/-! ## The untouched rest -/

@[simp] theorem equiv_apply (L : RegisterFrame S R) (s : S) :
    L.equiv s = (L.get s, L.untouched s) := rfl
@[simp] theorem equiv_symm_apply (L : RegisterFrame S R) (p : R × L.Untouched) :
    L.equiv.symm p = p.2.1 p.1 := rfl

/-- Putting registers keeps the untouched part. -/
@[simp] theorem untouched_put (L : RegisterFrame S R) (s : S) (r : R) :
    L.untouched (L.put s r) = L.untouched s :=
  Subtype.ext (funext fun r' => L.put_put s r r')

/-- Two states agree when their registers and their untouched parts do. -/
theorem eq_of_get_untouched (L : RegisterFrame S R) {s t : S} (hg : L.get s = L.get t)
    (hu : L.untouched s = L.untouched t) : s = t :=
  L.equiv.injective (Prod.ext hg hu)

@[simp] theorem ofEquiv_get {U : Type x} (e : S ≃ R × U) (s : S) :
    (ofEquiv e).get s = (e s).1 := rfl
@[simp] theorem ofEquiv_put {U : Type x} (e : S ≃ R × U) (s : S) (r : R) :
    (ofEquiv e).put s r = e.symm (r, (e s).2) := rfl

/-- For an explicit split `S ≃ R × U`, putting registers keeps the `U` component. -/
@[simp] theorem ofEquiv_put_snd {U : Type x} (e : S ≃ R × U) (s : S) (r : R) :
    (e ((ofEquiv e).put s r)).2 = (e s).2 := by
  simp

@[simp] theorem fst_get {U : Type x} (p : R × U) : (fst R U).get p = p.1 := rfl
@[simp] theorem fst_put {U : Type x} (p : R × U) (r : R) : (fst R U).put p r = (r, p.2) := rfl
@[simp] theorem snd_get {U : Type x} (p : U × R) : (snd U R).get p = p.2 := rfl
@[simp] theorem snd_put {U : Type x} (p : U × R) (r : R) : (snd U R).put p r = (p.1, r) := rfl
@[simp] theorem id_get (s : S) : (RegisterFrame.id S).get s = s := rfl
@[simp] theorem id_put (s t : S) : (RegisterFrame.id S).put s t = t := rfl

/-! ## Total lifts -/

@[simp] theorem lift_apply (L : RegisterFrame S R) (f : R → R) (s : S) :
    L.lift f s = L.put s (f (L.get s)) := rfl

@[simp] theorem get_lift (L : RegisterFrame S R) (f : R → R) (s : S) :
    L.get (L.lift f s) = f (L.get s) := L.get_put _ _

/-- A lifted map keeps the untouched part. -/
@[simp] theorem untouched_lift (L : RegisterFrame S R) (f : R → R) (s : S) :
    L.untouched (L.lift f s) = L.untouched s := untouched_put _ _ _

/-- For an explicit split `S ≃ R × U`, a lifted map keeps the `U` component. -/
theorem ofEquiv_lift_snd {U : Type x} (e : S ≃ R × U) (f : R → R) (s : S) :
    (e ((ofEquiv e).lift f s)).2 = (e s).2 := ofEquiv_put_snd e s _

@[simp] theorem lift_id (L : RegisterFrame S R) : L.lift id = id :=
  funext L.put_get

theorem lift_comp (L : RegisterFrame S R) (f g : R → R) :
    L.lift (g ∘ f) = L.lift g ∘ L.lift f := by
  funext s
  simp [L.put_put, L.get_put]

@[simp] theorem id_lift (f : S → S) : (RegisterFrame.id S).lift f = f := rfl

theorem comp_lift (a : RegisterFrame S T) (b : RegisterFrame T R) (f : R → R) :
    (a.comp b).lift f = a.lift (b.lift f) := rfl

/-! ## Effectful lifts -/

section Functor

variable {M : Type u → Type u} [Functor M] [LawfulFunctor M] {S T R : Type u}

omit [LawfulFunctor M] in
theorem liftM_apply (L : RegisterFrame S R) (f : R → M R) (s : S) :
    L.liftM f s = L.put s <$> f (L.get s) := rfl

@[simp] theorem liftM_id_frame (f : S → M S) : (RegisterFrame.id S).liftM f = f :=
  funext fun s => id_map (f s)

theorem comp_liftM (a : RegisterFrame S T) (b : RegisterFrame T R) (f : R → M R) :
    (a.comp b).liftM f = a.liftM (b.liftM f) :=
  funext fun s => comp_map (b.put (a.get s)) (a.put s) (f (b.get (a.get s)))

/-- Lifting a step whose outcomes are post-processed by `g` puts each processed outcome back:
an outcome `r` of `f (L.get s)` becomes `L.put s (g r)`. -/
theorem liftM_comp_map (L : RegisterFrame S R) (g : R → R) (f : R → M R) :
    L.liftM (fun r => g <$> f r) = fun s => (fun r => L.put s (g r)) <$> f (L.get s) :=
  funext fun s => (comp_map g (L.put s) (f (L.get s))).symm

/-- Every outcome of a lifted step keeps the untouched part. -/
theorem untouched_liftM (L : RegisterFrame S R) (f : R → M R) (s : S) :
    L.untouched <$> L.liftM f s = (fun _ => L.untouched s) <$> f (L.get s) := by
  rw [liftM_apply, ← comp_map]
  congr 1
  funext r
  exact untouched_put L s r

/-- For an explicit split `S ≃ R × U`, every outcome of a lifted step keeps the `U`
component. -/
theorem ofEquiv_liftM_snd {U : Type u} (e : S ≃ R × U) (f : R → M R) (s : S) :
    (fun t => (e t).2) <$> (ofEquiv e).liftM f s = (fun _ => (e s).2) <$> f (e s).1 := by
  rw [liftM_apply, ← comp_map]
  congr 1
  funext r
  simp

/-- For `M = Id`, the effectful lift is the total one. -/
theorem liftM_eq_lift (L : RegisterFrame S R) (f : R → R) :
    L.liftM (M := Id) f = L.lift f := rfl

end Functor

/-! ## Register files -/

section Files

variable {Reg : Type u} (V : Reg → Type v) (P : Reg → Prop) [DecidablePred P]

@[simp] theorem subset_get (regs : ∀ r, V r) (r : {r // P r}) :
    (subset V P).get regs r = regs r := rfl

/-- Putting the registers of the subset sets each of them. -/
theorem subset_put_of_mem (regs : ∀ r, V r) (x : ∀ r : {r // P r}, V r) {r : Reg} (h : P r) :
    (subset V P).put regs x r = x ⟨r, h⟩ :=
  Proofs.Machine.RegisterFrame.subset_put_of_mem V P regs x h

/-- Putting the registers of the subset keeps every other register: the untouched rest of a
register file. -/
theorem subset_put_of_not_mem (regs : ∀ r, V r) (x : ∀ r : {r // P r}, V r) {r : Reg}
    (h : ¬ P r) : (subset V P).put regs x r = regs r :=
  Proofs.Machine.RegisterFrame.subset_put_of_not_mem V P regs x h

/-- Writing a register of the subset through the frame is writing it in the whole file. -/
theorem fileSubset_lift_write {Register : Type u} {Value : Type v} [DecidableEq Register]
    (P : Register → Prop) [DecidablePred P] (dest : {r // P r}) (value : Value)
    (regs : RegisterFile Register Value) :
    (fileSubset Value P).lift (fun x => RegisterFile.write x dest value) regs =
      RegisterFile.write regs dest.1 value :=
  Proofs.Machine.RegisterFrame.fileSubset_lift_write P dest value regs

end Files

end Silmaril.Machine.RegisterFrame
