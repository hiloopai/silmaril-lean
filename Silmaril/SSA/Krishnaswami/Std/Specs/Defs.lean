module

public import Silmaril.SSA.Krishnaswami.Std.Model.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Judge.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Specs.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The standard model: the specifications of the actions (notes/concurrent/syntax.md 3.8)

* `Std.readSpec`, `Std.writeSpec`, `Std.allocSpec`, `Std.freeSpec`, `Std.chSpec`: the triples

      { v : Val. l ↦ v }   read(l)       { x. x = v ∧ l ↦ v }
      { l ↦ − }            write(l, v)   { l ↦ v }
      { emp }              alloc(v)      { l. l ↦ v },   and `l` is new
      { l ↦ − }            free(l)       { emp }
      { emp }              ch()          { emp }

  Each is valid (`Ref.Spec.Valid`): (I0) and (I2), and for `alloc` (I7), the result is new.
* `Std.specs`: the `Ref.Specs` of the model.  `Std.specs_valid`: each specification is valid.
* The attributes of the actions.  `read` is read-only (I6).  `read`, `write`, `free` and `alloc` are
  deterministic (I7): the outcomes of `alloc` differ in the name that is made, which is bound in
  the outcome, so they are one outcome.  The choice of the scheduler is neither.
* `Std.pt l v`: the assertion `l ↦ v`.  `Std.ptAny l`: `l ↦ −`.  The pre- and postconditions of the
  specifications are these assertions (`read_preAt`, …).
-/

@[expose] public section

namespace SSA

open Nom SepAlg Heap

open scoped Pointwise

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## Heaps with one cell -/

omit [Infinite 𝔸] in
theorem single_val_self (l : 𝔸) (v : Val 𝔸) : (Heap.single l v).val l = some v := by
  rw [Heap.single_val, ite_eq_left rfl]

/-! ## The specifications -/

/-- `{ v : Val. l ↦ v } read(l) { x. x = v ∧ l ↦ v }` -/
def readSpec : Ref.Spec (model 𝔸) SEOp.read where
  G := .base .val
  pre := fun (l : 𝔸) (v : Val 𝔸) => {Heap.single l v}
  post := fun (l : 𝔸) (v : Val 𝔸) (x : Val 𝔸) => {h | x = v ∧ h = Heap.single l v}
  pre_smul := fun π (l : 𝔸) (v : Val 𝔸) h hh => by
    obtain rfl : h = Heap.single l v := hh
    exact Heap.smul_single π l v
  post_smul := fun π (l : 𝔸) (v : Val 𝔸) (x : Val 𝔸) h hh => by
    obtain ⟨rfl, rfl⟩ : x = v ∧ h = Heap.single l v := hh
    exact ⟨rfl, Heap.smul_single π l x⟩

/-- `{ l ↦ − } write(l, v) { l ↦ v }` -/
def writeSpec : Ref.Spec (model 𝔸) SEOp.write where
  G := .unit
  pre := fun (a : 𝔸 × Val 𝔸) _ => {h | ∃ v', h = Heap.single a.1 v'}
  post := fun (a : 𝔸 × Val 𝔸) _ _ => {Heap.single a.1 a.2}
  pre_smul := fun π (a : 𝔸 × Val 𝔸) _ h hh => by
    obtain ⟨v', rfl⟩ : ∃ v', h = Heap.single a.1 v' := hh
    exact ⟨π • v', Heap.smul_single π a.1 v'⟩
  post_smul := fun π (a : 𝔸 × Val 𝔸) _ _ h hh => by
    obtain rfl : h = Heap.single a.1 a.2 := hh
    exact Heap.smul_single π a.1 a.2

/-- `{ emp } alloc(v) { l. l ↦ v }` -/
def allocSpec : Ref.Spec (model 𝔸) SEOp.alloc where
  G := .unit
  pre := fun _ _ => {emp}
  post := fun (v : Val 𝔸) _ (l : 𝔸) => {Heap.single l v}
  pre_smul := fun π _ _ h hh => by
    obtain rfl : h = emp := hh
    exact NomSepAlg.smul_emp π
  post_smul := fun π (v : Val 𝔸) _ (l : 𝔸) h hh => by
    obtain rfl : h = Heap.single l v := hh
    exact Heap.smul_single π l v

/-- `{ l ↦ − } free(l) { emp }` -/
def freeSpec : Ref.Spec (model 𝔸) SEOp.free where
  G := .unit
  pre := fun (l : 𝔸) _ => {h | ∃ v, h = Heap.single l v}
  post := fun _ _ _ => {emp}
  pre_smul := fun π (l : 𝔸) _ h hh => by
    obtain ⟨v, rfl⟩ : ∃ v, h = Heap.single l v := hh
    exact ⟨π • v, Heap.smul_single π l v⟩
  post_smul := fun π _ _ _ h hh => by
    obtain rfl : h = emp := hh
    exact NomSepAlg.smul_emp π

/-- `{ emp } ch() { emp }` -/
def chSpec : Ref.Spec (model 𝔸) SEOp.ch where
  G := .unit
  pre := fun _ _ => {emp}
  post := fun _ _ _ => {emp}
  pre_smul := fun π _ _ h hh => by
    obtain rfl : h = emp := hh
    exact NomSepAlg.smul_emp π
  post_smul := fun π _ _ _ h hh => by
    obtain rfl : h = emp := hh
    exact NomSepAlg.smul_emp π

variable (𝔸) in
/-- The specifications of the standard model.  `alloc` is the fresh action.  There is no region
axiom. -/
def specs : Ref.Specs (model 𝔸) where
  sp
    | .read => readSpec
    | .write => writeSpec
    | .alloc => allocSpec
    | .free => freeSpec
    | .ch => chSpec
  fresh f := f = SEOp.alloc
  ax := fun _ _ _ _ => False

/-! ## The assertions `l ↦ v` and `l ↦ −` -/

section Assn

variable {Γ : Ctx sig}

/-- `l ↦ v` -/
def pt (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val)) :
    Ref.Assn (model 𝔸) Γ :=
  ⟨fun γ => {h | h = Heap.single ((model 𝔸).val l γ) ((model 𝔸).val v γ)}, fun π γ h hh => by
    obtain rfl : h = Heap.single ((model 𝔸).val l γ) ((model 𝔸).val v γ) := hh
    rw [(model 𝔸).val_smul, (model 𝔸).val_smul]
    exact Heap.smul_single π _ _⟩

/-- `l ↦ −` -/
def ptAny (l : Tm sig .pure Γ (.base .loc)) : Ref.Assn (model 𝔸) Γ :=
  ⟨fun γ => {h | ∃ v, h = Heap.single ((model 𝔸).val l γ) v}, fun π γ h hh => by
    obtain ⟨v, rfl⟩ := hh
    rw [(model 𝔸).val_smul]
    exact ⟨π • v, Heap.smul_single π _ _⟩⟩

end Assn

end Std

end SSA
