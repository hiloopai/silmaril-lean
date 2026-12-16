module

public import Silmaril.SSA.KrishnaswamiDec16.Std.Specs.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Judge.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Model.Thms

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

/-! ## The specifications -/

/-- `{ v : Val. l ↦ v } read(l) { x. x = v ∧ l ↦ v }` -/
def readSpec : Ref.Spec (model 𝔸).toInterpretation SEOpD16.read where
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
def writeSpec : Ref.Spec (model 𝔸).toInterpretation SEOpD16.write where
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
def allocSpec : Ref.Spec (model 𝔸).toInterpretation SEOpD16.alloc where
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
def freeSpec : Ref.Spec (model 𝔸).toInterpretation SEOpD16.free where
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
def flipSpec : Ref.Spec (model 𝔸).toInterpretation SEOpD16.flip where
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
def specs : Ref.Specs (model 𝔸).toInterpretation where
  sp
    | .read => readSpec
    | .write => writeSpec
    | .alloc => allocSpec
    | .free => freeSpec
    | .flip => flipSpec
  fresh f := f = SEOpD16.alloc
  ax := fun _ _ _ _ => False

/-! ## The assertions `l ↦ v` and `l ↦ −` -/

section Assn

variable {Γ : Ctx sigD16}

/-- `l ↦ v` -/
noncomputable def pt (l : Tm sigD16 .pure Γ (.base .loc)) (v : Tm sigD16 .pure Γ (.base .val)) :
    Ref.Assn (model 𝔸).toInterpretation Γ :=
  ⟨fun γ => {Heap.single ((model 𝔸).val l γ) ((model 𝔸).val v γ)}, fun π γ h hh => by
    obtain rfl : h = Heap.single ((model 𝔸).val l γ) ((model 𝔸).val v γ) := hh
    rw [(model 𝔸).val_smul, (model 𝔸).val_smul]
    exact Heap.smul_single π _ _⟩

/-- `l ↦ −` -/
def ptAny (l : Tm sigD16 .pure Γ (.base .loc)) : Ref.Assn (model 𝔸).toInterpretation Γ :=
  ⟨fun γ => {h | ∃ v, h = Heap.single ((model 𝔸).val l γ) v}, fun π γ h hh => by
    obtain ⟨v, rfl⟩ := hh
    rw [(model 𝔸).val_smul]
    exact ⟨π • v, Heap.smul_single π _ _⟩⟩

end Assn

end SC.Std

end SSA.Designated
