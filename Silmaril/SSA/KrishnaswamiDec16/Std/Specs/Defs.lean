module

public import Silmaril.SSA.Krishnaswami.Std.Specs.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Model.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Judge.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Specs.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Heap

open scoped Pointwise

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The specifications -/

/-- `{ v : Val. l ↦ v } read(l) { x. x = v ∧ l ↦ v }` -/
def readSpecD16 : Ref.SpecD16 (modelD16 𝔸) SEOpD16.read where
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
def writeSpecD16 : Ref.SpecD16 (modelD16 𝔸) SEOpD16.write where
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
def allocSpecD16 : Ref.SpecD16 (modelD16 𝔸) SEOpD16.alloc where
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
def freeSpecD16 : Ref.SpecD16 (modelD16 𝔸) SEOpD16.free where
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
def flipSpec : Ref.SpecD16 (modelD16 𝔸) SEOpD16.flip where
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
def specsD16 : Ref.SpecsD16 (modelD16 𝔸) where
  sp
    | .read => readSpecD16
    | .write => writeSpecD16
    | .alloc => allocSpecD16
    | .free => freeSpecD16
    | .flip => flipSpec
  fresh f := f = SEOpD16.alloc
  ax := fun _ _ _ _ => False

/-! ## The assertions `l ↦ v` and `l ↦ −` -/

section Assn

variable {Γ : Ctx sigD16}

/-- `l ↦ v` -/
noncomputable def ptD16 (l : Tm sigD16 .pure Γ (.base .loc)) (v : Tm sigD16 .pure Γ (.base .val)) :
    Ref.AssnD16 (modelD16 𝔸) Γ :=
  ⟨fun γ => {Heap.single ((modelD16 𝔸).val l γ) ((modelD16 𝔸).val v γ)}, fun π γ h hh => by
    obtain rfl : h = Heap.single ((modelD16 𝔸).val l γ) ((modelD16 𝔸).val v γ) := hh
    rw [(modelD16 𝔸).val_smul, (modelD16 𝔸).val_smul]
    exact Heap.smul_single π _ _⟩

/-- `l ↦ −` -/
def ptAnyD16 (l : Tm sigD16 .pure Γ (.base .loc)) : Ref.AssnD16 (modelD16 𝔸) Γ :=
  ⟨fun γ => {h | ∃ v, h = Heap.single ((modelD16 𝔸).val l γ) v}, fun π γ h hh => by
    obtain ⟨v, rfl⟩ := hh
    rw [(modelD16 𝔸).val_smul]
    exact ⟨π • v, Heap.smul_single π _ _⟩⟩

end Assn

end Std

end SSA
