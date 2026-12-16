module

public import Silmaril.SSA.MixedDerivations.Instruction.Defs
public import Silmaril.SSA.MixedSafety.Heap.Defs
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms

/-! A client of the atomic signature. Reserve the empty resource at
each value, allocate an atomic cell and observe a separate heap entry
while owning the full protocol token. -/

noncomputable section
@[expose] public section
namespace Silmaril.SSA.MixedDerivations.Allocation
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open SSA.Guarded.Ref
open scoped ProdAlg

abbrev W := State ℕ Unit

local instance : SepAlg W := (inferInstance : NomSepAlg ℕ W).toSepAlg
local instance : SepAlg (SSA.Part ℕ W Unit) := (inferInstance : NomSepAlg ℕ (SSA.Part ℕ W Unit)).toSepAlg

abbrev interp : Interpretation ℕ Atomic.sig W where
  base := Std.base ℕ
  pop := Std.popD16
  pop_smul := Std.pop_smulD16
  loc := .loc
  ofName a := a
  ofName_smul _ _ := rfl
  flip := ⟨.inl .flip, rfl, rfl⟩
  Observable _ P := NoCell P

abbrev threads : ThrModel interp where
  Fml := Unit
  sem _ := {emp}
  sem_smul π _ _ hp := by
    rw [Set.mem_singleton_iff] at hp ⊢
    rw [hp, NomSepAlg.smul_emp]
  lvl _ := 0
  lvl_smul _ _ := rfl
  tid := .tid
  tidN := ⟨id, id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  lck := .lck
  lckN := ⟨id, id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

def app (_ : Unit) (_ : Val ℕ) : threads.Fml := ()

def actions : ActSig.Hom ℕ (Ref.actSigOf Atomic.sig interp.base) (Atomic.asig ℕ) where
  kind := id
  arg _ := id
  ret _ := id
  arg_smul _ _ _ := rfl
  ret_smul _ _ _ := rfl

theorem replies : actions.RetBij := fun _ => Function.bijective_id

theorem injective : actions.Inj := ⟨Function.injective_id, fun _ => Function.injective_id⟩

/-- Own the entire protocol share at the returned name. -/
def share (l : ℕ) : Set W := {w | ∃ c : ACell Unit, c.q = 1 ∧ w = (emp, FMap.single l c)}

def allocSpec : Spec interp (.inr .allocAt) where
  G := .unit
  pre _ _ := {emp}
  post _ _ l := share l
  pre_smul π _ _ _ h := by
    rw [Set.mem_singleton_iff] at h ⊢
    rw [h, NomSepAlg.smul_emp]
  post_smul π _ _ _ _ h := by
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨π • c, hc, Prod.ext (NomSepAlg.smul_emp π) (FMap.smul_single π _ c)⟩

/-- Only atomic allocation is specified by this client. -/
def unspecified (k : Atomic.sig.EOp) : Spec interp k where
  G := .unit
  pre _ _ := ∅
  post _ _ _ := ∅
  pre_smul _ _ _ _ h := h.elim
  post_smul _ _ _ _ _ h := h.elim

def specs : Specs interp where
  sp
    | .inr .allocAt => allocSpec
    | .inr .cas => unspecified _
    | .inr .xchg => unspecified _
    | .inr .unshare => unspecified _
    | .inl _ => unspecified _
  fresh _ := False
  ax _ _ _ _ := False

end Silmaril.SSA.MixedDerivations.Allocation
