module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Defs
public import Silmaril.SSA.MemoryDialects.Typed.Thms
public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Languages

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.RAModelBridge
open Silmaril.SSA.SeparationInstitution
open Silmaril.SSA.MemoryDialects.Typed (standard_valid)
open scoped ProdAlg

theorem static_init {X : Type} [Nominal Nat X] {c : SchedulerRA.Tree X} {K : Finset Nat}
    (hs : HasSupp (𝔸 := Nat) c) (acts : SSA.Machine.Acts persistentLocks c) :
    Static ⟨St.init c, K⟩ := by
  intro i t ht
  have hi : i ∈ (St.init c).threads := St.mem_threads.mpr ⟨_, ht⟩
  rw [St.threads_init, Finset.mem_singleton] at hi
  subst i
  rw [St.tree_init_main hs] at ht
  rwa [Option.some.inj ht] at acts

variable {Γ : Ctx Std.sig} {l k : Std.sig.LTy} {L : LTyR (Std.thr Nat).parts Γ l}
  {γ : (Std.model Nat).env Γ} {h : Heap Nat} {s : ReleaseAcquire.Start Nat}

theorem typed_region {P : CAssn (Std.thr Nat) Γ} {r : CTm (Std.thr Nat) Γ l .reg}
    {ε : (Std.eff Nat).E Γ}
    (der : CDer (Std.specs Nat) (Std.eff Nat) (Std.ax Nat) (.reg .part L r P ε))
    (pre : h ∈ ReleaseAcquire.entry (P.sat γ)) (adm : s.admits (supp γ) h) :
    Certified s.root (startAt s.root (r.den γ) s.memory) := by
  have valid := Concurrent.region_part.mpr (standard_valid der)
  exact (ReleaseAcquire.region valid γ (by simp)).certified s h pre adm

theorem typed_label {M : LTyR (Std.thr Nat).parts Γ k} {t : CTm (Std.thr Nat) Γ l (.lab k)}
    {a : (Std.model Nat).lab k}
    (der : CDer (Std.specs Nat) (Std.eff Nat) (Std.ax Nat) (.lab .part L t M))
    (pre : h ∈ ReleaseAcquire.entry (M.at γ a)) (adm : s.admits (supp γ ∪ supp a) h) :
    Certified s.root (startAt s.root (t.den γ a) s.memory) := by
  have valid := Concurrent.label_part.mpr (standard_valid der)
  exact (ReleaseAcquire.label valid γ a (by simp)).certified s h pre adm

end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs
