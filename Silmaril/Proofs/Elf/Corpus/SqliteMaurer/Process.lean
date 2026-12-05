module

public import Silmaril.Elf.Corpus.SqliteMaurer.Defs
public import Silmaril.Process.Mt.MaurerSqlite.Thms

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteMaurer

open Silmaril.Elf.Corpus.SqliteMaurer
open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.X86 (Core Env)
open Silmaril.X86 (State Word)

private theorem setTh_same {σ : Type} (th : Nat → Option (TRec σ))
    (t : Nat) (r : TRec σ) : setTh th t r t = some r := by simp [setTh, upd]

private theorem setTh_twice {σ : Type} (th : Nat → Option (TRec σ))
    (t : Nat) (r s : TRec σ) : setTh (setTh th t r) t s = setTh th t s := by
  funext u
  by_cases e : u = t <;> simp [setTh, upd, e]

theorem retires_reach {X : Env Unit} {t : Nat} {C : Config} {r : TRec Core}
    {pcs : List Word} {c fin : Core} {out : Memory}
    (live : C.Live (X86.mtX X)) (present : C.th t = some r) (running : r.st = .run c)
    (run : Retires X pcs c C.ms fin out) :
    MtReach (X86.mtX X) sc Prim.table MaurerSqlite.base C (resume C t r fin out) := by
  have follow {m : Memory} (trace : Retires X pcs c m fin out) :
      MtReach (X86.mtX X) sc Prim.table MaurerSqlite.base
        (resume C t r c m) (resume C t r fin out) := by
    clear run present running
    induction trace with
    | nil => exact .refl
    | @cons pcs cur next fin before mid out hs _ ih =>
      apply Relation.ReflTransGen.head _ ih
      have first : MtStep (X86.mtX X) sc Prim.table MaurerSqlite.base
          (resume C t r cur before) (resume (resume C t r cur before) t
            { r with st := .run cur } next mid) :=
        .user live (setTh_same _ _ _) rfl ((hs t _).mpr rfl) rfl
      simpa only [resume, setTh_twice] using first
  have recEq : { r with st := .run c } = r := by cases r; simp_all
  have eq : setTh C.th t r = C.th := by
    funext u
    by_cases h : u = t
    · subst u; simp [setTh, upd, present]
    · simp [setTh, upd, h]
  have start : resume C t r c C.ms = C := by cases C; simp_all [resume]
  have path := follow run
  rwa [start] at path

private theorem decLE_eq (bs : List Byte) : decLE bs = Silmaril.X86.Ext.leValue bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change b.toNat + 256 * decLE bs = b.toNat + 256 * Silmaril.X86.Ext.leValue bs
    rw [ih]

theorem retAddr {c : Core} {m : Memory} {ra : Word} (stack : stackReturn c m ra) :
    X86.retAddr c.core m = some ra := by
  unfold X86.retAddr Prim.rd
  rw [stack]
  simp only [Option.map_some, decLE_eq, ← Silmaril.X86.Ext.leBytes_eight,
    Silmaril.X86.Ext.leValue_leBytes]
  rw [Nat.mod_eq_of_lt ra.isLt]
  simp

theorem bound_primitive {X : Env Unit} {c : Core} {m : Memory}
    {call : Prim.Std} {ra : Word} {target : Word}
    (binding : X.prims.find? (·.1 == c.core.rip) = some (target, call.id))
    (stack : stackReturn c m ra) : BoundPrimitive X call c m ra := by
  intro t o
  change Silmaril.Process.Mt.X86.step X t c m () o ↔ _
  simp only [Silmaril.Process.Mt.X86.step, binding, retAddr stack]
  rfl

theorem primK_ret (c : Core) (ra v : Word) : X86.PrimRet c.core ra v (X86.primK c ra v) := by
  refine ⟨rfl, ?_, ?_, ?_, rfl⟩
  · simp [X86.primK, State.read, State.write]
  · simp [X86.primK, State.read, State.write]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [X86.primK, State.read, State.write]

theorem commit {X : Env Unit} {C : Config} {t : Nat} {r : TRec Core} {c : Core} {ra : Word}
    (w : Wrapper) (live : C.Live (X86.mtX X)) (present : C.th t = some r) (running : r.st = .run c)
    (bound : BoundPrimitive X w.prim c C.ms ra) (can : w.enabled t (c.core.read .rdi) C.ps) :
    MtStep (X86.mtX X) sc Prim.table MaurerSqlite.base C
      { resume C t r (X86.primK c ra 0) C.ms with
        ps := ⟨upd C.ps.locks (c.core.read .rdi).toNat (w.ownerAfter t)⟩ } := by
  have step := (bound t _).2 ⟨X86.primK c ra, primK_ret c ra, rfl⟩
  have args : Prim.arg (X86.callArgs c.core) 0 = (c.core.read .rdi).toNat := rfl
  cases w with
  | enter =>
    change C.ps.locks (c.core.read .rdi).toNat = none at can
    apply MtStep.prim (M := sc) (P := Prim.table) (base := MaurerSqlite.base)
      (ret := 0) (sp := Prim.mutexLock)
      (sh2 := ⟨C.ms, ⟨upd C.ps.locks (c.core.read .rdi).toNat (some (t, 1))⟩, C.g, C.mt⟩)
      live present running trivial step rfl
    · intro d
      change C.ps.locks (Prim.arg _ 0) ≠ _
      rw [args, can]
      simp
    · refine ⟨?_, rfl, rfl, rfl, ?_⟩
      · change C.ps.locks (Prim.arg _ 0) = none
        rwa [args]
      · change PrimSt.mk _ = PrimSt.mk (upd C.ps.locks (Prim.arg _ 0) _)
        rw [args]
  | leave =>
    change C.ps.locks (c.core.read .rdi).toNat = some (t, 1) at can
    apply MtStep.prim (M := sc) (P := Prim.table) (base := MaurerSqlite.base)
      (ret := 0) (sp := Prim.mutexUnlock)
      (sh2 := ⟨C.ms, ⟨upd C.ps.locks (c.core.read .rdi).toNat none⟩, C.g, C.mt⟩)
      live present running trivial step rfl
    · change C.ps.locks (Prim.arg _ 0) = some (t, 1)
      rwa [args]
    · refine ⟨rfl, rfl, rfl, ?_⟩
      change PrimSt.mk _ = PrimSt.mk (upd C.ps.locks (Prim.arg _ 0) _)
      rw [args]

end Silmaril.Proofs.Elf.Corpus.SqliteMaurer
