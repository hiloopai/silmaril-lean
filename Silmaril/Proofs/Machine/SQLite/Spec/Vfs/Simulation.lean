module

public import Silmaril.Machine.SQLite.Spec.Vfs.Defs

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SqliteVfs

variable {N N' : Type}

/-! ## Honest simulation of `storeStep` under injective name mappings

Each operation on a mapped name against a corresponding store yields the same
response and preserves store correspondence. The three operations are proved
separately so that each response type is concrete. -/

private theorem set_corresponds [DecidableEq N] [DecidableEq N']
    {f : N → N'} (hf : Function.Injective f)
    {s : Store N} {s' : Store N'}
    (hcorr : Store.Corresponds f s s')
    (name : N) (path : String) (file : Option Bytes) :
    Store.Corresponds f (s.set name path file) (s'.set (f name) path file) := by
  intro n p
  simp only [Store.set]
  by_cases hn : n = name ∧ p = path
  · obtain ⟨rfl, rfl⟩ := hn
    simp
  · have hfn : ¬(f n = f name ∧ p = path) := by
      intro ⟨hfe, hpe⟩
      exact hn ⟨hf hfe, hpe⟩
    simp [hn, hfn, hcorr n p]

theorem storeStep_read_sim [DecidableEq N] [DecidableEq N']
    (f : N → N') (_hf : Function.Injective f)
    (name : N) (path : String) (offset count : Nat)
    (s : Store N) (s' : Store N')
    (hcorr : Store.Corresponds f s s') :
    (storeStep s' (.read (f name) path offset count)).1 =
    (storeStep s (.read name path offset count)).1 ∧
    Store.Corresponds f (storeStep s (.read name path offset count)).2
                        (storeStep s' (.read (f name) path offset count)).2 := by
  simp only [storeStep, hcorr name path]
  split <;> exact ⟨rfl, hcorr⟩

theorem storeStep_write_sim [DecidableEq N] [DecidableEq N']
    (f : N → N') (hf : Function.Injective f)
    (name : N) (path : String) (offset : Nat) (data : Bytes)
    (s : Store N) (s' : Store N')
    (hcorr : Store.Corresponds f s s') :
    (storeStep s' (.write (f name) path offset data)).1 =
    (storeStep s (.write name path offset data)).1 ∧
    Store.Corresponds f (storeStep s (.write name path offset data)).2
                        (storeStep s' (.write (f name) path offset data)).2 := by
  simp only [storeStep, hcorr name path]
  split
  · exact ⟨rfl, hcorr⟩
  next file _ =>
    exact ⟨rfl, set_corresponds hf hcorr name path _⟩

theorem storeStep_fileSize_sim [DecidableEq N] [DecidableEq N']
    (f : N → N') (_hf : Function.Injective f)
    (name : N) (path : String)
    (s : Store N) (s' : Store N')
    (hcorr : Store.Corresponds f s s') :
    (storeStep s' (.fileSize (f name) path)).1 =
    (storeStep s (.fileSize name path)).1 ∧
    Store.Corresponds f (storeStep s (.fileSize name path)).2
                        (storeStep s' (.fileSize (f name) path)).2 := by
  simp only [storeStep, hcorr name path]
  split <;> exact ⟨rfl, hcorr⟩

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs
