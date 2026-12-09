module

public import Silmaril.Machine.SQLite.Spec.Vfs.Defs

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SqliteVfs

variable {N N' : Type} {α : Type}

/-! ## Program-level simulation

An end-to-end theorem: running a `Free N α` program against a `Store N`
(via `storeHandler`) produces the same result as running the name-transported
program against a corresponding `Store N'`. Proved by structural induction on
`Free`, composing the per-step simulation at each operation. -/

/-- Program-level simulation: running `p.fold storeHandler` on `s` and
    `(p.mapName f).fold storeHandler` on a corresponding `s'` yields the
    same result value and final stores that still correspond.

    This lifts the per-step simulation to entire programs by structural
    induction on the free tree, matching each `Op` constructor to resolve
    the dependent response types. -/
theorem fold_simulation [DecidableEq N] [DecidableEq N']
    (f : N → N') (hf : Function.Injective f) :
    (p : Free N α) → ∀ (s : Store N) (s' : Store N'),
    Store.Corresponds f s s' →
    SimResult f ((p.fold storeHandler).run s)
               (((p.mapName f).fold storeHandler).run s')
  | .pure _ => fun _ _ hcorr => ⟨rfl, hcorr⟩
  | .op (.read name path offset count) k => fun s s' hcorr => by
    -- Both sides reduce (definitionally) to: run storeStep, then fold continuation.
    show SimResult f
      (let (r, s₁) := storeStep s (.read name path offset count)
       ((k r).fold storeHandler).run s₁)
      (let (r', s₁') := storeStep s' (.read (f name) path offset count)
       (((k r').mapName f).fold storeHandler).run s₁')
    -- Align the match via correspondence
    simp only [storeStep, hcorr name path]
    split
    · exact fold_simulation f hf (k (.error .invalidHandle)) s s' hcorr
    · next file _ =>
        exact fold_simulation f hf (k (readFile file offset count)) s s' hcorr
  | .op (.write name path offset data) k => fun s s' hcorr => by
    show SimResult f
      (let (r, s₁) := storeStep s (.write name path offset data)
       ((k r).fold storeHandler).run s₁)
      (let (r', s₁') := storeStep s' (.write (f name) path offset data)
       (((k r').mapName f).fold storeHandler).run s₁')
    simp only [storeStep, hcorr name path]
    split
    · exact fold_simulation f hf (k (.error .invalidHandle)) s s' hcorr
    · next file _ =>
        apply fold_simulation f hf (k (.ok ())) _ _ _
        intro n p
        simp only [Store.set]
        by_cases hn : n = name ∧ p = path
        · obtain ⟨rfl, rfl⟩ := hn; simp
        · have hfn : ¬(f n = f name ∧ p = path) := by
            intro ⟨hfe, hpe⟩; exact hn ⟨hf hfe, hpe⟩
          simp [hn, hfn, hcorr n p]
  | .op (.fileSize name path) k => fun s s' hcorr => by
    show SimResult f
      (let (r, s₁) := storeStep s (.fileSize name path)
       ((k r).fold storeHandler).run s₁)
      (let (r', s₁') := storeStep s' (.fileSize (f name) path)
       (((k r').mapName f).fold storeHandler).run s₁')
    simp only [storeStep, hcorr name path]
    split
    · exact fold_simulation f hf (k (.error .invalidHandle)) s s' hcorr
    · next file _ =>
        exact fold_simulation f hf (k (.ok file.length)) s s' hcorr

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs
