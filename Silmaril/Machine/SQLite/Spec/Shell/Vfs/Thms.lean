module

public import Silmaril.Machine.SQLite.Spec.Shell.Vfs.Defs

@[expose] public section
namespace Silmaril.Machine.SQLite.Spec.Shell.Vfs

namespace Trace

variable {N Sql Cmd : Type}

theorem shell_append (a b : Trace N Sql Cmd) :
    (a ++ b).shell = a.shell ++ b.shell :=
  List.filterMap_append

theorem vfs_append (a b : Trace N Sql Cmd) :
    (a ++ b).vfs = a.vfs ++ b.vfs :=
  List.filterMap_append

theorem shell_prefix {a b : Trace N Sql Cmd} (h : a <+: b) :
    a.shell <+: b.shell := by
  obtain ⟨tail, rfl⟩ := h
  exact ⟨_, (shell_append a tail).symm⟩

theorem vfs_prefix {a b : Trace N Sql Cmd} (h : a <+: b) :
    a.vfs <+: b.vfs := by
  obtain ⟨tail, rfl⟩ := h
  exact ⟨_, (vfs_append a tail).symm⟩

theorem shell_ofShell (tr : Silmaril.Machine.SQLite.Spec.Shell.Trace Sql Cmd) :
    (ofShell (N := N) tr).shell = tr := by
  induction tr with
  | nil => rfl
  | cons head _ ih => exact congrArg (List.cons head) ih

theorem vfs_ofShell (tr : Silmaril.Machine.SQLite.Spec.Shell.Trace Sql Cmd) :
    (ofShell (N := N) tr).vfs = [] := by
  induction tr with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem vfs_ofVfs (tr : Silmaril.Machine.SQLite.Spec.Vfs.Trace N) :
    (ofVfs (Sql := Sql) (Cmd := Cmd) tr).vfs = tr := by
  induction tr with
  | nil => rfl
  | cons head _ ih => exact congrArg (List.cons head) ih

theorem shell_ofVfs (tr : Silmaril.Machine.SQLite.Spec.Vfs.Trace N) :
    (ofVfs (Sql := Sql) (Cmd := Cmd) tr).shell = [] := by
  induction tr with
  | nil => rfl
  | cons _ _ ih => exact ih

end Trace

namespace TraceSet

variable {N Sql Cmd : Type}

theorem shell_mono {L M : TraceSet N Sql Cmd} (h : L ⊆ M) : shell L ⊆ shell M :=
  fun _ ⟨tr, htr, eq⟩ => ⟨tr, h htr, eq⟩

theorem vfs_mono {L M : TraceSet N Sql Cmd} (h : L ⊆ M) : vfs L ⊆ vfs M :=
  fun _ ⟨tr, htr, eq⟩ => ⟨tr, h htr, eq⟩

theorem shell_subset_iff (L : TraceSet N Sql Cmd)
    (S : Silmaril.Machine.SQLite.Spec.Shell.TraceSet Sql Cmd) :
    shell L ⊆ S ↔ ∀ tr ∈ L, tr.shell ∈ S :=
  ⟨fun h tr htr => h ⟨tr, htr, rfl⟩, fun h _ ⟨tr, htr, eq⟩ => eq ▸ h tr htr⟩

theorem vfs_subset_iff (L : TraceSet N Sql Cmd)
    (S : Silmaril.Machine.SQLite.Spec.Vfs.TraceSet N) :
    vfs L ⊆ S ↔ ∀ tr ∈ L, tr.vfs ∈ S :=
  ⟨fun h tr htr => h ⟨tr, htr, rfl⟩, fun h _ ⟨tr, htr, eq⟩ => eq ▸ h tr htr⟩

end TraceSet

end Silmaril.Machine.SQLite.Spec.Shell.Vfs
