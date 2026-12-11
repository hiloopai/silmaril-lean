module

public import Silmaril.Formats.Linux.Procfs.Defs

public section

namespace Silmaril.Formats.Linux.Procfs

theorem table11_complete (k : EntryKind) : k ∈ table11 := by
  cases k <;> simp [table11]

theorem table11_length : table11.length = 19 := by decide

theorem ofName_name (k : EntryKind) : EntryKind.ofName k.name = some k := by
  cases k <;> rfl

theorem name_injective : Function.Injective EntryKind.name := by
  intro a b h
  cases a <;> cases b <;> simp [EntryKind.name] at h ⊢

theorem present_isPresent {α : Type} (value : α) :
    (Availability.present value).isPresent = true := by
  rfl

theorem absent_isNotPresent {α : Type} :
    (Availability.absent : Availability α).isPresent = false := by
  rfl

theorem table11_nodup : table11.Nodup := by
  decide

theorem root_lookup_dispatch (k : RootKind) (root : RootCapture k)
    (key : Silmaril.Formats.Linux.Pagemap.PFN) :
    RootCapture.lookup k root key =
      root.layout.map (fun layout =>
        match k with
        | .kpageflags => Silmaril.Formats.Linux.Pagemap.ProcFile.kpageflags.lookupWords layout key
        | .kpagecount => Silmaril.Formats.Linux.Pagemap.ProcFile.kpagecount.lookupWords layout key
        | .kpagecgroup => Silmaril.Formats.Linux.Pagemap.ProcFile.kpagecgroup.lookupWords layout key) := by
  cases k <;> rfl

theorem pagemap_path_pid (pid : Pid) (entry : Entry pid .pagemap)
    (ast : PagemapAst pid) (_h : entry.payload = .present ast) :
    ast.capture.metadata.pid = pid.value := by
  exact ast.pid_eq

theorem path_dispatch_kind (pid : Pid) (k : EntryKind) (entry : Entry pid k) :
    Entry.path pid k entry = "/proc/" ++ toString pid.value ++ "/" ++ k.name := by
  rfl

theorem typed_path_dispatch (path : TypedProcPath) :
    path.path = match path with
      | .rootFile entry _ => ProcPath.name (.rootFile entry)
      | .processFile pid entry _ => ProcPath.name (.processFile pid entry) := by
  cases path <;> rfl

end Silmaril.Formats.Linux.Procfs
