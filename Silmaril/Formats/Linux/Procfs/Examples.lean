module

import Silmaril.Formats.Linux.Procfs.Thms

namespace Silmaril.Formats.Linux.Procfs

private def pid : Pid := ⟨42⟩
private def text (s : String) : ByteText := ⟨s.toUTF8.toList⟩

private def status : Entry .status :=
  { pid := pid
    payload := .present { fields := [(text "Name", text "demo")], raw := text "Name:\tdemo\n" } }

private def capture : Silmaril.Formats.Linux.Pagemap.PageTableCapture :=
  { metadata := ⟨42, 12, .little, ⟨.guardWp, .maskPayload, true, .unknown⟩⟩
    pagemap := [.whole (.leaf 8 0x8000000000000000) 0] }

private def disclosedCapture := capture

private def redactedCapture : Silmaril.Formats.Linux.Pagemap.PageTableCapture :=
  { capture with metadata.context.canSeePayload := false }

private def wrongCapture : Silmaril.Formats.Linux.Pagemap.PageTableCapture :=
  { capture with metadata.pid := 7 }


private def cwd : Entry .cwd :=
  { pid := pid, payload := .present { target := text "/work/repo" } }

private def fd : Entry .fd :=
  { pid := pid, payload := .present { descriptors :=
      [{ number := some 0, raw := text "0 -> /dev/null" },
       { number := some 1, raw := text "1 -> pipe:[9]" }] } }

private def mem : Entry .mem :=
  { pid := pid, payload := .present { offset := 4096, bytes := ⟨[0, 255, 10]⟩ } }

private def statm : Entry .statm :=
  { pid := pid
    payload := .present
      { sizePages := some 10, residentPages := some 7, sharedPages := some 2,
        textPages := some 3, libraryPages := some 1, dataPages := some 4, dirtyPages := some 0,
        raw := text "10 7 2 3 1 4 0\n" } }

example : Entry.path .status status = "/proc/" ++ toString status.pid.value ++ "/" ++ EntryKind.name .status := by rfl
example : Entry.path .cwd cwd = "/proc/" ++ toString cwd.pid.value ++ "/" ++ EntryKind.name .cwd := by rfl
example : Entry.path .fd fd = "/proc/" ++ toString fd.pid.value ++ "/" ++ EntryKind.name .fd := by rfl
example : Entry.path .statm statm = "/proc/" ++ toString statm.pid.value ++ "/" ++ EntryKind.name .statm := by rfl
example : mem.payload.isPresent = true := by rfl
example : (PagemapAst.ofCapture pid disclosedCapture).map (fun ast =>
    ast.parsed.map (fun state => (state.lookupPage ⟨0⟩).map (fun page => page.observation))) =
    .ok (.ok (some (.ok ⟨.present (.disclosed 0), none, some false, some false, .clear, false⟩))) := by rfl
example : (PagemapAst.ofCapture pid redactedCapture).map (fun ast =>
    ast.parsed.map (fun state => (state.lookupPage ⟨0⟩).map (fun page => page.observation))) =
    .ok (.ok (some (.ok ⟨.present .redacted, none, some false, some false, .clear, false⟩))) := by rfl
example : PagemapAst.ofCapture pid wrongCapture = .error (.pidMismatch 42 7) := by rfl
example : ProcPath.name (.rootFile .kpagecount) = "/proc/kpagecount" := by rfl
example : ProcPath.name (.processFile pid .pagemap) =
    "/proc/" ++ toString pid.value ++ "/" ++ EntryKind.name .pagemap := by rfl
example : TypedProcPath.path (.rootFile .kpageflags
    (RootCapture.ofCapture .kpageflags .little (.whole (.leaf 8 0) 0))) =
    "/proc/kpageflags" := by rfl
example : (RootCapture.ofCapture .kpagecount .little
    (.whole (.leaf 8 0) 0)).layout.isOk := by rfl
example : (table11.map EntryKind.name).length = 19 := by decide
example : EntryKind.name .smapsRollup = "smaps_rollup" := rfl
example : (EntryKind.name .pagemap = EntryKind.name .pagemap) := by rfl

end Silmaril.Formats.Linux.Procfs
