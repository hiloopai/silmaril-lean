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
    pagemap := [] }


private def cwd : Entry .cwd :=
  { pid := pid, payload := .present { target := text "/work/repo" } }

private def fd : Entry .fd :=
  { pid := pid, payload := .present { descriptors := [text "0", text "1"] } }

private def mem : Entry .mem :=
  { pid := pid, payload := .present { offset := 4096, bytes := ⟨[0, 255, 10]⟩ } }

private def pagemap : Entry .pagemap :=
  { pid := pid
    payload := .present (PagemapAst.ofCapture capture) }

example : Entry.path .status status = "/proc/" ++ toString status.pid.value ++ "/" ++ EntryKind.name .status := by rfl
example : Entry.path .pagemap pagemap = "/proc/" ++ toString pagemap.pid.value ++ "/" ++ EntryKind.name .pagemap := by rfl
example : Entry.path .cwd cwd = "/proc/" ++ toString cwd.pid.value ++ "/" ++ EntryKind.name .cwd := by rfl
example : Entry.path .fd fd = "/proc/" ++ toString fd.pid.value ++ "/" ++ EntryKind.name .fd := by rfl
example : mem.payload.isPresent = true := by rfl
example : (table11.map EntryKind.name).length = 19 := by decide
example : EntryKind.name .smapsRollup = "smaps_rollup" := rfl
example : (EntryKind.name .pagemap = EntryKind.name .pagemap) := by rfl

end Silmaril.Formats.Linux.Procfs
