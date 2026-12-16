module

import Silmaril.Dwarf.Names.Links.Thms
meta import Silmaril.Dwarf.Names.Links.Defs

open Silmaril.Dwarf Silmaril.Dwarf.Names.Index Silmaril.Dwarf.Names.Links

private def name (n : UInt8) : Info.Attribute := ⟨3, 8, .octets [n]⟩
private def cu : Info.DebugUnit :=
  ⟨⟨⟨4, .info, 256⟩, .v5, .dwarf32, 8, 0, .compile, 281⟩,
   ⟨268, 269, none, 1, 0x11, true, []⟩,
   [.entry ⟨269, 272, some 268, 2, 0x39, true, [name 78]⟩,
    .entry ⟨272, 275, some 269, 2, 0x39, true, [name 77]⟩,
    .entry ⟨275, 278, some 272, 3, 0x13, false, [name 65]⟩,
    .close 278 279, .close 279 280, .close 280 281]⟩

private def ctx (e : Wire.Endian := .little) : Context :=
  { info := ⟨{ units := [cu] }, fun _ _ => none, e⟩ }

-- Independent Python hashlib.md5(b"C9N\0C9M\0D\x13A\x03\x08A\0\0").digest()[8:].
private def a : Entry := ⟨10, 22, 0x13, .cu 256, 19, .entry 0, some 0x3248e84668c60ec8⟩
private def n : Entry := ⟨0, 3, 0x39, .cu 256, 13, .absent, none⟩
private def m : Entry := ⟨3, 6, 0x39, .cu 256, 16, .entry 0, none⟩
private def tab (x : Entry := a) (ps : List Entry := [n]) : Table :=
  ⟨.dwarf32, ⟨[256], [], []⟩, [], [], [], 1000, [⟨[65], 2, 10, 23, [x]⟩], ps⟩

#guard (check (ctx .little) 4 (tab a)).isOk
#guard (check (ctx .big) 4 (tab { a with typeHash := some 0xc80ec66846e84832 })).isOk
#guard !(check (ctx .little) 4 (tab { a with typeHash := some 0 })).isOk
#guard !(check (ctx .little) 4 (tab { a with tag := 0x24 })).isOk
#guard !(check (ctx .little) 4 (tab { a with die := 20 })).isOk
#guard !(check (ctx .little) 4 (tab { a with parent := .entry 10 })).isOk
#guard !(check (ctx .little) 4 (tab a [n, m])).isOk
#guard (check (ctx .little) 4 (tab { a with parent := .entry 3 } [n, m])).isOk
#guard !(check (ctx .little) 4 (tab a [{ n with parent := .entry 10 }])).isOk
#guard !(check (ctx .little) 5 (tab a)).isOk
#guard !(check (ctx .little) 4 (tab a) 1).isOk

private def pubs : PublicSet := ⟨.dwarf32, 256, 25, [⟨[65], 256, 19⟩]⟩
#guard (checkPublic (ctx .little) 4 .types pubs).isOk
#guard !(checkPublic (ctx .little) 4 .names pubs).isOk
#guard !(checkPublic (ctx .little) 4 .types { pubs with size := 26 }).isOk
#guard !(checkPublic (ctx .little) 4 .types { pubs with symbols := [⟨[66], 256, 19⟩] }).isOk

-- Unit selection in isolation. The foreign signature alone is ambiguous.
private def stub (id : Info.UnitId) (k : Info.Kind) : Info.DebugUnit :=
  { cu with header := { cu.header with id, kind := k } }
private def cat : Info.Catalog := { units := [
  stub ⟨4, .info, 128⟩ (.skeleton 9), stub ⟨8, .dwo, 32⟩ (.splitCompile 9),
  stub ⟨8, .dwo, 0⟩ (.splitType 7 24), stub ⟨9, .dwo, 0⟩ (.splitType 7 24)] }

#guard (owner cat 4 (.foreign 7 (some 128))).toOption.map (·.header.id.objectId) == some 8
#guard !(owner cat 4 (.foreign 7 none)).isOk
#guard !(owner cat 4 (.foreign 8 (some 128))).isOk
#guard !(owner cat 4 (.foreign 7 (some 0))).isOk
#guard !(owner { units := [cu, cu] } 4 (.cu 256)).isOk

private def proxy (off : Nat) : Info.Target :=
  ⟨cu, ⟨283, 286, some 268, 2, 0x13, false, [⟨0x47, 0x11, .unsigned off⟩]⟩⟩

#guard (effective (ctx .little).info 3 (proxy 19) 2).toOption == some (some [65])
#guard !(effective (ctx .little).info 3 (proxy 20) 2).isOk
#guard !(effective (ctx .little).info 3 (proxy 19) 1).isOk

example : spellings .v5 0x39 none none = [anonymous] := by decide +kernel
example : spellings .v5 0x2e (some [65]) (some [66]) = [[65], [66]] := by decide +kernel
