module

public import Silmaril.X86.SqliteGetters.Defs
import Silmaril.Proofs.X86.SqliteGetters.Sound

@[expose] public section

namespace Silmaril.X86.SqliteGetters

open Ext (Mem)

theorem guard_sound {body : Body} {g : Guard} {rel : BitVec 8} {nullOffset : Nat}
    (enc : GuardEncoding g body rel nullOffset) : GuardCorrect g body :=
  Silmaril.Proofs.X86.SqliteGetters.guardSound enc

theorem pager_sound {body : Body} {member : Nat} {disp : BitVec 32}
    (lea : At body 0 4 (.lea .q .rax (Mem.ofReg .rdi none disp))) (ret : At body 4 1 .ret)
    (offset : disp.signExtend 64 = BitVec.ofNat 64 member) : PagerCorrect member body :=
  Silmaril.Proofs.X86.SqliteGetters.pagerSound lea ret offset

theorem sourceid_sound {body : Body} {address : Nat} {bytes : List Byte} {disp : BitVec 32}
    (lea : At body 0 7 (.lea .q .rax (Mem.ofRip disp))) (ret : At body 7 1 .ret)
    (offset : BitVec.ofNat 64 body.address + 7#64 + disp.signExtend 64 = BitVec.ofNat 64 address) :
    SourceIdCorrect address bytes body :=
  Silmaril.Proofs.X86.SqliteGetters.sourceIdSound lea ret offset

theorem libversion_sound {body : Body} {slot address : Nat} {bytes : List Byte} {disp : BitVec 32}
    (load : At body 0 7 (.load .q .rax (Mem.ofRip disp))) (ret : At body 7 1 .ret)
    (offset : BitVec.ofNat 64 body.address + 7#64 + disp.signExtend 64 = BitVec.ofNat 64 slot) :
    LibversionCorrect slot address bytes body :=
  Silmaril.Proofs.X86.SqliteGetters.libversionSound load ret offset

end Silmaril.X86.SqliteGetters
