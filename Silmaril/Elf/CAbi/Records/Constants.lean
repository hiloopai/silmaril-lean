module

public import Init.Data.UInt

/-! Numeric constants for symbols, dynamic entries and notes. Note values are grouped by
their use in elf(5). The core group still requires OS and machine context. Numeric values
come from glibc's elf/elf.h and binutils' include/elf/common.h.

Dynamic tags are `Int64` because `Elf64_Dyn.d_tag` is an `Elf64_Sxword`. Flag words are
`UInt64` because they are carried in `d_un.d_val`. The generic tags and `DF_*` flags are the
gABI 4.3 draft Table 8.1 and Table 8.3 (elf(5) lists the subset up to `DT_RUNPATH` and the
processor range). The GNU and Sun groups are OS- and vendor-range values from glibc 2.40
`elf/elf.h`; their meaning is defined by those implementations, not by the gABI. -/

@[expose] public section

namespace Silmaril.Elf.CAbi.Records

namespace Constants

def STB_LOCAL : UInt8 := 0
def STB_GLOBAL : UInt8 := 1
def STB_WEAK : UInt8 := 2
def STB_LOOS : UInt8 := 10
def STB_HIOS : UInt8 := 12
def STB_LOPROC : UInt8 := 13
def STB_HIPROC : UInt8 := 15

def STT_NOTYPE : UInt8 := 0
def STT_OBJECT : UInt8 := 1
def STT_FUNC : UInt8 := 2
def STT_SECTION : UInt8 := 3
def STT_FILE : UInt8 := 4
def STT_COMMON : UInt8 := 5
def STT_TLS : UInt8 := 6
def STT_LOOS : UInt8 := 10
def STT_HIOS : UInt8 := 12
def STT_LOPROC : UInt8 := 13
def STT_HIPROC : UInt8 := 15

def STV_DEFAULT : UInt8 := 0
def STV_INTERNAL : UInt8 := 1
def STV_HIDDEN : UInt8 := 2
def STV_PROTECTED : UInt8 := 3

def SHN_UNDEF : UInt16 := 0
def SHN_LORESERVE : UInt16 := 0xff00
def SHN_XINDEX : UInt16 := 0xffff
def SHN_ABS : UInt16 := 0xfff1
def SHN_COMMON : UInt16 := 0xfff2

def SHN_LOPROC : UInt16 := 0xff00
def SHN_HIPROC : UInt16 := 0xff1f
def SHN_LOOS : UInt16 := 0xff20
def SHN_HIOS : UInt16 := 0xff3f
def SHN_HIRESERVE : UInt16 := 0xffff
def PN_XNUM : UInt16 := 0xffff
def STN_UNDEF : UInt32 := 0

def STB_GNU_UNIQUE : UInt8 := 10
def STT_GNU_IFUNC : UInt8 := 10

/-! ## Dynamic tags (`Elf64_Dyn.d_tag`) -/

namespace Dynamic

def DT_NULL : Int64 := 0
def DT_NEEDED : Int64 := 1
def DT_PLTRELSZ : Int64 := 2
def DT_PLTGOT : Int64 := 3
def DT_HASH : Int64 := 4
def DT_STRTAB : Int64 := 5
def DT_SYMTAB : Int64 := 6
def DT_RELA : Int64 := 7
def DT_RELASZ : Int64 := 8
def DT_RELAENT : Int64 := 9
def DT_STRSZ : Int64 := 10
def DT_SYMENT : Int64 := 11
def DT_INIT : Int64 := 12
def DT_FINI : Int64 := 13
def DT_SONAME : Int64 := 14
def DT_RPATH : Int64 := 15
def DT_SYMBOLIC : Int64 := 16
def DT_REL : Int64 := 17
def DT_RELSZ : Int64 := 18
def DT_RELENT : Int64 := 19
def DT_PLTREL : Int64 := 20
def DT_DEBUG : Int64 := 21
def DT_TEXTREL : Int64 := 22
def DT_JMPREL : Int64 := 23
def DT_BIND_NOW : Int64 := 24
def DT_INIT_ARRAY : Int64 := 25
def DT_FINI_ARRAY : Int64 := 26
def DT_INIT_ARRAYSZ : Int64 := 27
def DT_FINI_ARRAYSZ : Int64 := 28
def DT_RUNPATH : Int64 := 29
def DT_FLAGS : Int64 := 30
/-- The start of the range governed by the even/odd `d_un` encoding rule. It shares its
value with `DT_PREINIT_ARRAY`. -/
def DT_ENCODING : Int64 := 32
def DT_PREINIT_ARRAY : Int64 := 32
def DT_PREINIT_ARRAYSZ : Int64 := 33
def DT_SYMTAB_SHNDX : Int64 := 34
def DT_RELRSZ : Int64 := 35
def DT_RELR : Int64 := 36
def DT_RELRENT : Int64 := 37
/-- gABI 4.3 draft only; glibc 2.40 does not define it. -/
def DT_SYMTABSZ : Int64 := 39
def DT_LOOS : Int64 := 0x6000000d
def DT_HIOS : Int64 := 0x6ffff000
def DT_LOPROC : Int64 := 0x70000000
def DT_HIPROC : Int64 := 0x7fffffff

/-! `DT_FLAGS` bits. -/

def DF_ORIGIN : UInt64 := 0x1
def DF_SYMBOLIC : UInt64 := 0x2
def DF_TEXTREL : UInt64 := 0x4
def DF_BIND_NOW : UInt64 := 0x8
def DF_STATIC_TLS : UInt64 := 0x10

/-! GNU tags between `DT_HIOS` and `DT_LOPROC`, where the encoding rule does not apply.
glibc groups them into a value range, an address range and the versioning tags. -/

namespace Gnu

def DT_VALRNGLO : Int64 := 0x6ffffd00
def DT_GNU_PRELINKED : Int64 := 0x6ffffdf5
def DT_GNU_CONFLICTSZ : Int64 := 0x6ffffdf6
def DT_GNU_LIBLISTSZ : Int64 := 0x6ffffdf7
def DT_CHECKSUM : Int64 := 0x6ffffdf8
def DT_PLTPADSZ : Int64 := 0x6ffffdf9
def DT_MOVEENT : Int64 := 0x6ffffdfa
def DT_MOVESZ : Int64 := 0x6ffffdfb
def DT_FEATURE_1 : Int64 := 0x6ffffdfc
def DT_POSFLAG_1 : Int64 := 0x6ffffdfd
def DT_SYMINSZ : Int64 := 0x6ffffdfe
def DT_SYMINENT : Int64 := 0x6ffffdff
def DT_VALRNGHI : Int64 := 0x6ffffdff

def DT_ADDRRNGLO : Int64 := 0x6ffffe00
def DT_GNU_HASH : Int64 := 0x6ffffef5
def DT_TLSDESC_PLT : Int64 := 0x6ffffef6
def DT_TLSDESC_GOT : Int64 := 0x6ffffef7
def DT_GNU_CONFLICT : Int64 := 0x6ffffef8
def DT_GNU_LIBLIST : Int64 := 0x6ffffef9
def DT_CONFIG : Int64 := 0x6ffffefa
def DT_DEPAUDIT : Int64 := 0x6ffffefb
def DT_AUDIT : Int64 := 0x6ffffefc
def DT_PLTPAD : Int64 := 0x6ffffefd
def DT_MOVETAB : Int64 := 0x6ffffefe
def DT_SYMINFO : Int64 := 0x6ffffeff
def DT_ADDRRNGHI : Int64 := 0x6ffffeff

def DT_VERSYM : Int64 := 0x6ffffff0
def DT_RELACOUNT : Int64 := 0x6ffffff9
def DT_RELCOUNT : Int64 := 0x6ffffffa
def DT_FLAGS_1 : Int64 := 0x6ffffffb
def DT_VERDEF : Int64 := 0x6ffffffc
def DT_VERDEFNUM : Int64 := 0x6ffffffd
def DT_VERNEED : Int64 := 0x6ffffffe
def DT_VERNEEDNUM : Int64 := 0x6fffffff

/-! `DT_FLAGS_1` bits. -/

def DF_1_NOW : UInt64 := 0x00000001
def DF_1_GLOBAL : UInt64 := 0x00000002
def DF_1_GROUP : UInt64 := 0x00000004
def DF_1_NODELETE : UInt64 := 0x00000008
def DF_1_LOADFLTR : UInt64 := 0x00000010
def DF_1_INITFIRST : UInt64 := 0x00000020
def DF_1_NOOPEN : UInt64 := 0x00000040
def DF_1_ORIGIN : UInt64 := 0x00000080
def DF_1_DIRECT : UInt64 := 0x00000100
def DF_1_TRANS : UInt64 := 0x00000200
def DF_1_INTERPOSE : UInt64 := 0x00000400
def DF_1_NODEFLIB : UInt64 := 0x00000800
def DF_1_NODUMP : UInt64 := 0x00001000
def DF_1_CONFALT : UInt64 := 0x00002000
def DF_1_ENDFILTEE : UInt64 := 0x00004000
def DF_1_DISPRELDNE : UInt64 := 0x00008000
def DF_1_DISPRELPND : UInt64 := 0x00010000
def DF_1_NODIRECT : UInt64 := 0x00020000
def DF_1_IGNMULDEF : UInt64 := 0x00040000
def DF_1_NOKSYMS : UInt64 := 0x00080000
def DF_1_NOHDR : UInt64 := 0x00100000
def DF_1_EDITED : UInt64 := 0x00200000
def DF_1_NORELOC : UInt64 := 0x00400000
def DF_1_SYMINTPOSE : UInt64 := 0x00800000
def DF_1_GLOBAUDIT : UInt64 := 0x01000000
def DF_1_SINGLETON : UInt64 := 0x02000000
def DF_1_STUB : UInt64 := 0x04000000
def DF_1_PIE : UInt64 := 0x08000000
def DF_1_KMOD : UInt64 := 0x10000000
def DF_1_WEAKFILTER : UInt64 := 0x20000000
def DF_1_NOCOMMON : UInt64 := 0x40000000

/-! `DT_FEATURE_1` and `DT_POSFLAG_1` bits. -/

def DTF_1_PARINIT : UInt64 := 0x1
def DTF_1_CONFEXP : UInt64 := 0x2
def DF_P1_LAZYLOAD : UInt64 := 0x1
def DF_P1_GROUPPERM : UInt64 := 0x2

end Gnu

/-! x86-64 psABI tags, in the processor range (glibc 2.40 `elf.h`). They follow the
encoding rule: `DT_X86_64_PLT` is an address, the other two are sizes. -/

namespace X86_64

def DT_X86_64_PLT : Int64 := 0x70000000
def DT_X86_64_PLTSZ : Int64 := 0x70000001
def DT_X86_64_PLTENT : Int64 := 0x70000003

end X86_64

/-! Sun filter tags, which glibc implements, in the processor range. -/

namespace Sun

def DT_AUXILIARY : Int64 := 0x7ffffffd
def DT_FILTER : Int64 := 0x7fffffff

end Sun

end Dynamic

namespace CoreNote

def NT_PRSTATUS : UInt32 := 1
def NT_FPREGSET : UInt32 := 2
def NT_PRPSINFO : UInt32 := 3
def NT_PRXREG : UInt32 := 4
def NT_TASKSTRUCT : UInt32 := 4
def NT_PLATFORM : UInt32 := 5
def NT_AUXV : UInt32 := 6
def NT_GWINDOWS : UInt32 := 7
def NT_ASRS : UInt32 := 8
def NT_PSTATUS : UInt32 := 10
def NT_PSINFO : UInt32 := 13
def NT_PRCRED : UInt32 := 14
def NT_UTSNAME : UInt32 := 15
def NT_LWPSTATUS : UInt32 := 16
def NT_LWPSINFO : UInt32 := 17
def NT_PRFPXREG : UInt32 := 20
def NT_SIGINFO : UInt32 := 0x53494749
def NT_FILE : UInt32 := 0x46494c45
def NT_PRXFPREG : UInt32 := 0x46e62b7f
def NT_PPC_VMX : UInt32 := 0x100
def NT_PPC_SPE : UInt32 := 0x101
def NT_PPC_VSX : UInt32 := 0x102
def NT_386_TLS : UInt32 := 0x200
def NT_386_IOPERM : UInt32 := 0x201
def NT_X86_XSTATE : UInt32 := 0x202
def NT_S390_HIGH_GPRS : UInt32 := 0x300
def NT_S390_TIMER : UInt32 := 0x301
def NT_S390_TODCMP : UInt32 := 0x302
def NT_S390_TODPREG : UInt32 := 0x303
def NT_S390_CTRS : UInt32 := 0x304
def NT_S390_PREFIX : UInt32 := 0x305
def NT_S390_LAST_BREAK : UInt32 := 0x306
def NT_S390_SYSTEM_CALL : UInt32 := 0x307
def NT_S390_TDB : UInt32 := 0x308
def NT_ARM_VFP : UInt32 := 0x400
def NT_ARM_TLS : UInt32 := 0x401
def NT_ARM_HW_BREAK : UInt32 := 0x402
def NT_ARM_HW_WATCH : UInt32 := 0x403
def NT_ARM_SYSTEM_CALL : UInt32 := 0x404

end CoreNote

namespace GnuNote

def NT_GNU_ABI_TAG : UInt32 := 1
def ELF_NOTE_OS_LINUX : UInt32 := 0
def ELF_NOTE_OS_GNU : UInt32 := 1
def NT_GNU_HWCAP : UInt32 := 2
def NT_GNU_BUILD_ID : UInt32 := 3
def NT_GNU_GOLD_VERSION : UInt32 := 4
/-- glibc 2.40 `elf.h`. glibc's loader accepts a `PT_GNU_PROPERTY` note only with
`p_align` 8 on ELF64 (`_dl_process_pt_gnu_property`). -/
def NT_GNU_PROPERTY_TYPE_0 : UInt32 := 5
def ELF_NOTE_OS_SOLARIS2 : UInt32 := 2
def ELF_NOTE_OS_FREEBSD : UInt32 := 3

end GnuNote

namespace OtherNote

def NT_VERSION : UInt32 := 1
def NT_ARCH : UInt32 := 2

end OtherNote

end Constants

end Silmaril.Elf.CAbi.Records
