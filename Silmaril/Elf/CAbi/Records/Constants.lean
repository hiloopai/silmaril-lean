module

public import Init.Data.UInt

/-! Numeric constants for symbols and notes. Note values are grouped by their use
in elf(5). The core group still requires OS and machine context. Numeric values
come from glibc's elf/elf.h and binutils' include/elf/common.h. -/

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
def ELF_NOTE_OS_SOLARIS2 : UInt32 := 2
def ELF_NOTE_OS_FREEBSD : UInt32 := 3

end GnuNote

namespace OtherNote

def NT_VERSION : UInt32 := 1
def NT_ARCH : UInt32 := 2

end OtherNote

end Constants

end Silmaril.Elf.CAbi.Records
