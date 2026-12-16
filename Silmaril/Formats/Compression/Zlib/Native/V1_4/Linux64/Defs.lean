module

public import Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64.Deflate.Defs
public import Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64.Inflate.Defs
public import Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64.Gz.Defs

@[expose] public section
namespace Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64

def ZLIB_VERSION := "1.4"
def ZLIB_VERNUM : Nat := 0x1400
def sourceCommit := "99623ef7097352da7993ba614161fd6a311e046e"
def archiveSha256 := "02dd159783677a749c04adbdd02b55b8a2bcc7e054f51b76b549199a916ad584"
abbrev target := ScalarABI.Target.x86_64SysV
def buildFlags := ["-std=gnu11", "-DHAVE_UNISTD_H", "-D_LARGEFILE64_SOURCE=1"]

end Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64
