module

public import Silmaril.X86.CPUID.Pages.Word
public import Silmaril.X86.CPUID.Pages.Leaf0
public import Silmaril.X86.CPUID.Pages.Leaf1
public import Silmaril.X86.CPUID.Pages.Other

/-!
# CPUID pages

The `Pages` entry point exports the fixed-width word API, lossless leaf 0 and
leaf 1 views, common basic/extended page codecs, and the raw fallback decoder.
-/
