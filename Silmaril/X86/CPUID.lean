module

public import Silmaril.X86.CPUID.Defs
public import Silmaril.X86.CPUID.Thms
public import Silmaril.X86.CPUID.Indexed.Thms

/-!
# Abstract CPUID data

The public entry point for the first x86 abstract-data instance.  Raw leaf and
subleaf observations are lossless; feature interpretation and lawfulness are
separate predicates.
-/
