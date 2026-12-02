module

public import Silmaril.Logic.ACL2.X86Run.WithStep.NoTlbWalkBoundary.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.NoTlbWalkBoundary.Source

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.NoTlbWalkBoundary

open Standard Object Translated Status

def operations (member ctri : Binary) (walk : Walk) : List (Name × AppView.Operation) :=
  [(⟨"X86ISA", "IA32E-LA-TO-PA-PML4-TABLE"⟩, ⟨11, walk⟩),
   AppView.binary ⟨"X86ISA", "CTRI"⟩ ctri,
   AppView.binary ⟨"ACL2", "MEMBER-EQUAL"⟩ member,
   AppView.unary appViewName appView,
   AppView.unary ⟨"COMMON-LISP", "NOT"⟩ logicalNot,
   AppView.binary ⟨"ACL2", "LOGEXT"⟩ Rip.logext,
   AppView.binary ⟨"ACL2", "LOGHEAD$INLINE"⟩ loghead,
   AppView.binary ⟨"COMMON-LISP", "ASH"⟩ ash,
   AppView.binary ⟨"ACL2", "MV-NTH"⟩ mvNth,
   AppView.unary ⟨"X86ISA", "CR3BITS->PDB$INLINE"⟩ pageDirectoryBase,
   AppView.unary ⟨"X86ISA", "CR3BITS-FIX$INLINE"⟩ (loghead (integer 64)),
   (⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩,
    ⟨3, fun args => partSelectWidthLow (args 0) (args 1) (args 2)⟩)]

def eval (member ctri : Binary) (walk : Walk) (scope : List Name) (body : Raw)
    (h : (lower (AppView.signatureOf (operations member ctri walk)) scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower (AppView.signatureOf (operations member ctri walk)) scope body).get h).eval
    (AppView.interpretationOf (operations member ctri walk)) args

end Silmaril.Logic.ACL2.X86Run.WithStep.NoTlbWalkBoundary
