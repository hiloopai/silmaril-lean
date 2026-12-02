module

public import Silmaril.Logic.ACL2.X86Run.WithStep.TranslationRemainingInputs.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.TranslationRemainingInputs.Source
public import Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.TranslationRemainingInputs

open Standard Object Translated Status

def checkedInputs (args : Fin 9 → Object) : Object :=
  TranslationKeyInputs.eval TranslationKeyInputs.Source.selectFormals
    TranslationKeyInputs.Source.select (by decide) args

def operations : List (Name × AppView.Operation) :=
  [AppView.binary ⟨"ACL2", "MEMBER-EQUAL"⟩ memberEqual,
   AppView.unary ⟨"COMMON-LISP", "ENDP"⟩ (fun value => ofBool (!value.consp)),
   AppView.unary ⟨"COMMON-LISP", "CAR"⟩ car,
   AppView.unary ⟨"COMMON-LISP", "CDR"⟩ cdr,
   AppView.binary ⟨"X86ISA", "CTRI"⟩ ctr,
   AppView.binary ⟨"X86ISA", "CTRI$A"⟩ ctr,
   AppView.unary ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩ supervisor,
   AppView.unary ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS$A"⟩ supervisor,
   AppView.unary ⟨"X86ISA", "N32$INLINE"⟩ ReadIp.n32,
   AppView.unary ⟨"X86ISA", "N22$INLINE"⟩ n22,
   AppView.unary ⟨"X86ISA", "CR0BITS-FIX$INLINE"⟩ ReadIp.n32,
   AppView.unary ⟨"X86ISA", "CR4BITS-FIX$INLINE"⟩ (loghead (integer 26)),
   AppView.unary ⟨"X86ISA", "CR0BITS->WP$INLINE"⟩ wpBit,
   AppView.unary ⟨"X86ISA", "CR4BITS->SMEP$INLINE"⟩ smepBit,
   AppView.unary ⟨"X86ISA", "CR4BITS->SMAP$INLINE"⟩ smapBit,
   AppView.unary ⟨"X86ISA", "SEGMENT-SELECTORBITS-FIX"⟩ (loghead (integer 16)),
   AppView.unary ⟨"X86ISA", "SEGMENT-SELECTORBITS->RPL$INLINE"⟩ rpl,
   AppView.binary ⟨"X86ISA", "SEG-VISIBLEI"⟩ AddressModeDispatch.visible,
   AppView.binary ⟨"ACL2", "LOGHEAD$INLINE"⟩ loghead,
   (⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩,
     ⟨3, fun args => partSelectWidthLow (args 0) (args 1) (args 2)⟩),
   (AppView.Source.xrName, ⟨3, fun args => persistentRead (args 0) (args 1) (args 2)⟩),
   (Source.checkedInputsName, ⟨9, checkedInputs⟩)]

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.WithStep.TranslationRemainingInputs
