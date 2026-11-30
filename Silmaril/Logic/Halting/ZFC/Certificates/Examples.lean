module

import Silmaril.Logic.Halting.ZFC.Certificates.Thms

namespace Silmaril.Logic.Halting.ZFC.Certificates

open SetTheory.Inductive

-- A ZF axiom in the empty variable context, and a choice instance under universal introduction.
example : (check (.conjI (.ax (.zf 2 (.nul 0 1) #v[none, none])) (.allI (.ax (.choice 0)))) []
    (.conj ZF.emptySet SetTheory.Inductive.ZFC.choiceSentence)).isSome = true := by decide

-- Separation rejects the output name even when it occurs only as a binder.
example : (SchemaCertificate.check (.sep (0 : Fin 3) 1 2 (.all 1 (.eq 0 0)))).isSome = false :=
  by decide

-- Pairing allows coincident input names.
example : (SchemaCertificate.check (.pair (0 : Fin 3) 0 1 2)).isSome = true := by decide

private def extensionality : Formula 3 := (ZF.Axioms.ext (0 : Fin 3) 1 2).lower id

-- The free names must be assigned. The bound name can remain unassigned.
example : (AxiomCertificate.check extensionality
    (.zf 3 (.ext 0 1 2) #v[some 0, some 1, none])).isSome = true := by decide
example : (AxiomCertificate.check extensionality
    (.zf 3 (.ext 0 1 2) #v[none, some 1, none])).isSome = false := by decide

-- Universal introduction weakens every hypothesis before checking the body.
example : (check (n := 1) (.allI .hyp) [.eq 0 0] (.all (.eq 1 1))).isSome = true := by decide
example : (check (n := 1) (.allI .hyp) [.eq 0 0] (.all (.eq 0 0))).isSome = false := by decide

-- Universal elimination checks the result of the native capture-avoiding instantiation.
example : (check (n := 2) (.allE (.eq 0 1) 1 .hyp) [.all (.eq 0 1)]
    (.eq 1 0)).isSome = true := by decide
example : (check (n := 2) (.allE (.eq 0 1) 1 .hyp) [.all (.eq 0 1)]
    (.eq 0 1)).isSome = false := by decide

example : checkRefutation .hyp = false := by decide

end Silmaril.Logic.Halting.ZFC.Certificates
