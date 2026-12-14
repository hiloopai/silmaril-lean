module

public import Silmaril.Languages.Python.Source.Scope.Defs

/-! # Source-independent lexical collection and resolution certificates

The data and equations are supplied explicitly. This interface neither runs the
analyzer nor exposes its private implementation, and does not certify parsing.
-/

@[expose] public section
namespace Silmaril.Languages.Python.Source

/-- Separate checked phase results, retaining the concrete lexical and scope
outputs for downstream compiler proofs. No successful analyzer result is assumed. -/
structure ScopeCertificate (source : Module) (mode : AnnotationMode := .eager)
    (policy : NonlocalPolicy := .reject) where
  lexical : LexicalTree
  tree : ScopeTree
  collected : collectLexical source mode = .ok lexical
  inferred : (inferLexical lexical policy).map Subtype.val = .ok tree

end Silmaril.Languages.Python.Source
