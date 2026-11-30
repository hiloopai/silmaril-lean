module
public import Silmaril.Formats.Lemon.Semantics.Defs
import Silmaril.Proofs.Formats.Lemon.GrammarCertificate

namespace Silmaril.Formats.Lemon.Semantics

public theorem Tree.wrapFolds_erase {T : Type} (tree : Tree T) (steps : List Table.FoldStep) :
    (tree.wrapFolds steps).eraseFolds = tree.eraseFolds :=
  Proofs.Formats.Lemon.GrammarCertificate.wrapFolds_erase tree steps

public theorem Tree.eraseFoldForest_eq_map {T : Type} (trees : List (Tree T)) :
    Tree.eraseFoldForest trees = trees.map Tree.eraseFolds :=
  Proofs.Formats.Lemon.GrammarCertificate.eraseFoldForest_eq_map trees

/-- A successful finite check supplies every local premise of the grammar proof. -/
public theorem Policy.local_of_check {Q : Type} [DecidableEq Q] {policy : Policy Q}
    (checked : policy.check = true) : Local policy :=
  Proofs.Formats.Lemon.GrammarCertificate.local_of_check checked

variable {Q T : Type} [DecidableEq Q] {policy : Policy Q} {capacity : Nat}

/-- Reductions preserve the stack yield. A shift appends its original token. -/
public theorem Derives.yield_eq {look : Look T} {stack : List (Frame Q T)} {out : Outcome Q T}
    {trace : Trace T} {n : Nat} (d : Derives policy capacity look stack out trace n) :
    out.yield = stackYield stack ++ look.consumed :=
  Proofs.Formats.Lemon.GrammarCertificate.derives_yield d

/-- The root preserves original terminal names, payloads and their order. -/
public theorem Stream.yield_eq {eof : T} {tokens : List (Token T)} {stack : List (Frame Q T)}
    {root : Frame Q T} {trace : Trace T} {bound : Nat}
    (d : Stream policy capacity eof tokens stack root trace bound) :
    root.tree.yield = stackYield stack ++ tokens :=
  Proofs.Formats.Lemon.GrammarCertificate.stream_yield d

end Silmaril.Formats.Lemon.Semantics
