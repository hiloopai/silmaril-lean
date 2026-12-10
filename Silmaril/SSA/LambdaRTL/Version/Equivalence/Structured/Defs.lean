module

public import Silmaril.SSA.LambdaRTL.Loop.Thms
public import Silmaril.SSA.LambdaRTL.RoundTrip.Thms

/-! Versioning for the existing structured self-recursive region syntax.
A loop handler installs its own packet layout for back edges. A join handler
restores the enclosing layout, even if the label shadows an outer label. -/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured

universe v w
variable {V W L : Type w} {F : Type v}

/-- Forget recursion only for collecting syntactic reads and register support. -/
def skeleton : Loop.Region V L F → Region V L F
  | .br ℓ a => .br ℓ a
  | .let1 x o r => .let1 x o (skeleton r)
  | .let2 x y o r => .let2 x y o (skeleton r)
  | .case o x r y s => .case o x (skeleton r) y (skeleton s)
  | .join r ℓ x t | .loop r ℓ x t => .join (skeleton r) ℓ x (skeleton t)

/-- Rename all registers, preserving lexical label scopes and recursion. -/
def rename (f : V → W) : Loop.Region V L F → Loop.Region W L F
  | .br ℓ a => .br ℓ (a.rename f)
  | .let1 x o r => .let1 (f x) (o.rename f) (rename f r)
  | .let2 x y o r => .let2 (f x) (f y) (o.rename f) (rename f r)
  | .case o x r y s => .case (o.rename f) (f x) (rename f r) (f y) (rename f s)
  | .join r ℓ x t => .join (rename f r) ℓ (f x) (rename f t)
  | .loop r ℓ x t => .loop (rename f r) ℓ (f x) (rename f t)

/-- The structured analogue of Version.unpack. -/
def unpack : List V → V × ℕ → ℕ → Loop.Region (V × ℕ) L F → Loop.Region (V × ℕ) L F
  | [], _, _, b => b
  | y :: ys, src, d, b =>
      .let2 (y, d + 1) (y, d + 2) (.val (.var src)) (unpack ys (y, d + 2) (d + 2) b)

def handler (x : V) (ys : List V) (d : ℕ) (b : Loop.Region (V × ℕ) L F) :
    Loop.Region (V × ℕ) L F :=
  .let2 (x, d + 2) (x, d + 3) (.val (.var (x, d + 1))) (unpack ys (x, d + 3) (d + 3) b)

variable [DecidableEq V] [DecidableEq L]

/-- Extend the acyclic versioner. Only the final clause puts the label
and its live-ins in scope on both sides. -/
def version (env : L → Option (List V)) (live : List V) (cur : V → ℕ) (d : ℕ) :
    Loop.Region V L F → Loop.Region (V × ℕ) L F
  | .br ℓ a => .ofAcyclic (Version.version env live cur d (.br ℓ a))
  | .let1 x o r =>
      .let1 (x, d + 1) (rnOp cur o) (version env live (setv cur x (d + 1)) (d + 1) r)
  | .let2 x y o r =>
      .let2 (x, d + 1) (y, d + 2) (rnOp cur o)
        (version env live (setv (setv cur x (d + 1)) y (d + 2)) (d + 2) r)
  | .case o x r y s =>
      .case (rnOp cur o) (x, d + 1) (version env live (setv cur x (d + 1)) (d + 1) r)
        (y, d + 1) (version env live (setv cur y (d + 1)) (d + 1) s)
  | .join r ℓ x t =>
      let ys := liveIns (skeleton t) x live
      .join (version (setl env ℓ ys) (ys ++ live).dedup cur d r) ℓ (x, d + 1)
        (handler x ys d (version env live (unpackCur ys (setv cur x (d + 2)) (d + 3))
          (d + 3 + 2 * ys.length) t))
  | .loop r ℓ x t =>
      let ys := liveIns (skeleton t) x live
      let env' := setl env ℓ ys
      let live' := (ys ++ live).dedup
      .loop (version env' live' cur d r) ℓ (x, d + 1)
        (handler x ys d (version env' live' (unpackCur ys (setv cur x (d + 2)) (d + 3))
          (d + 3 + 2 * ys.length) t))

def versionTop (r : Loop.Region V L F) : Loop.Region (V × ℕ) L F :=
  version (fun _ => none) [] (fun _ => 0) 0 r

end Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured
