module

public import Silmaril.SSA.SSAClosure.Semantics.Thms
public import Silmaril.SSA.SSAClosure.Scope.Thms

/-!
# A recursive closure passed out of its creation scope

Start with a continuation saving a number. Build an unbounded chain of
continuations of the same class, each saving the previous one. The last
activation calls through its argument, without naming the original site.
-/

@[expose] public section

namespace SSA.Closure.Examples

inductive Kind where
  | reply
  | grow

abbrev num : SortTy Unit Kind := .base (.inl ())
abbrev reply : SortTy Unit Kind := .base (.inr .reply)

def schema : Schema where
  Ground := Unit
  Kind := Kind
  arg
    | .reply => .unit
    | .grow => .prod num reply
  sites := [(.reply, [num]), (.reply, [reply]), (.grow, [])]
  POp := Unit
  EOp := Empty
  psrc _ := num
  ptrg _ := .sum .unit num
  esrc := Empty.elim
  etrg := Empty.elim

def machine : Runtime schema where
  ground _ := Nat
  pureOp
    | _, 0 => .inl ()
    | _, n + 1 => .inr n
  effectOp f := f.elim

abbrev finish : schema.Site .reply [num] := .here
abbrev wrap : schema.Site .reply [reply] := .there .here
abbrev grow : schema.Site .grow [] := .there (.there .here)

def one {S : Sig} {Γ : Ctx S} {A : S.Ty} (x : Var Γ A) : Ren [A] Γ
  | _, .z => x

def closed {S : Sig} {Γ : Ctx S} : Ren [] Γ := fun _ x => nomatch x

/-- Locals at the branch are the payload, test, saved continuation,
counter and original pair, in that order. -/
def loop : Body schema num [.prod num reply] :=
  .letpair (.var .z) (.pop () (.var (.s .z)) (.case (.var .z)
    (.call (k := .reply) (.var (.s (.s .z))) .unit)
    (.label wrap (one (.s (.s .z))) (.label grow closed
      (.call (k := .grow) (.var .z) (.pair (.var (.s (.s .z))) (.var (.s .z))))))))

/-- The two inputs are the depth and the number to be retrieved. -/
def program : Program schema [num, num] num where
  main := .label finish (one (.s .z)) (.label grow closed
    (.call (k := .grow) (.var .z) (.pair (.var (.s (.s .z))) (.var (.s .z)))))
  block
    | .here => .ret (.var (.s .z))
    | .there .here => .call (k := .reply) (.var (.s .z)) .unit
    | .there (.there .here) => loop

/-- Semantic continuation after n wrapping steps. -/
def chain (saved : Nat) : Nat → machine.val reply
  | 0 => Datum.saved finish (.pair .unit (.atom saved))
  | n + 1 => Datum.saved wrap (.pair .unit (chain saved n))

def depth {M : Schema} {G : M.Ground → Type} : {A : M.T} → Datum M G A → Nat
  | _, .atom _ | _, .unit => 0
  | _, .saved _ e => depth e + 1
  | _, .pair x y => max (depth x) (depth y)
  | _, .inl x | _, .inr x => depth x

end SSA.Closure.Examples
