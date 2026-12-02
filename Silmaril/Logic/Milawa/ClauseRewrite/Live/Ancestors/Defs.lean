module

public import Silmaril.Logic.Milawa.Level8.EqTrace.Defs
public import Silmaril.Logic.Milawa.World.Defs

@[expose] public section

namespace Silmaril.Milawa.ClauseRewrite.Live

open Level8.EqTrace (negative? objectCompare termCounts)

def isQuote : Term → Bool
  | .quote _ => true
  | _ => false

def atomic : Term → Bool
  | .var _ | .quote _ => true
  | _ => false

mutual
  def subterm (needle : Term) (term : Term) : Bool :=
    needle == term || match term with
    | .call _ args | .lambda _ _ args => subtermArgs needle args
    | _ => false

  def subtermArgs (needle : Term) : Arguments → Bool
    | .nil => false
    | .cons first rest => subterm needle first || subtermArgs needle rest
end

mutual
  def pseudoVariant : Term → Term → Bool
    | .var _, y => !isQuote y
    | .quote x, y => y == .quote x
    | .call f xs, .call g ys => f == g && pseudoVariantArgs xs ys
    | .lambda xs body left, .lambda ys other right =>
      xs == ys && body == other && pseudoVariantArgs left right
    | _, _ => false

  def pseudoVariantArgs : Arguments → Arguments → Bool
    | .cons x xs, .cons y ys => pseudoVariant x y && pseudoVariantArgs xs ys
    | _, _ => true
end

def sameOperator (x y : Term) : Bool :=
  match x, y with
  | .call f _, .call g _ => f == g
  | .lambda xs body _, .lambda ys other _ => xs == ys && body == other
  | _, _ => false

mutual
  /-- RW.WORSE-TERMP, including the pseudo-variant cutoff before descending
  into arguments. Lambda bodies participate in operator equality only. -/
  def worse (x y : Term) : Bool :=
    if basicWorse x y then true else if pseudoVariant x y then false else
      match x with
      | .call _ args | .lambda _ _ args => someSubtermWorseArgs args y
      | _ => false
  termination_by (sizeOf x + sizeOf y, 1)

  def basicWorse (x y : Term) : Bool :=
    match x, y with
    | .quote a, .quote b => objectCompare b a == .lt
    | .quote _, _ => false
    | _, .quote _ => true
    | .var _, _ => false
    | x, .var name => subterm (.var name) x
    | .call f xs, .call g ys => f == g && !pseudoVariantArgs xs ys && correspondingWorse xs ys
    | .lambda xs body as, .lambda ys other bs =>
      xs == ys && body == other && !pseudoVariantArgs as bs && correspondingWorse as bs
    | _, _ => false
  termination_by (sizeOf x + sizeOf y, 0)

  def someSubtermWorse (x y : Term) : Bool :=
    if (match x with | .var _ => true | _ => false) then x == y
    else
      (if pseudoVariant x y then x == y else basicWorse x y) ||
      match x with
      | .call _ args | .lambda _ _ args => someSubtermWorseArgs args y
      | _ => false
  termination_by (sizeOf x + sizeOf y, 1)

  def someSubtermWorseArgs (xs : Arguments) (y : Term) : Bool :=
    match xs with
    | .nil => false
    | .cons x rest => someSubtermWorse x y || someSubtermWorseArgs rest y
  termination_by (sizeOf xs + sizeOf y, 1)

  /-- Pairwise source comparison. A worse corresponding argument is needed,
  and an uglier argument on the right vetoes the result. -/
  def correspondingWorse (xs ys : Arguments) : Bool :=
    let (veto, grows) := corresponding xs ys
    !veto && grows
  termination_by (sizeOf xs + sizeOf ys, 2)

  def corresponding (xs ys : Arguments) : Bool × Bool :=
    match xs, ys with
    | .cons x xs, .cons y ys =>
      let (veto, grows) := corresponding xs ys
      ((atomic x && !atomic y) || worse y x || veto, worse x y || grows)
    | _, _ => (false, false)
  termination_by (sizeOf xs + sizeOf ys, 1)
end

/-- A conditional rewrite frame has a single rule token. The guts and
function count are determined by the term, as in RW.ANFRAME. -/
structure Ancestor where
  term : Term
  rule : Rule
  deriving Repr

def Ancestor.guts (frame : Ancestor) : Term :=
  ((negative? frame.term).map Prod.snd).getD frame.term

def functionCount (term : Term) : Nat := (termCounts term).2.1

def worseOrEqual (x y : Term) : Bool := if pseudoVariant x y then x == y else worse x y

def earlierBigger (guts : Term) (count : Nat) (token : Rule) (ancestors : List Ancestor) : Bool :=
  ancestors.any fun prior =>
    token == prior.rule &&
      (count < functionCount prior.guts ||
        (count == functionCount prior.guts && worseOrEqual guts prior.guts))

def ancestorsCheckAux (term guts : Term) (count : Nat) (token : Rule) : List Ancestor → Bool
  | [] => false
  | prior :: rest =>
    let priorCount := functionCount prior.guts
    if term == prior.term || guts == prior.guts then true
    else if token == prior.rule then
      ((priorCount < count || (priorCount == count && worseOrEqual guts prior.guts)) &&
        sameOperator guts prior.guts) || ancestorsCheckAux term guts count token rest
    else
      (priorCount ≤ count && worseOrEqual guts prior.guts &&
        !earlierBigger guts count prior.rule rest) || ancestorsCheckAux term guts count token rest

def ancestorsCheck (term : Term) (rule : Rule) (stack : List Ancestor) : Bool :=
  let guts := (Ancestor.mk term rule).guts
  ancestorsCheckAux term guts (functionCount guts) rule stack

end Silmaril.Milawa.ClauseRewrite.Live
