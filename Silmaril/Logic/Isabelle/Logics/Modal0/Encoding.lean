module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Rules

@[expose] public section

/-! # Prefix code for the ordered modal judgments -/

namespace Silmaril.Logic.Isabelle.Logics.Modal0.Encode

/-- Prepend a unary natural to a bit stream, least significant bit first. -/
def put : Nat → Nat → Nat
  | 0, t => 2 * t + 1
  | n + 1, t => 2 * put n t

def formula : Formula → Nat → Nat
  | .atom i, t => put 0 (put i t)
  | .bot, t => put 1 t
  | .neg p, t => put 2 (formula p t)
  | .conj p q, t => put 3 (formula p (formula q t))
  | .disj p q, t => put 4 (formula p (formula q t))
  | .imp p q, t => put 5 (formula p (formula q t))
  | .box p, t => put 6 (formula p t)
  | .dia p, t => put 7 (formula p t)

def context : Context → Nat → Nat
  | [], t => put 0 t
  | p :: ps, t => put 1 (formula p (context ps t))

def judgment : Judgment → Nat
  | .seq L R => put 0 (context L (context R 0))
  | .star .left G H => put 1 (context G (context H 0))
  | .star .right G H => put 2 (context G (context H 0))
  | .pi L X R Y B D => put 3 (context L (context X (context R (context Y (context B (context D 0))))))

end Silmaril.Logic.Isabelle.Logics.Modal0.Encode
