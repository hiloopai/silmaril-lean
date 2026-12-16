module

public import Silmaril.SSA.Krishnaswami.Thread.PoolEnv.Thms

/-!
# Private lock formulas in Neel Krishnaswami's pool calculus

New protocol types for a relay of certificates of increasing level.
See NOTICES/KrishnaswamiSSA for the source revision and attribution.
-/

@[expose] public section
namespace SSA.LocalDivergence.Relay
open Nom Pool SepAlg
open scoped ProdAlg

scoped instance natNames : Nominal ℤ ℕ := Nominal.discrete _ _

/-- A finite capacity or the exact private name of a predecessor. -/
abbrev Credit := ℕ ⊕ ℤ

def permits : Credit → ℤ → ℕ → Prop
  | .inl k, _, n => n < k
  | .inr a, x, _ => a = x

/-- A level certificate names the credential lock and the predecessor's key. -/
inductive Formula where
  | channel
  | done
  | credential (c : Credit)
  | sign (y x : ℤ) (n : ℕ)
  | send (wire y : ℤ) (c : Credit) (i : ℕ)
  deriving DecidableEq

/-- The two sides announce a credential id and disclose a key in that order.
A proof message carries the whole held cell of the named certificate lock. -/
inductive Msg where
  | idle
  | hello (y : ℤ)
  | key (x : ℤ)
  | proof (ℓ y x : ℤ) (n : ℕ)
  deriving DecidableEq

/-- An exclusive register. -/
abbrev World := Option (Excl Msg)
abbrev PartR := Part ℤ World Formula

inductive Op where
  | pick
  | read
  | write
  | wait
  deriving DecidableEq

def Op.arg : Op → Type
  | .write => Msg
  | _ => Unit

def Op.ret : Op → Type
  | .pick => ℤ × ℕ
  | .read => Msg
  | .write => Unit
  | .wait => PEmpty

abbrev sig : ActSig := ⟨Op, Op.arg, Op.ret⟩
abbrev Code (X : Type) := Tree (thrSigF ℤ Formula sig).R X
abbrev Config (X : Type) := Cfg ℤ sig World Formula X

end SSA.LocalDivergence.Relay
