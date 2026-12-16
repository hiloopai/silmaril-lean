module

public import Silmaril.SSA.MixedSCBounds.Pool.Thms

/-! A singleton pool executing one typed machine action and
returning its reply. Used to test whether a difference in local
outcomes survives scheduling. -/

@[expose] public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom
variable (𝔸 : Type) [DecidableEq 𝔸] (S : ActSig.{0})
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

noncomputable def probe (k : S.Kind) (a : S.Arg k) : St 𝔸 S (S.Ret k) :=
  St.init (SSA.Tree.node ⟨.inl k, a⟩ SSA.Tree.ret)

end Silmaril.SSA.MixedSCBounds
