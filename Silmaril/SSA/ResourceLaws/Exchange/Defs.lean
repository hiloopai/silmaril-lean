module

public import Silmaril.SSA.ResourceLaws.Refill.Thms

/-! Neel Krishnaswami's λ_lab with assertions, theory §§5.4 and 8.4.
A semantic nonfreeing condition. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.ResourceLaws

open Nom SepAlg Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- No successful step makes space for a previously incompatible part.
On finite heaps this follows from domain inclusion, even if cell values change. -/
def ReflectsFit (I : Model 𝔸 S W) (b : I.sig.Act) : Prop :=
  ∀ {w B x u}, I.M.Exits (Tree.op b) w B x u → ∀ {q v}, Join u q v → ∃ t, Join w q t

end SSA.ResourceLaws
