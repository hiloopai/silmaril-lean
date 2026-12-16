module

public import Silmaril.SSA.ResourceLaws.Exchange.Defs

import Silmaril.Proofs.SSA.ResourceLaws.Exchange

/-! Neel Krishnaswami's λ_lab with assertions, theory §5.4.
New nominal step exchange proof. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws

open Nom SepAlg Ref Machine LocalOutcomes Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {A : S.Ty} {X : Type} [Nominal 𝔸 X]
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (h1 : NomSepAlg.W1 𝔸 W)

include he hi h1 in
/-- An independent inhale whose result is discarded crosses any local step
that reflects compatibility. The continuation can fault or diverge. -/
theorem inhale_exchange {b : I.sig.Act} (F : Fam 𝔸 (I.ty A) W) {D : Set W}
    (hc : Local I.M (Tree.op b) D) (hn : ReflectsFit I b)
    {r : I.sig.R b → I.T X} {t : Finset 𝔸} (hr : FunSupports (↑t : Set 𝔸) r) :
    I.M.Agree ((I.inhale A F).bind fun _ => (Tree.op b).bind r)
      ((Tree.op b).bind fun x => (I.inhale A F).bind fun _ => r x) D :=
  Proofs.inhale_exchange he hi h1 F hc hn hr

include he hi h1 in
/-- Commutation without a trailing havoc. No availability assumption is needed. -/
theorem havoc_exchange {b : I.sig.Act} {Q : Assn I Γ} (γ : I.env Γ) (hq : Precise Q)
    {D : Set W} (hc : Local I.M (Tree.op b) D) (hn : ReflectsFit I b)
    (hp : ∀ p ∈ D, ∃ o, I.M.ExitsTo (Tree.op b) p o)
    {r : I.sig.R b → I.T X} {t : Finset 𝔸} (hr : FunSupports (↑t : Set 𝔸) r) :
    I.M.Agree ((I.havocT (Q.wk.fam γ)).bind fun _ => (Tree.op b).bind r)
      ((Tree.op b).bind fun x => (I.havocT (Q.wk.fam γ)).bind fun _ => r x)
      (star (Q.sat γ) D) :=
  Proofs.havoc_exchange he hi h1 γ hq hc hn hp hr

end SSA.ResourceLaws
