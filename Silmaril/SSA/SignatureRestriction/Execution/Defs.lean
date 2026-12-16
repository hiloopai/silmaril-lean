module

public import Silmaril.SSA.SignatureRestriction.SC.Thms
public import Silmaril.SSA.SignatureRestriction.Scheduler.Thms

/-! Observations of the SC scheduler on typed trees at corresponding exit sorts. -/

@[expose] public section

namespace SSA.SignatureRestriction

open Nom Designated.Ref

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)
  (T : ThrModel I.toInterpretation (h.thr N))

local notation "I₀" => reduct h I hf hl
local notation "T₀" => threads h I hf hl T

/-- Start a singleton after forgetting only the thread formulas. Exits are compared
in the quotient by renaming private names. Faults do not mask the other tests. -/
structure ScheduledAt {X Y : NomCat.{0,0} 𝔸} (e : X = Y)
    (c : (T₀).Tr X) (d : T.Tr Y) (w : W) : Prop where
  exits : ∀ (D : Finset 𝔸) (a : X) (v : W),
    (I₀).Mt.withSched.ExitsTo (run (St.init (Tree.forget c))) w (Res.mk D (a, v)) ↔
      I.Mt.withSched.ExitsTo (run (St.init (Tree.forget d))) w (Res.mk D (elem e a, v))
  faults : (I₀).Mt.withSched.Faults (run (St.init (Tree.forget c))) w ↔
    I.Mt.withSched.Faults (run (St.init (Tree.forget d))) w
  diverges : (I₀).Mt.withSched.Diverges (run (St.init (Tree.forget c))) w ↔
    I.Mt.withSched.Diverges (run (St.init (Tree.forget d))) w
  blocked : (I₀).Mt.withSched.Blocked (run (St.init (Tree.forget c))) w ↔
    I.Mt.withSched.Blocked (run (St.init (Tree.forget d))) w
  outcomes : (e ▸ (I₀).Mt.withSched.out (run (St.init (Tree.forget c))) w :
    Option (Set (Option (Res 𝔸 (Y × W))))) = I.Mt.withSched.out (run (St.init (Tree.forget d))) w

end SSA.SignatureRestriction
