module

public import Silmaril.SSA.RefillCalculus.Defs

import Silmaril.Proofs.SSA.RefillCalculus.Core

/-! Soundness and preservation of derivations for the refill rules.
New proofs for Neel Krishnaswami's λ_lab, theory §§5.3, 8.4. -/

public section

namespace SSA.RefillCalculus

open Nom SepAlg Ref Machine FreshRefill

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {l : S.LTy}
  {E : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l}
  {P Q R F : Assn I Γ} {r s : RTm I Γ l .reg}

theorem take_den (P : Assn I Γ) (r : RTm I Γ l .reg) (γ : I.env Γ) :
    (take P r).den γ = (I.exhale .unit (P.wk.fam γ)).bind (fun _ => r.den γ) :=
  Proofs.take_den P r γ

theorem put_den (Q : Assn I Γ) (r : RTm I Γ l .reg) (γ : I.env Γ) :
    (put Q r).den γ = (I.inhale .unit (Q.wk.fam γ)).bind (fun _ => r.den γ) :=
  Proofs.put_den Q r γ

theorem put_wk (Q : Assn I Γ) (r : RTm I Γ l .reg) :
    (put Q r).wk (A := .unit) = put Q.wk r.wk :=
  Proofs.put_wk Q r

theorem take_wk (Q : Assn I Γ) (r : RTm I Γ l .reg) :
    (take Q r).wk (A := .unit) = take Q.wk r.wk :=
  Proofs.take_wk Q r

theorem havoc_eq (P : Assn I Γ) (r : RTm I Γ l .reg) :
    RTm.havoc P r = take P (put P r) :=
  Proofs.havoc_eq P r

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (h1 : NomSepAlg.W1 N W) (h2 : NomSepAlg.W2 N W)

include he hi h1 h2 in
/-- On the actual whole input the new part only needs to fit once.
Removal may ask for a larger precise class of parts. -/
theorem cancel_at (hr : Silmaril.SSA.FixIgnores.Precise R) (sub : Q.Entails R) (γ : I.env Γ) (w : W)
    (room : ∃ p ∈ Q.sat γ, ∃ t, Join w p t) (r : RTm I Γ l .reg) :
    I.M.out ((put Q (take R r)).den γ) w = I.M.out (r.den γ) w :=
  Proofs.cancel_at he hi h1 h2 hr sub γ w room r

include he hi h1 h2 in
/-- Agreement on all fixed frames, including the possibility of fault and divergence. -/
theorem agrees (h : Schema F r s) : AgreeReg r s F :=
  Proofs.agrees he hi h1 h2 h

include he hi h1 h2 in
theorem valid (h : Schema F r s) (d : TypReg L s F) : EqReg L r s F :=
  Proofs.valid he hi h1 h2 h d

include he hi h1 h2 in
/-- Any admissible original model remains a model of the extended rules. -/
theorem sound (hv : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (ha : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r s : RTm I Γ l .reg) (F : Assn I Γ),
      Sg.ax L r s F → EqReg L r s F) {j : Judg I E} (h : Der (extend Sg) E j) : j.Valid :=
  Proofs.sound he hi h1 h2 hv ha h

/-- Every old proof still works, including equation-based typing rules. -/
theorem lift {j : Judg I E} (h : Der Sg E j) : Der (extend Sg) E j :=
  Proofs.lift h

/-- Use the new rule without changing the ordinary substitution and framing rule. -/
theorem derive (h : Schema F r s) (d : TypReg L s F) :
    Der (extend Sg) E (.eqReg L r s F) :=
  Proofs.derive h d

end SSA.RefillCalculus
