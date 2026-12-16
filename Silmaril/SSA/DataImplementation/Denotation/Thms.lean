module

public import Silmaril.SSA.DataImplementation.Reduct.Thms
public import Silmaril.SSA.SpawnLaws.Image.Thms

import Silmaril.Proofs.SSA.DataImplementation.Denotation

/-! Tree and outcome comparison for all sequential regions and labels. -/

public section

namespace SSA.Ref.DataImplementation.Values

open Nom Machine ImplementationMaps Silmaril.SSA.SpawnLaws

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W}
  (V : Values F I J) (C : Calls F J) {Γ : Ctx S} {l k : S.LTy}

theorem call_den {A B Δ m} (c : Call J A B) (v : Tm T .pure Δ A)
    (r : RTm J (B :: Δ) m .reg) (γ : J.env Δ) :
    (c.run v r).den γ = Tree.bind (c.tree (J.val v γ)) (fun x => r.den (γ, x)) :=
  Proofs.call_den c v r γ

theorem region_den (r : RTm I Γ l .reg) (h : Sequential r) (γ : J.env (F.ctx Γ)) :
    expand (V.fullCode C) (r.den (V.env Γ γ)) = recode (V.lab l) ((V.term C r).den γ) :=
  Proofs.region_den V C r h γ

theorem label_den (t : RTm I Γ l (.lab k)) (h : Sequential t) (γ : J.env (F.ctx Γ))
    (x : J.lab (F.lab k)) :
    expand (V.fullCode C) (t.den (V.env Γ γ) (V.lab k x)) = recode (V.lab l) ((V.term C t).den γ x) :=
  Proofs.label_den V C t h γ x

variable (red : I.mach = V.machine C) (hm : J.mach.Equivariant) (hi : J.mach.NoInvent)
  (hw : NomSepAlg.W1 𝔸 W)

include red hm hi hw in
theorem region_out (r : RTm I Γ l .reg) (h : Sequential r) (γ : J.env (F.ctx Γ))
    {w : W} (safe : ¬ I.M.Faults (r.den (V.env Γ γ)) w) :
    I.M.out (r.den (V.env Γ γ)) w =
      onOut (V.lab l) (V.lab_smul l) (J.M.out ((V.term C r).den γ) w) :=
  Proofs.region_out V C red hm hi hw r h γ safe

include red hm hi hw in
theorem label_out (t : RTm I Γ l (.lab k)) (h : Sequential t) (γ : J.env (F.ctx Γ))
    (x : J.lab (F.lab k)) {w : W} (safe : ¬ I.M.Faults (t.den (V.env Γ γ) (V.lab k x)) w) :
    I.M.out (t.den (V.env Γ γ) (V.lab k x)) w =
      onOut (V.lab l) (V.lab_smul l) (J.M.out ((V.term C t).den γ x) w) :=
  Proofs.label_out V C red hm hi hw t h γ x safe

end SSA.Ref.DataImplementation.Values
