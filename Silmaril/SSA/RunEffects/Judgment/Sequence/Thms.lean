module

public import Silmaril.SSA.RunEffects.Judgment.Sequence.Defs
public import Silmaril.SSA.RunEffects.Structural.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNames.Thms

import Silmaril.Proofs.SSA.RunEffects.Judgment.Sequence

/-! Stoup substitution for Neel Krishnaswami's §7.1 run effects.
Independent Silmaril proofs of §7.9, step 5. -/

public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

/-- No sequencing hypothesis is needed for read-only trees. -/
theorem bind_ro : BindLaw T .ro :=
  Proofs.bind_ro he hi hw hl

variable {π : Pred} {X : Type} [Nominal A X] {D : Finset A} {q : LPart A W T.Fml}
  {c : T.Tr X} {d : X → T.Tr (I.lab l)} {Mid : Set (X × Part A W T.Fml)}
  {L : LTyR T.parts Γ l} {N : LTyR T.parts Γ k}

/-- The destination tag after a bind needs no composition law for the predicate. -/
theorem exits_bind (hd : FunSupports (↑D : Set A) d)
    (v : Pool.ValidRuns I.Mt T.sem (fun _ => Mid) (fun _ => ∅) D c q.1)
    (next : ∀ K x p, D ⊆ K → supp x ⊆ K → supp p ⊆ K → (x, p) ∈ Mid →
      Reserved.Exits π L K (d x) p) : Reserved.Exits π L D (Tree.bind c d) q.1 :=
  Proofs.exits_bind he hi hw hl hd v next

theorem effect_bind (seq : Binds T π c d) (known : supp q.1 ⊆ D) (hd : FunSupports (↑D : Set A) d)
    (v : Pool.ValidRuns I.Mt T.sem (fun _ => Mid) (fun _ => ∅) D c q.1)
    (u : Reserved.UnitR I.Mt T.sem D c q.1 π)
    (next : ∀ K x p, D ⊆ K → supp x ⊆ K → supp p ⊆ K → (x, p) ∈ Mid →
      Reserved.EffAtR π L K (d x) (p, q.2)) : Reserved.EffAtR π L D (Tree.bind c d) q :=
  Proofs.effect_bind he hi hw hl seq known hd v u next

variable {t : CTm T Γ ξ l (.lab k)}

/-- The safety post supplies the lockset and assertion. The independent exit
post supplies the incoming predicate of the label. -/
theorem bind_label {γ : I.env Γ} {a : T.Tr (I.lab k)}
    (seq : Binds T π a (t.den γ)) (env : supp γ ⊆ D) (known : supp q.1 ⊆ D)
    (v : Pool.ValidRuns I.Mt T.sem (fun _ => postD N γ q.2) (fun _ => ∅) D a q.1)
    (eff : Reserved.EffAtR π N D a q) (cont : Reserved.CEffLab L t N) :
    Reserved.EffAtR π L D (Tree.bind a (t.den γ)) q :=
  Proofs.bind_label he hi hw hl seq env known v eff cont

theorem sletReg {P : CAssn T Γ} {δ : Fx} {r : CTm T Γ ξ k .reg}
    (seq : ∀ π, δ.has π → ∀ γ, Binds T π (r.den γ) (t.den γ))
    (ht : Reserved.Lab .part L t N) (hr : Reserved.Reg .part N r P δ) :
    Reserved.Reg .part L (.slet t r) P δ :=
  Proofs.sletReg he hi hw hl seq ht hr

theorem sletLab {j : S.LTy} {K : LTyR T.parts Γ j} {s : CTm T Γ ξ k (.lab j)}
    (seq : ∀ π γ e, (K.fx e).has π → Binds T π (s.den γ e) (t.den γ))
    (ht : Reserved.Lab .part L t N) (hs : Reserved.Lab .part N s K) :
    Reserved.Lab .part L (.slet t s) K :=
  Proofs.sletLab he hi hw hl seq ht hs

end SSA.RunEffects.Judgment
