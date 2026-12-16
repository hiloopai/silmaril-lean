module

public import Silmaril.SSA.ThreadLaws.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Compatibility.Concurrent.Thms
import Silmaril.Proofs.SSA.ThreadLaws.Revised

/-!
# Fork-join with revised child typing

Neel Krishnaswami, *SSA v2*, `lean/SSA/Conc/Thread.lean` and `MetaDerived.lean`
at `711cf0cab4de013945e8ec850db0aa752b2a2165` (decision 43). These applications
of his path-based law use Silmaril's existing revised release safety
at `dc2923236a7349a66e9b3a9670d6590f23c112b5` and the shared pool observations.
-/

public section

namespace Silmaril.SSA.ThreadLaws

open _root_.SSA Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}

/-- The raw comparison restricted to the revised safety domain. -/
theorem forkJoin_childStopsRev (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {X Z : Type} [Nominal 𝔸 X] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X) (hc : Tree.ChildStops c) :
    PoolEqTRev T (forkT T P Q c fun a => joinT T a r) (Tree.bind c fun _ => r) :=
  (forkJoin_childStops hE hW P Q c r hc).toRevised

/-- Both typed regions are valid under the revised safety check. No global
precision hypothesis or child typing rule is required for this comparison. -/
theorem forkJoinAtRev (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {P₀ : CAssn T Γ} (P Q : FmlIn T Γ) (c : CTm T Γ (.arr .unit) .reg) (r : CTm T Γ l .reg)
    (hlhs : CValidRegRev L (.fork P Q c (.join (.var .z) r.wk)) P₀)
    (hrhs : CValidRegRev L (.slet (.lam r.wk) c) P₀) :
    PoolEqAt (.fork P Q c (.join (.var .z) r.wk)) (.slet (.lam r.wk) c) P₀ :=
  forkJoinAt_of_equivariant hE hW P Q c r
    (fun γ q hq D hγ hp => Machine.SafeDRev.toPinned (hlhs γ q hq D hγ hp))
    (fun γ q hq D hγ hp => Machine.SafeDRev.toPinned (hrhs γ q hq D hγ hp))

/-- Construct parallel validity from the child and parent premises of decision 43,
then compare with a valid serial region. The child keeps a pure fact `Φ`
entailed by the parent precondition. Its exit token `O` owns no resource.
Use `obsAny` for a partial child or `obsA` and `CValidRegTRev.forget` for a
total child. The conclusion asserts no termination or effect bound. -/
theorem forkJoinAtRev_of_child (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {P Q : FmlIn T Γ} {F Φ : CAssn T Γ} {φ : Fx} {O : CAssn T (.unit :: Γ)}
    {c : CTm T Γ (.arr .unit) .reg} {r : CTm T Γ l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hΦ : ∀ γ w w', w ∈ Φ.sat γ → w' ∈ Φ.sat γ) (hent : (P.assn.star F).Entails Φ)
    (hO : ∀ γ e, e ∈ O.sat γ → e.1 = emp)
    (hc : CValidRegRev (.arr .unit (O.star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and Φ))
    (hj : CValidRegRev L.wk (.join (.var .z) r.wk) ((handle (.var .z) Q.wk).star F.wk))
    (hs : CValidRegRev L (.slet (.lam r.wk) c) (P.assn.star F)) :
    CValidRegRev L (.fork P Q c (.join (.var .z) r.wk)) (P.assn.star F) ∧
      PoolEqAt (.fork P Q c (.join (.var .z) r.wk)) (.slet (.lam r.wk) c) (P.assn.star F) := by
  have hp := Ref.ThreadLaws.joined_valid hW hP hΦ hent hO hc hj
  exact ⟨hp, forkJoinAtRev hE hW P Q c r hp hs⟩

end Silmaril.SSA.ThreadLaws
