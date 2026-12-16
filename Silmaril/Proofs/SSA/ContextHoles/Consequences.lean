module

public import Silmaril.SSA.ContextHoles.Defs
public import Silmaril.SSA.Krishnaswami.Std.EqTEqCtx.Thms
public import Silmaril.SSA.PoolBisim.Thms
import Silmaril.Proofs.SSA.ContextHoles.Coverage
import Silmaril.Proofs.SSA.ContextHoles.Substitution

/-!
# Context substitution and unbounded outcomes in Neel Krishnaswami’s concurrent SSA

New proofs for *ssa-v2*, concurrent notes P4 and T3.
The outcome statements extend `Conc/EqTEqCtx.lean` and `Std/EqTEqCtx.lean`.
See `docs/projects/ssa-context-holes.md` for the source pin and scope.
-/

public section

namespace SSA.Ref.ContextHoles

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ₀ : Ctx S} {l₀ : S.LTy}

namespace Proofs

theorem image_toFill (f : Pool.Fill 𝔸 I.sig T.Fml (regHoles I Γ₀ l₀)) :
    (∃ r : Filling T Γ₀ l₀, r.toFill = f) ↔
      Pool.Fill.Supports ∅ f ∧ ∀ γ o o', f PUnit.unit (γ, o) = f PUnit.unit (γ, o') := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨fun _ π _ z => r.equivar π z.1, fun _ _ _ => rfl⟩
  · rintro ⟨hs, he⟩
    refine ⟨⟨fun γ => f PUnit.unit (γ, Obs.none), ?_⟩, ?_⟩
    · intro π γ
      exact hs PUnit.unit π (by intro a ha; simp at ha) (γ, Obs.none)
    · funext k z
      cases k
      exact he _ _ _

variable {L : LTyR T.parts Γ₀ l₀} {P : CAssn T Γ₀} {r r' : Filling T Γ₀ l₀}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {R : CRule → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
include hE hI hW1 hL hSg

theorem le_iff (hV : ∀ j, CDerOn Sg 𝓔 Ax R j → j.Safe)
    (hr : Pool.Fill.Has I.Mt T.sem (regTy L P) ∅ r.toFill)
    (hr' : Pool.Fill.Has I.Mt T.sem (regTy L P) ∅ r'.toFill) :
    Pool.Fill.Le I.Mt T.sem (regTy L P) ∅ r.toFill r'.toFill ↔
      ∀ J, CCtxDer Sg 𝓔 Ax R L P J → ContextLe r r' J := by
  constructor
  · intro hl J hJ
    have h := covers_comp hE hI hW1 hL hSg hV hJ id (L₀ := L) (P₀ := P)
      (fun _ _ hm _ hγ hp => Program.call hm hγ hp)
    cases J with
    | reg _ _ _ =>
      exact fun γ q hm D hγ hp => le hE hW1 hI hL hr hr' hl (h γ q hm D hγ hp)
    | lab _ _ _ =>
      exact fun γ e q hm D hγ hp => le hE hW1 hI hL hr hr' hl (h γ e q hm D hγ hp)
  · intro h _ γo D p _ hγ hp hm
    exact h _ .hole γo.1 (p, γo.2) hm D (supp_env_subset hγ) hp

end Proofs
end SSA.Ref.ContextHoles

namespace SSA.Ref.ContextHoles

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ₀ : Ctx S} {l₀ : S.LTy}

namespace Proofs

variable {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
include hE hI hW1 hL

theorem outOfTEqAt {r r' : CTm T Γ l .reg} (h : TEqAt L r r' P) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (r'.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r'.den γ)))) w := by
  have he : PoolEqAt r r' P := fun _ _ hm _ hD hq =>
    let e := poolBridgeT T hL hE hI hW1 (h.teq_univ hm hD hq)
    ⟨e.1.shows, e.2.shows⟩
  exact ⟨(PoolEqAt.out_eq hE hI hW1 h.valid_left h.valid_right he γ hp hj).1,
    (h.exits_eq hE hI hW1 hL γ hp hj).2⟩

end Proofs
end SSA.Ref.ContextHoles
