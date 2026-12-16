module

public import Silmaril.SSA.ContextHoles.Defs
public import Silmaril.SSA.Krishnaswami.Std.EqTEqCtx.Thms
public import Silmaril.SSA.PoolBisim.Thms
import Silmaril.Proofs.SSA.ContextHoles.Interpretation
import Silmaril.Proofs.SSA.ContextHoles.Coverage
import Silmaril.Proofs.SSA.ContextHoles.Substitution

/-!
# Context substitution and unbounded outcomes in Neel Krishnaswami’s concurrent SSA

New proofs for *ssa-v2*, concurrent notes P4 and T3.
The outcome statements extend `Conc/EqTEqCtx.lean` and `Std/EqTEqCtx.lean`.
See `docs/ssa/guides/ssa-context-holes.md` for the source pin and scope.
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

omit hSg

section Equivalence

variable {X : Type} [Nominal 𝔸 X] {c : Filling T Γ₀ l₀ → T.Tr X}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}

theorem equiv (hr : Pool.Fill.Has I.Mt T.sem (regTy L P) ∅ r.toFill)
    (hr' : Pool.Fill.Has I.Mt T.sem (regTy L P) ∅ r'.toFill)
    (he : Pool.Fill.Equiv I.Mt T.sem (regTy L P) ∅ r.toFill r'.toFill)
    (h : Program L P c Q Sp D p) : Pool.EquivS I.Mt T.sem Sp D (c r) (c r') p :=
  ⟨le hE hW1 hI hL hr hr' (fun k z B u a b d m => (he k z B u a b d m).1) h,
    le hE hW1 hI hL hr' hr (fun k z B u a b d m => (he k z B u a b d m).2) h⟩

end Equivalence

variable [Nonempty T.Fml]

theorem out_program {X : Type} [Nominal 𝔸 X] {c : Filling T Γ₀ l₀ → T.Tr X}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)} {D : Finset 𝔸}
    {u v : CTm T Γ₀ l₀ .reg} (he : TEqAt L u v P) {h₀ g w : W}
    (hc : Program L P c Q (fun _ => ∅) D (h₀, emp))
    (hh : supp h₀ ⊆ D) (hg : supp g ⊆ D) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (c (Filling.ofTerm u))))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (c (Filling.ofTerm v))))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (c (Filling.ofTerm u))))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (c (Filling.ofTerm v))))) w := by
  have e : Pool.Fill.Equiv I.Mt T.sem (regTy L P) ∅ (regFill u) (regFill v) :=
    fun _ z _ p _ hγ hp hq =>
      poolBridgeT T hL hE hI hW1 (he.teq_univ (q := (p, z.2)) hq (supp_env_subset hγ) hp)
  have h : Pool.Equiv I.Mt T.sem D (c (Filling.ofTerm u)) (c (Filling.ofTerm v)) (h₀, emp) :=
    equiv hE hI hW1 hL he.valid_left.has he.valid_right.has e hc
  have h₁ := Pool.Equiv.out_closed (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
    h hh hg hj
  have h₂ := Pool.Equiv.out_closed (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
    h.symm hh hg hj
  exact ⟨h₁.1, h₁.2, h₂.2⟩

theorem out_of_covers {Γ : Ctx S} {l : S.LTy} {K : LTyR T.parts Γ l} {F : CAssn T Γ}
    {u v : CTm T Γ₀ l₀ .reg} (he : TEqAt L u v P) {C : CCtx T Γ₀ l₀ Γ l .reg}
    (hc : Covers L P id (.reg K C F)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hm : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ F.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug u).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug v).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug u).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug v).den γ)))) w := by
  let D : Finset 𝔸 := supp γ ∪ supp h₀ ∪ supp g
  have hγ : supp γ ⊆ D := Finset.subset_union_left.trans Finset.subset_union_left
  have hh : supp h₀ ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
  have hp : supp (𝔸 := 𝔸) ((h₀, emp) : Part 𝔸 W T.Fml) ⊆ D := by
    rwa [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
  have e := out_program hE hI hW1 hL (c := fun r => eval r.run C γ) he
    (hc γ _ hm D hγ hp) hh Finset.subset_union_right hj
  simpa only [Filling.ofTerm, eval_plug] using e

end Proofs
end SSA.Ref.ContextHoles
