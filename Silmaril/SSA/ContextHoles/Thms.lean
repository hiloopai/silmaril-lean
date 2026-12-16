module

public import Silmaril.SSA.ContextHoles.Defs
public import Silmaril.SSA.Krishnaswami.Std.EqTEqCtx.Thms
public import Silmaril.SSA.PoolBisim.Thms
import Silmaril.Proofs.SSA.ContextHoles.Consequences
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

/-- Interpretation agrees with plugging, for every region and label context. -/
theorem eval_plug {Γ : Ctx S} {l : S.LTy} {p : S.CTy}
    (C : CCtx T Γ₀ l₀ Γ l p) (t : CTm T Γ₀ l₀ .reg) :
    eval t.den C = (C.plug t).den :=
  Proofs.eval_plug C t

/-- Renaming under binders acts on the hole by the pinned `renHole`. -/
theorem eval_ren {Γ Δ : Ctx S} {l : S.LTy} {p : S.CTy}
    (C : CCtx T Γ₀ l₀ Γ l p) (r : I.env Γ₀ → T.Tr (I.lab l₀)) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    eval (fun z => r (I.renEnv (C.renHole ρ) z)) (C.ren ρ) δ =
      eval r C (I.renEnv ρ δ) :=
  Proofs.eval_ren C r ρ δ

/-- The interpreter preserves equivariance in the environment and incoming label. -/
theorem eval_smul (w : Filling T Γ₀ l₀) (π : FinPerm 𝔸)
    {Γ : Ctx S} {l : S.LTy} {p : S.CTy} (C : CCtx T Γ₀ l₀ Γ l p) (γ : I.env Γ) :
    CTm.CSemRel T π l p (eval w.run C γ) (eval w.run C (π • γ)) :=
  Proofs.eval_smul w π C γ

/-- Syntactic region fillings have exactly the pinned interpretation. -/
theorem Filling.ofTerm_toFill (r : CTm T Γ₀ l₀ .reg) :
    (Filling.ofTerm r).toFill = regFill r := rfl

/-- The precise range of semantic region fillings in the pinned signature. -/
theorem image_toFill (f : Pool.Fill 𝔸 I.sig T.Fml (regHoles I Γ₀ l₀)) :
    (∃ r : Filling T Γ₀ l₀, r.toFill = f) ↔
      Pool.Fill.Supports ∅ f ∧ ∀ γ o o', f PUnit.unit (γ, o) = f PUnit.unit (γ, o') :=
  Proofs.image_toFill f

variable {L : LTyR T.parts Γ₀ l₀} {P : CAssn T Γ₀}
  {X : Type} [Nominal 𝔸 X] {c : Filling T Γ₀ l₀ → T.Tr X}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W T.Fml} {r r' : Filling T Γ₀ l₀}

/-- Restrict any pinned holed program to the semantic region families. -/
theorem Program.of_holed {Φ : Pool.Fill 𝔸 I.sig T.Fml (regHoles I Γ₀ l₀) → T.Tr X}
    (h : Pool.Holed I.Mt T.sem (regTy L P) Φ Q Sp D p) :
    Program L P (fun f => Φ f.toFill) Q Sp D p :=
  Proofs.fromHoled h

/-- A pinned filling may stop outside the specified token. -/
theorem not_holed_wrong_token (L : LTyR T.parts Γ₀ l₀) (γ : I.env Γ₀)
    {o : Obs} {m : WithTop ℕ} {O : Finset ℕ} (hne : o ≠ Obs.obs m O)
    (D : Finset 𝔸) (Q : Finset 𝔸 → Set (I.lab l₀ × Part 𝔸 W T.Fml)) :
    ¬ Pool.Holed (X := I.lab l₀) I.Mt T.sem (regTy L (obsA T Γ₀ m O))
      (fun f => f PUnit.unit (γ, o)) Q (fun _ => ∅) D emp :=
  Proofs.not_holed_wrong_token L γ hne D Q

/-- One program for all syntactic regions, at any given entry of a covered context. -/
theorem Covers.region {Γ : Ctx S} {l : S.LTy} {K : LTyR T.parts Γ l}
    {C : CCtx T Γ₀ l₀ Γ l .reg} {F : CAssn T Γ} (hc : Covers L P id (.reg K C F))
    (γ : I.env Γ) {q : LPart 𝔸 W T.Fml} (hm : q ∈ F.sat γ) (hγ : supp γ ⊆ D)
    (hp : supp q.1 ⊆ D) :
    ∃ Φ, At L P K γ D Φ q ∧ ∀ t, Φ (Filling.ofTerm t) = (C.plug t).den γ :=
  ⟨fun r => eval r.run C γ, hc γ q hm D hγ hp, fun t => congrFun (eval_plug C t) γ⟩

/-- The same representation at each incoming exit of a label context. -/
theorem Covers.label {Γ : Ctx S} {l k : S.LTy} {K : LTyR T.parts Γ l}
    {C : CCtx T Γ₀ l₀ Γ l (.lab k)} {M : LTyR T.parts Γ k} (hc : Covers L P id (.lab K C M))
    (γ : I.env Γ) (e : I.lab k) {q : LPart 𝔸 W T.Fml} (hm : q ∈ M.at γ e)
    (hγ : supp γ ∪ supp e ⊆ D) (hp : supp q.1 ⊆ D) :
    ∃ Φ, At L P K γ D Φ q ∧ ∀ t, Φ (Filling.ofTerm t) = (C.plug t).den γ e :=
  ⟨fun r => eval r.run C γ e, hc γ e q hm D hγ hp,
    fun t => congrFun (congrFun (eval_plug C t) γ) e⟩

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
include hE hW1

/-- Filling preserves the specified return and stop postconditions. -/
theorem Program.safe (hr : Pool.Fill.Has I.Mt T.sem (regTy L P) ∅ r.toFill)
    (h : Program L P c Q Sp D p) : I.Mt.SafeD T.sem Q Sp D (c r) p :=
  Proofs.safe hE hW1 hr h

include hI hL

/-- P4 for semantic context programs, in the one-way open-pool order. -/
theorem Program.le (hr : Pool.Fill.Has I.Mt T.sem (regTy L P) ∅ r.toFill)
    (hr' : Pool.Fill.Has I.Mt T.sem (regTy L P) ∅ r'.toFill)
    (hle : Pool.Fill.Le I.Mt T.sem (regTy L P) ∅ r.toFill r'.toFill)
    (h : Program L P c Q Sp D p) : Pool.LeS I.Mt T.sem Sp D (c r) (c r') p :=
  Proofs.le hE hW1 hI hL hr hr' hle h

/-- Substitution preserves all four open-pool observations in both directions. -/
theorem Program.equiv (hr : Pool.Fill.Has I.Mt T.sem (regTy L P) ∅ r.toFill)
    (hr' : Pool.Fill.Has I.Mt T.sem (regTy L P) ∅ r'.toFill)
    (he : Pool.Fill.Equiv I.Mt T.sem (regTy L P) ∅ r.toFill r'.toFill)
    (h : Program L P c Q Sp D p) : Pool.EquivS I.Mt T.sem Sp D (c r) (c r') p :=
  Proofs.equiv hE hI hW1 hL hr hr' he h

/-- Unbounded T3 for any generated non-stopping program at the empty table. -/
theorem Program.out_eq_of_teqAt [Nonempty T.Fml]
    {u v : CTm T Γ₀ l₀ .reg} (he : TEqAt L u v P) {h₀ g w : W}
    (hc : Program L P c Q (fun _ => ∅) D (h₀, emp))
    (hh : supp h₀ ⊆ D) (hg : supp g ⊆ D) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (c (Filling.ofTerm u))))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (c (Filling.ofTerm v))))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (c (Filling.ofTerm u))))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (c (Filling.ofTerm v))))) w :=
  Proofs.out_program hE hI hW1 hL he hc hh hg hj

variable {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {R : CRule → Prop}
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
include hSg

/-- Composition through a family of region programs at the hole contract. -/
theorem covers_comp (hV : ∀ j, CDerOn Sg 𝓔 Ax R j → j.Safe)
    {J : CCtxJ T Γ' l'} (h : CCtxDer Sg 𝓔 Ax R L' P' J) (g : Filling T Γ₀ l₀ → Filling T Γ' l')
    (hg : Regions L P L' (fun w => (g w).run) P') : Covers L P g J :=
  Proofs.covers_comp hE hI hW1 hL hSg hV h g hg

/-- Every typed region or label context is a semantic program at each admissible input. -/
theorem covers (hV : ∀ j, CDerOn Sg 𝓔 Ax R j → j.Safe)
    {J : CCtxJ T Γ₀ l₀} (h : CCtxDer Sg 𝓔 Ax R L P J) : Covers L P id J :=
  covers_comp hE hI hW1 hL hSg hV h id (fun _ _ hm _ hγ hp => Program.call hm hγ hp)

/-- The open-pool order is preserved and reflected by all typed contexts.
Reflection tests the identity context against the same open environments. -/
theorem le_iff_contextLe (hV : ∀ j, CDerOn Sg 𝓔 Ax R j → j.Safe)
    (hr : Pool.Fill.Has I.Mt T.sem (regTy L P) ∅ r.toFill)
    (hr' : Pool.Fill.Has I.Mt T.sem (regTy L P) ∅ r'.toFill) :
    Pool.Fill.Le I.Mt T.sem (regTy L P) ∅ r.toFill r'.toFill ↔
      ∀ J, CCtxDer Sg 𝓔 Ax R L P J → ContextLe r r' J :=
  Proofs.le_iff hE hI hW1 hL hSg hV hr hr'

end SSA.Ref.ContextHoles

namespace SSA
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ' Γ : Ctx S} {l' l : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
  {L : LTyR T.parts Γ l} {P : CAssn T Γ}

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
include hE hI hW1 hL

variable (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
include hSg

/-- Full scheduler outcomes in a typed context whose other subterms are sound. -/
theorem CCtxDer.out_eq_of_teqAt_of {R : CRule → Prop}
    (hV : ∀ j, CDerOn Sg 𝓔 Ax R j → j.Safe) {r r' : CTm T Γ' l' .reg}
    (he : TEqAt L' r r' P') {C : CCtx T Γ' l' Γ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  ContextHoles.Proofs.out_of_covers hE hI hW1 hL he
    (ContextHoles.covers hE hI hW1 hL hSg hV hC) γ hp hj

variable (hW2 : NomSepAlg.W2 𝔸 W)
  (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)
include hLP hW2 hAx

/-- Arbitrary context rules, including `eq-effect`. Neither tree needs a depth bound. -/
theorem CCtxDer.out_eq_of_teqAt {R : CRule → Prop} {r r' : CTm T Γ' l' .reg}
    (he : TEqAt L' r r' P') {C : CCtx T Γ' l' Γ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  CCtxDer.out_eq_of_teqAt_of hE hI hW1 hL hSg
    (fun _ hj => (CDer.valid_std hE hI hW1 hW2 hL hSg (EqSem.ofTEq T hE hI hW1 hLP)
      (sat_ofTEq_inner hE hI hW1 hL hLP hW2 hAx) (keepsEff_ofTEq hE hI hW1 hL hLP) hj.toCDer).1)
    he hC γ hp hj

end Ref

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ' : Ctx sig} {l' : sig.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
  {r r' : CTm (thr 𝔸) Γ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}

/-- Coverage with arbitrary context rules, including `eq-effect`, in the standard model. -/
theorem covers_std {R : CRule → Prop} {J : CCtxJ (thr 𝔸) Γ' l'}
    (h : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R L' P' J) : ContextHoles.Covers L' P' id J :=
  ContextHoles.covers equivariant noInvent Heap.w1 localAct specs_valid
    (fun _ hj => (CDer.valid_std equivariant noInvent Heap.w1 w2 localAct specs_valid (teqEq 𝔸)
      sat_teqEq_inner keepsEff_teqEq hj.toCDer).1) h

/-- T3 at the standard model for an inner equation and any typed context.
Equality includes divergence, and neither side faults. -/
theorem CEq.out_ctx_std_inner {R R' : CRule → Prop}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' l' Γ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  ContextHoles.Proofs.out_of_covers equivariant noInvent Heap.w1 localAct
    (CEq.teqAt_std_inner h) (covers_std hC) γ hp hj

/-- Closed T3 with the initial obligation token. -/
theorem CEq.out_closed_ctx_std_inner {R R' : CRule → Prop}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {l : sig.LTy} {L : LTyR (thr 𝔸).parts [] l} {C : CCtx (thr 𝔸) Γ' l' [] l .reg}
    {P : CAssn (thr 𝔸) []}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out
          (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (model 𝔸).env []))))) w =
        (model 𝔸).Mt.withSched.out
          (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (model 𝔸).env []))))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults
          (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (model 𝔸).env []))))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults
          (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (model 𝔸).env []))))) w :=
  CEq.out_ctx_std_inner h hC _ hp hj

end Std
end SSA
