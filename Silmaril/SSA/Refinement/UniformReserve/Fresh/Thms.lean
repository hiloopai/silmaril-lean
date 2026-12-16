module

public import Silmaril.SSA.Refinement.UniformReserve.Fresh.Defs
public import Silmaril.SSA.Refinement.UniformReserve.Execution.Thms
import Silmaril.Proofs.SSA.Refinement.UniformReserve.Fresh

/-!
# Uniformity when the hidden thread ID changes each round

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.UniformReserve.Fresh

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open ForgetLocation (Label void exit repeatUnit)
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

/-- No names of the chosen preimage are required at the target. -/
theorem onto : Onto erase M K := Proofs.onto

theorem step : Fixed ℕ (.lab .part (.prod K M) source M) := Proofs.step

/-- The intermediate comparison retains the thread nodes. -/
theorem inner : Fixed ℕ (.eqLab false (.prod K K) left via M) := Proofs.inner

/-- Project the fresh ID, then eliminate the empty child at the outer flag. -/
theorem square : Fixed ℕ (.eqLab true (.prod K K) left right M) := Proofs.square

/-- Pool equality suffices for both directions of `histories_of_pool`. -/
theorem poolLoop : CEqLab (poolEq ℕ) K loopL loopR M := Proofs.poolLoop

/-- The original square fails at the type. The intermediate body matters. -/
theorem notTyped : ¬ CEqLab (teqEq ℕ) (.prod K K) left right M := Proofs.notTyped

theorem notInner : ¬ CDer (specs ℕ) (eff ℕ) (ax ℕ) (.eqLab false (.prod K K) left right M) :=
  fun d => notTyped (CEq.sound_std_teq (j := .lab _ _ _ _) d.toOn)

/-- Even semantic validity of the fixed-index body is impossible, for
every ghost type and every candidate indexed invariant. -/
theorem noIndex {O : sigD16.Ty} (V : LTyR (thr ℕ).parts [O] key) (idx : Indexed M erase V) :
    ¬ CValidLab (.prod K.wk V) source.wkG V :=
  Proofs.noIndex V idx

theorem noStableProof {O : sigD16.Ty} (V : LTyR (thr ℕ).parts [O] key) (idx : Indexed M erase V) :
    ¬ CDer (specs ℕ) (eff ℕ) (ax ℕ) (.lab .part (.prod K.wk V) source.wkG V) :=
  fun d => noIndex V idx (validLabel_of_der d)

local instance : Nominal ℕ (thr ℕ).Fml := (thr ℕ).nomF
local instance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml) := inferInstance

local instance : SepAlg (Part ℕ (Heap ℕ) (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (Part ℕ (Heap ℕ) (thr ℕ).Fml)).toSepAlg

/-- On the empty heap the postcondition must admit every fresh ID
even though no handle remains. -/
theorem freshPost {D : Finset ℕ} {P : Set ((model ℕ).lab (.prod void key) × Part ℕ (Heap ℕ) (thr ℕ).Fml)}
    {x a : ℕ} (ha : a ∉ D)
    (h : (model ℕ).Mt.SafeDRev (thr ℕ).sem (fun _ => P) (fun _ => ∅) D (source.den () x) emp) :
    (Sum.inr a, emp) ∈ P :=
  Proofs.freshPost ha h

/-- No well-founded source variant can admit even one empty input. -/
theorem noVariant {O : sigD16.Ty} (V : LTyR (thr ℕ).parts [O] key)
    (ρ : (thr ℕ).parts.ty O → (thr ℕ).parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm ℕ) a b, ρ a b → ρ (π • a) (π • b)) (wf : WellFounded ρ)
    {x : (model ℕ).lab key} {b : Obs} (init : (emp, b) ∈ V.ex.at () x) :
    ¬ CValidLab (.prod K.wk (V.lower ρ hρ)) source.wkG V :=
  Proofs.noVariant V ρ hρ wf init

/-- The changing-ID loop and the fixed-location loop have the very
same infinite thread tree. This transports the three-step execution. -/
theorem sameLoop (x y : ℕ) : loopL.den () x = Repeat.loopL.den () y :=
  Proofs.sameLoop x y

theorem targetBot (x : ℕ) : loopR.den () x = ⊥ := Repeat.targetBot x

end SSA.Designated.SC.Std.UniformReserve.Fresh
