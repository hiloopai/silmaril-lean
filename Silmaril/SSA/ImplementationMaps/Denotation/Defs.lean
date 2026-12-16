module

public import Silmaril.SSA.ImplementationMaps.Model.Thms
public import Silmaril.SSA.SpawnLaws.Image.Thms

/-!
# The source side of Neel Krishnaswami's model pullback

Interpret values and assertions by their chosen representations. Actions stay
primitive on this side and run on the reduct machine.
-/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} (F : Syntax I) (keep : F.body I.sched.ch.kind = none)

noncomputable def predicate (P : Assn I Γ) : Assn (reduct F keep) Γ :=
  ⟨(F.assn P).sat, (F.assn P).smul_mem⟩

noncomputable def exits : {l : S.LTy} → LTyR I Γ l → LTyR (reduct F keep) Γ l
  | _, .arr A P φ => .arr A (predicate F keep P) φ
  | _, .prod L M => .prod (exits L) (exits M)
  | _, .top => .top

/-- A term in the pulled-back model. Syntax.term installs
each implementation in the target calculus. -/
noncomputable def represent : {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} → RTm I Γ l p → RTm (reduct F keep) Γ l p
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst (represent t)
  | _, _, _, .snd t => .snd (represent t)
  | _, _, _, .pair t u => .pair (represent t) (represent u)
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam (represent r)
  | _, _, _, .fix s t => .fix (represent s) (represent t)
  | _, _, _, .app t v => .app (represent t) (F.value v)
  | _, _, _, .let_ v r => .let_ (F.value v) (represent r)
  | _, _, _, .op f v r => .op f (F.value v) (represent r)
  | _, _, _, .letpair v r => .letpair (F.value v) (represent r)
  | _, _, _, .case v r s => .case (F.value v) (represent r) (represent s)
  | _, _, _, .abort v => .abort (F.value v)
  | _, _, _, .slet t u => .slet (represent t) (represent u)
  | _, _, _, .inhale A P r => .inhale A (predicate F keep P) (represent r)
  | _, _, _, .exhale A P r => .exhale A (predicate F keep P) (represent r)
  | _, _, _, .observe A P r => .observe A (predicate F keep P) (represent r)
  | _, _, _, .new r => .new (represent r)
  | _, _, _, .par r s t => .par (represent r) (represent s) (represent t)

/-- The source axioms and specifications in their representations. -/
noncomputable def theory (U : Specs I) : Specs (reduct F keep) where
  sp f := contract F keep (U.sp f)
  fresh := U.fresh
  ax L r s P := ∃ M t u Q, U.ax M t u Q ∧
    L = exits F keep M ∧ r = represent F keep t ∧ s = represent F keep u ∧ P = predicate F keep Q

/-- Sufficient progress for reflection on arbitrary states, including states
outside the specified preconditions. -/
def Progress : Prop :=
  ∀ a w, ¬ I.M.Faults (F.code a) w → Accepts I.M (F.code a) w

/-- Safety is needed only on the framed precondition of the equation. -/
def Safe {l : S.LTy} (r : RTm I Γ l .reg) (P : Assn I Γ) : Prop :=
  ∀ γ h, h ∈ (F.assn P).sat γ → ∀ g w, SepAlg.Join h g w →
    ¬ (reduct F keep).M.Faults ((represent F keep r).den γ) w

end SSA.Ref.ImplementationMaps
