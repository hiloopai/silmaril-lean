module

public import Silmaril.Proofs.SSA.RestrictiveExits.Uniform.Compose

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Uniform.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg
open ConcurrentSyntax (BasicEq)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m n : S.LTy} {p : S.CTy}
  {Sg : Specs I} {B : S.Ty} {E : CEffAlg T} {Ax : CAx T} {b : Bool}

open _root_.SSA.Std _root_.SSA.SepAlg
open Uniform.Scheduler

theorem dead_entry : LEqv one two :=
  .app_congr (LEqv.fix_dead .top body (.snd (.snd .stoup))).symm (.refl _)

theorem admitted (P : CAssn (thr 𝔸) []) :
    Admits (specs 𝔸) .unit .top (one.emb (thr 𝔸)) P := by
  intro γ _ w _
  refine ⟨fun _ => Set.univ, ?_, trivial⟩
  intro x q _
  refine ⟨(), (), emp, q, ⟨rfl, rfl, rfl⟩, ?_, join_comm (join_emp _)⟩
  exact fun _ _ _ _ _ _ => trivial

theorem both (P : CAssn (thr 𝔸) []) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part .top (one.emb (thr 𝔸)) P Fx.none) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part .top (two.emb (thr 𝔸)) P Fx.none) := by
  have d := admitted P
  have e := transfer dead_entry d
  exact ⟨.subEffectReg _ (type_reg d).choose_spec (Fx.le_none _),
    .subEffectReg _ (type_reg e).choose_spec (Fx.le_none _)⟩

-- A scheduler round always allows a return to the same entry and resource.
-- Its calculated precondition therefore implies the next entry condition.
theorem no_variant {O : sig.Ty} {M : LTyR (thr 𝔸).parts [O] (.arr .unit)}
    {ρ : (thr 𝔸).parts.ty O → (thr 𝔸).parts.ty O → Prop}
    {equi : ∀ (π : FinPerm 𝔸) i j, ρ i j → ρ (π • i) (π • j)}
    {v : Lbl sig [O] (.prod .top (.arr .unit)) (.arr .unit)} (a : LEqv v body.wk)
    (wf : WellFounded ρ)
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .part (.prod .top (M.lower ρ equi)) (v.emb (thr 𝔸)) M)) :
    M.ex.at () () = ∅ := by
  obtain ⟨B, hv⟩ := Allocating.heap_admits (u := v) d
  have hb := transfer a hv
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  rw [LTyR.at_ex] at hw
  obtain ⟨n, hn⟩ := hw
  induction n using wf.induction with
  | h n ih =>
    obtain ⟨g, z, q, f, hp, post, j⟩ := hb ((), n) () hn
    have h := post (.inl ()) (fun e => (SEOp.noConfusion e)) q hp w j
    change w ∈ (M.lower ρ equi).at ((), n) () at h
    rw [LTyR.at_lower] at h
    obtain ⟨i, hi, hm⟩ := h
    exact ih i hi hm

end Silmaril.SSA.RestrictiveExits.Uniform.Arguments
