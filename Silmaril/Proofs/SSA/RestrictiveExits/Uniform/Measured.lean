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

variable {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {O : S.Ty}
  {s : Lbl S Γ l k} {h : Lbl S Γ n m} {t : Lbl S Γ (.prod k m) m}
  {u : Lbl S Γ (.prod k n) n} {M : LTyR T.parts (O :: Γ) m}
  {ρ : T.parts.ty O → T.parts.ty O → Prop}
  {equi : ∀ (π : FinPerm 𝔸) i j, ρ i j → ρ (π • i) (π • j)}

theorem measured (a : BasicEq (t.ssubst (route k h)) (h.ssubst u))
    (d : Admits Sg B L ((h.ssubst (.fix s u)).emb T) M.ex)
    (wf : WellFounded ρ) (ds : CDer Sg E Ax (.lab .part L (s.emb T) K))
    (dec : CDer Sg E Ax (.lab .part (.prod K.wk (M.lower ρ equi)) (t.emb T).wk M)) :
    CDer Sg E Ax (.eqLab b L ((LTm.fix s t).emb T) ((h.ssubst (.fix s u)).emb T) M.ex) := by
  have e := solves (E := E) (Ax := Ax) (b := b) s h t u (ConcurrentSyntax.basic_leqv a)
    (fun i => lift a i) d
  rw [LTm.emb_ssubst t] at e
  exact .symmLab (.fixUnique ρ equi wf ds dec e)

theorem measured_type (ds : CDer Sg E Ax (.lab .part L (s.emb T) K))
    (dec : CDer Sg E Ax (.lab .part (.prod K.wk (M.lower ρ equi)) (t.emb T).wk M)) :
    CDer Sg E Ax (.lab .part L ((LTm.fix s t).emb T) M.ex) :=
  .fix ds (.exLab _ (.narrowLab _ dec (.prod (.refl _) (SubD.ex_wk_lower ρ equi M))))

open _root_.SSA.Std

variable {Γ : Ctx sig} {l k m n : sig.LTy} {O : sig.Ty}
  {L : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
  {s : Lbl sig Γ l k} {h : Lbl sig Γ n m} {t : Lbl sig Γ (.prod k m) m}
  {u : Lbl sig Γ (.prod k n) n} {M : LTyR (thr 𝔸).parts (O :: Γ) m}
  {ρ : (thr 𝔸).parts.ty O → (thr 𝔸).parts.ty O → Prop}
  {equi : ∀ (π : FinPerm 𝔸) i j, ρ i j → ρ (π • i) (π • j)}

theorem heap_measured (hp : h.Pure) (a : BasicEq (t.ssubst (route k h)) (h.ssubst u))
    (wf : WellFounded ρ)
    (ds : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .part L (s.emb (thr 𝔸)) K))
    (dec : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.lab .part (.prod K.wk (M.lower ρ equi)) (t.emb (thr 𝔸)).wk M)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.eqLab b L ((LTm.fix s t).emb (thr 𝔸)) ((h.ssubst (.fix s u)).emb (thr 𝔸)) M.ex) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .part L ((h.ssubst (.fix s u)).emb (thr 𝔸)) M.ex) := by
  have src := measured_type ds dec
  obtain ⟨B, d⟩ := Allocating.heap_admits (u := .fix s t) src
  have dt := transfer (.fix_unif s h t u hp (ConcurrentSyntax.basic_leqv a)) d
  exact ⟨measured a dt wf ds dec, .eqEffectLab _ (type_lab dt) (LTyR.set_set _ _ _)
    (.symmLab (measured a dt wf ds dec)) src⟩

end Silmaril.SSA.RestrictiveExits.Uniform.Arguments
