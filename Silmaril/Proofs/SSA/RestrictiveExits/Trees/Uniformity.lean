module

public import Silmaril.SSA.RestrictiveExits.Trees.Defs
public import Silmaril.SSA.Krishnaswami.Seg.Trees.Thms
public import Silmaril.SSA.Krishnaswami.Conc.SameTree.Thms

/-! Apply Krishnaswami's tree uniformity to the original, formula-bearing syntax. -/

public section
namespace Silmaril.SSA.RestrictiveExits.Trees.Arguments
open _root_.SSA _root_.SSA.Ref
variable {N : Type} [DecidableEq N] [Infinite N] {S : Sig} {W : Type} [NomSepAlg N W]
  {I : Ref.Model N S W} {T : ThrModel I} {Γ : Ctx S} {l k m n : S.LTy} {p : S.CTy}

theorem pure_returns {u : LTm S Γ l p} (hu : u.Pure) (γ : I.env Γ) : Returns γ (u.emb T) := by
  induction hu with
  | stoup => exact fun x => ⟨x, rfl⟩
  | fst _ ih => exact fun x => ih γ (.inl x)
  | snd _ ih => exact fun x => ih γ (.inr x)
  | pair _ _ ih ik =>
    intro x
    cases x with
    | inl a => exact ih γ a
    | inr a => exact ik γ a
  | top => exact fun e => e.elim
  | lam _ ih => exact fun x => ih (γ, x)
  | app v _ ih => exact ih γ (I.val v γ)
  | let_ v _ ih => exact ih (γ, I.val v γ)
  | letpair v _ ih => exact ih ((γ, (I.val v γ).1), (I.val v γ).2)
  | case v _ _ ih ik =>
    simp only [Returns, LTm.emb, CTm.den]
    cases I.val v γ <;> first | exact ih _ | exact ik _
  | abort v => exact (I.val v γ).elim
  | @slet Γ l k p t u _ _ ih ik =>
    cases p with
    | reg =>
      obtain ⟨x, ex⟩ := ik γ
      simpa only [Returns, LTm.emb, CTm.den, ex, Tree.ret_bind] using ih γ x
    | lab _ =>
      intro y
      obtain ⟨x, ex⟩ := ik γ y
      simpa only [LTm.emb, CTm.den, ex, Tree.ret_bind] using ih γ x

theorem fix_unif (s : CTm T Γ l (.lab k)) (h : CTm T Γ n (.lab m))
    (t : CTm T Γ (.prod k m) (.lab m)) (u : CTm T Γ (.prod k n) (.lab n))
    (γ : I.env Γ) (hh : Returns γ h)
    (sq : (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))).den γ = (h.ssubst u).den γ) :
    (CTm.fix s t).den γ = (h.ssubst (.fix s u)).den γ := by
  choose f hf using hh
  have map : (CTm.pair (.fst .stoup) (h.ssubst (.snd .stoup)) : CTm T Γ (.prod k n) _).den γ =
      Sum.elim (fun a => Tree.ret (.inl a)) (fun x => Tree.ret (.inr (f x))) := by
    funext x
    cases x with
    | inl _ => rfl
    | inr x => simp only [CTm.den, CTm.den_ssubst_lab, hf, Tree.ret_bind, Sum.elim_inr]
  have eq (z : I.lab m) : u.den γ (f z) = Tree.bind (t.den γ z)
      (Sum.elim (fun a => Tree.ret (.inl a)) (fun x => Tree.ret (.inr (f x)))) := by
    simpa only [CTm.den_ssubst_lab, hf, Tree.ret_bind, map] using (congrFun sq z).symm
  funext x
  rw [CTm.den_ssubst_lab, hf, Tree.ret_bind]
  simp only [CTm.den, Tree.dagger_unif _ _ _ eq]

end Silmaril.SSA.RestrictiveExits.Trees.Arguments
