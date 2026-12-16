module

public import Silmaril.Proofs.SSA.RestrictiveExits.Outer.Locks

/-! # An exchange of two different thread operations is genuinely outer -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Outer.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

open _root_.SSA.Std
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m n : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

open Witness
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
private abbrev ctx : Ctx sig := [.base .tid]
private abbrev v : Tm sig .pure ctx (.base .tid) := .var .z
private abbrev R : FmlIn T ctx := empty
private abbrev H : CAssn T ctx := handle v R

private theorem create {F : CAssn T Γ} {r : CTm T (.base .lck :: Γ) (.arr .unit) .reg}
    (h : D (.reg .part target r ((lockA 1 one_pos (le_refl 1) (.var .z) empty.wk).star F.wk) Fx.none)) :
    D (.reg .part target (.newlock empty r) F Fx.none) := by
  have a := CDer.newlock (𝓔 := eff 𝔸) .part (R := empty) (F := F) (L := target) (ε := Fx.none)
    (fun γ => thr_precise _) (by intro e; cases e) h
  rw [show (empty (𝔸 := 𝔸)).assn = Assn.emp from fml_emp_assn 0, SSA.Std.emp_star] at a
  exact .subEffectReg _ a (Fx.le_none _)

private theorem detach (t : Tm sig .pure Γ (.base .tid)) {F : CAssn T Γ}
    {r : CTm T Γ (.arr .unit) .reg} (h : D (.reg .part target r F Fx.none)) :
    D (.reg .part target (.detach t r) ((handle t empty).star F) Fx.none) :=
  .subEffectReg _ (.detach _ (fun _ _ k => Body.mem_sem_emp.mp k) h) (Fx.le_none _)

theorem commute_allowed {A : Law → Prop} (h : A .detachNewlock) :
    Der (specs 𝔸) (eff 𝔸) (ax 𝔸) A (commute.judg true) := by
  have d : D (.reg .part target (.detach v (.newlock R jump)) H Fx.none) := by
    rw [← SSA.Std.star_emp H]
    exact detach v (create (jump_type _))
  have e : D (.reg .part target (.newlock R (.detach (.var (.s .z)) jump)) H Fx.none) := by
    apply create
    rw [SSA.Std.star_comm, H, v, handle_wk]
    exact detach (.var (.s .z)) (jump_type _)
  exact .law (.detachNewlock h v R jump) d e

-- At two thread nodes the standard inner tree comparison forces
-- the same head kind. Run both first segments in the inert environment.
private theorem head_kind {X : Type} [Nominal 𝔸 X] {c c' : (T).Tr X} {k k' : ThrKind}
    {x : ThrKind.ArgF 𝔸 (T).Fml k} {x' : ThrKind.ArgF 𝔸 (T).Fml k'}
    {f : ThrKind.Ret 𝔸 k → (T).Tr X} {g : ThrKind.Ret 𝔸 k' → (T).Tr X}
    {Q Sp G w} (e : (I).Mt.TEq (T).sem Q Sp G c c' w)
    (a : c = _root_.SSA.Tree.node (⟨.inr k, x⟩ : (thrSigF 𝔸 (T).Fml (I).sig).Act) f)
    (b : c' = _root_.SSA.Tree.node (⟨.inr k', x'⟩ : (thrSigF 𝔸 (T).Fml (I).sig).Act) g) : k = k' := by
  have h := e.unfold.seg
  rw [a, b, Tree.cut_thr, Tree.cut_thr, ← a, ← b] at h
  obtain ⟨_, _, hy, _, i⟩ := h.left.exits (Env.triv 𝔸 (Heap 𝔸)) G () Finset.Subset.rfl
    (Env.triv_named G) (Env.triv_supports _ _) (Env.triv_fits _ _) ∅ ∅ _ _ () (.ret ..) ∅
  rw [hy.of_ret.2.1] at i
  rcases i with ⟨_, z, _⟩ | ⟨_, _, _, _, _, _, p, q, t, u, _⟩
  · cases z
  · rw [← Sum.inr.inj p, Tree.fs_val e.unfold.safe.supports, a] at t
    rw [← Sum.inr.inj q, Tree.fs_val e.unfold.safe'.supports, b] at u
    exact Sum.inr.inj ((Tree.node_kind_eq t).trans (Tree.node_kind_eq u).symm)

theorem commute_not_inner : ¬ D (commute.judg false) := by
  intro d
  obtain ⟨a⟩ := Infinite.nonempty 𝔸
  let γ : (I).env ctx := ((), a)
  obtain ⟨w, hw⟩ : ((H (𝔸 := 𝔸)).sat γ).Nonempty := ⟨(_, .none), rfl, rfl⟩
  let G := supp (𝔸 := 𝔸) γ ∪ supp w.1
  have u := CEq.teqAt_std_inner d.toOn γ w hw G Finset.subset_union_left Finset.subset_union_right
  have e := head_kind (k := .detach) (k' := .newlock) u
    (Tree.thrOp_bind .detach _ _) (Tree.thrOp_bind .newlock _ _)
  cases e

end Silmaril.SSA.RestrictiveExits.Outer.Arguments
