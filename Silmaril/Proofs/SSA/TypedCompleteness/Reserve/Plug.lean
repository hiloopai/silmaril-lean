module

public import Silmaril.SSA.TypedCompleteness.Reserve.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Core.Reduction
public import Silmaril.Proofs.SSA.TypedCompleteness.Syntax
public import Silmaril.SSA.FootprintCompleteness.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Reserve.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Core.Proofs (R agree)
open Existing.Proofs (sound)
open Silmaril.SSA.AssertionCompleteness (heapStraight)

abbrev X : sig.Ty := .base .loc
abbrev V (Γ : Ctx sig) := Tm sig .pure Γ (.base .val)
abbrev T (Γ : Ctx sig) (A : sig.Ty) := Reg sig Γ (.arr A)
abbrev Ty (P : Assn (model N) Γ) (r : R N Γ A) :=
  Der (specs N) (effects N) (.reg .part (.arr A .top .one) r P Fx.none)
abbrev Eql (P : Assn (model N) Γ) (r s : R N Γ A) :=
  Der (specs N) (effects N) (.eqReg (.arr A .top .one) r s P)
abbrev Safe (P : Assn (model N) Γ) (r : R N Γ A) :=
  ∀ γ w, w ∈ P.sat γ → ¬ (model N).M.Faults (r.den γ) w

variable {P : Assn (model N) Γ} {r s : R N Γ A} {d n e m : ℕ}

theorem typed (hr : Block A d n r) (ok : Safe P r) : Ty P r :=
  (Core.total hr ok).forgetReg.subEffectReg (Fx.le_none _)

theorem safe_l (eq : Eql P r s) : Safe P r :=
  fun γ w hw => ((sound eq).1.typ γ w hw _ _ (join_emp w)).1

theorem out (eq : Eql P r s) {γ : (model N).env Γ} {w : Heap N} (hw : w ∈ P.sat γ) :
    (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w :=
  (sound eq).2.2 γ w hw _ _ (join_emp w)

theorem post (hr : Block A d n r) (hs : Block A e m s) (hp : Exact P)
    {U : Assn (model N) (A :: Γ)} (h : LocalPost n r P U) (eq : Eql P r s) :
    Der (specs N) (effects N) (.eqReg (.arr A U .one) r s P) := by
  obtain ⟨u, hu, rfl⟩ := hr.real
  obtain ⟨v, hv, rfl⟩ := hs.real
  have tr := (block_total hr hp.named h).forgetReg
  have he : EqReg (.arr A U .one) (realize (model N) u) (realize (model N) v) P := by
    refine (FootprintCompleteness.bare_iff hu hv).mpr ?_
    have self := (FootprintCompleteness.bare_iff hu hu).mp (sound tr.reflReg)
    exact fun γ w hw => ⟨(self γ w hw).1, (self γ w hw).2.1, out eq hw⟩
  have ts := (block_total hs hp.named ((local_iff_typ hs hp.named).mpr he.2.1.typ)).forgetReg
  exact Permissive.change_exits tr ts eq

variable {B : sig.Ty} {k : R N (A :: Γ) B} {i j : ℕ}

-- Choose the safety predicate of the continuation as the intermediate
-- assertion. The prefix equation then suffices without a supplied post.
theorem plug (hr : Block A d n r) (hs : Block A e m s) (hk : Block B i j k)
    (hp : Exact P) (eq : Eql P r s) (ok : Safe P (.slet (.lam k) r)) :
    Eql P (.slet (.lam k) r) (.slet (.lam k) s) := by
  have h : LocalPost n r P (agree k k) := by
    intro γ w hw
    refine ⟨safe_l eq γ w hw, fun _ _ _ hx hd _ => ?_⟩
    exact ⟨Machine.not_faults_cont (funSupports_cont k γ id (fun _ _ => rfl)) (ok γ w hw) hx hd, rfl⟩
  have ht : Ty (agree k k) k := typed hk (fun _ _ hw => hw.1)
  exact .congSletReg (.congLam ht.reflReg) (post hr hs hp h eq)

-- Contract the binding to the two direct sequences via S8.
theorem inline {r s : T Γ A} {k : T (A :: Γ) B} {u v : T Γ B}
    (hr : Block A d n (realize (model N) r)) (hs : Block A e m (realize (model N) s))
    (hk : Block B i j (realize (model N) k))
    (ru : LEqv (.slet (.lam k) r) u) (sv : LEqv (.slet (.lam k) s) v)
    (hp : Exact P) (eq : Eql P (realize (model N) r) (realize (model N) s))
    (tu : Ty P (realize (model N) u)) :
    Eql P (realize (model N) u) (realize (model N) v) := by
  obtain ⟨_, eu⟩ := Direct.rewrite ru.symm tu
  let K := realize (model N) k
  have h := plug hr hs hk hp eq (safe_l eu.symmReg)
  have hh : LocalPost m (realize (model N) s) P (agree K K) := by
    intro γ w hw
    refine ⟨safe_l eq.symmReg γ w hw, fun _ _ _ hx hd _ => ?_⟩
    exact ⟨Machine.not_faults_cont (funSupports_cont K γ id (fun _ _ => rfl))
      (safe_l h.symmReg γ w hw) hx hd, rfl⟩
  have dk : Ty (agree K K) K := typed hk (fun _ _ hw => hw.1)
  have dg := (block_total hs hp.named hh).forgetReg.thenReg (𝓔 := effects N) Fx.none
  have su : SubD (.arr A (agree K K) .none) ((LTyR.arr A (agree K K) Fx.one).seq Fx.none) :=
    .arr (fun _ _ h => h) (Fx.both_le_right _ _)
  have ds : Ty P (realize (model N) (.slet (.lam k) s)) :=
    .sletReg (.lam (𝓔 := effects N) (ε := Fx.none) dk)
      ((dg.narrowReg su).subEffectReg (Fx.le_none _))
  exact eu.transReg (h.transReg (Direct.rewrite sv ds).2)

end SSA.TypedCompleteness.Reserve.Proofs
