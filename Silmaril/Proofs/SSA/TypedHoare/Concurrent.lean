module

public import Silmaril.SSA.TypedHoare.Concurrent.Defs
import Silmaril.SSA.TypedHoare.Completion.Thms

public section

namespace Silmaril.SSA.TypedHoare.Concurrent.Proofs

open _root_.SSA SSA.Nom SSA.Ref SSA.SepAlg Silmaril.Logic.Hoare.Typed
open scoped ProdAlg Pointwise

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : Ref.Model A S W} {T : ThrModel I} (F : Frontend (Region T)) {i : F.program.Input} {o : F.program.Output}
  {p : Set (I.env (F.context i) × W)} {r : F.program.Code i o}
  {q : I.env (F.context i) → Set (I.lab (F.exits o) × W)}

theorem partial_iff :
    PartialCorrectness (logic F) p r q ↔
      ∀ γ, I.Mt.withSched.Triple (scheduled (F.lower r) γ) (slice p γ) (q γ) := by
  constructor
  · exact fun h γ w hw => h (γ, w) hw w rfl
  · rintro h ⟨γ, w⟩ hw x rfl
    exact h γ x hw

theorem total_iff :
    TotalCorrectness (logic F) p r q ↔
      ∀ γ, I.Mt.withSched.TripleTotal (scheduled (F.lower r) γ) (slice p γ) (q γ) := by
  constructor
  · exact fun h γ => ⟨(partial_iff F).mp h.1 γ, fun w hw => h.2 (γ, w) hw⟩
  · exact fun h => ⟨(partial_iff F).mpr fun γ => (h γ).1, fun ⟨γ, w⟩ hw => (h γ).2 w hw⟩

theorem total_completion (ht : TotalCorrectness (logic F) p r q)
    {γ : I.env (F.context i)} {h g w : W} (hp : (γ, h) ∈ p) (j : Join h g w)
    {d : Tree (schedSig A I.sig).R (I.lab (F.exits o))} {v : W}
    (hr : I.Mt.withSched.Reaches (scheduled (F.lower r) γ) w d v) :
    ∃ B x w', I.Mt.withSched.Exits d v B x w' := by
  let σ := St.init (Tree.forget ((F.lower r).den γ))
  have t := (total_iff F).mp ht γ
  have n := t.2 h hp g w j
  apply Completion.after (s := supp σ) _ (t.1 h hp g w j).1 n.2 n.1 hr
  exact fun π he => (smul_run π σ).trans (congrArg run (smul_eq_of_fixes_supp he))

/-- The usual return assertion carries an exclusive token with
no remaining obligations, beside any additional postcondition. -/
theorem discharged_arr {Γ : Ctx S} {a : S.Ty} (Q : CAssn T (a :: Γ)) (φ : Fx) :
    Discharged (.arr a ((obsA T (a :: Γ) ⊤ ∅).star Q) φ) := by
  rintro γ x p O ⟨u, v, hu, _, j⟩
  have e : u.2 = Obs.obs ⊤ ∅ := hu.2
  rcases Obs.join_iff.mp j.2 with ⟨bad, _⟩ | ⟨_, same⟩
  · cases e.symm.trans bad
  · exact (Obs.obs.inj (same.trans e)).2

private theorem part_support (h : W) :
    supp (𝔸 := A) ((h, emp) : Part A W T.Fml) = supp h := by
  rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]

variable [Nonempty T.Fml] (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
  {P : CAssn T (F.context i)} {L : LTyR T.parts (F.context i) (F.exits o)}

include he hw

/-- Use the union of the immutable and owned names at entry. This
extends the scheduler argument for closed terms to every environment. -/
theorem of_valid (v : CValidReg L (F.lower r) P) (hp : p ⊆ entry P) :
    PartialCorrectness (logic F) p r (exit L) := by
  apply (partial_iff F).mpr
  intro γ
  refine Machine.run_triple_safeT (tot := False) (sem := T.sem) (lvl := T.lvl)
    (I.mt_equivariant he) hw (supports_postD L γ _) ?_
  intro h hh
  refine ⟨supp γ ∪ supp h, Finset.subset_union_right, ?_⟩
  have safe := v γ ((h, emp), Obs.obs ⊤ ∅) (hp hh) _ Finset.subset_union_left
    ((part_support (T := T) h).subset.trans Finset.subset_union_right)
  exact (Machine.SafeD.safeT id T.lvl safe ⊤ ∅).conseq
    (fun _ _ _ h => ⟨h, False.elim⟩) (fun _ _ => subset_rfl)

theorem of_valid_total (v : CValidRegT L (F.lower r) P) (hp : p ⊆ entry P) (hd : Discharged L) :
    TotalCorrectness (logic F) p r (exit L) := by
  apply (total_iff F).mpr
  intro γ
  refine Machine.run_tripleTotal (tot := True) (sem := T.sem) (lvl := T.lvl)
    trivial (I.mt_equivariant he) hw (supports_postD L γ _) ?_
  intro h hh
  refine ⟨supp γ ∪ supp h, Finset.subset_union_right, ?_⟩
  have safe := v γ ((h, emp), Obs.obs ⊤ ∅) (hp hh) _ Finset.subset_union_left
    ((part_support (T := T) h).subset.trans Finset.subset_union_right) ⊤ ∅ (Obs.allows_self _ _)
  refine (Machine.SafeDTot.conseq safe (fun O _ y hy => ?_) (fun _ _ => subset_rfl)).safeTot
  exact ⟨⟨O, hy.1⟩, fun _ => hd γ y.1 y.2 O hy.1⟩

theorem sound {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T}
    (hi : I.mach.NoInvent) (hw' : NomSepAlg.W2 A W)
    (hl : ∀ a, I.mach.LocalAct a) (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) :
    Sound (proofs F Sg E Ax) := by
  constructor
  · rintro i o p r q ⟨P, L, ε, hp, rfl, _, d⟩
    have v := CDerOn.valid_std he hi hw hw' hl hs (fun h => h.1 rfl) (fun h => h.2 rfl) d
    exact of_valid F he hw v.1 hp
  · rintro i o p r q ⟨P, L, ε, hp, rfl, hd, d⟩
    have v := CDerOn.valid_std he hi hw hw' hl hs (fun h => h.1 rfl) (fun h => h.2 rfl) d
    exact of_valid_total F he hw v.1 hp (hd rfl)

end Silmaril.SSA.TypedHoare.Concurrent.Proofs
