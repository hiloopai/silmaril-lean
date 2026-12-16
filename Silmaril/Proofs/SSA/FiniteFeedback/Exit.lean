module

public import Silmaril.SSA.OuterSoundness.Thms
public import Silmaril.SSA.FiniteFeedback.Splice.Thms
public import Silmaril.Proofs.SSA.FiniteFeedback.Unroll

/-!
# Finite exits of Neel Krishnaswami’s two feedback programs

New proofs for *ssa-v2* §§4.6 and 4.14. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.FiniteFeedback.Proofs

open Nom Ref
open scoped ProdAlg

section Model

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k j j' : S.LTy}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ j} {J' : LTyR T.parts Γ j'}
  {s : CTm T Γ l (.lab k)} {t : CTm T Γ (.prod k j) (.lab j)}
  {t' : CTm T Γ (.prod k j') (.lab j')} {h : CTm T Γ j' (.lab j)}

open Pool

/-- Exhaust the budget with an immediate silent back edge. -/
private def spin : CTm T Γ l (.lab j') := .fix .stoup (.snd .stoup)

private theorem spin_den (γ : I.env Γ) (e : I.lab j') :
    (spin : CTm T Γ l (.lab j')).den γ e = ⊥ := by
  change Tree.bind (Tree.dagger (fun x => Tree.ret (Sum.inr x)) e) Tree.ret = _
  rw [Tree.bind_ret]
  by_contra nonbot
  obtain ⟨x, _, progress, _⟩ := Tree.dagger_ne_bot nonbot
  exact progress x rfl

private theorem spin_valid : CValidLab L spin J' := by
  intro γ e p _ D _ _
  rw [spin_den]
  exact Machine.safeD_bot _ _ _ _

variable (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)

include hE hW

/-- The exhaustion branch is usable only with the invariant, at a
supported entry and with the part's names known. -/
private theorem rounds_safe (hs : CValidLab L s K) (ht : CValidLab (.prod K J) t J)
    {γ : I.env Γ} {e : I.lab j} {r : LPart 𝔸 W T.Fml} {D : Finset 𝔸}
    (hr : r ∈ J.at γ e) (hD : supp γ ∪ supp e ⊆ D) (hp : supp r.1 ⊆ D) (n : ℕ) :
    I.Mt.SafeD T.sem (fun D' => sumPost Set.univ (Machine.namesPost (postD J γ r.2) D'))
      (fun _ => ∅) D (Tree.rounds ((closed s t).den γ) n e) r.1 := by
  have proj := CValidLab.stoup (.prod L J)
  have valid : CValidLab (.prod L J) (closed s t) J :=
    CValidLab.slet hE hW ((CValidLab.slet hE hW proj.fst hs).pair proj.snd) ht
  refine safeD_rounds ((closed s t).funSupports_den γ) ?_ n (Finset.subset_union_left.trans hD)
    (supports_ret_of (Finset.subset_union_right.trans hD)) ?_
  · rintro D' x p hγ hx ⟨⟨O, mem⟩, names⟩
    have safe := (valid γ x (p, r.2.set O) mem D' (Finset.union_subset hγ
      (supp_of_supports_ret hx)) names).names hE hW hγ names
    rw [postD_set] at safe
    refine safe.conseq ?_ (fun _ => subset_rfl)
    rintro _ ⟨y, part⟩ hy
    cases y with
    | inl _ => trivial
    | inr _ => exact hy
  · obtain ⟨O, ho⟩ := Obs.exists_set r.2
    exact ⟨⟨O, by rw [ho]; exact hr⟩, hp⟩

private theorem restore (hs : CValidLab L s K) (ht : CValidLab (.prod K J) t J)
    (hh : CValidLab J' h J) (n : ℕ)
    {γ : I.env Γ} {e : I.lab j} {r : LPart 𝔸 W T.Fml} {D : Finset 𝔸}
    (hr : r ∈ J.at γ e) (hD : supp γ ∪ supp e ⊆ D)
    {E : Pool.Env 𝔸 W T.Fml (I.lab l)} [MulAction (FinPerm 𝔸) E.Q]
    {tbl : Tbl 𝔸 W T.Fml} {i : 𝔸} {o : Option T.Fml} {q qf : E.Q}
    (start : Start E D tbl i r.1 o q)
    (fit : Fits T.sem (Cfg.one tbl i ((CTm.fix s t).den γ e) r.1 o) (E.part q))
    {σf : Cfg 𝔸 I.sig W T.Fml (I.lab l)}
    (ends : Ends I.Mt T.sem E D (Cfg.one tbl i ((unroll s t (.slet spin h) n).den γ e) r.1 o) q σf qf) :
    Ends I.Mt T.sem E D (Cfg.one tbl i ((CTm.fix s t).den γ e) r.1 o) q σf qf := by
  have valid := unroll_valid hE hW hs ht (CValidLab.slet hE hW (spin_valid (L := L)) hh) n
  have safe := safeD_univ (valid γ e r hr D hD start.part)
  have rounds := rounds_safe hE hW hs ht hr hD start.part n
  rw [unroll_den] at safe ends
  rw [fix_den, Tree.dagger_rounds _ n]
  refine ends_replace _ hW ?_ start (fits_one_iff.mp fit) rounds safe ?_ ends
  · exact fun _ _ ge => Pool.sumPost_mono (fun _ _ sub => monotone_namesPost _ sub) _ _ ge
  · rintro D' x p sub hx ⟨⟨O, mem⟩, names⟩
    have hγ := (Finset.subset_union_left.trans hD).trans sub
    have mh := hh γ x (p, r.2.set O) mem D' (Finset.union_subset hγ (supp_of_supports_ret hx)) names
    refine Machine.SafeD.bind (spin.funSupports_den γ) hγ mh ?_
    intro D'' y z _ _ _
    rw [spin_den]
    exact Machine.safeD_bot _ _ _ _

variable (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)

theorem exits_let (hs : CValidLab L s K) (ht : CValidLab (.prod K J) t J)
    (ht' : CValidLab (.prod K J') t' J') (hh : CValidLab J' h J)
    (square : CEqLab (EqSem.pool T hE hI hW hL) (.prod K J')
      (.slet (.pair (.fst .stoup) (.slet (.snd .stoup) h)) t) (.slet t' h) J) :
    ExitsAt (.fix s t) (.slet (.fix s t') h) J := by
  intro γ e r hr E _ D q i tbl o hD start fit σf qf
  let done := fun (a : T.Tr (I.lab l)) => Ends I.Mt T.sem E D (Cfg.one tbl i a r.1 o) q σf qf
  have slide (d : CTm T Γ l (.lab j')) (valid : CValidLab L d J') (n : ℕ) :
      done ((unroll s t (.slet d h) n).den γ e) ↔
        done (Tree.bind (h.den γ e) ((unroll s t' d n).den γ)) := by
    have rel := unroll_square hE hW hs ht ht' hh square valid n γ e r hr D hD start.part
    obtain ⟨_, _, fwd, rev⟩ := rel
    exact ⟨fwd.shows.ends E D q i tbl o (Finset.Subset.refl _) start (stopOk_empty o)
        (fits_one_iff.mp fit) σf qf,
      rev.shows.ends E D q i tbl o (Finset.Subset.refl _) start (stopOk_empty o)
        (fits_one_iff.mp fit) σf qf⟩
  change done ((CTm.fix s t).den γ e) ↔ done (Tree.bind (h.den γ e) ((CTm.fix s t').den γ))
  constructor
  · -- Beyond the witness, continue with the mediator and the full second loop.
    rintro ⟨empty, Df, run⟩
    rw [fix_den] at run
    obtain ⟨n, τ, unrolled, eq⟩ := cut_reach_one ((CTm.slet (.fix s t') h).den γ) run
    rw [eq empty, ← unroll_den] at unrolled
    have result := (slide (.fix s t') (CValidLab.fix hE hW hs ht') n).mp ⟨empty, Df, unrolled⟩
    rw [unroll_den, fix_den] at result
    have eq : Tree.cutOff ((closed s t').den γ) (Tree.dagger ((closed s t').den γ)) n =
        Tree.dagger ((closed s t').den γ) := funext (Tree.dagger_cutOff _ n)
    rwa [eq, ← fix_den] at result
  · -- Cut the second loop after the mediator. Once moved to the tail,
    -- the mediator followed by bottom cannot account for a finite exit.
    rintro ⟨empty, Df, run⟩
    rw [fix_den] at run
    obtain ⟨n, enough⟩ := cut_after_prefix ((closed s t').den γ)
      ((spin : CTm T Γ l (.lab j')).den γ) (h.den γ e) run empty
    have cut := enough n le_rfl
    rw [← unroll_den] at cut
    exact restore hE hW hs ht hh n hr hD start fit ((slide spin spin_valid n).mpr ⟨empty, Df, cut⟩)

theorem exits (hs : CValidLab L s K) (ht : CValidLab (.prod K J) t J)
    (ht' : CValidLab (.prod K J') t' J') (hh : CValidLab J' h J)
    (square : CEqLab (EqSem.pool T hE hI hW hL) (.prod K J')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') J) :
    ExitsAt (.fix s t) (h.ssubst (.fix s t')) J := by
  have sq : CEqLab (EqSem.pool T hE hI hW hL) (.prod K J')
      (.slet (.pair (.fst .stoup) (.slet (.snd .stoup) h)) t) (.slet t' h) J := by
    intro γ e r hr D hD hp
    have rel := square γ e r hr D hD hp
    rw [← CTm.den_slet_beta, ← CTm.den_slet_beta] at rel
    have inner : (CTm.slet (.snd .stoup) h : CTm T Γ (.prod k j') (.lab j)).den γ =
        (h.ssubst (.snd .stoup)).den γ := CTm.den_slet_beta _ _ γ
    have sub : (CTm.pair (.fst .stoup) (.slet (.snd .stoup) h) :
        CTm T Γ (.prod k j') (.lab (.prod k j))).den γ =
        (CTm.pair (.fst .stoup) (h.ssubst (.snd .stoup))).den γ := by
      funext x
      cases x with
      | inl _ => rfl
      | inr y => exact congrFun inner y
    change RelAt _ _ _ _ (Tree.bind (t.den γ e) _) _ _
    rw [sub]
    exact rel
  intro γ e r hr E _ D q i tbl o hD start fit σf qf
  rw [← CTm.den_slet_beta]
  exact exits_let hE hW hI hL hs ht ht' hh sq γ e r hr E D q i tbl o hD start fit σf qf

omit hE hW in
private theorem drop_grades {α β : Fx} (v : CValidLab (L.set α) s (K.set β)) :
    CValidLab L s K := by
  intro γ e r hr D hD hp
  have mem : r ∈ (K.set β).at γ e := by rwa [LTyR.at_set]
  exact (v γ e r mem D hD hp).narrow fun y => (LTyR.at_set L α γ y).subset

end Model

section Heap

open SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k j j' : sig.LTy}
  {L : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
  {J : LTyR (thr 𝔸).parts Γ j} {J' : LTyR (thr 𝔸).parts Γ j'}
  {s : CTm (thr 𝔸) Γ l (.lab k)} {t : CTm (thr 𝔸) Γ (.prod k j) (.lab j)}
  {t' : CTm (thr 𝔸) Γ (.prod k j') (.lab j')} {h : CTm (thr 𝔸) Γ j' (.lab j)}

local notation "Der" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

theorem standard {b : Bool} {ε ε' εh : Fx}
    (hs : Der (.lab .part L s K))
    (ht : Der (.lab .part ((LTyR.prod K J).set Fx.one) t (J.set ε)))
    (ht' : Der (.lab .part ((LTyR.prod K J').set Fx.one) t' (J'.set ε')))
    (hh : Der (.lab .tot (J'.set Fx.one) h (J.set εh)))
    (square : Der (.eqLab b (.prod K J')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') J)) :
    ExitsAt (.fix s t) (h.ssubst (.fix s t')) J := by
  have total : CValidLabT (J'.set Fx.one) h (J.set εh) := (OuterSoundness.standard hh).1
  exact exits equivariant Heap.w1 noInvent localAct (OuterSoundness.standard hs).1
    (drop_grades (OuterSoundness.standard ht).1) (drop_grades (OuterSoundness.standard ht').1)
    (drop_grades total.forget) (OuterSoundness.label square)

end Heap

end SSA.FiniteFeedback.Proofs
