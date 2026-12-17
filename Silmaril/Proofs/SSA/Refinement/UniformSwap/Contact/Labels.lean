module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Order.Thms
public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thms
public import Silmaril.SSA.Refinement.UniformDer.Finite.Thms

/-!
# Uniformity of infinitely marked runs at typed labels

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `952a19cc2f180390b1094bccffd6788e76e9a6da`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformSwap

open _root_.SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
  {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')}

namespace Proofs
open Pool.UniformSwap.Contact

variable {γ : I.env Γ} {o : Obs} {τ : I.lab m → I.lab m'}

-- Strengthen the source invariant at the parts with a start, as
-- in Krishnaswami's EqSemRuns.pool_unifN. No transport is needed
-- on the non-fitting parts. Exit results need no strengthening.
private abbrev fitting (M : LTyR T.parts Γ m) (γ : I.env Γ) (o : Obs) :
    Set (I.lab m × Part A W T.Fml) :=
  {u | u ∈ postD M γ o ∧ HasStart I.sig (I.lab m) T.sem ∅ u.2}

include he hi hw hl in
private theorem valid_body (ht : (scRuns T).ValidLab (.prod K M) t M)
    {D : Finset A} {x : I.lab m} {p : Part A W T.Fml} (base : supp γ ⊆ D)
    (sx : Supports (↑D : Set A) (Tree.ret x : T.Tr (I.lab m)))
    (entry : (x, p) ∈ Machine.namesPost (fitting M γ o) D) :
    ValidRuns I.Mt T.sem (fun V => sumPost Set.univ (Machine.namesPost (fitting M γ o) V))
      (fun _ => ∅) D (t.den γ x) p := by
  obtain ⟨⟨⟨O, hO⟩, _⟩, hp⟩ := entry
  have val := (ht γ x (p, o.set O) hO D (Finset.union_subset base (Machine.supported_ret_subset sx)) hp).names hw
  have h := val.hasStart hw (Model.mt_persAct hl hw) (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
    T.sem_smul (fun _ _ h => monotone_namesPost _ h)
  refine h.conseq ?_ fun _ => subset_rfl
  rintro U ⟨y | a, r⟩ ⟨⟨⟨O', hy⟩, hr⟩, st⟩
  · exact trivial
  · rw [Obs.set_set] at hy
    exact ⟨⟨⟨O', hy⟩, st.cast⟩, hr⟩

-- Purity gives the same value map at every entry. The environment
-- and observation stay fixed throughout a square.
include he hi hw hl in
private theorem label_square (ht : (scRuns T).ValidLab (.prod K M) t M)
    (ht' : (scRuns T).ValidLab (.prod K M') t' M') (hh : (scRuns T).ValidLab M' h M)
    (sq : PoolRelRuns.Lab (.prod K M') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst t') M)
    (map : ∀ x, h.den γ x = Tree.ret (τ x)) (sp : FunSupports (↑(supp (𝔸 := A) γ) : Set A) τ) :
    RunSquare I.Mt T.sem (fitting M γ o) (Machine.namesPost (fitting M' γ o))
      (supp γ) (t.den γ) (t'.den γ) τ where
  hW := hw
  hM := Model.mt_persAct hl hw
  hE := Model.mt_equivariant he
  hI := Model.mt_noInvent hi hw
  hsem := T.sem_smul
  hJ := fun _ _ d => monotone_namesPost _ d
  hJ' := fun _ _ d => monotone_namesPost _ d
  hcs := t.funSupports_den γ
  hcs' := t'.funSupports_den γ
  hτs := sp
  hc := fun _ _ _ => valid_body he hi hw hl ht
  hc' := fun _ _ _ => valid_body he hi hw hl ht'
  hτJ := by
    rintro _ x p ⟨⟨⟨O, hx⟩, fit⟩, hp⟩
    have h₁ := hh γ x (p, o.set O) hx (supp p ∪ (supp γ ∪ supp x))
      Finset.subset_union_right Finset.subset_union_left
    rw [map] at h₁
    obtain ⟨_, _, h₂⟩ := ValidRuns.ret_mem_of_hasStart fit.cast.any h₁
    change (τ x, p) ∈ postD M' γ (o.set O) at h₂
    rw [postD_set] at h₂
    exact ⟨⟨h₂, fit.cast⟩, hp⟩
  stable := by
    rintro π hπ x p ⟨mem, fit⟩
    have fix := supports_postD M γ o π fun a ha => hπ a (Finset.mem_coe.mp ha)
    refine ⟨?_, fit.smul T.sem_smul π⟩
    rw [← fix]
    exact Set.smul_mem_smul_set mem
  round := by
    rintro D x p base sx ⟨⟨⟨O, hO⟩, _⟩, hp⟩
    have step := (sq γ x (p, o.set O) hO D (Finset.union_subset base (Machine.supported_ret_subset sx)) hp).2.2.1
    rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, map, Tree.ret_bind] at step
    have eq : (CTm.pair (.fst .stoup) (h.ssubst (.snd .stoup)) :
        CTm T Γ ξ (.prod k m') (.lab (.prod k m))).den γ = Tree.rmap τ := by
      funext z
      cases z with
      | inl y => rfl
      | inr a =>
        change (h.ssubst (.snd .stoup)).den γ a = _
        rw [CTm.den_ssubst_lab, map, Tree.ret_bind]
        rfl
    rwa [eq] at step

include he hi hw hl in
theorem infs_of_no_contact (hp : h.Pure) (ht : (scRuns T).ValidLab (.prod K M) t M)
    (ht' : (scRuns T).ValidLab (.prod K M') t' M') (hh : (scRuns T).ValidLab M' h M)
    (sq : PoolRelRuns.Lab (.prod K M') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst t') M)
    {x : I.lab m} {q : LPart A W T.Fml} (entry : q ∈ M.at γ x)
    (no : ∀ τ : I.lab m → I.lab m', (∀ a, h.den γ a = Tree.ret (τ a)) →
      ¬ Recurs I.Mt T.sem (postD M γ q.2) (supp γ) (t.den γ) τ)
    {D : Finset A} (bound : supp γ ∪ supp x ⊆ D) {E : Pool.Env A W T.Fml (I.lab k)}
    [MulAction (FinPerm A) E.Q] {z : E.Q} {i : A} {U : Tbl A W T.Fml} {opt : Option T.Fml}
    (st : Start E D U i q.1 opt z)
    (fit : Fits T.sem (Cfg.one U i ((CTm.fix .stoup t).den γ x) q.1 opt) (E.part z))
    (yes : Infs I.Mt T.sem E D (Cfg.one U i ((CTm.fix .stoup t).den γ x) q.1 opt) z) :
    Infs I.Mt T.sem E D (Cfg.one U i ((h.ssubst (.fix .stoup t')).den γ x) q.1 opt) z := by
  obtain ⟨τ, map, sp⟩ := hp.exists_map γ
  have H := label_square (o := q.2) he hi hw hl ht ht' hh sq map sp
  have absent : ¬ Recurs I.Mt T.sem (fitting M γ q.2) (supp γ) (t.den γ) τ :=
    fun bad => no τ map (bad.mono (fun _ y => y.1))
  obtain ⟨O, hO⟩ := q.2.exists_set
  have hx : (x, q.1) ∈ fitting M γ q.2 :=
    ⟨⟨O, by rw [hO]; exact entry⟩, (HasStart.of_start (Finset.empty_subset _) st fit).cast⟩
  have left : (CTm.fix .stoup t).den γ x = Tree.dagger (t.den γ) x := Tree.bind_ret _
  have right : (CTm.fix .stoup t').den γ (τ x) = Tree.dagger (t'.den γ) (τ x) := Tree.bind_ret _
  rw [left] at fit yes
  rw [CTm.den_ssubst_lab, map, Tree.ret_bind, right]
  exact infs_of_not_recurs H absent bound hx st fit yes

end Proofs
end SSA.Designated.Ref.UniformSwap
