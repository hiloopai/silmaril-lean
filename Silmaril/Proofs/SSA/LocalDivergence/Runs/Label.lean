module

public import Silmaril.SSA.LocalDivergence.Runs.Uniformity.Thms

/-!
# Obtain a square from the four label typings on runs

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.RunLimit

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 B W} {T : ThrModel I.toInterpretation N}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 𝔸 W) (hl : ∀ a, I.mach.LocalAct a)
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ m'}
  {s : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {t' : CTm T Γ ξ (.prod k m') (.lab m')}
  {γ : I.env Γ} {o : Obs} {τ : I.lab m → I.lab m'}

namespace Proofs

private theorem post_sum (O : Finset ℕ) (V : Finset 𝔸) :
    Machine.namesPost (postD (LTyR.prod K M) γ (o.set O)) V ⊆
      sumPost (Machine.namesPost (postD K γ o) V) (Machine.namesPost (postD M γ o) V) := by
  rintro ⟨y | x, p⟩ ⟨⟨O', mem⟩, known⟩ <;> rw [Obs.set_set] at mem <;> exact ⟨⟨O', mem⟩, known⟩

include hw in
private theorem typed_body (ht : (scRuns T).ValidLab (.prod K M) t M) {D : Finset 𝔸}
    {x : I.lab m} {p : Part 𝔸 W T.Fml} (base : supp γ ⊆ D)
    (arg : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr (I.lab m))) (e : (x, p) ∈ Machine.namesPost (postD M γ o) D) :
    ValidRuns I.Mt T.sem (fun V => sumPost (Machine.namesPost (postD K γ o) V)
      (Machine.namesPost (postD M γ o) V)) (fun _ => ∅) D (t.den γ x) p := by
  obtain ⟨⟨O, mem⟩, names⟩ := e
  have ok := ht γ x (p, o.set O) mem D (Finset.union_subset base (Machine.supported_ret_subset arg)) names
  exact (ok.names hw).conseq (post_sum O) (fun _ => subset_rfl)

/-- As in Krishnaswami's rule on runs, recover the invariant only
at fitting starts. Retain the return post of the common exit. -/
theorem typed_square (ht : (scRuns T).ValidLab (.prod K M) t M)
    (ht' : (scRuns T).ValidLab (.prod K M') t' M') (hh : (scRuns T).ValidLab M' h M)
    (sq : PoolRelRuns.Lab (.prod K M') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst t') M)
    (map : ∀ x, h.den γ x = Tree.ret (τ x)) (sup : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) τ) :
    Square (EqSemRuns.pool T he hi hw hl) (postD K γ o) (postD M γ o) (postD M' γ o)
      (supp γ) (t.den γ) (t'.den γ) τ where
  exitSupp := supports_postD K γ o
  leftSupp := supports_postD M γ o
  rightSupp := supports_postD M' γ o
  left := t.funSupports_den γ
  right := t'.funSupports_den γ
  map := sup
  valid := fun _ _ _ => typed_body hw ht
  valid' := fun _ _ _ => typed_body hw ht'
  transport := by
    rintro x p ⟨O, mem⟩ start
    have ok := hh γ x (p, o.set O) mem (supp p ∪ (supp γ ∪ supp x))
      Finset.subset_union_right Finset.subset_union_left
    rw [map] at ok
    obtain ⟨_, _, val⟩ := ValidRuns.ret_mem_of_hasStart start.any ok
    change (τ x, p) ∈ postD M' γ (o.set O) at val
    rwa [postD_set] at val
  commutes := by
    rintro D x p base arg ⟨⟨O, mem⟩, names⟩
    have step := sq γ x (p, o.set O) mem D (Finset.union_subset base (Machine.supported_ret_subset arg)) names
    have eq : (CTm.pair (.fst .stoup) (h.ssubst (.snd .stoup)) :
        CTm T Γ ξ (.prod k m') (.lab (.prod k m))).den γ = Tree.rmap τ := by
      funext z
      cases z with
      | inl y => rfl
      | inr a =>
        change (h.ssubst (.snd .stoup)).den γ a = _
        rw [CTm.den_ssubst_lab, map, Tree.ret_bind]
        rfl
    rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, map, Tree.ret_bind, eq] at step
    exact ⟨step.1.conseq (post_sum O) (fun _ => subset_rfl),
      step.2.1.conseq (post_sum O) (fun _ => subset_rfl), step.2.2⟩

include he hi hw hl in
theorem label_failure (hf : Pool.RunLimit.FiniteOutcomes I.Mt) (hp : h.Pure)
    (hs : (scRuns T).ValidLab L s K) (ht : (scRuns T).ValidLab (.prod K M) t M)
    (ht' : (scRuns T).ValidLab (.prod K M') t' M') (hh : (scRuns T).ValidLab M' h M)
    (sq : PoolRelRuns.Lab (.prod K M') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst t') M) (fail : ¬ PoolRelRuns.Lab L (.fix s t) (h.ssubst (.fix s t')) M) :
    ∃ (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m'),
      (∀ x, h.den γ x = Tree.ret (τ x)) ∧
      SourceTest T (postD M γ o) (supp γ) (t.den γ) τ ∧
      Pool.UniformSwap.Contact.Recurs I.Mt T.sem (postD M γ o) (supp γ) (t.den γ) τ := by
  by_contra no
  apply fail
  intro γ x q hx D env names
  obtain ⟨τ, map, sup⟩ := hp.exists_map γ
  have law := typed_square (o := q.2) he hi hw hl ht ht' hh sq map sup
  obtain ⟨base, arg⟩ := Finset.union_subset_iff.mp env
  obtain ⟨O, same⟩ := q.2.exists_set
  have mem : (x, q.1) ∈ Machine.namesPost (postD M γ q.2) D := ⟨⟨O, by rwa [same]⟩, names⟩
  rcases RunLimit.alternative he hi hw hl hf law base (Machine.supports_ret_of_supp arg) mem with eq | bad
  swap
  · exact (no ⟨γ, q.2, τ, map, bad.2⟩).elim
  -- The exit is a common continuation. Its validity on runs suffices.
  let R := EqSemRuns.pool T he hi hw hl
  rw [CTm.den_ssubst_lab, map, Tree.ret_bind]
  refine R.bindN (monotone_namesPost _) monotone_const (s.funSupports_den γ) (s.funSupports_den γ)
    base names eq ?_
  rintro V y p sub sy sp ⟨O', hy⟩
  have ok : ValidAtRuns L γ V (s.den γ y) (p, q.2.set O') :=
    hs γ y (p, q.2.set O') hy V (Finset.union_subset (base.trans sub) sy) sp
  unfold ValidAtRuns at ok
  rw [postD_set] at ok
  exact R.refl (monotone_namesPost _) monotone_const sp (ok.names hw)

end Proofs
end SSA.Designated.Ref.RunLimit
