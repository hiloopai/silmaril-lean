module

public import Silmaril.SSA.RecordObstruction.Thms

/-! # What a branch selector must preserve on simultaneous frames

New proofs for Neel Krishnaswami’s refined SSA. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.RecordBasis.Proofs

open Ref Nom SepAlg

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {k : S.LTy} {M U B : LTyR I Γ k}
    {h : RTm I Γ (.prod k k) (.lab k)} {γ : I.env Γ} {x : I.lab k} {p q f g w : W}

theorem dispatch_overlap (em : I.M.Equivariant)
    (typed : TypLab (.prod M U) h B)
    (folded : AgreeLab (.slet (.pair .stoup .stoup) h) .stoup B)
    (hp : p ∈ B.at γ x) (hq : q ∈ B.at γ x) (jp : Join p f w) (jq : Join q g w) :
    (p ∈ M.at γ x ∧ q ∈ M.at γ x) ∨ (p ∈ U.at γ x ∧ q ∈ U.at γ x) := by
  let fold : RTm I Γ k (.lab (.prod k k)) := .pair .stoup .stoup
  have eq : I.M.out (Tree.ret x) w = I.M.out (Tree.bind (h.den γ x) (fold.den γ)) w :=
    (folded γ x p hp f w jp).symm
  have seen := ((Machine.out_eq_iff.mp eq).2 I.M.not_faults_ret).1 (Res.mk ∅ (x, w))
  obtain ⟨_, _, _, run, result⟩ := seen.mp ⟨∅, x, w, .ret x w, rfl⟩
  let avoid := supp (𝔸 := N) f ∪ supp g ∪ supp γ
  obtain ⟨D, y, w', E, z, v, step, last, disj, same⟩ :=
    run.of_bind em ((h.funSupports_den γ).apply x) avoid
  obtain ⟨hz, hv⟩ := Prod.mk.inj (Res.eq_of_mk_eq_mk_empty (result.trans same).symm).1
  subst z
  subst v
  let erase : I.lab (.prod k k) → I.lab k := Sum.elim id id
  have ret : fold.den γ y = Tree.ret (erase y) := by cases y <;> rfl
  rw [ret, Machine.exits_ret_iff] at last
  obtain ⟨_, value, state⟩ := last
  subst w'
  have check {a b : W} (ha : a ∈ B.at γ x) (j : Join a b w)
      (sub : supp (𝔸 := N) b ∪ supp γ ⊆ avoid) : a ∈ (M.prod U).at γ y := by
    obtain ⟨a', j', ha'⟩ := (typed γ x).exits ((M.prod U).supports_post γ) ha j step
      (disj.mono Finset.subset_union_left sub)
    rwa [join_cancel j' j] at ha'
  have p' := check hp jp (Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _))
  have q' := check hq jq (Finset.union_subset_union Finset.subset_union_right (Finset.Subset.refl _))
  rw [value]
  cases y with
  | inl _ => exact .inl ⟨p', q'⟩
  | inr _ => exact .inr ⟨p', q'⟩

end SSA.RecordBasis.Proofs
