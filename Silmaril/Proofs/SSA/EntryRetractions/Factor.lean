module

public import Silmaril.SSA.EntryRetractions.Defs
public import Silmaril.SSA.Krishnaswami.Ref.Valid.Thms
public import Silmaril.Proofs.SSA.EntryRetractions.Cross

/-! When no ambient key is owned, a framed identity preserves conflicts
between exclusive inputs, even across an arbitrary change of record. -/

public noncomputable section

namespace SSA.EntryRetractions.Proofs
open Nom Ref SSA.Std SepAlg Machine

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
    {γ : (model N).env Γ} {k l : sig.LTy}

omit [Infinite N] in
private theorem larger {S : Set (Heap N)} {p f w : Heap N}
    (j : Join p f w) (h : p ∈ SepAlg.star S Set.univ) :
    w ∈ SepAlg.star S Set.univ := by
  obtain ⟨p', _, hp, _, j'⟩ := h
  obtain ⟨_, _, i⟩ := join_assoc j' j
  exact ⟨p', _, hp, trivial, i⟩

omit [Infinite N] in
private theorem up {S : Set (Heap N)} {p : Heap N} (h : p ∈ S) :
    p ∈ SepAlg.star S Set.univ := ⟨p, emp, h, trivial, join_emp p⟩

omit [Infinite N] in
private theorem parts {G : Finset N} {P Q : Set (Heap N)} {p q f g w : Heap N}
    (hp : p ∈ SepAlg.star (P ∪ Q) Set.univ) (hq : q ∈ SepAlg.star (P ∪ Q) Set.univ)
    (np : p ∉ SepAlg.star Q Set.univ) (nq : q ∉ SepAlg.star P Set.univ)
    (j : Join p f w) (k : Join q g w) (o : Disjoint w.dom G) : Conflict G P Q := by
  obtain ⟨a, _, h, _, i⟩ := hp
  obtain ⟨b, _, u, _, v⟩ := hq
  have na : a ∉ SepAlg.star Q Set.univ := fun e => np (larger i e)
  have nb : b ∉ SepAlg.star P Set.univ := fun e => nq (larger v e)
  obtain ⟨_, _, i'⟩ := join_assoc i j
  obtain ⟨_, _, v'⟩ := join_assoc v k
  exact ⟨a, h.resolve_right (fun e => na (up e)), b, u.resolve_left (fun e => nb (up e)),
    na, nb, w, _, _, i', v', o⟩

variable {L R : LTyR (model N) Γ l} {U V : LTyR (model N) Γ k}
    {send : RTm (model N) Γ k (.lab l)} {recv : RTm (model N) Γ l (.lab k)}

/-- Reflect a side after saturating both entry and exit by true. -/
private theorem receive (h : TypLab (L.star .top) recv U)
    {p q f w v : Heap N} {x : (model N).lab l} {y : (model N).lab k} {B : Finset N}
    (j : Join p f w) (i : Join q f v) (hb : Disjoint B (supp f ∪ supp γ))
    (r : (model N).M.Exits (recv.den γ y) w B x v) (hs : p ∈ SepAlg.star (U.at γ y) Set.univ) :
    q ∈ SepAlg.star (L.at γ x) Set.univ := by
  let T := (L.star .top).star .top
  have d := (h γ y).frame ((L.star .top).supports_post γ) ((Assn.top (I := model N)).supports γ)
  rw [← LTyR.post_star] at d
  obtain ⟨q', k, hq⟩ := d.exits (T.supports_post γ) hs j r hb
  rw [join_cancel k i] at hq
  change q ∈ ((L.star .top).star .top).at γ x at hq
  rw [LTyR.at_star, LTyR.at_star] at hq
  obtain ⟨_, _, m, _, n⟩ := hq
  exact larger n m

-- Numeric reservations as in SSA.BasePreservation.GhostKeyTransfer.
private def markers (D : Finset N) : Heap N where
  dom := D
  val i := if i ∈ D then some (.num 0) else none
  hdom i := by simp

private theorem support (D : Finset N) : supp (𝔸 := N) (markers D) = D := by
  rw [Heap.supp_eq]
  have eq : (markers D).rng = ∅ := by
    ext i
    simp only [Heap.rng, Finset.mem_biUnion, markers, Finset.notMem_empty, iff_false]
    rintro ⟨z, hz, k⟩
    simp [hz, Val.names] at k
  rw [eq, Finset.union_empty]
  rfl

/-- If the whole heap owns no ambient address, the same new argument and
whole heap work for *every* admitted decomposition.
The frame is unchanged, and every applicable receiver typing reflects
saturated membership back to the old part. -/
theorem factor_frames {x : (model N).lab l} {w : Heap N}
    (hx : ¬ supp (𝔸 := N) x ⊆ supp γ) (vacant : Disjoint w.dom (supp γ))
    (inh : w ∈ SepAlg.star (L.at γ x) Set.univ)
    (pack : TypLab U send L) (fold : AgreeLab (.slet recv send) .stoup L) :
    ∃ y v, ¬ supp (𝔸 := N) y ⊆ supp γ ∧ Disjoint v.dom (supp γ) ∧
      ∀ p f, p ∈ L.at γ x → Join p f w →
        ∃ q, q ∈ U.at γ y ∧ Join q f v ∧
          ∀ (R : LTyR (model N) Γ l) (V : LTyR (model N) Γ k), TypLab (R.star .top) recv V →
            q ∈ SepAlg.star (V.at γ y) Set.univ → p ∈ SepAlg.star (R.at γ x) Set.univ := by
  obtain ⟨a, b, ha, _, ab⟩ := inh
  let z := markers (supp (𝔸 := N) γ)
  let full := w.union z
  have sz : supp (𝔸 := N) z = supp γ := support _
  have whole : Join w z full := Heap.join_iff.mpr ⟨vacant, rfl⟩
  have all : ∀ f u, Join full f u →
      (model N).M.out (Tree.bind (send.den γ x) (recv.den γ)) u =
        (model N).M.out (Tree.ret x) u := by
    intro f u s
    obtain ⟨_, _, i⟩ := join_assoc whole s
    obtain ⟨_, _, j⟩ := join_assoc ab i
    exact fold γ x a ha _ u j
  have seen := ((Machine.out_eq_iff.mp (all _ _ (join_emp full)).symm).2
    (model N).M.not_faults_ret).1 (Res.mk ∅ (x, full))
  obtain ⟨_, _, _, run, hout⟩ := seen.mp ⟨∅, x, full, .ret x full, rfl⟩
  have em : (model N).M.Equivariant := withGhost_equivariant Std.equivariant
  obtain ⟨D, y, endHeap, E, x', w', first, last, disj, eq⟩ :=
    run.of_bind em ((send.funSupports_den γ).apply x) (supp full ∪ supp γ)
  obtain ⟨e, u⟩ := Prod.mk.inj (Res.eq_of_mk_eq_mk_empty (hout.trans eq).symm).1
  subst x'; subst w'
  have each (p f : Heap N) (h : p ∈ L.at γ x) (j : Join p f w) :
      ∃ q v, q ∈ U.at γ y ∧ Join q f v ∧ Join v z endHeap ∧
        ∀ (R : LTyR (model N) Γ l) (V : LTyR (model N) Γ k), TypLab (R.star .top) recv V →
          q ∈ SepAlg.star (V.at γ y) Set.univ → p ∈ SepAlg.star (R.at γ x) Set.univ := by
    obtain ⟨g, i, k⟩ := join_assoc j whole
    have sub : supp (𝔸 := N) g ⊆ supp full := by
      rw [Heap.w1 _ _ _ k]
      exact Finset.subset_union_right
    have d := disj.mono_right (Finset.union_subset_union sub (Finset.Subset.refl _))
    obtain ⟨df, ef⟩ := Finset.disjoint_union_left.mp d
    obtain ⟨q, jq, hq⟩ := (pack γ x).exits (U.supports_post γ) h k first df
    obtain ⟨v, jv, m⟩ := join_assoc' jq i
    exact ⟨q, v, hq, jv, m, fun _ _ t h => receive t jq k ef last h⟩
  obtain ⟨_, v, _, _, jv, _⟩ := each a b ha ab
  have off : Disjoint v.dom (supp γ) := (Heap.join_iff.mp jv).1
  have hy := payload_support hx (recv.funSupports_den γ) all first last
    (disj.mono_right Finset.subset_union_right) jv off sz.subset
  refine ⟨y, v, hy, off, ?_⟩
  intro p f hp j
  obtain ⟨q, u, hq, hu, hz, ref⟩ := each p f hp j
  rw [join_cancel hz jv] at hu
  exact ⟨q, hq, hu, ref⟩

theorem conflict_preserved (h : ConflictAt L R γ)
    (pack : TypLab ((U.meet V).star .top) send (L.meet R))
    (left : TypLab (L.star .top) recv U) (right : TypLab (R.star .top) recv V)
    (fold : AgreeLab (.slet recv send) .stoup (L.meet R)) : ConflictAt U V γ := by
  obtain ⟨x, hx, p, hp, q, hq, np, nq, w, f, g, j, k, off⟩ := h
  have a : p ∈ (L.meet R).at γ x := by rw [LTyR.at_meet]; exact .inl hp
  have b : q ∈ (L.meet R).at γ x := by rw [LTyR.at_meet]; exact .inr hq
  obtain ⟨y, v, hy, hv, each⟩ := factor_frames hx off ⟨p, f, a, trivial, j⟩ pack fold
  obtain ⟨r, hr, ir, pr⟩ := each p f a j
  obtain ⟨s, hs, is', ps⟩ := each q g b k
  rw [LTyR.at_star, LTyR.at_meet] at hr hs
  exact ⟨y, hy, parts hr hs (fun m => np (pr _ _ right m)) (fun m => nq (ps _ _ left m)) ir is' hv⟩

end SSA.EntryRetractions.Proofs
