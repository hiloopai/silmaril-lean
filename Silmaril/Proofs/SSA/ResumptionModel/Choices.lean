module

public import Silmaril.SSA.ResumptionModel.Obstruction.Defs

/-! Arbitrary subsets of name-free results can be detected even after waiting on both sides. -/

public section

namespace Silmaril.SSA.ResumptionModel.Proofs

open _root_.SSA _root_.SSA.Nom
universe u

variable {𝔸 P L Y : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 P] [Nominal 𝔸 L] [Nominal 𝔸 Y] (E : Seg.NEnv 𝔸 P L)

private def seed (A : Set (Static 𝔸 Y)) (p : P) : Seg.NObs 𝔸 P L Y where
  ex := {z | ∃ x ∈ A, z = (1, Res.mk ∅ (x.1, p))}
  dead := ∅
  inf := False

private theorem seed_supp (A : Set (Static 𝔸 Y)) :
    Seg.NSupp ∅ fun (_ : Seg.Pt.{0}) p => seed (P := P) (L := L) A p := by
  refine ⟨?_, fun _ _ _ _ _ h => h.elim, fun _ _ _ _ h => h.elim, ?_, fun _ _ _ h => h.elim⟩
  · rintro π _ _ p m o ⟨x, hx, eq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    refine ⟨x, hx, ?_⟩
    simp only [Res.smul_mk, Finset.map_empty, Prod.smul_mk, x.2 π]
  · rintro _ p m o ⟨x, _, eq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    apply supp_subset
    intro π h
    rw [Res.smul_mk, Finset.map_empty, Prod.smul_mk, x.2 π]
    rw [smul_eq_of_fixes_supp (x := p) (fun a ha => h a (by simp [ha]))]

private def initialChoice (A : Set (Static 𝔸 Y)) : Seg.NSeg E.div Y :=
  ⟨seed A, ⟨∅, seed_supp A⟩, by
    rintro p m o ⟨x, _, eq⟩ _
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rfl⟩

private noncomputable def ret (x : Y) := ((Seg.segN 𝔸 E).ret x).1.1

private theorem ret_supp : Seg.NSupp E.G (ret (Y := Y) E) := by
  let M := Seg.nseg 𝔸 E.div
  have he (x : Y) : ret E x = Seg.nbind (Seg.waitN E) fun (_ : Seg.Pt.{u}) => Seg.nret x :=
    Seg.NSeg.bind_val (Seg.waitS E) (M.adm_const (M.ret x))
  rw [funext he]
  have hg : Seg.NSupp ∅ fun (q : Y × Seg.Pt.{u}) p => (Seg.nret q.1 p : Seg.NObs 𝔸 P L Y) :=
    Seg.nsupp_nret_comp (fun _ _ _ => rfl)
  simpa only [Finset.union_empty] using (Seg.nsupp_waitN E).const.nbind_param
    (g := fun x _ => Seg.nret x) hg

private noncomputable def tailChoice (A : Set (Static 𝔸 Y)) :=
  Seg.nbind (seed A) (ret E)

private theorem tail_supp (A : Set (Static 𝔸 Y)) :
    Seg.NSupp E.G fun (_ : Seg.Pt.{u}) => tailChoice E A := by
  have h := ((seed_supp (P := P) (L := L) A).const (X := Seg.Pt.{u})).nbind (ret_supp E)
  rwa [Finset.empty_union] at h

private noncomputable def choices (A : Set (Static 𝔸 Y)) : (Seg.segN 𝔸 E).T Y :=
  ⟨(Seg.nseg 𝔸 E.div).wrap (Seg.waitS E) (initialChoice E A),
    (Seg.nseg 𝔸 E.div).fixed_wrap _ (Seg.waitS_waitS E) _⟩

private theorem observe_choices (A : Set (Static 𝔸 Y)) :
    (choices E A).1.1 = Seg.nbind (Seg.waitN E) (fun (_ : Seg.Pt.{u}) => tailChoice E A) := by
  let M := Seg.nseg 𝔸 E.div
  let w := Seg.waitS E
  let s := initialChoice E A
  let t := M.bind s (M.waitRet w)
  have he : (choices E A).1 = M.bind w fun _ => t := M.wait_bind w s (M.adm_waitRet w)
  have ht : t.1 = tailChoice E A := Seg.NSeg.bind_val s (M.adm_waitRet w)
  rw [he]
  exact (Seg.NSeg.bind_val w (M.adm_const t)).trans (congrArg (fun x => Seg.nbind w.1 (fun _ => x)) ht)

private theorem choices_inv (A : Set (Static 𝔸 Y)) : Invariant E (choices E A) := by
  have hs := (Seg.nsupp_waitN E).nbind (tail_supp E A)
  rw [Finset.union_self] at hs
  intro π h p
  rw [observe_choices]
  exact ⟨hs.ex π h .pt p, hs.dead π h .pt p, hs.inf π h .pt p⟩

private theorem detect (p : P) (A : Set (Static 𝔸 Y)) (x : Static 𝔸 Y) :
    (1, Res.mk ∅ (x.1, p)) ∈ ((choices E A).1.1 p).ex ↔ x ∈ A := by
  rw [observe_choices]
  have ht := Seg.ext_mk (tail_supp E A) (Finset.disjoint_empty_left _) Seg.Pt.pt p
  rw [Seg.nuO_empty] at ht
  have hr (y : Y) := Seg.ext_mk (ret_supp E) (Finset.disjoint_empty_left _) y p
  constructor
  · rintro ⟨m, o, m', ⟨N, p', hm, eq⟩, rest, marks⟩
    have h := congrArg Seg.Mark.moved marks
    change false = (m.moved || m'.moved) at h
    have h1 : m.moved = false := by cases hx : m.moved <;> simp_all
    have h2 : m'.moved = false := by simpa [h1] using h.symm
    obtain ⟨rfl, he⟩ := hm.eq_of_not_moved h1
    subst p'
    change o = _ at eq
    rw [eq, ht] at rest
    obtain ⟨l, k, l', ⟨y, hy, ey⟩, finish, mark⟩ := rest
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ey
    rw [hr, Seg.nuO_empty] at finish
    change (l', Res.mk ∅ (x.1, p)) ∈ (((Seg.segN 𝔸 E).ret y.1).1.1 p).ex at finish
    rw [Seg.segN_ret_run] at finish
    obtain ⟨B, q, hq, heq⟩ := finish
    have hm' : l'.moved = false := by rw [show l' = m' by simpa using mark.symm, h2]
    obtain ⟨rfl, rfl⟩ := hq.eq_of_not_moved hm'
    rw [Seg.kmap_mk (fun π _ _ => y.2 π) (Finset.disjoint_empty_left _)] at heq
    obtain ⟨π, hp, _⟩ := Res.mk_eq_mk.mp heq
    have eq : x = y := Subtype.ext ((x.2 π).symm.trans (congrArg Prod.fst hp))
    exact eq ▸ hy
  · intro hx
    refine ⟨1, Res.mk ∅ (Seg.Pt.pt, p), 1, ⟨∅, p, .refl _, rfl⟩, ?_, rfl⟩
    rw [ht]
    refine ⟨1, Res.mk ∅ (x.1, p), 1, ⟨x, hx, rfl⟩, ?_, rfl⟩
    rw [hr, Seg.nuO_empty]
    exact Seg.segN_ret_end E _ (.refl p) (Finset.disjoint_empty_left _)

/-- Arbitrary subsets survive uniform support, keeping the position, and waiting. -/
theorem powerset_segments (p : P) :
    Nonempty (Set (Static 𝔸 Y) ↪ {s : (Seg.segN 𝔸 E).T Y // Invariant E s}) := by
  refine ⟨⟨fun A => ⟨choices E A, choices_inv E A⟩, fun A B h => ?_⟩⟩
  have e : choices E A = choices E B := congrArg Subtype.val h
  ext x
  rw [← detect E p, ← detect E p, e]

end Silmaril.SSA.ResumptionModel.Proofs
