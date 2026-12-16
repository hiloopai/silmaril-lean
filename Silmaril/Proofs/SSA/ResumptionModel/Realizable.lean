module

public import Silmaril.SSA.ResumptionModel.Machine.Thms
public import Silmaril.SSA.ResumptionModel.Obstruction.Thms

public section

namespace Silmaril.SSA.ResumptionModel.Proofs

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 P L Y : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 P] [Nominal 𝔸 L] [Nominal 𝔸 Y]

private def flag : Seg.NObs 𝔸 P L Y := ⟨∅, ∅, True⟩

private theorem flag_supp :
    Seg.NSupp ∅ (fun (_ : Seg.Pt.{0}) (_ : P) => (flag : Seg.NObs 𝔸 P L Y)) :=
  ⟨fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim, fun _ _ _ _ _ => trivial,
    fun _ _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩

private def rawFlag (E : Seg.NEnv 𝔸 P L) : Seg.NSeg E.div Y :=
  ⟨fun _ => flag, ⟨∅, flag_supp⟩, fun _ _ _ h => h.elim⟩

/-- The wait-fixed carrier permits a segment with the infinite bit set
at every position even if marked moves are impossible. -/
theorem infinite_segment (E : Seg.NEnv 𝔸 P L) :
    ∃ s : (Seg.segN 𝔸 E).T Y, Invariant E s ∧ ∀ p, (s.1.1 p).ex = ∅ ∧ (s.1.1 p).inf := by
  let M := Seg.nseg 𝔸 E.div
  let w := Seg.waitS E
  let r := rawFlag (Y := Y) E
  have hr : M.bind r (M.waitRet w) = r := by
    apply Subtype.ext
    refine (Seg.NSeg.bind_val r (M.adm_waitRet w)).trans ?_
    funext p
    exact Seg.Obs.ext' (fun _ _ => ⟨fun ⟨_, _, _, h, _⟩ => h.elim, fun h => h.elim⟩)
      (fun _ => ⟨fun h => h.elim id (fun ⟨_, _, h, _⟩ => h.elim), Or.inl⟩)
      ⟨fun _ => trivial, Or.inl⟩
  let s : (Seg.segN 𝔸 E).T Y := ⟨M.wrap w r, M.fixed_wrap w (Seg.waitS_waitS E) r⟩
  have he : s.1.1 = Seg.nbind (Seg.waitN E) (fun (_ : Seg.Pt.{u}) _ => flag) := by
    have e : s.1 = M.bind w (fun _ => r) := by
      exact (M.wait_bind w r (M.adm_waitRet w)).trans (congrArg (fun y => M.bind w fun _ => y) hr)
    rw [e]
    exact Seg.NSeg.bind_val w (M.adm_const r)
  have h := (flag_supp (𝔸 := 𝔸) (P := P) (L := L) (Y := Y)).const (X := Seg.Pt.{u})
  refine ⟨s, ?_, ?_⟩
  · intro π fix p
    rw [he]
    have hs := (Seg.nsupp_waitN E).nbind h
    rw [Finset.union_empty] at hs
    exact ⟨hs.ex π fix .pt p, hs.dead π fix .pt p, hs.inf π fix .pt p⟩
  · intro p
    rw [he]
    constructor
    · apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, _, he, _⟩, _⟩
      exact he
    · right
      refine ⟨1, Res.mk ∅ (Seg.Pt.pt, p), ⟨∅, p, .refl _, rfl⟩, ?_⟩
      rw [Seg.ext_mk h (Finset.disjoint_empty_left _), Seg.nuO_empty]
      trivial

variable {Fml X W : Type u} [Nominal 𝔸 Fml] [Nominal 𝔸 X] [NomSepAlg 𝔸 W]
  {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)

/-- With no marked move, even a zero-exit, invariant, wait-fixed segment
may be outside the image of every class at this fitting position. -/
theorem unrealizable (i : Test 𝔸 W) (hm : ∀ q N q', ¬ i.env.move q N true q') :
    ∃ s : (Seg.segN 𝔸 (i.env.nenv i.named)).T (Head 𝔸 Fml X (Classes hE hI hW Fml X)),
      Invariant (i.env.nenv i.named) s ∧ (∀ p, (s.1.1 p).ex = ∅) ∧
        ∀ q, out hE hI hW q i ≠ s.1.1 i.pos := by
  obtain ⟨s, hs, h⟩ := infinite_segment (Y := Head 𝔸 Fml X (Classes hE hI hW Fml X))
    (i.env.nenv i.named)
  refine ⟨s, hs, fun p => (h p).1, fun q he => ?_⟩
  have inf : (out hE hI hW q i).inf := he.symm ▸ (h i.pos).2
  obtain ⟨_, hx, step⟩ := inf
  obtain ⟨_, _, _, ⟨_, _, move, _⟩, _⟩ := step _ hx
  exact hm _ _ _ move

end Silmaril.SSA.ResumptionModel.Proofs
