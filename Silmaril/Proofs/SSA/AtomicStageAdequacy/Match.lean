module

public import Silmaril.SSA.MixedSCBounds.Pool.Thms

public section
namespace Silmaril.Proofs.SSA.AtomicStageAdequacy
open _root_.SSA SSA.RAV SSA.Nom Silmaril.SSA.MixedSCBounds

variable {𝔸 X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X]
  {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S (Heap 𝔸)} {N : Machine 𝔸 (S.withView 𝔸) (Mem 𝔸)}
  {c : St 𝔸 S X × Views 𝔸} {m : Mem 𝔸} {h : Heap 𝔸} {B : Finset 𝔸} {x : X}

/-- Lift an SC exit along the lower simulation while maintaining
an RA invariant. Both runs realize the same fresh representative,
including the final heap. No equivariance of the invariant is needed. -/
theorem matched_exit {Y : Type*} (low : Below M N) (he : M.Equivariant)
    (Inv : St 𝔸 S X × Views 𝔸 → Mem 𝔸 → Y → Prop) (avoid : Y → Finset 𝔸)
    (safe : ∀ s w y, Inv s w y → ¬ RPoolFault N s w)
    (advance : ∀ s w y K t z, Inv s w y → RPoolStep N s w K t z → Disjoint K (avoid y) →
      ∃ y', Inv t z y')
    {y : Y} (hi : Inv c m y) (hx : M.PoolExits c.1 (erase m) B x h) (F : Finset 𝔸) :
    ∃ C u z d y', Inv d z y' ∧ d.1.Done u ∧ Disjoint C F ∧
      M.PoolExits c.1 (erase m) C u (erase z) ∧ RPoolExitsV N c m C u (d.2.view Thr.main) z ∧
      Res.mk B (x, h) = Res.mk C (u, erase z) := by
  let A := (St 𝔸 S X × Views 𝔸) × Mem 𝔸 × Y
  let link (a : A) K (b : A) := M.PoolStep a.1.1 (erase a.2.1) K b.1.1 (erase b.2.1) ∧
    RPoolStep N a.1 a.2.1 K b.1 b.2.1 ∧ Disjoint K F
  have replay {a b : A} {K : Finset 𝔸} (r : Machine.Chain link a K b) {u : X} (hd : b.1.1.Done u) :
      M.PoolExits a.1.1 (erase a.2.1) K u (erase b.2.1) ∧
      RPoolExitsV N a.1 a.2.1 K u (b.1.2.view Thr.main) b.2.1 ∧ Disjoint K F := by
    induction r with
    | refl => exact ⟨.done hd, .done hd, Finset.disjoint_empty_left _⟩
    | step h _ ih =>
      obtain ⟨hs, hr, hf⟩ := ih hd
      exact ⟨.step h.1 hs, .step h.2.1 hr, Finset.disjoint_union_left.mpr ⟨h.2.2, hf⟩⟩
  obtain ⟨C, u, _, _, b, hr, ⟨rfl, rfl, hb⟩, hd, eq⟩ := hx.chain he
    (fun s h (a : A) => s = a.1.1 ∧ h = erase a.2.1 ∧ Inv a.1 a.2.1 a.2.2)
    (fun a => (supp a.1.2 ∪ supp a.2.1) ∪ (avoid a.2.2 ∪ F)) link
    (by
      rintro _ _ ⟨⟨s, vs⟩, w, y⟩ K t _ ⟨rfl, rfl, hy⟩ hs hk
      obtain ⟨hl, hk⟩ := Finset.disjoint_union_right.mp hk
      obtain ⟨hv, hf⟩ := Finset.disjoint_union_right.mp hk
      obtain ⟨us, n, ht, rfl⟩ := low.step (safe _ _ _ hy) hs hl
      obtain ⟨v, hv'⟩ := advance _ _ _ _ _ _ hy ht hv
      exact ⟨((t, us), n, v), ⟨hs, ht, hf⟩, rfl, rfl, hv'⟩)
    (a := (c, m, y)) ⟨rfl, rfl, hi⟩
  obtain ⟨hs, hr', hf⟩ := replay hr hd
  exact ⟨C, u, _, _, _, hb, hd, hf, hs, hr', eq⟩

end Silmaril.Proofs.SSA.AtomicStageAdequacy
