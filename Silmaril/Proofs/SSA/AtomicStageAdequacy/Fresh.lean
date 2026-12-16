module

public import Silmaril.SSA.AtomicStageAdequacy.Views.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.SchedNom.Thms

public section
namespace Silmaril.Proofs.SSA.AtomicStageAdequacy
open Silmaril.SSA.AtomicStageAdequacy
open _root_.SSA SSA.RAV SSA.Nom

variable {𝔸 W X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {N : Machine 𝔸 (S.withView 𝔸) W} {c : St 𝔸 S X × Views 𝔸} {m n : W} {B : Finset 𝔸}
  {x : X} {V : RA.View 𝔸}

/-- Replay a nominal exit while preserving a local invariant.
Name avoidance may depend on the current witness. The resulting
representative is itself a run from the original input. -/
theorem fresh_exit {Y : Type*} (he : N.Equivariant)
    (Inv : St 𝔸 S X × Views 𝔸 → W → Y → Prop) (avoid : Y → Finset 𝔸)
    (advance : ∀ s w y K t z, Inv s w y → RPoolStep N s w K t z → Disjoint K (avoid y) →
      ∃ y', Inv t z y')
    {y : Y} (hi : Inv c m y) (hx : RPoolExitsV N c m B x V n) (F : Finset 𝔸) :
    ∃ C u z d y', Inv d z y' ∧ d.1.Done u ∧ Disjoint C F ∧
      RPoolExitsV N c m C u (d.2.view Thr.main) z ∧
      Res.mk B (x, V, n) = Res.mk C (u, d.2.view Thr.main, z) := by
  let A := (St 𝔸 S X × Views 𝔸) × W × Y
  let link (a : A) K (b : A) := RPoolStep N a.1 a.2.1 K b.1 b.2.1 ∧ Disjoint K F
  have replay {a b : A} {K : Finset 𝔸} (r : Machine.Chain link a K b) {u : X} (hd : b.1.1.Done u) :
      RPoolExitsV N a.1 a.2.1 K u (b.1.2.view Thr.main) b.2.1 ∧ Disjoint K F := by
    induction r with
    | refl => exact ⟨.done hd, Finset.disjoint_empty_left _⟩
    | step h _ ih =>
      obtain ⟨hr, hf⟩ := ih hd
      exact ⟨.step h.1 hr, Finset.disjoint_union_left.mpr ⟨h.2, hf⟩⟩
  obtain ⟨C, u, z, d, b, hr, ⟨rfl, rfl, hb⟩, hd, eq⟩ := hx.chain he
    (fun s w (a : A) => s = a.1 ∧ w = a.2.1 ∧ Inv s w a.2.2)
    (fun a => avoid a.2.2 ∪ F) link
    (by
      rintro _ _ a K t w ⟨rfl, rfl, h⟩ hs hk
      obtain ⟨hy, hf⟩ := Finset.disjoint_union_right.mp hk
      obtain ⟨v, hv⟩ := advance _ _ _ _ _ _ h hs hy
      exact ⟨(t, w, v), ⟨hs, hf⟩, rfl, rfl, hv⟩)
    (a := (c, m, y)) ⟨rfl, rfl, hi⟩
  obtain ⟨hx', hf⟩ := replay hr hd
  exact ⟨C, u, _, _, _, hb, hd, hf, hx', eq⟩

end Silmaril.Proofs.SSA.AtomicStageAdequacy
