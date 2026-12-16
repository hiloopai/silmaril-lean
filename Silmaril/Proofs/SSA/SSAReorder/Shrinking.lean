module

public import Silmaril.SSA.SSAReorder.Defs

/-! (R5) on both contexts preserves the comparison of named blocks. -/

public section

namespace SSA.Ord.Proofs

variable {S : Sig} {Γ L : Ctx S} {P Q : Iface S Γ L}

private theorem shrink_ren (G : Prog P) (n : P.Node) {V K : Ctx S}
    (u : Ren (P.use n) V) (j : Ren (P.jmp n) K) :
    (G.exact.fv.blk n).ren ((G.occRen n).comp j)
        (Ren.appLift (ent n) ((G.exact.fvRen n).comp u)) =
      (G.blk n).ren j (Ren.appLift (ent n) u) := by
  erw [← G.exact_blk n, ← G.exact.fv_blk n, Blk.ren_comp, Blk.ren_comp, Ren.appLift_comp]
  rfl

theorem Prog.named_exact_fv (G : Prog P) (n : P.Node) :
    G.exact.fv.named n = G.named n := by
  exact shrink_ren G n (fun _ x => (P.useName n x).index) (fun _ x => (P.jmpName n x).index)

theorem Prog.namedAs_exact_fv (G : Prog P) (H : Prog Q) (f : Ren Q.N P.N)
    (hb : ∀ n, Q.bnd n = P.bnd (mapNode f n)) (n : Q.Node) :
    H.exact.fv.namedAs G.exact.fvIface f hb n = H.namedAs P f hb n := by
  exact shrink_ren H n (fun _ x => (GVar.relab f hb (Q.useName n x)).index)
    (fun _ x => (GLab.relab f (Q.jmpName n x)).index)

/-- Neither restricting jumps nor thinning assumptions changes the comparison. -/
theorem Prog.sameBlocks_exact_fv_iff (G : Prog P) (H : Prog Q) (f : Ren Q.N P.N)
    (hb : ∀ n, Q.bnd n = P.bnd (mapNode f n)) :
    G.exact.fv.SameBlocks H.exact.fv f hb ↔ G.SameBlocks H f hb := by
  constructor
  · intro h n
    exact (heq_of_eq (Prog.namedAs_exact_fv G H f hb n).symm).trans
      ((h n).trans (heq_of_eq (Prog.named_exact_fv G (mapNode f n))))
  · intro h n
    exact (heq_of_eq (Prog.namedAs_exact_fv G H f hb n)).trans
      ((h n).trans (heq_of_eq (Prog.named_exact_fv G (mapNode f n)).symm))

/-- Shrinking the free variables after the jump labels leaves every jump live. -/
theorem Prog.exact_fv_exact (G : Prog P) : G.exact.fv.Exact := by
  intro n A y
  have hy := G.exact_exact n y
  rw [← G.exact.fv_blk n] at hy
  obtain ⟨x, hx, rfl⟩ := Blk.Occ_of_ren _ _ _ _ hy
  exact hx

theorem Prog.exact_fv_injective (G : Prog P) (n : P.Node)
    (h : Inj (P.useName n) ∧ Inj (P.jmpName n)) :
    Inj (G.exact.fvIface.useName n) ∧ Inj (G.exact.fvIface.jmpName n) := by
  exact ⟨fun _ _ _ he => G.exact.fvRen_inj n _ _ (h.1 _ _ he),
    fun _ _ _ he => G.occRen_inj n _ _ (h.2 _ _ he)⟩

end SSA.Ord.Proofs
