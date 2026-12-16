module

public import Silmaril.Proofs.SSA.WitnessCuts.Binary.Inspect
public import Silmaril.Proofs.SSA.WitnessCuts.Binary.Square

/-! Rebuild each congruence at the requested entry. Use semantics only
to type one operand. Comparisons are always original derivations. -/

@[expose] public noncomputable section
namespace SSA.WitnessCuts.Proofs
open Ref SSA.Std BaseStructure BasePreservation.Escape RecordDerivations RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {B : LTyR (model N) Γ k} {C : LTyR (model N) Γ j}
    {t u : RTm (model N) Γ l (.lab k)}

local notation "X" => anyExit N Γ

def Compare (t u : RTm (model N) Γ l (.lab k)) (B : LTyR (model N) Γ k) : Prop :=
  ∀ {W}, Inc W B → Checks (X l) t W → Checks (X l) u W → Proven (.eqLab (X l) t u W)

theorem Compare.refl : Compare t t B :=
  fun _ a _ => a.at_exit.reflLab.effEqLab rfl (LTyR.set_set ..)

theorem Compare.flip (f : Compare t u B) : Compare u t B :=
  fun i a b => (f i b a).symmLab

theorem Compare.restrict {D : LTyR (model N) Γ k} (f : Compare t u B) (i : Inc D B) : Compare t u D :=
  fun h => f (h.comp i)

private theorem Compare.at {D : LTyR (model N) Γ k} (f : Compare t u B) (h : Inc D B)
    (a : Checks L t D) (b : Checks L u D) : Proven (.eqLab L t u D) :=
  change_exits a.at_exit b.at_exit (f h a.allow b.allow)

theorem Compare.fst {v w : RTm (model N) Γ l (.lab (.prod k j))} (f : Compare v w (.prod B C)) :
    Compare (.fst v) (.fst w) B := by
  intro M h a b
  obtain ⟨D, g⟩ := a.inspect
  obtain ⟨E, i⟩ := b.inspect
  have p := g.input ((Inc.id M).prod ((right C (cap D E)).comp (left D E)))
  have q := i.input ((Inc.id M).prod ((right C (cap D E)).comp (right D E)))
  exact (f (h.prod (left C (cap D E))) p q).congFst

theorem Compare.snd {v w : RTm (model N) Γ l (.lab (.prod k j))} (f : Compare v w (.prod B C)) :
    Compare (.snd v) (.snd w) C := by
  intro M h a b
  obtain ⟨D, g⟩ := a.inspect
  obtain ⟨E, i⟩ := b.inspect
  have p := g.input (((right B (cap D E)).comp (left D E)).prod (.id M))
  have q := i.input (((right B (cap D E)).comp (right D E)).prod (.id M))
  exact (f ((left B (cap D E)).prod h) p q).congSnd

theorem Compare.pair {r s : RTm (model N) Γ l (.lab j)}
    (a : Compare t u B) (b : Compare r s C) : Compare (.pair t r) (.pair u s) (.prod B C) := by
  intro M h f g
  cases M
  have p := a (fun γ x => h γ (.inl x)) f.inspect.1 g.inspect.1
  have q := b (fun γ x => h γ (.inr x)) f.inspect.2 g.inspect.2
  exact p.congPair q

private theorem Demand.add {D : LTyR (model N) Γ k}
    (d : Demand L t u B) (a : Checks K t D) : Demand (cap L K) t u (cap B D) :=
  (d.flip.cut ⟨fun _ _ _ _ _ _ _ => rfl, a.fits, a.fits⟩).flip

private theorem compose {r s : RTm (model N) Γ k (.lab j)}
    (f : Compare t u B) (g : Compare r s C) (d : Demand B r s C) (h : Nonallocating r) :
    Compare (.slet t r) (.slet u s) C := by
  intro W i a b
  obtain ⟨D, j, v⟩ := a.inspect
  obtain ⟨E, k, w⟩ := b.inspect
  let A := cap (cap B D) E
  have m := ((d.add v).flip.add w).flip.restrict ((i.cap (.id W)).cap (.id W))
  have x : Checks A r W := .of_types (m.first.typing h)
  have e := f ((left _ E).comp (left B D)) (j.input ((left _ E).comp (right B D))) (k.input (right _ E))
  have first := e.congSletLab (x.at_exit.reflLab.effEqLab rfl (LTyR.set_set ..))
  have last := g.at i (x.output (right _ E)) w
  exact first.transLab ((k.at_exit.reflLab.effEqLab rfl (LTyR.set_set ..)).congSletLab last)

theorem Compare.slet {r s : RTm (model N) Γ k (.lab j)}
    (f : Compare t u B) (g : Compare r s C) (d : Demand B r s C)
    (h : t = u ∨ Nonallocating r ∨ Nonallocating s) : Compare (.slet t r) (.slet u s) C := by
  rcases h with rfl | h | h
  · intro W i a b
    obtain ⟨D, j, v⟩ := a.inspect
    obtain ⟨E, k, w⟩ := b.inspect
    have e := g.at i (v.output (bound_left D E)) (w.output (bound_right D E))
    exact ((j.union k).at_exit.reflLab.effEqLab rfl (LTyR.set_set ..)).congSletLab e
  · exact compose f g d h
  · exact Compare.flip (compose f.flip g.flip d.flip h)

/-- The invariant for changing the seed respects both endpoint typings and
the normalized comparison. The other body keeps its own larger invariant. -/
private theorem loop {r s : RTm (model N) Γ (.prod k j) (.lab j)}
    (f : Compare t u B) (g : Compare r s C) (d : Demand (.prod B C) r s C) (h : Nonallocating r) :
    Compare (.fix t r) (.fix u s) C := by
  intro W i a b
  obtain ⟨D, F, lF, v, y⟩ := a.inspect
  obtain ⟨E, G, lG, w, z⟩ := b.inspect
  let A := cap (cap B D) E
  let J := cap (cap C F) G
  have m : Demand (.prod A J) r s J := ((d.add y).flip.add z).flip
  have x : Checks (.prod A J) r J := .of_types (m.first.typing h)
  have y' := v.input ((left _ E).comp (right B D))
  have z' := w.input (right (cap B D) E)
  have e := f ((left _ E).comp (left B D)) y' z'
  have first := e.congFix (x.at_exit.reflLab.effEqLab rfl (LTyR.set_set ..))
  have old : Checks (X l) (.fix u r) J := .fix z' x
  have new : Checks (X l) (.fix u s) G := .fix w z
  have toG : Inc J G := right _ _
  have step := g ((left (cap C F) G).comp (left C F)) x.allow (z.input toG).allow
  have last := simulate toG h (x.output ((right _ E).prod (.id J))) z old (new.input toG) step
  exact limit_eq (first.transLab last) ((i.cap lF).cap lG)

theorem Compare.fix {r s : RTm (model N) Γ (.prod k j) (.lab j)}
    (f : Compare t u B) (g : Compare r s C) (d : Demand (.prod B C) r s C)
    (h : Nonallocating r ∨ Nonallocating s) : Compare (.fix t r) (.fix u s) C :=
  h.elim (fun a => loop f g d a) (fun b => Compare.flip (loop f.flip g.flip d.flip b))

end SSA.WitnessCuts.Proofs
