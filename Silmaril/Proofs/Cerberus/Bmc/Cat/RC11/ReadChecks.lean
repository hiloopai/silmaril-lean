module

public import Silmaril.Cerberus.Bmc.Cat.RC11.Defs
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms

@[expose] public section

namespace Silmaril.Cerberus.Bmc.Cat.RC11

variable {n : Nat}

private theorem evalChecks_eq (η : Env n) :
    program.evalChecks η = .ok [CheckKind.irreflexive.test (coherence η),
      CheckKind.irreflexive.test ((matrix η "eco").guard η.active),
      CheckKind.irreflexive.test (((SimpleExpr.seq (.ref (matrix η "fr")) (.ref (matrix η "mo"))).eval η id).guard η.active),
      CheckKind.acyclic.test ((matrix η "psc").guard η.active),
      CheckKind.acyclic.test (sbRf η)] := rfl

/-- Project both obligations from the real CAT check list, not a separate CAT
program or an assumed relation graph. -/
theorem readChecksProof (η : Env n) {bs : List Bool}
    (run : program.evalChecks η = .ok bs) (accepted : bs.all id = true) : ReadChecks η := by
  rw [evalChecks_eq] at run
  injection run with values
  subst bs
  have h := List.all_eq_true.mp accepted
  have coh : CheckKind.irreflexive.test (coherence η) = true := h _ (.head _)
  have nta : CheckKind.acyclic.test (sbRf η) = true := h _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  constructor
  · intro a ha
    have xy := List.all_eq_true.mp coh a (mem_vertices a)
    simp [Matrix.Holds] at ha
    simp [ha] at xy
  · exact (Matrix.acyclic_iff _).mp nta

local notation "P" => SimpleExpr.prim
local notation "M(" η "," key ")" => SimpleExpr.ref (matrix η key)
local notation "S" => SetExpr.base
local infixr:55 " |ᵣ " => SimpleExpr.union
local infixr:60 " ;ᵣ " => SimpleExpr.seq

theorem sb_from_po (η : Env n) {a b : Fin n}
    (aa : η.active a = true) (ab : η.active b = true) (po : η.rel .po a b = true) :
    (matrix η "sb").Holds a b := by
  change (Expr.simple (P .po |ᵣ SimpleExpr.prod (S .i) (.diff (S .m) (S .i)))).evalBinding η id a b = true
  simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
    BaseRel.bounds, allEvents, Expr.eval, Matrix.guard, SimpleExpr.eval, SetExpr.eval, Env.baseRel, Env.baseSet, aa, ab, po]

theorem sb_from_initial (η : Env n) {a b : Fin n}
    (aa : η.active a = true) (ab : η.active b = true) (initial : η.set .i a = true)
    (ordinary : η.set .i b = false) (mem : η.set .r b = true ∨ η.set .w b = true) :
    (matrix η "sb").Holds a b := by
  change (Expr.simple (P .po |ᵣ SimpleExpr.prod (S .i) (.diff (S .m) (S .i)))).evalBinding η id a b = true
  rcases mem with read | write <;>
    simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
      BaseRel.bounds, allEvents, Expr.eval, Matrix.guard, SimpleExpr.eval, SetExpr.eval, Env.baseRel, Env.baseSet, *]

private theorem hb_from_sb (η : Env n) {a b : Fin n} (aa : η.active a = true) (ab : η.active b = true)
    (sb : (matrix η "sb").Holds a b) : (matrix η "hb").Holds a b := by
  change (Expr.plus (M(η,"sb") |ᵣ M(η,"sw"))).evalBinding η id a b = true
  simp only [Expr.evalBinding, Expr.prepare, allEvents, tabulate_apply, SetExpr.eval, Env.baseSet, Bool.true_and,
    Expr.eval, SimpleExpr.eval]
  apply (Matrix.plus_iff _ _ _).mpr
  exact .single (by simp [Matrix.Holds, Matrix.guard, aa, ab, show matrix η "sb" a b = true from sb])

private theorem mo_of_co (η : Env n) {a b : Fin n}
    (aa : η.active a = true) (ab : η.active b = true) (wa : η.set .w a = true) (wb : η.set .w b = true)
    (co : η.rel .co a b = true) : matrix η "mo" a b = true := by
  change (Expr.simple (P .co)).evalBinding η id a b = true
  simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
    BaseRel.bounds, Expr.eval, Matrix.guard, SimpleExpr.eval, SetExpr.eval, Env.baseRel, Env.baseSet, aa, ab, wa, wb, co]

private theorem eco_cell (η : Env n) {a b : Fin n} (aa : η.active a = true) (ab : η.active b = true)
    (h : matrix η "mo" a b = true ∨ matrix η "fr" a b = true) : (matrix η "eco").Holds a b := by
  change (Expr.simple (P .rf |ᵣ M(η,"mo") |ᵣ M(η,"fr") |ᵣ M(η,"mo") ;ᵣ P .rf |ᵣ M(η,"fr") ;ᵣ P .rf)).evalBinding η id a b = true
  rcases h with mo | fr <;>
    simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
      BaseRel.bounds, allEvents, Expr.eval, Matrix.guard, SimpleExpr.eval, SetExpr.eval, Env.baseRel, Env.baseSet, *]

private theorem fr_of_rf_co (η : Env n) {s a b : Fin n} (aa : η.active a = true) (ab : η.active b = true)
    (as : η.active s = true) (ra : η.set .r a = true) (ws : η.set .w s = true) (wb : η.set .w b = true)
    (rf : η.rel .rf s a = true) (co : η.rel .co s b = true) (ne : a ≠ b) : matrix η "fr" a b = true := by
  have mo := mo_of_co η as ab ws wb co
  change (Expr.simple (SimpleExpr.diff (P .rfInv ;ᵣ M(η,"mo")) (P .id))).evalBinding η id a b = true
  simp [Expr.evalBinding, Expr.prepare, SimpleExpr.bounds, SimpleExpr.stripHead, SimpleExpr.stripTail,
    BaseRel.bounds, allEvents, Expr.eval, Matrix.guard, SimpleExpr.eval, SetExpr.eval, Env.baseRel, Env.baseSet, aa, ab, ra, ne]
  exact ⟨s, ⟨as, rf⟩, mo⟩

private theorem no_hb_eco {η : Env n} (checks : ReadChecks η) {a b : Fin n}
    (aa : η.active a = true) (ab : η.active b = true) (hb : (matrix η "hb").Holds a b)
    (eco : (matrix η "eco").Holds b a) : False := by
  apply checks.coh a
  change (η.active a && η.active a &&
    (vertices n).any (fun x => η.active x && matrix η "hb" a x && matrix η "eco" x a)) = true
  simp only [aa, Bool.and_self, Bool.true_and]
  exact List.any_eq_true.mpr ⟨b, mem_vertices _, by
    simp [ab, show matrix η "hb" a b = true from hb, show matrix η "eco" b a = true from eco]⟩

theorem ReadChecks.noFutureRfSbProof {η : Env n} (checks : ReadChecks η) {r w : Fin n}
    (ar : η.active r = true) (aw : η.active w = true)
    (sr : (matrix η "sb").Holds r w) (rf : η.rel .rf w r = true) : False := by
  have go : (sbRf η).Holds r w := by simp [sbRf, Matrix.Holds, Matrix.guard, SimpleExpr.eval, ar, aw, show matrix η "sb" r w = true from sr]
  have back : (sbRf η).Holds w r := by simp [sbRf, Matrix.Holds, Matrix.guard, SimpleExpr.eval, Env.baseRel, ar, aw, rf]
  exact checks.noThinAir r (.tail (.single go) back)

theorem ReadChecks.noBackwardCoSbProof {η : Env n} (checks : ReadChecks η) {a b : Fin n}
    (aa : η.active a = true) (ab : η.active b = true)
    (wa : η.set .w a = true) (wb : η.set .w b = true)
    (sb : (matrix η "sb").Holds a b) (co : η.rel .co b a = true) : False :=
  no_hb_eco checks aa ab (hb_from_sb η aa ab sb)
    (eco_cell η ab aa (.inl (mo_of_co η ab aa wb wa co)))

theorem ReadChecks.noStaleRfSbProof {η : Env n} (checks : ReadChecks η) {s w r : Fin n}
    (as : η.active s = true) (aw : η.active w = true) (ar : η.active r = true)
    (ws : η.set .w s = true) (ww : η.set .w w = true) (rr : η.set .r r = true)
    (sb : (matrix η "sb").Holds w r) (rf : η.rel .rf s r = true)
    (co : η.rel .co s w = true) (different : r ≠ w) : False :=
  no_hb_eco checks aw ar (hb_from_sb η aw ar sb)
    (eco_cell η ar aw (.inr (fr_of_rf_co η ar aw as rr ws ww rf co different)))

end Silmaril.Cerberus.Bmc.Cat.RC11
