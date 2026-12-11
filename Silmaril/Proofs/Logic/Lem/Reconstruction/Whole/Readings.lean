module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Readings

public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole.Proofs
open Core Elaboration
variable {P : Profile} {A : Alignment P} {r : Option Rules} {D : TypeModel}
    (R : ReaderAt A r D) {w v : World} {js : List Job}

theorem unique {b : Saved w} (x y : Saved.Reading R b) : x = y := by
  obtain ⟨hr, hd, c, hc, a, ha⟩ := x
  obtain ⟨_, _, e, he, k, hk⟩ := y
  cases Term.erase_injective (he.trans hc.symm)
  cases Option.some.inj (hk.symm.trans ha)
  rfl

private theorem saved (hr : w.rules = r) (hd : w.types = D) (b : Saved w)
    (term : b.site.Code w.frag) (same : term.erase = b.linked) :
    (R.saved? hr hd b term same).isSome =
      (R.expression w hr hd b.ns b.params b.site.locals b.site.ctx b.site.node term).isSome := by
  unfold ReaderAt.saved?
  split <;> simp_all

private theorem claims (hr : w.rules = r) (hd : w.types = D) {ns} (e : Surface.Expr) (c : ClaimBody w ns e.val) :
    (R.matrix? hr hd e c).isSome = (readClaim? (R.expression w hr hd ns) e c).isSome := by
  cases c with
  | concrete t =>
    simp only [ReaderAt.matrix?, readClaim?]
    erw [saved R hr hd]
    dsimp only [Saved.claim, eraseMatrix]
    cases R.expression w hr hd ns [] [] Fin.elim0 e.val t.term <;> rfl
  | schema ls ds src _ t =>
    simp only [ReaderAt.matrix?, readClaim?]
    erw [saved R hr hd]
    dsimp only [Saved.claim, eraseMatrix]
    cases R.expression w hr hd ns ds.params ls ds.ctx src t.term <;> rfl

universe u

private theorem pair {α β γ : Type u} (a : Option α) (b : Option β) (f : α → β → γ) :
    (a.bind fun x => b.bind fun y => some (f x y)).isSome = (a.isSome && b.isSome) := by
  cases a <;> cases b <;> rfl

private theorem code (c : Code w js v) (hr : w.rules = r) (hd : w.types = D) :
    (R.readings? c hr hd).isSome = (R.code? c hr hd).isSome := by
  induction c with
  | done => rfl
  | install i _ _ ih => simp [ReaderAt.readings?, ReaderAt.code?, pair, ih]
  | claim t _ ih => simp [ReaderAt.readings?, ReaderAt.code?, pair, ih, claims]
  | @defn w _ _ ns _ e _ sig t _ _ rest ih =>
    simp only [ReaderAt.readings?, ReaderAt.code?, bind, pure, pair]
    erw [ih hr hd, saved R hr hd]
    dsimp only [Saved.definition]
    cases R.expression w hr hd ns sig.params [] Fin.elim0 e.val t.term <;> cases R.code? rest hr hd <;> rfl

theorem files {t reg fs out} (c : Files t reg w fs out v) (hr : w.rules = r) (hd : w.types = D) :
    (R.readFiles? c hr hd).isSome = (R.files? c hr hd).isSome := by
  induction c with
  | nil => rfl
  | cons a _ ih =>
    simp only [ReaderAt.readFiles?, ReaderAt.files?, bind, pure]
    erw [pair, pair, code, ih]

end Silmaril.Logic.Lem.Reconstruction.Whole.Proofs
