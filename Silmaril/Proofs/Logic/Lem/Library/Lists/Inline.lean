module

public import Silmaril.Logic.Lem.Library.Lists.Inline.Defs
import Silmaril.Logic.Lem.Library.Lists.Equations.Thms
import Silmaril.Logic.Lem.Core.Library.Thms

public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline.Proofs
open Core Elaboration

variable {n : Nat} {F : Fragment} {a : Ty n} {D : TypeModel}

private theorem eval_lift (g : Closed F a) {d} {Γ : Ctx n d} (M : Model F)
    (δ : TyEnv n) (ρ : Env δ Γ) : (lift g).eval M δ ρ = g.value M δ := by
  rw [lift, Indreln.Binders.eval_rename, Term.value]
  congr 1
  exact funext fun i => i.elim0

theorem same {w : Frame} {g u : Closed w.frag a} (h : Evidence w g u) :
    Directives.Linker.Same w u g := by
  let _ := w.types
  intro δ ρ
  have emp : ρ = (fun i => i.elim0) := funext fun i => i.elim0
  subst ρ
  cases h with
  | null g eq h =>
    obtain ⟨std, laws⟩ := h
    obtain ⟨nil, cons, test⟩ := laws δ
    simp only [null, Term.eval, eval_lift, Term.eval_map, std, Core.Lists.eval_nil]
    funext xs
    change eq.value w.runtime δ xs [] = g.value w.runtime δ xs
    cases xs with
    | nil => exact ((test []).mpr rfl).trans nil.symm
    | cons y ys =>
      apply Bool.eq_iff_iff.mpr
      erw [test, cons]
      simp
  | reverse g ap rev h =>
    have law := h δ
    simp only [reverseAppend, Term.eval, eval_lift]
    funext xs ys
    change ap.value _ _ (rev.value _ _ xs) ys = g.value _ _ xs ys
    erw [law.reverse, Equations.reverse_eq _ law.nil law.cons,
      Equations.append_eq _ law.apNil law.apCons, Equations.reverseAppend_eq _ law.nil law.cons]
  | split g take drop h =>
    obtain ⟨std, laws⟩ := h
    simp only [splitAt, Term.eval, eval_lift, Term.eval_map, std, Data.eval_pair]
    funext i xs
    change (take.value w.runtime δ i xs, drop.value w.runtime δ i xs) = g.value w.runtime δ i xs
    erw [(laws δ i xs).1, (laws δ i xs).2]
    exact Prod.eta _
  | part g rp rev h =>
    simp only [partition, Term.eval, eval_lift]
    funext p l
    change rp.value _ _ p (rev.value _ _ l) = g.value _ _ p l
    erw [(h δ).2, (h δ).1 l]

end Silmaril.Logic.Lem.Library.Lists.Inline.Proofs
