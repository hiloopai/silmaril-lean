module

import Silmaril.SSA.QuotientIteration.Transport.Thms
import Silmaril.SSA.QuotientIteration.Fork.Thms
import Silmaril.SSA.QuotientIteration.Positive.Thms
import Silmaril.SSA.QuotientIteration.NameLoss.Bounded.Thms

/-! # Safe pool operations on Krishnaswami's actual tree and pool quotients -/

namespace Silmaril.SSA.QuotientIteration.Fork

open _root_.SSA Nom PoolBisim PoolBisimCounter
open scoped PoolBisimCounter

-- These different trees really do give one admissible continuation.
example : inc ≠ stay := by
  intro h
  have diff := Tree.node_act_inj (congrArg Subtype.val h)
  cases congrArg ActSig.Act.kind diff

example :
    Arrow.ofTree (fun _ : Unit => inc) (FsTree.adm_const inc) (fun _ => inc_safe) =
      Arrow.ofTree (fun _ : Unit => stay) (FsTree.adm_const stay) (fun _ => stay_safe) :=
  Arrow.ext fun _ => parents_eq

-- A loop with no visible actions still diverges if every round goes right.
private def spin : Arrow M sem Unit (Unit ⊕ Unit) := Arrow.pure Sum.inr FsFun.inr

example : (Arrow.dagger hyp spin).run () = toPool M sem (Tree.fs ℤ (⊥ : Thread)) :=
  Arrow.dagger_pure_right hyp _ FsFun.id ()

-- Even the first exit is an actual return in the old quotient.
private def done : Arrow M sem Unit (Unit ⊕ Unit) := Arrow.pure Sum.inl FsFun.inl

example : (Arrow.dagger hyp done).run () = toPool M sem (FsTree.ret ()) :=
  Arrow.dagger_pure_left hyp _ FsFun.id ()

-- The loop preserves positivity starting from a single unit of resource.
example : M.SafeD sem (Positive.pos Unit) (fun _ => ∅) ∅
    (Positive.body.dagger.tree Positive.first.input).val Positive.first.part :=
  (Positive.safe_iff _ _).2 (Nat.zero_lt_succ 0)

example : Positive.loop = Typed.seq hyp (Typed.round_mono (Positive.pos_mono Unit) (Positive.pos_mono PC))
    Positive.body.proj (Typed.resume Positive.loop) :=
  Typed.dagger_fix hyp (Positive.pos_mono PC) (Positive.pos_mono Unit) Positive.body.proj

-- Arbitrary loop bodies may merge their two discrete states. Only the
-- quotient square is required, even when the representatives differ.
private def collapse : PC → Unit := fun _ => ()
private theorem supportedCollapse : FsFun ℤ collapse := FsFun.const ()

example (f : Arrow M sem Unit (Unit ⊕ Unit)) (g : Arrow M sem PC (Unit ⊕ PC))
    (sq : ∀ z, f.run () = (Arrow.seq hyp g (Arrow.rename collapse supportedCollapse)).run z) (z : PC) :
    (Arrow.dagger hyp f).run () = (Arrow.dagger hyp g).run z :=
  Arrow.dagger_discrete hyp (t := collapse) (by rintro π (⟨⟩ | ⟨⟩) <;> rfl) sq z

end Silmaril.SSA.QuotientIteration.Fork

namespace Silmaril.SSA.QuotientIteration.NameLoss

open _root_.SSA Pool.PoolTraces.Uniformity
open scoped Pool.PoolTraces.Uniformity

example (s : Finset ℤ) : ¬ Pool.KeepsNames (W := World) (Fml := ℤ) s Set.univ forgetKey :=
  fun names => separates (Arrow.dagger_keepsNames hyp names commutes (0, 0))

-- Run the allocating round with an extra state field. Every feedback
-- resets the field to one fixed name. Initial names are unrestricted.
private noncomputable abbrev E := Bounded.model hyp

private noncomputable def tag : Unit ⊕ ℕ → E.T (Unit ⊕ State) :=
  Sum.elim (fun y => E.ret (.inl y)) (fun n => E.ret (.inr (n, 0)))

private noncomputable def erase : Unit ⊕ State → E.T (Unit ⊕ ℕ) :=
  Sum.elim (fun y => E.ret (.inl y)) (fun z => E.ret (.inr (forgetKey z)))

private theorem tag_adm : E.Adm tag :=
  E.adm_elim (E.adm_pure FsFun.inl) (E.adm_pure ⟨{0}, fun _ h n =>
    congrArg (fun k => Sum.inr (n, k)) (h 0 (Finset.mem_singleton_self _))⟩)

private theorem erase_adm : E.Adm erase :=
  E.adm_elim (E.adm_pure FsFun.inl) (E.adm_pure (FsFun.inr.comp forget_adm))

private theorem cancel : (fun v => E.bind (tag v) erase) = E.ret := by
  funext v
  cases v <;> exact E.ret_bind _ erase_adm

private noncomputable def tagged (z : State) : E.T (Unit ⊕ State) :=
  E.bind (rankedFamily (forgetKey z)) tag

private theorem tagged_adm : E.Adm tagged :=
  E.adm_bind' (E.adm_comp admitted forget_adm) tag_adm

private theorem tagged_square (z : State) : rankedFamily (forgetKey z) = E.bind (tagged z) erase := by
  rw [tagged, E.bind_assoc _ tag_adm erase_adm, cancel, E.bind_ret]

example (z : State) : E.dagger rankedFamily (forgetKey z) = E.dagger tagged z :=
  E.dagger_unif admitted tagged_adm forget_adm tagged_square z

end Silmaril.SSA.QuotientIteration.NameLoss
