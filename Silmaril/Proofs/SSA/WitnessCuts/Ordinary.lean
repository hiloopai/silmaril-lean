module

public import Silmaril.Proofs.SSA.WitnessCuts.Domains
import Silmaril.SSA.BasePreservation.Tightening.Thms

@[expose] public section
namespace SSA.WitnessCuts.Proofs
open Ref SSA.Std BaseStructure BasePreservation.Escape RecordDerivations RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u v : RTm (model N) Γ l (.lab k)} {p q : Spine}

open Conservativity.Sequential (embed embed_ren)
open Silmaril.SSA.RestrictiveExits.Sequential (lift_heap transfer_lab Typed)

variable {A : sig.Ty} {P : Assn (model N) (A :: Γ)} {s r : Lbl sig Γ l k}

private abbrev jump (s : Lbl sig Γ l (.arr A)) : Reg sig (A :: Γ) l := .app s.wk (.var .z)

private theorem enter {s : Lbl sig Γ l (.arr A)}
    (a : Proven (.lab .part L (embed (model N) s) (.arr A P .none))) :
    Proven (.reg .part L.wk (embed (model N) (jump s)) P Fx.none) := by
  have d := mono (R' := NoReplace) (BasePreservation.Tightening.regular_lab a) (fun _ h => h.2)
  have e := (covered_of_noReplace d).weaken A
  rw [jump, embed, LTm.wk, embed_ren]
  refine .conseq (.app e (.var .z) (Fx.le_refl _)) ?_
  rintro ⟨γ, x⟩ w h
  change w ∈ P.sat (γ, (model N).val (.var .z) (γ, x))
  rwa [Model.val_var]

private theorem chain (a : Outer RecordRule (.eqLab L t u M)) (b : Outer RecordRule (.eqLab L u v M)) :
    Outer RecordRule (.eqLab L t v M) := Outer.step (.transLab a b) trivial

private theorem reverse (a : Outer RecordRule (.eqLab L t u M)) :
    Outer RecordRule (.eqLab L u t M) := Outer.step (.symmLab a) trivial

private theorem extensional (e : LEqv s r)
    (a : Types L (embed (model N) s) M) (b : Types L (embed (model N) r) M) :
    Outer RecordRule (.eqLab L (embed (model N) s) (embed (model N) r) (M.set .none)) := by
  induction M with
  | top =>
    exact chain (Outer.step (.topEta (.lab a) (.lab .top)) trivial)
      (reverse (Outer.step (.topEta (.lab b) (.lab .top)) trivial))
  | prod _ _ f g =>
    have p := f (.fst_congr e) a.fst b.fst
    have q := g (.snd_congr e) a.snd b.snd
    exact chain (reverse (Outer.step (.andEta (.lab (.pair a.fst a.snd)) (.lab a)) trivial))
      (chain (Outer.step (.congPair p q) trivial)
        (Outer.step (.andEta (.lab (.pair b.fst b.snd)) (.lab b)) trivial))
  | arr A P φ =>
    have x := enter a
    have y := enter b
    have h : LEqv (jump s) (jump r) := .app_congr (e.ren Ren.wk) (.refl _)
    have z : Proven (.eqReg L.wk (embed (model N) (jump s)) (embed (model N) (jump r)) P) :=
      lift_heap h (show Typed (specs N) (HeapTypicality.effects N) .part L.wk (jump s) P from ⟨_, x⟩)
    simp only [embed, LTm.wk, embed_ren] at x y z
    exact chain (reverse (Outer.step (.arrEta (.lab (.lam x)) (.lab a)) trivial))
      (chain (Outer.step (.congLam (.eqReg z)) trivial) (Outer.step (.arrEta (.lab (.lam y)) (.lab b)) trivial))

theorem ordinary (e : LEqv s r) (a : Types L (embed (model N) s) M) :
    Outer RecordRule (.eqLab L (embed (model N) s) (embed (model N) r) M) := by
  have b := transfer_lab e a
  rw [LTyR.set_set] at b
  exact Outer.step (.effEqLab (extensional e a b) rfl (LTyR.set_set ..)) trivial

end SSA.WitnessCuts.Proofs
