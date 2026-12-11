module

public import Silmaril.Logic.Lem.Recursion.Clauses.Sum
public import Silmaril.Logic.Lem.Library.Adapter.Defs
import Silmaril.Logic.Lem.Core.Library.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Clauses.Sum.Proofs
open Core Library.Scalar
open Spine.Ordered (weaken_eval)

section
variable {F : Fragment} {B : TypeModel} (i : Inputs F) (M : @Model (types B) F)
  (hd : @Model.reduct (types B) _ _ i.data M = @Data.model (types B))
  (hs : @Model.reduct (types B) _ _ i.scalar M = model B)

include hd hs

private theorem plus (δ : TyEnv 0) : @Term.value _ (types B) _ _ M i.plus δ = Nat.add := by
  let _ := types B
  simp only [Inputs.plus, field, Term.value, Term.eval, Term.eval_map, hd, Data.eval_fst, Data.eval_pair]
  erw [Term.eval_map, hs, External.eval]
  rfl

private theorem number (δ : TyEnv 0) (k : Nat) : @Term.value _ (types B) _ _ M (i.number k) δ = k := by
  let _ := types B
  simp only [Inputs.number, field, Term.value, Term.eval, Term.eval_map, hd, hs, Data.eval_fst, Data.eval_pair]
  erw [Term.eval_map, hs, External.eval]
  rfl

theorem binary (δ : TyEnv 0) : @Term.value _ (types B) _ _ M i.binary δ = Nat.add := by
  let _ := types B
  unfold Term.value
  simp only [Inputs.binary, Term.eval, weaken_eval, plus i M hd hs]
  rfl

theorem group (L : Hom Lists.fragment F) (hl : @Model.reduct (types B) _ _ L M = @Lists.model (types B))
    (k : Nat) (q : Spine.Compiled (i.group k).arms) (δ : TyEnv 0) :
    letI := types B
    (q.body i.data L).value M δ = total k ∧ (i.group k).peer.value M δ = (fun x : Nat => x + k) := by
  let _ := types B
  let f := (q.body i.data L).value M δ
  let h := (i.group k).peer.value M δ
  have eq : (i.group k).Equations M δ f h :=
    ((i.group k).implements q _ _ _ M hd hl _ _).mpr ⟨rfl, rfl⟩ δ
  have peer : h = (fun x : Nat => x + k) := by
    unfold h Term.value
    simp only [Inputs.group, Term.eval, weaken_eval, plus i M hd hs, number i M hd hs]
    rfl
  refine ⟨?_, peer⟩
  apply funext
  intro xs
  change f xs = total k xs
  induction xs with
  | nil =>
    rw [eq.2.1]
    simp only [Inputs.group, weaken_eval, number i M hd hs]; rfl
  | cons x xs ih =>
    rw [eq.2.2]
    simp only [Inputs.group, Term.eval, weaken_eval, plus i M hd hs]
    change Nat.add (h x) (f xs) = total k (x :: xs)
    rw [ih, peer]
    rfl

end

variable {B : TypeModel}
variable {H : TypeModel} (w : Elaboration.World) (hd : w.types = H) (hs : H = types B)
  (lib : Library.Adapter.Imports B w (hd.trans hs))
  (d : @Pattern.Includes H _ _ (w.runtimeAt hd) (@Data.model H))
  (l : @Pattern.Includes H _ _ (w.runtimeAt hd) (@Lists.model H))
  (f : w.frag.Const ⟨0, fold⟩) (h : w.frag.Const ⟨0, step⟩)

theorem joint (k : Nat) (ok : ∀ δ, w.runtimeAt hd _ f δ = total k ∧
    w.runtimeAt hd _ h δ = (fun x : Nat => x + k)) :
    let scalar := letI := types B; lib.scalar.hom
    letI := H
    let i : Inputs w.frag := ⟨d.hom, scalar⟩
    ClosedTargets ((i.group k).sides (Hom.id _) l.hom f h) (w.runtimeAt hd) := by
  cases hs
  let _ := types B
  let i : Inputs w.frag := ⟨d.hom, lib.scalar.hom⟩
  let M := w.runtimeAt hd
  apply ((i.group k).targets_iff (Hom.id _) _ _ _ M l.agrees).mpr
  intro δ
  change (i.group k).Equations M δ (M _ f δ) (M _ h δ)
  have ⟨hf, hh⟩ := ok δ
  change M _ f δ = _ at hf
  change M _ h δ = _ at hh
  rw [hf, hh]
  have ha := plus i M d.agrees lib.scalar.agrees δ
  have hn := number i M d.agrees lib.scalar.agrees δ
  unfold Group.Equations Term.value
  simp only [Inputs.group, Term.eval, weaken_eval, ha, hn]
  exact ⟨rfl, rfl, fun _ _ => rfl⟩

end Silmaril.Logic.Lem.Recursion.Clauses.Sum.Proofs
