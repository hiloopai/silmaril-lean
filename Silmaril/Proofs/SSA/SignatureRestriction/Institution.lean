module

public import Silmaril.SSA.SignatureRestriction.Institution.Defs

/-! Identity and composition on the machines, trees and corridors. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {𝔸 W F X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 F] [Nominal 𝔸 X] {S U : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij)
  {M : Machine 𝔸 U W} {sem : F → Set (Part 𝔸 W F)}

open Silmaril.Logic.Institution CategoryTheory

variable {V : ActSig.{u}} [∀ k, Nominal 𝔸 (V.Arg k)] [∀ k, Nominal 𝔸 (V.Ret k)]
  {g : ActSig.Hom 𝔸 U V} (hg : g.RetBij)

theorem restrict_id (m : Machine 𝔸 S W) : m.restrict (identity 𝔸 S) = m := by
  cases m with
  | mk step =>
    unfold Machine.restrict
    congr 1
    funext a w
    let i := identity 𝔸 S
    have he : Res.map (Machine.backOut (W := W) i a.kind) (Machine.backOut_smul i a.kind) = id := by
      funext o
      induction o using Res.ind with | h _ _ => rfl
    change (step a w).map (fun O => Res.map (Machine.backOut i a.kind) _ '' O) = step a w
    erw [he]
    change (step a w).map (fun O => id '' O) = step a w
    cases step a w <;> simp

theorem restrict_comp (m : Machine 𝔸 V W) :
    m.restrict (compose f g) = (m.restrict g).restrict f := by
  unfold Machine.restrict
  congr 1
  funext a w
  have he : Res.map (Machine.backOut (W := W) (compose f g) a.kind)
      (Machine.backOut_smul (compose f g) a.kind) =
      Res.map (Machine.backOut f a.kind) (Machine.backOut_smul f a.kind) ∘
        Res.map (Machine.backOut g (f.kind a.kind)) (Machine.backOut_smul g (f.kind a.kind)) := by
    funext o
    induction o using Res.ind with | h _ _ => rfl
  change (m.step (g.act (f.act a)) w).map _ = ((m.step (g.act (f.act a)) w).map _).map _
  cases m.step (g.act (f.act a)) w with
  | none => rfl
  | some O => simp only [Option.map_some, he, Set.image_image, Function.comp_def]; rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 X] in
theorem relabel_id (c : Tree (thrSigF 𝔸 F S).R X) :
    Tree.relabel (identity 𝔸 S) identityReplies c = c := by
  refine Tree.eq_of_bisim (fun a b => Tree.relabel (identity 𝔸 S) identityReplies b = a) ?_ rfl
  rintro _ b rfl
  rcases b.cases with rfl | ⟨x, rfl⟩ | ⟨⟨k | k, v⟩, κ, rfl⟩
  · exact Or.inl (Tree.relabel_bot _ _)
  · exact Or.inl (Tree.relabel_ret _ _ _)
  · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, Tree.relabel_act _ _ k v κ, rfl, fun _ => rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, Tree.relabel_thr _ _ k v κ, rfl, fun _ => rfl⟩))

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 X] in
theorem relabel_comp (c : Tree (thrSigF 𝔸 F S).R X) :
    Tree.relabel (compose f g) (composeReplies hf hg) c =
      Tree.relabel g hg (Tree.relabel f hf c) := by
  refine Tree.eq_of_bisim (fun a b => ∃ c : Tree (thrSigF 𝔸 F S).R X,
    Tree.relabel (compose f g) (composeReplies hf hg) c = a ∧
      Tree.relabel g hg (Tree.relabel f hf c) = b) ?_ ⟨c, rfl, rfl⟩
  rintro _ _ ⟨z, rfl, rfl⟩
  rcases z.cases with rfl | ⟨x, rfl⟩ | ⟨⟨k | k, v⟩, κ, rfl⟩
  · left; rw [Tree.relabel_bot, Tree.relabel_bot, Tree.relabel_bot]
  · left; rw [Tree.relabel_ret, Tree.relabel_ret, Tree.relabel_ret]
  · right; right; right
    erw [Tree.relabel_act, Tree.relabel_act, Tree.relabel_act]
    exact ⟨_, _, _, rfl, rfl, fun _ => ⟨_, rfl, rfl⟩⟩
  · right; right; right
    erw [Tree.relabel_thr, Tree.relabel_thr, Tree.relabel_thr]
    exact ⟨_, _, _, rfl, rfl, fun _ => ⟨_, rfl, rfl⟩⟩

theorem corridor_id : corridor identityReplies = 𝟙 (room X S sem) := by
  apply Corridor.ext
  · funext j
    change translate identityReplies j = j
    cases j; simp only [translate, relabel_id]
  · change Discrete.functor (fun m : Machine 𝔸 S W => Discrete.mk (m.restrict _)) = 𝟭 _
    refine CategoryTheory.Functor.ext ?_ (fun _ _ _ => Subsingleton.elim _ _)
    exact fun m => congrArg Discrete.mk (restrict_id m.as)

theorem corridor_comp :
    corridor (X := X) (sem := sem) (composeReplies hf hg) = corridor hf ≫ corridor hg := by
  apply Corridor.ext
  · funext j
    change translate (composeReplies hf hg) j = translate hg (translate hf j)
    simp only [translate, relabel_comp hf hg]
  · change Discrete.functor (fun m : Machine 𝔸 V W => Discrete.mk (m.restrict (compose f g))) =
      Discrete.functor (fun m : Machine 𝔸 V W => Discrete.mk (m.restrict g)) ⋙
        Discrete.functor (fun m : Machine 𝔸 U W => Discrete.mk (m.restrict f))
    refine CategoryTheory.Functor.ext ?_ (fun _ _ _ => Subsingleton.elim _ _)
    exact fun m => congrArg Discrete.mk (restrict_comp m.as)

end SSA.SignatureRestriction.Proofs
