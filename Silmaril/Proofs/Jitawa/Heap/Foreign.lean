module

public import Silmaril.Jitawa.Heap.Defs
import Silmaril.Containers.Cas.Thms
import Silmaril.Proofs.Jitawa.Heap.Arena

/-!
# Proofs: foreign imports over content-addressed stores

Proofs for the foreign-import part of `Silmaril.Jitawa.Heap.Thms`: decoding depends on the
resolver only through the arena's imports, and foreign-resolved decoding depends on the store
only through the import closure. With integrity (`Store.Sound`) and binding (`Store.InjOn`), a
witness store that holds the closure therefore decodes exactly as the live store does. Nothing
imports this module except that header.
-/

public section

namespace Silmaril.Proofs.Jitawa.Heap

open Silmaril.Jitawa.Heap
open Silmaril.Containers.Cas

variable {D : Type}

theorem decodeWith_mono_res {res res' : D → Option (SExp D)} {a : DenseArena D}
    (h : ∀ d ∈ a.imports, ∀ e, res d = some e → res' d = some e) {i : NodeId} {e : SExp D}
    (hd : a.decodeWith res i = some e) : a.decodeWith res' i = some e := by
  induction i using Nat.strongRecOn generalizing e with
  | ind i ih =>
    obtain ⟨n, hn, ht⟩ := decodeWith_eq_some hd
    refine decodeWith_of_decodesTo hn ?_
    cases n with
    | cons x y =>
      obtain ⟨hx, hy, ex, ey, hex, hey, rfl⟩ := ht
      exact ⟨hx, hy, ex, ey, ih x hx hex, ih y hy hey, rfl⟩
    | importRef k =>
      obtain ⟨d, hk, hr⟩ := ht
      exact ⟨d, hk, h d (List.mem_of_getElem? hk) e hr⟩
    | _ => exact ht

theorem decodeWith_congr_res {res res' : D → Option (SExp D)} {a : DenseArena D}
    (h : ∀ d ∈ a.imports, res d = res' d) (i : NodeId) :
    a.decodeWith res i = a.decodeWith res' i :=
  Option.ext fun _ =>
    ⟨decodeWith_mono_res (fun d hd _ he => (h d hd) ▸ he),
      decodeWith_mono_res (fun d hd _ he => (h d hd).symm ▸ he)⟩

theorem decodeForeign_congr {S T : Store D (DenseArena D)} :
    ∀ (fuel : Nat) (a : DenseArena D), (∀ d, ImportClosure S fuel a d → S d = T d) →
      ∀ i, decodeForeign S fuel a i = decodeForeign T fuel a i := by
  intro fuel
  induction fuel with
  | zero => intro a _ i; rfl
  | succ n ih =>
    intro a hST i
    apply decodeWith_congr_res
    intro d hd
    simp only [resolve]
    rw [hST d (.inl hd)]
    cases hT : T d with
    | none => rfl
    | some b =>
      have hS : S d = some b := (hST d (.inl hd)).trans hT
      simp only [Option.bind_some]
      exact ih b (fun d' hd' => hST d' (.inr ⟨d, hd, b, hS, hd'⟩)) b.top

theorem decodeForeign_mono {S T : Store D (DenseArena D)} :
    ∀ (fuel : Nat) (a : DenseArena D),
      (∀ d, ImportClosure S fuel a d → ∀ b, S d = some b → T d = some b) →
      ∀ i e, decodeForeign S fuel a i = some e → decodeForeign T fuel a i = some e := by
  intro fuel
  induction fuel with
  | zero => intro a _ i e h; exact h
  | succ n ih =>
    intro a hST i e
    apply decodeWith_mono_res
    intro d hd e' he'
    simp only [resolve] at he' ⊢
    obtain ⟨b, hb, hdec⟩ := Option.bind_eq_some_iff.mp he'
    rw [hST d (.inl hd) b hb]
    exact ih b (fun d' hd' b' hb' => hST d' (.inr ⟨d, hd, b, hb, hd'⟩) b' hb') b.top e' hdec

/-- Sound stores under a binding hash agree wherever both have a content. -/
theorem store_eq_of_sound {h : DenseArena D → D} {S T : Store D (DenseArena D)}
    (hS : Store.Sound h S) (hT : Store.Sound h T)
    (hinj : Store.InjOn h (fun c => S.Holds c ∨ T.Holds c)) {d : D}
    (hiff : (S d).isSome ↔ (T d).isSome) : S d = T d := by
  cases hSd : S d <;> cases hTd : T d
  · rfl
  · rw [hSd, hTd] at hiff; simp at hiff
  · rw [hSd, hTd] at hiff; simp at hiff
  · rw [Store.agree_of_sound hS hT hinj hSd hTd]

theorem foreign_decode_agree_of_sound {h : DenseArena D → D} {S T : Store D (DenseArena D)}
    (hS : Store.Sound h S) (hT : Store.Sound h T)
    (hinj : Store.InjOn h (fun c => S.Holds c ∨ T.Holds c)) {fuel : Nat} {a : DenseArena D}
    (hW : ∀ d, ImportClosure S fuel a d → ((S d).isSome ↔ (T d).isSome)) (i : NodeId) :
    decodeForeign T fuel a i = decodeForeign S fuel a i :=
  (decodeForeign_congr fuel a (fun d hd => store_eq_of_sound hS hT hinj (hW d hd)) i).symm

theorem foreign_decode_replay_of_sound {h : DenseArena D → D} {S T : Store D (DenseArena D)}
    (hS : Store.Sound h S) (hT : Store.Sound h T)
    (hinj : Store.InjOn h (fun c => S.Holds c ∨ T.Holds c)) {fuel : Nat} {a : DenseArena D}
    (hW : ∀ d, ImportClosure S fuel a d → (S d).isSome → (T d).isSome) {i : NodeId}
    {e : SExp D} (hd : decodeForeign S fuel a i = some e) : decodeForeign T fuel a i = some e := by
  refine decodeForeign_mono fuel a (fun d hd b hb => ?_) i e hd
  have hTd := hW d hd (by rw [hb]; rfl)
  cases hT' : T d with
  | none => rw [hT'] at hTd; cases hTd
  | some b' => rw [Store.agree_of_sound hS hT hinj hb hT']

theorem witness_replay_soundness [DecidableEq D] {h : DenseArena D → D}
    {check : SExp D → Bool} {S T : Store D (DenseArena D)} {act : ProofAction D}
    (hS : Store.Sound h S) (hT : Store.Sound h T)
    (hinj : Store.InjOn h (fun c => S.Holds c ∨ T.Holds c)) (hrec : act.Recorded S)
    (hdeps : ∀ d ∈ act.deps, (T d).isSome) (hacc : runAction h check S act = .accepted) :
    runAction h check T act = .accepted := by
  unfold runAction at hacc ⊢
  by_cases hm : act.deps.all (fun d => (S d).isSome) = true
  · have hTm : act.deps.all (fun d => (T d).isSome) = true := List.all_eq_true.mpr hdeps
    have hTc : act.deps.all (fun d => (T d).all fun b => decide (h b = d)) = true := by
      apply List.all_eq_true.mpr
      intro d _
      cases hTd : T d with
      | none => rfl
      | some b => simp [hT d b hTd]
    have hagree : decodeForeign T act.fuel act.arena act.root =
        decodeForeign S act.fuel act.arena act.root := by
      apply foreign_decode_agree_of_sound hS hT hinj
      intro d hd
      have hdm := hrec d hd
      exact ⟨fun _ => hdeps d hdm, fun _ => List.all_eq_true.mp hm d hdm⟩
    simp only [hm, hTm, hTc, not_true_eq_false, ite_false] at hacc ⊢
    rw [hagree]
    split at hacc
    · cases hacc
    · exact hacc
  · simp [hm] at hacc

end Silmaril.Proofs.Jitawa.Heap
