module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Memory.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total.Basic

@[expose] public section

/-! # The memory lane recurses below every instruction -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Lower.Total
open Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Target

theorem memory_bind_congr {α β : Type} {m : LowerM α} {P : α → Prop}
    (hm : ∀ t s a s', m t s = .ok (a, s') → P a) {k1 k2 : α → LowerM β}
    (hk : ∀ a, P a → k1 a = k2 a) : m >>= k1 = m >>= k2 := by
  funext t s
  show (do let (a, s') ← m t s; k1 a t s') = (do let (a, s') ← m t s; k2 a t s')
  cases h : m t s with
  | error e => rfl
  | ok p =>
    obtain ⟨a, s'⟩ := p
    show k1 a t s' = k2 a t s'
    rw [hk a (hm t s a s' h)]

theorem memory_forIn_post {α β : Type} (l : List α) (f : α → β → LowerM (ForInStep β))
    (I : β → Prop)
    (hf : ∀ a ∈ l, ∀ b, I b → ∀ t s r s', f a b t s = .ok (r, s') → I r.value) :
    ∀ b, I b → ∀ t s r s', forIn l b f t s = .ok (r, s') → I r := by
  induction l with
  | nil =>
    intro b hb t s r s' h
    simp only [List.forIn_nil] at h
    cases h; exact hb
  | cons a l ih =>
    intro b hb t s r s' h
    rw [List.forIn_cons] at h
    change (do let (x, s1) ← f a b t s; _) = _ at h
    cases hx : f a b t s with
    | error e => rw [hx] at h; cases h
    | ok p =>
      obtain ⟨x, s1⟩ := p
      rw [hx] at h
      have hIx := hf a List.mem_cons_self b hb t s x s1 hx
      cases x with
      | done c => cases h; exact hIx
      | yield c =>
        exact ih (fun a' ha' => hf a' (List.mem_cons_of_mem a ha')) c hIx t s1 r s' h

theorem memory_bind_post {α β : Type} {m : LowerM α} {k : α → LowerM β} {P : α → Prop}
    {Q : β → Prop} (hm : ∀ t s a s', m t s = .ok (a, s') → P a)
    (hk : ∀ a, P a → ∀ t s b s', k a t s = .ok (b, s') → Q b) :
    ∀ t s b s', (m >>= k) t s = .ok (b, s') → Q b := by
  intro t s b s' h
  change (do let (a, s1) ← m t s; k a t s1) = _ at h
  cases hx : m t s with
  | error e => rw [hx] at h; cases h
  | ok p =>
    obtain ⟨a, s1⟩ := p
    rw [hx] at h
    exact hk a (hm t s a s1 hx) t s1 b s' h

theorem memory_split_sub (args : List TypedInstr) :
    ∀ t s pos labels s', (Memory.split args : LowerM _) t s = .ok ((pos, labels), s') →
      ∀ x ∈ pos, x ∈ args := by
  intro t s pos labels s' h
  unfold Memory.split at h
  refine memory_bind_post (P := fun p : Array TypedInstr × Array (String × Nat) => ∀ x ∈ p.1.toList, x ∈ args)
    (Q := fun p : List TypedInstr × List (String × Nat) => ∀ x ∈ p.1, x ∈ args) ?_ ?_ t s (pos, labels) s' h
  · refine memory_forIn_post args _ (fun p : Array TypedInstr × Array (String × Nat) => ∀ x ∈ p.1.toList, x ∈ args) ?_ _ (by simp)
    intro a ha b hb t s r s' hr
    obtain ⟨d, info, hints⟩ := a
    cases d
    case labelled l e =>
      refine memory_bind_post (P := fun _ => True)
        (Q := fun r : ForInStep (Array TypedInstr × Array (String × Nat)) =>
          ∀ x ∈ r.value.1.toList, x ∈ args) (fun _ _ _ _ _ => trivial) ?_ t s r s' hr
      intro _ _ t s b' s' hb'
      cases hb'
      exact hb
    all_goals
      cases hr
      intro x hx
      simp only [ForInStep.value, Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hb x hx
      · exact ha
  · intro a ha t s b s' hb
    cases hb
    exact ha

theorem memory_lowerAll_congr {r1 r2 : TypedInstr → LowerM (List TInstr)} {is : List TypedInstr}
    (h : ∀ x ∈ is, r1 x = r2 x) : (Memory.lowerAll r1 is : LowerM _) = Memory.lowerAll r2 is := by
  have : is.mapM r1 = is.mapM r2 := by
    induction is with
    | nil => rfl
    | cons a l ih =>
      simp only [List.mapM_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
  simp only [Memory.lowerAll, this]

theorem memory_named_sub {k : Elab.Memory.Static} {args rest : List TypedInstr} {x : Ident}
    (h : Memory.named? k args = some (x, rest)) : ∀ y ∈ rest, y ∈ args := by
  intro y hy
  cases args with
  | nil => simp [Memory.named?] at h
  | cons a l =>
    simp only [Memory.named?] at h
    split at h
    · split at h
      · cases h; exact List.mem_cons_of_mem a hy
      · cases h
    · cases h

theorem memory_split_post (args : List TypedInstr) :
    ∀ t s (a : List TypedInstr × List (String × Nat)) s',
      (Memory.split args : LowerM _) t s = .ok (a, s') → ∀ x ∈ a.1, x ∈ args :=
  fun t s a s' h => memory_split_sub args t s a.1 a.2 s' h

theorem memory_lowerMemoryCall_congr (t : Typing) {r1 r2 : TypedInstr → LowerM (List TInstr)}
    (m meth : Ident) {args : List TypedInstr} (h : ∀ x ∈ args, r1 x = r2 x) :
    (Memory.lowerMemoryCall t r1 m meth args : LowerM _) = Memory.lowerMemoryCall t r2 m meth args := by
  unfold Memory.lowerMemoryCall
  repeat' split
  all_goals dsimp only
  all_goals first
    | rfl
    | rw [memory_lowerAll_congr h]
    | (rename_i heq; rw [memory_lowerAll_congr (fun x hx => h x (memory_named_sub heq x hx))])
    | (refine memory_bind_congr (memory_split_post args) ?_
       rintro ⟨pos, labels⟩ hP
       first
       | rw [memory_lowerAll_congr (fun x hx => h x (hP x hx))]
       | rw [memory_lowerAll_congr (fun x hx => h x (hP x (List.mem_of_mem_take hx)))])

theorem memory_lowerTableCall_congr {r1 r2 : TypedInstr → LowerM (List TInstr)}
    (tb meth : Ident) {args : List TypedInstr} (h : ∀ x ∈ args, r1 x = r2 x) :
    (Memory.lowerTableCall r1 tb meth args : LowerM _) = Memory.lowerTableCall r2 tb meth args := by
  unfold Memory.lowerTableCall
  repeat' split
  all_goals dsimp only
  all_goals first
    | rfl
    | rw [memory_lowerAll_congr h]
    | (rename_i heq; rw [memory_lowerAll_congr (fun x hx => h x (memory_named_sub heq x hx))])

theorem memory_restrict_mem {i : TypedInstr} (r : TypedInstr → LowerM (List TInstr))
    {args : List TypedInstr} (h : listDepth args < lowerDepth i) :
    ∀ x ∈ args, restrict i r x = r x :=
  fun _ hx => restrict_of_lt r (Nat.lt_of_le_of_lt (le_listDepth hx) h)

theorem memory_lowerForm_restrict (t : Typing) (i : TypedInstr) (r : TypedInstr → LowerM (List TInstr)) :
    (Memory.lower?.lowerForm t (restrict i r) i : LowerM _) = Memory.lower?.lowerForm t r i := by
  rcases i with ⟨d, info, hints⟩
  unfold Memory.lower?.lowerForm
  rw [show (Instr.mk d info hints).desc = d from rfl]
  cases d
  case call f args =>
    dsimp only
    repeat' split
    all_goals first
      | rfl
      | rw [memory_lowerMemoryCall_congr t _ _ (memory_restrict_mem r (by depth_lt))]
      | rw [memory_lowerTableCall_congr _ _ (memory_restrict_mem r (by depth_lt))]
  all_goals simp (disch := depth_lt) only [restrict_of_lt]

theorem memory_lower?_restrict (t : Typing) (i : TypedInstr) (r : TypedInstr → LowerM (List TInstr)) :
    (Memory.lower? t (restrict i r) i : LowerM _) = Memory.lower? t r i := by
  simp only [Memory.lower?, memory_lowerForm_restrict]

theorem memory_fuse_congr {r1 r2 : TypedInstr → LowerM (List TInstr)} (inner : TypedInstr)
    (target : CastType) (h : ∀ j, lowerDepth j < lowerDepth inner → r1 j = r2 j) :
    (Memory.lowerCast?.fuse r1 inner target : LowerM _) = Memory.lowerCast?.fuse r2 inner target := by
  rcases inner with ⟨d, info, hints⟩
  unfold Memory.lowerCast?.fuse
  rw [show (Instr.mk d info hints).desc = d from rfl]
  cases d
  case call f args =>
    have hargs : ∀ x ∈ args, r1 x = r2 x := fun x hx =>
      h x (Nat.lt_of_le_of_lt (le_listDepth hx) (by depth_lt))
    dsimp only
    repeat' split
    all_goals first
      | rfl
      | (refine memory_bind_congr (memory_split_post args) ?_
         rintro ⟨pos, labels⟩ hP
         dsimp only
         repeat' split
         all_goals first
           | rfl
           | rw [memory_lowerAll_congr (fun x hx => hargs x (hP x hx))]
           | rw [memory_lowerAll_congr (fun x hx => hargs x (hP x (List.mem_of_mem_take hx)))])
  all_goals rfl

theorem memory_lowerCast?_restrict {i : TypedInstr} (r : TypedInstr → LowerM (List TInstr))
    {inner : TypedInstr} (target : CastType) (hints : Hints) (hi : lowerDepth inner < lowerDepth i) :
    (Memory.lowerCast? (restrict i r) inner target hints : LowerM _) =
      Memory.lowerCast? r inner target hints := by
  simp only [Memory.lowerCast?, memory_fuse_congr inner target
    (fun j hj => restrict_of_lt r (Nat.lt_trans hj hi))]

theorem laneBelow_memory : LaneBelow Lower.Memory.lane := by
  intro i r
  rcases i with ⟨d, info, hints⟩
  simp only [Lower.Memory.lane, lowerHooksOf_lowerInstr, memory_lower?_restrict]
  rw [show (Instr.mk d info hints).desc = d from rfl]
  cases d <;> simp (disch := depth_lt) only [memory_lowerCast?_restrict]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Total
