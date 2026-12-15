module

public import Silmaril.SSA.IndexedKrishnaswami.Defs

public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami

open SSA.Indexed

variable {α β : Type} {c : Connective α} {e : Connective β} {P Q : α → Type}

theorem pack_map (f : ∀ {a}, P a → Q a)
    {z : P c.empty} {z' : Q c.empty}
    {p : ∀ {a b}, P a → P b → P (c.join a b)}
    {q : ∀ {a b}, Q a → Q b → Q (c.join a b)}
    (h₀ : f z = z') (h₂ : ∀ {a b} (x : P a) (y : P b), f (p x y) = q (f x) (f y)) :
    ∀ {n} (A : Fin n → α) (x : ∀ i, P (A i)),
      f (c.pack z p A x) = c.pack z' q A (fun i => f (x i))
  | 0, _, _ => h₀
  | 1, _, _ => rfl
  | _ + 2, A, x => (h₂ _ _).trans
      (congrArg _ (pack_map f h₀ h₂ (fun i => A i.succ) (fun i => x i.succ)))

theorem pick_map (f : ∀ {a}, P a → Q a)
    {l : ∀ {a b}, P (c.join a b) → P a} {r : ∀ {a b}, P (c.join a b) → P b}
    {l' : ∀ {a b}, Q (c.join a b) → Q a} {r' : ∀ {a b}, Q (c.join a b) → Q b}
    (hl : ∀ {a b} (x : P (c.join a b)), f (l x) = l' (f x))
    (hr : ∀ {a b} (x : P (c.join a b)), f (r x) = r' (f x)) :
    ∀ {n} (A : Fin n → α) (i : Fin n) (x : P (c.fold A)),
      f (c.pick l r A i x) = c.pick l' r' A i (f x)
  | 0, _, i, _ => Fin.elim0 i
  | 1, _, i, _ => Fin.cases rfl (fun j => Fin.elim0 j) i
  | _ + 2, A, i, x => Fin.cases (hl x) (fun j =>
      (pick_map f hl hr (fun k => A k.succ) j (r x)).trans
        (congrArg (c.pick l' r' (fun k => A k.succ) j) (hr x))) i

theorem tag_map (f : ∀ {a}, P a → Q a)
    {l : ∀ {a b}, P a → P (c.join a b)} {r : ∀ {a b}, P b → P (c.join a b)}
    {l' : ∀ {a b}, Q a → Q (c.join a b)} {r' : ∀ {a b}, Q b → Q (c.join a b)}
    (hl : ∀ {a b} (x : P a), f (l (b := b) x) = l' (f x))
    (hr : ∀ {a b} (x : P b), f (r (a := a) x) = r' (f x)) :
    ∀ {n} (A : Fin n → α) (i : Fin n) (x : P (A i)),
      f (c.tag l r A i x) = c.tag l' r' A i (f x)
  | 0, _, i => Fin.elim0 i
  | 1, _, i => Fin.cases (fun _ => rfl) (fun j => Fin.elim0 j) i
  | _ + 2, A, i => Fin.cases hl (fun j x =>
      (hr _).trans (congrArg r' (tag_map f hl hr (fun k => A k.succ) j x))) i

theorem switch_map {P' Q' : α → Type} {R R' : Type}
    (f : ∀ {a}, P a → P' a) (g : ∀ {a}, Q a → Q' a) (h : R → R')
    {z : P c.empty → R} {z' : P' c.empty → R'}
    {one : ∀ {a}, P a → Q a → R} {one' : ∀ {a}, P' a → Q' a → R'}
    {two : ∀ {a b}, P (c.join a b) → Q a → Q b → R}
    {two' : ∀ {a b}, P' (c.join a b) → Q' a → Q' b → R'}
    {i : Q c.empty} {i' : Q' c.empty}
    {k : ∀ {a b}, Q a → Q b → Q (c.join a b)}
    {k' : ∀ {a b}, Q' a → Q' b → Q' (c.join a b)}
    (hz : ∀ x, h (z x) = z' (f x))
    (ho : ∀ {a} (x : P a) l, h (one x l) = one' (f x) (g l))
    (ht : ∀ {a b} (x : P (c.join a b)) l r, h (two x l r) = two' (f x) (g l) (g r))
    (hi : g i = i') (hk : ∀ {a b} (l : Q a) (r : Q b), g (k l r) = k' (g l) (g r)) :
    ∀ {n} (A : Fin n → α) (v : P (c.fold A)) (s : ∀ j, Q (A j)),
      h (c.switch z one two i k A v s) =
        c.switch z' one' two' i' k' A (f v) (fun j => g (s j))
  | 0, _, v, _ => hz v
  | 1, _, v, s => ho v (s 0)
  | _ + 2, A, v, s => (ht v _ _).trans
      (congrArg _ (pack_map (P := Q) (Q := Q') g hi hk (fun j => A j.succ) (fun j => s j.succ)))

end Silmaril.Proofs.SSA.IndexedKrishnaswami
