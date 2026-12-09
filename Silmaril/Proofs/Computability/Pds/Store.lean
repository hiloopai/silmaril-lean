module

public import Silmaril.Computability.Pds.Store.Defs
public import Silmaril.Computability.Pds.Cost.Defs
public import Silmaril.Proofs.Computability.Pds.Encode
public import Silmaril.Computability.Pds.Stage.Thms
public import Silmaril.Proofs.Computability.Pds.Stage

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Cost
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Store
open Turing

/-! ## The stacks, as a function

Every stack holds the same alphabet, so a configuration's stacks **are** a function
`WStk → List WSym` and `Function.update` is the only frame machinery needed. -/

theorem upd_id (s : WStk → List WSym) (k : WStk) : Function.update s k (s k) = s := by
  funext x
  by_cases hx : x = k
  · subst hx
    exact Function.update_self ..
  · exact Function.update_of_ne hx _ _

theorem upd_self {s : WStk → List WSym} {k : WStk} (h : s k = []) :
    Function.update s k [] = s := by
  funext x
  by_cases hx : x = k
  · subst hx
    rw [Function.update_self]
    exact h.symm
  · exact Function.update_of_ne hx _ _

@[simp] theorem wska_key (key kbk str sbk cand cbk out obk npre pbk v : List WSym) :
    Function.update (wska key kbk str sbk cand cbk out obk npre pbk) WStk.key v = wska v kbk str sbk cand cbk out obk npre pbk := by
  funext x
  cases x <;> simp [Function.update, wska]

@[simp] theorem wska_kbk (key kbk str sbk cand cbk out obk npre pbk v : List WSym) :
    Function.update (wska key kbk str sbk cand cbk out obk npre pbk) WStk.kbk v = wska key v str sbk cand cbk out obk npre pbk := by
  funext x
  cases x <;> simp [Function.update, wska]

@[simp] theorem wska_str (key kbk str sbk cand cbk out obk npre pbk v : List WSym) :
    Function.update (wska key kbk str sbk cand cbk out obk npre pbk) WStk.str v = wska key kbk v sbk cand cbk out obk npre pbk := by
  funext x
  cases x <;> simp [Function.update, wska]

@[simp] theorem wska_sbk (key kbk str sbk cand cbk out obk npre pbk v : List WSym) :
    Function.update (wska key kbk str sbk cand cbk out obk npre pbk) WStk.sbk v = wska key kbk str v cand cbk out obk npre pbk := by
  funext x
  cases x <;> simp [Function.update, wska]

@[simp] theorem wska_cand (key kbk str sbk cand cbk out obk npre pbk v : List WSym) :
    Function.update (wska key kbk str sbk cand cbk out obk npre pbk) WStk.cand v = wska key kbk str sbk v cbk out obk npre pbk := by
  funext x
  cases x <;> simp [Function.update, wska]

@[simp] theorem wska_cbk (key kbk str sbk cand cbk out obk npre pbk v : List WSym) :
    Function.update (wska key kbk str sbk cand cbk out obk npre pbk) WStk.cbk v = wska key kbk str sbk cand v out obk npre pbk := by
  funext x
  cases x <;> simp [Function.update, wska]

@[simp] theorem wska_out (key kbk str sbk cand cbk out obk npre pbk v : List WSym) :
    Function.update (wska key kbk str sbk cand cbk out obk npre pbk) WStk.out v = wska key kbk str sbk cand cbk v obk npre pbk := by
  funext x
  cases x <;> simp [Function.update, wska]

@[simp] theorem wska_obk (key kbk str sbk cand cbk out obk npre pbk v : List WSym) :
    Function.update (wska key kbk str sbk cand cbk out obk npre pbk) WStk.obk v = wska key kbk str sbk cand cbk out v npre pbk := by
  funext x
  cases x <;> simp [Function.update, wska]

@[simp] theorem wska_npre (key kbk str sbk cand cbk out obk npre pbk v : List WSym) :
    Function.update (wska key kbk str sbk cand cbk out obk npre pbk) WStk.npre v = wska key kbk str sbk cand cbk out obk v pbk := by
  funext x
  cases x <;> simp [Function.update, wska]

@[simp] theorem wska_pbk (key kbk str sbk cand cbk out obk npre pbk v : List WSym) :
    Function.update (wska key kbk str sbk cand cbk out obk npre pbk) WStk.pbk v = wska key kbk str sbk cand cbk out obk npre v := by
  funext x
  cases x <;> simp [Function.update, wska]

@[simp] theorem wska_at_key (key kbk str sbk cand cbk out obk npre pbk : List WSym) :
    wska key kbk str sbk cand cbk out obk npre pbk WStk.key = key := rfl

@[simp] theorem wska_at_kbk (key kbk str sbk cand cbk out obk npre pbk : List WSym) :
    wska key kbk str sbk cand cbk out obk npre pbk WStk.kbk = kbk := rfl

@[simp] theorem wska_at_str (key kbk str sbk cand cbk out obk npre pbk : List WSym) :
    wska key kbk str sbk cand cbk out obk npre pbk WStk.str = str := rfl

@[simp] theorem wska_at_sbk (key kbk str sbk cand cbk out obk npre pbk : List WSym) :
    wska key kbk str sbk cand cbk out obk npre pbk WStk.sbk = sbk := rfl

@[simp] theorem wska_at_cand (key kbk str sbk cand cbk out obk npre pbk : List WSym) :
    wska key kbk str sbk cand cbk out obk npre pbk WStk.cand = cand := rfl

@[simp] theorem wska_at_cbk (key kbk str sbk cand cbk out obk npre pbk : List WSym) :
    wska key kbk str sbk cand cbk out obk npre pbk WStk.cbk = cbk := rfl

@[simp] theorem wska_at_out (key kbk str sbk cand cbk out obk npre pbk : List WSym) :
    wska key kbk str sbk cand cbk out obk npre pbk WStk.out = out := rfl

@[simp] theorem wska_at_obk (key kbk str sbk cand cbk out obk npre pbk : List WSym) :
    wska key kbk str sbk cand cbk out obk npre pbk WStk.obk = obk := rfl

@[simp] theorem wska_at_npre (key kbk str sbk cand cbk out obk npre pbk : List WSym) :
    wska key kbk str sbk cand cbk out obk npre pbk WStk.npre = npre := rfl

@[simp] theorem wska_at_pbk (key kbk str sbk cand cbk out obk npre pbk : List WSym) :
    wska key kbk str sbk cand cbk out obk npre pbk WStk.pbk = pbk := rfl

theorem wsk_eq (key kbk str sbk cand cbk : List WSym) :
    wsk key kbk str sbk cand cbk = wska key kbk str sbk cand cbk [] [] [] [] := rfl


@[simp] theorem wsk_key (key kbk str sbk cand cbk v : List WSym) :
    Function.update (wsk key kbk str sbk cand cbk) WStk.key v
      = wsk v kbk str sbk cand cbk := by
  rw [wsk_eq, wsk_eq, wska_key]

@[simp] theorem wsk_kbk (key kbk str sbk cand cbk v : List WSym) :
    Function.update (wsk key kbk str sbk cand cbk) WStk.kbk v
      = wsk key v str sbk cand cbk := by
  rw [wsk_eq, wsk_eq, wska_kbk]

@[simp] theorem wsk_str (key kbk str sbk cand cbk v : List WSym) :
    Function.update (wsk key kbk str sbk cand cbk) WStk.str v
      = wsk key kbk v sbk cand cbk := by
  rw [wsk_eq, wsk_eq, wska_str]

@[simp] theorem wsk_sbk (key kbk str sbk cand cbk v : List WSym) :
    Function.update (wsk key kbk str sbk cand cbk) WStk.sbk v
      = wsk key kbk str v cand cbk := by
  rw [wsk_eq, wsk_eq, wska_sbk]

@[simp] theorem wsk_cand (key kbk str sbk cand cbk v : List WSym) :
    Function.update (wsk key kbk str sbk cand cbk) WStk.cand v
      = wsk key kbk str sbk v cbk := by
  rw [wsk_eq, wsk_eq, wska_cand]

@[simp] theorem wsk_cbk (key kbk str sbk cand cbk v : List WSym) :
    Function.update (wsk key kbk str sbk cand cbk) WStk.cbk v
      = wsk key kbk str sbk cand v := by
  rw [wsk_eq, wsk_eq, wska_cbk]

@[simp] theorem wsk_at_key (key kbk str sbk cand cbk : List WSym) :
    wsk key kbk str sbk cand cbk WStk.key = key := rfl

@[simp] theorem wsk_at_kbk (key kbk str sbk cand cbk : List WSym) :
    wsk key kbk str sbk cand cbk WStk.kbk = kbk := rfl

@[simp] theorem wsk_at_str (key kbk str sbk cand cbk : List WSym) :
    wsk key kbk str sbk cand cbk WStk.str = str := rfl

@[simp] theorem wsk_at_sbk (key kbk str sbk cand cbk : List WSym) :
    wsk key kbk str sbk cand cbk WStk.sbk = sbk := rfl

@[simp] theorem wsk_at_cand (key kbk str sbk cand cbk : List WSym) :
    wsk key kbk str sbk cand cbk WStk.cand = cand := rfl

@[simp] theorem wsk_at_cbk (key kbk str sbk cand cbk : List WSym) :
    wsk key kbk str sbk cand cbk WStk.cbk = cbk := rfl

/-! ## The transitions

One transition is one label-to-label move, and a `TM2.Stmt` may pop one stack and push onto two
others on the way — so comparing two stacks' heads costs **one** transition. -/

theorem step_xfer_nil {src dst : WStk} {self cont L : WLbl} {upd : WSt → WSt}
    (hL : wProgram L = xfer src dst self cont upd) (w : WSt) (s : WStk → List WSym)
    (h : s src = []) :
    TM2.step wProgram (wcfg L w s) = some (wcfg cont (upd { w with sym := none }) s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, xfer]
  simp only [TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_xfer_cons {src dst : WStk} {self cont L : WLbl} {upd : WSt → WSt}
    (hL : wProgram L = xfer src dst self cont upd) (hne : src ≠ dst) (w : WSt)
    (s : WStk → List WSym) (x : WSym) (xs : List WSym) (h : s src = x :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg self { w with sym := some x }
          (Function.update (Function.update s src xs) dst (x :: s dst))) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, xfer]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rw [Function.update_of_ne (Ne.symm hne)]
  rfl

theorem step_xfer2_nil {src d1 d2 : WStk} {self cont L : WLbl} {upd : WSt → WSt}
    (hL : wProgram L = xfer2 src d1 d2 self cont upd) (w : WSt) (s : WStk → List WSym)
    (h : s src = []) :
    TM2.step wProgram (wcfg L w s) = some (wcfg cont (upd { w with sym := none }) s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, xfer2]
  simp only [TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_xfer2_cons {src d1 d2 : WStk} {self cont L : WLbl} {upd : WSt → WSt}
    (hL : wProgram L = xfer2 src d1 d2 self cont upd) (h1 : src ≠ d1) (h2 : src ≠ d2)
    (h12 : d1 ≠ d2) (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s src = x :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg self { w with sym := some x }
          (Function.update (Function.update (Function.update s src xs) d1 (x :: s d1)) d2
            (x :: s d2))) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, xfer2]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rw [Function.update_of_ne (Ne.symm h12), Function.update_of_ne (Ne.symm h2),
    Function.update_of_ne (Ne.symm h1)]
  rfl

theorem step_drain_nil {src : WStk} {self cont L : WLbl}
    (hL : wProgram L = drain src self cont) (w : WSt) (s : WStk → List WSym)
    (h : s src = []) :
    TM2.step wProgram (wcfg L w s) = some (wcfg cont { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, drain]
  simp only [TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_drain_cons {src : WStk} {self cont L : WLbl}
    (hL : wProgram L = drain src self cont) (w : WSt) (s : WStk → List WSym) (x : WSym)
    (xs : List WSym) (h : s src = x :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg self { w with sym := some x } (Function.update s src xs)) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, drain]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rfl

/-! ## The reusable loops

`xfer` moves a whole stack onto another, reversing it; `drain` drops one. Each symbol is one
transition, and one more ends the loop — so the two stacks that back the key and the store cost
exactly what they hold. -/

theorem xfer_run {src dst : WStk} {self cont : WLbl} {upd : WSt → WSt}
    (hL : wProgram self = xfer src dst self cont upd) (hne : src ≠ dst) :
    ∀ (xs : List WSym) (w : WSt) (s : WStk → List WSym), s src = xs →
      RunsTo wProgram (xs.length + 1) (wcfg self w s)
        (wcfg cont (upd { w with sym := none })
          (Function.update (Function.update s src []) dst (xs.reverse ++ s dst))) := by
  intro xs
  induction xs with
  | nil =>
    intro w s hs
    rw [List.length_nil, List.reverse_nil, List.nil_append, upd_self hs, upd_id]
    exact RunsTo.one (step_xfer_nil hL w s hs)
  | cons x xs ih =>
    intro w s hs
    have h1 := step_xfer_cons hL hne w s x xs hs
    have hs' : (Function.update (Function.update s src xs) dst (x :: s dst)) src = xs := by
      rw [Function.update_of_ne hne, Function.update_self]
    have h2 := ih { w with sym := some x }
      (Function.update (Function.update s src xs) dst (x :: s dst)) hs'
    have hd : (Function.update (Function.update s src xs) dst (x :: s dst)) dst
        = x :: s dst := Function.update_self ..
    rw [hd] at h2
    have heq : Function.update
        (Function.update (Function.update (Function.update s src xs) dst (x :: s dst)) src [])
          dst (xs.reverse ++ (x :: s dst))
        = Function.update (Function.update s src []) dst ((x :: xs).reverse ++ s dst) := by
      funext y
      by_cases hy1 : y = dst
      · subst hy1
        simp [List.reverse_cons]
      · by_cases hy2 : y = src
        · subst hy2
          simp [hy1]
        · simp [hy1, hy2]
    rw [heq] at h2
    have := RunsTo.trans (RunsTo.one h1) h2
    rw [List.length_cons]
    exact (by omega : 1 + (xs.length + 1) = xs.length + 1 + 1) ▸ this

theorem drain_run {src : WStk} {self cont : WLbl} (hL : wProgram self = drain src self cont) :
    ∀ (xs : List WSym) (w : WSt) (s : WStk → List WSym), s src = xs →
      RunsTo wProgram (xs.length + 1) (wcfg self w s)
        (wcfg cont { sym := none, eq := w.eq, hit := w.hit } (Function.update s src [])) := by
  intro xs
  induction xs with
  | nil =>
    intro w s hs
    rw [List.length_nil, upd_self hs]
    exact RunsTo.one (step_drain_nil hL w s hs)
  | cons x xs ih =>
    intro w s hs
    have h1 := step_drain_cons hL w s x xs hs
    have hs' : (Function.update s src xs) src = xs := Function.update_self ..
    have h2 := ih { w with sym := some x } (Function.update s src xs) hs'
    rw [Function.update_idem] at h2
    have := RunsTo.trans (RunsTo.one h1) h2
    rw [List.length_cons]
    exact (by omega : 1 + (xs.length + 1) = xs.length + 1 + 1) ▸ this

theorem xfer2_run {src d1 d2 : WStk} {self cont : WLbl} {upd : WSt → WSt}
    (hL : wProgram self = xfer2 src d1 d2 self cont upd) (h1 : src ≠ d1) (h2 : src ≠ d2)
    (h12 : d1 ≠ d2) :
    ∀ (xs : List WSym) (w : WSt) (s : WStk → List WSym), s src = xs →
      RunsTo wProgram (xs.length + 1) (wcfg self w s)
        (wcfg cont (upd { w with sym := none })
          (Function.update (Function.update (Function.update s src []) d1
            (xs.reverse ++ s d1)) d2 (xs.reverse ++ s d2))) := by
  intro xs
  induction xs with
  | nil =>
    intro w s hs
    rw [List.length_nil, List.reverse_nil, List.nil_append, List.nil_append, upd_self hs,
      upd_id, upd_id]
    exact RunsTo.one (step_xfer2_nil hL w s hs)
  | cons x xs ih =>
    intro w s hs
    have h1' := step_xfer2_cons hL h1 h2 h12 w s x xs hs
    set s' := Function.update (Function.update (Function.update s src xs) d1 (x :: s d1)) d2
      (x :: s d2) with hs'def
    have hsrc' : s' src = xs := by
      rw [hs'def, Function.update_of_ne h2, Function.update_of_ne h1, Function.update_self]
    have hd1' : s' d1 = x :: s d1 := by
      rw [hs'def, Function.update_of_ne h12, Function.update_self]
    have hd2' : s' d2 = x :: s d2 := by rw [hs'def, Function.update_self]
    have h2' := ih { w with sym := some x } s' hsrc'
    rw [hd1', hd2'] at h2'
    have heq : Function.update (Function.update (Function.update s' src []) d1
          (xs.reverse ++ (x :: s d1))) d2 (xs.reverse ++ (x :: s d2))
        = Function.update (Function.update (Function.update s src []) d1
          ((x :: xs).reverse ++ s d1)) d2 ((x :: xs).reverse ++ s d2) := by
      funext y
      by_cases hy2 : y = d2
      · subst hy2
        simp [List.reverse_cons]
      · by_cases hy1 : y = d1
        · subst hy1
          simp [hy2, List.reverse_cons, hs'def]
        · by_cases hy0 : y = src
          · subst hy0
            simp [hy1, hy2, hs'def]
          · simp [hy0, hy1, hy2, hs'def]
    rw [heq] at h2'
    have := RunsTo.trans (RunsTo.one h1') h2'
    rw [List.length_cons]
    exact (by omega : 1 + (xs.length + 1) = xs.length + 1 + 1) ▸ this

/-! ## The scan's transitions -/

theorem step_cmp_nil (w : WSt) (kb st sb cd cb : List WSym) :
    TM2.step wProgram (wcfg .cmp w (wsk [] kb st sb cd cb))
      = some (wcfg .kend { w with sym := none } (wsk [] kb st sb cd cb)) := by
  show some (TM2.stepAux (wProgram .cmp) w (wsk [] kb st sb cd cb)) = _
  simp only [wProgram, TM2.stepAux, wsk_at_key, List.head?_nil, List.tail_nil, wsk_key]
  rfl

theorem step_cmp_cons (w : WSt) (x : WSym) (ks kb st sb cd cb : List WSym) :
    TM2.step wProgram (wcfg .cmp w (wsk (x :: ks) kb st sb cd cb))
      = some (wcfg .srd { w with sym := some x } (wsk ks (x :: kb) st sb cd cb)) := by
  show some (TM2.stepAux (wProgram .cmp) w (wsk (x :: ks) kb st sb cd cb)) = _
  simp only [wProgram, TM2.stepAux, wsk_at_key, wsk_at_kbk, List.head?_cons, List.tail_cons,
    wsk_key, wsk_kbk]
  rfl

theorem step_srd_nil (w : WSt) (ks kb sb cd cb : List WSym) :
    TM2.step wProgram (wcfg .srd w (wsk ks kb [] sb cd cb))
      = some (wcfg .fkey { w with sym := none } (wsk ks kb [] sb cd cb)) := by
  show some (TM2.stepAux (wProgram .srd) w (wsk ks kb [] sb cd cb)) = _
  simp only [wProgram, TM2.stepAux, srdUpd, wsk_at_str, List.head?_nil, List.tail_nil, wsk_str]
  rfl

theorem step_srd_sep (w : WSt) (ks kb st sb cd cb : List WSym) :
    TM2.step wProgram (wcfg .srd w (wsk ks kb (WSym.sep :: st) sb cd cb))
      = some (wcfg .nkey ⟨some .sep, false, w.hit⟩ (wsk ks kb st (WSym.sep :: sb) cd cb)) := by
  show some (TM2.stepAux (wProgram .srd) w (wsk ks kb (WSym.sep :: st) sb cd cb)) = _
  simp only [wProgram, TM2.stepAux, srdUpd, wsk_at_str, wsk_at_sbk, List.head?_cons,
    List.tail_cons, wsk_str, wsk_sbk]
  rfl

theorem step_srd_tok (w : WSt) (t : Tok) (ks kb st sb cd cb : List WSym) :
    TM2.step wProgram (wcfg .srd w (wsk ks kb (WSym.tok t :: st) sb cd cb))
      = some (wcfg .cmp ⟨some (.tok t), w.eq && (w.sym == some (.tok t)), w.hit⟩
          (wsk ks kb st (WSym.tok t :: sb) cd cb)) := by
  show some (TM2.stepAux (wProgram .srd) w (wsk ks kb (WSym.tok t :: st) sb cd cb)) = _
  simp only [wProgram, TM2.stepAux, srdUpd, wsk_at_str, wsk_at_sbk, List.head?_cons,
    List.tail_cons, wsk_str, wsk_sbk]
  rfl

theorem step_kend_nil (w : WSt) (ks kb sb cd cb : List WSym) :
    TM2.step wProgram (wcfg .kend w (wsk ks kb [] sb cd cb))
      = some (wcfg .fkey { w with sym := none } (wsk ks kb [] sb cd cb)) := by
  show some (TM2.stepAux (wProgram .kend) w (wsk ks kb [] sb cd cb)) = _
  simp only [wProgram, TM2.stepAux, kendUpd, wsk_at_str, List.head?_nil, List.tail_nil, wsk_str]
  rfl

theorem step_kend_sep (w : WSt) (ks kb st sb cd cb : List WSym) :
    TM2.step wProgram (wcfg .kend w (wsk ks kb (WSym.sep :: st) sb cd cb))
      = some (wcfg (if w.eq then .fkey else .nkey) ⟨some .sep, w.eq, w.hit || w.eq⟩
          (wsk ks kb st (WSym.sep :: sb) cd cb)) := by
  show some (TM2.stepAux (wProgram .kend) w (wsk ks kb (WSym.sep :: st) sb cd cb)) = _
  simp only [wProgram, TM2.stepAux, kendUpd, wsk_at_str, wsk_at_sbk, List.head?_cons,
    List.tail_cons, wsk_str, wsk_sbk]
  cases hw : w.eq <;> simp [wcfg]

theorem step_kend_tok (w : WSt) (t : Tok) (ks kb st sb cd cb : List WSym) :
    TM2.step wProgram (wcfg .kend w (wsk ks kb (WSym.tok t :: st) sb cd cb))
      = some (wcfg .skip ⟨some (.tok t), false, w.hit⟩
          (wsk ks kb st (WSym.tok t :: sb) cd cb)) := by
  show some (TM2.stepAux (wProgram .kend) w (wsk ks kb (WSym.tok t :: st) sb cd cb)) = _
  simp only [wProgram, TM2.stepAux, kendUpd, wsk_at_str, wsk_at_sbk, List.head?_cons,
    List.tail_cons, wsk_str, wsk_sbk]
  rfl

theorem step_skip_sep (w : WSt) (ks kb st sb cd cb : List WSym) :
    TM2.step wProgram (wcfg .skip w (wsk ks kb (WSym.sep :: st) sb cd cb))
      = some (wcfg .nkey ⟨some .sep, false, w.hit⟩ (wsk ks kb st (WSym.sep :: sb) cd cb)) := by
  show some (TM2.stepAux (wProgram .skip) w (wsk ks kb (WSym.sep :: st) sb cd cb)) = _
  simp only [wProgram, TM2.stepAux, skipUpd, wsk_at_str, wsk_at_sbk, List.head?_cons,
    List.tail_cons, wsk_str, wsk_sbk]
  rfl

theorem step_skip_tok (w : WSt) (t : Tok) (ks kb st sb cd cb : List WSym) :
    TM2.step wProgram (wcfg .skip w (wsk ks kb (WSym.tok t :: st) sb cd cb))
      = some (wcfg .skip ⟨some (.tok t), false, w.hit⟩
          (wsk ks kb st (WSym.tok t :: sb) cd cb)) := by
  show some (TM2.stepAux (wProgram .skip) w (wsk ks kb (WSym.tok t :: st) sb cd cb)) = _
  simp only [wProgram, TM2.stepAux, skipUpd, wsk_at_str, wsk_at_sbk, List.head?_cons,
    List.tail_cons, wsk_str, wsk_sbk]
  rfl

theorem step_ans_hit (w : WSt) (s : WStk → List WSym) (h : w.hit = true) :
    TM2.step wProgram (wcfg .ans w s) = some (wcfg .loop w s) := by
  show some (TM2.stepAux (wProgram .ans) w s) = _
  simp only [wProgram, TM2.stepAux, h]
  rfl

theorem step_ans_miss (w : WSt) (s : WStk → List WSym) (h : w.hit = false) :
    TM2.step wProgram (wcfg .ans w s) = some (wcfg .sep0 w s) := by
  show some (TM2.stepAux (wProgram .ans) w s) = _
  simp only [wProgram, TM2.stepAux, h]
  rfl

theorem step_sep0 (w : WSt) (ks kb st sb cd cb : List WSym) :
    TM2.step wProgram (wcfg .sep0 w (wsk ks kb st sb cd cb))
      = some (wcfg .mv1 w (wsk ks kb (WSym.sep :: st) sb cd cb)) := by
  show some (TM2.stepAux (wProgram .sep0) w (wsk ks kb st sb cd cb)) = _
  simp only [wProgram, TM2.stepAux, wsk_at_str, wsk_str]
  rfl

theorem step_next_nil (w : WSt) (ks kb st sb cb : List WSym) :
    TM2.step wProgram (wcfg .next w (wsk ks kb st sb [] cb))
      = some (wcfg .over { w with sym := none } (wsk ks kb st sb [] cb)) := by
  show some (TM2.stepAux (wProgram .next) w (wsk ks kb st sb [] cb)) = _
  simp only [wProgram, TM2.stepAux, scanRecS, wsk_at_cand, List.head?_nil, List.tail_nil,
    wsk_cand]
  rfl

/-- **The candidate loop's other stop**: a store separator, consumed, leaving a fold's
remaining sequence. -/
theorem step_next_ssep (w : WSt) (ks kb st sb cd cb : List WSym) :
    TM2.step wProgram (wcfg .next w (wsk ks kb st sb (WSym.ssep :: cd) cb))
      = some (wcfg .over { w with sym := some .ssep } (wsk ks kb st sb cd cb)) := by
  show some (TM2.stepAux (wProgram .next) w (wsk ks kb st sb (WSym.ssep :: cd) cb)) = _
  simp only [wProgram, TM2.stepAux, scanRecS, wsk_at_cand, List.head?_cons, List.tail_cons,
    wsk_cand]
  rfl

theorem step_next_sep (w : WSt) (ks kb st sb cd cb : List WSym) :
    TM2.step wProgram (wcfg .next w (wsk ks kb st sb (WSym.sep :: cd) cb))
      = some (wcfg .cp2 { w with sym := some .sep } (wsk ks kb st sb cd cb)) := by
  show some (TM2.stepAux (wProgram .next) w (wsk ks kb st sb (WSym.sep :: cd) cb)) = _
  simp only [wProgram, TM2.stepAux, scanRecS, wsk_at_cand, List.head?_cons, List.tail_cons,
    wsk_cand]
  rfl

theorem step_next_tok (w : WSt) (t : Tok) (ks kb st sb cd cb : List WSym) :
    TM2.step wProgram (wcfg .next w (wsk ks kb st sb (WSym.tok t :: cd) cb))
      = some (wcfg .next { w with sym := some (.tok t) }
          (wsk ks kb st sb cd (WSym.tok t :: cb))) := by
  show some (TM2.stepAux (wProgram .next) w (wsk ks kb st sb (WSym.tok t :: cd) cb)) = _
  simp only [wProgram, TM2.stepAux, scanRecS, wsk_at_cand, wsk_at_cbk, List.head?_cons,
    List.tail_cons, wsk_cand, wsk_cbk]
  rfl

/-! ## One record, compared against the key

The lockstep: one pair of symbols per two transitions, with the record's separator deciding
whether the record ended where the key did. `lock_run` is the comparison up to that separator —
the key split into what it consumed and what is left, which is all the restoration needs — and
`rec_run` adds the restoration, so a record that is **not** the key returns the machine to
exactly the configuration it was in one record earlier. -/

/-- Where a record's comparison ends: at the finish when it matched, at the key's restoration
otherwise. -/
def cmpEnd : Bool → WLbl
  | true => .fkey
  | false => .nkey

/-- The rest of a record that is already known not to be the key. -/
theorem skip_run (ks kc rest cd cb : List WSym) (hit : Bool) :
    ∀ (ts : List Tok) (rc : List WSym) (sym : Option WSym),
      RunsTo wProgram (ts.length + 1)
        (wcfg .skip ⟨sym, false, hit⟩
          (wsk ks kc (ts.map WSym.tok ++ WSym.sep :: rest) rc cd cb))
        (wcfg .nkey ⟨some .sep, false, hit⟩
          (wsk ks kc rest (WSym.sep :: (ts.map WSym.tok).reverse ++ rc) cd cb)) := by
  intro ts
  induction ts with
  | nil =>
    intro rc sym
    have h := RunsTo.one (step_skip_sep ⟨sym, false, hit⟩ ks kc rest rc cd cb)
    simpa using h
  | cons t ts ih =>
    intro rc sym
    have h1 := step_skip_tok ⟨sym, false, hit⟩ t ks kc (ts.map WSym.tok ++ WSym.sep :: rest)
      rc cd cb
    have h2 := ih (WSym.tok t :: rc) (some (.tok t))
    have hchain := RunsTo.trans (RunsTo.one h1) h2
    have hsb : WSym.sep :: (ts.map WSym.tok).reverse ++ (WSym.tok t :: rc)
        = WSym.sep :: ((t :: ts).map WSym.tok).reverse ++ rc := by
      simp only [List.map_cons, List.reverse_cons, List.cons_append, List.append_assoc,
        List.nil_append]
    rw [hsb] at hchain
    rw [show (t :: ts).length + 1 = 1 + (ts.length + 1) from by
      simp only [List.length_cons]; omega]
    simpa only [List.map_cons, List.cons_append] using hchain

/-- **The lockstep.** The key's symbols against one record's, two transitions a pair, ending
when the record's separator is reached: at the finish if every symbol agreed and the key ended
there, otherwise at the key's restoration. The key is left split as `p ++ q`, which is all the
restoration needs. -/
theorem lock_run (cd cb : List WSym) (hit : Bool) :
    ∀ (r k : List Tok) (kc rc rest : List WSym) (eqf : Bool) (sym : Option WSym),
      ∃ (j : Nat) (p q : List WSym), j ≤ 2 * r.length + 2 * k.length + 2 ∧
        p ++ q = keySyms k ∧
        RunsTo wProgram j
          (wcfg .cmp ⟨sym, eqf, hit⟩ (wsk (keySyms k) kc (recSyms r ++ rest) rc cd cb))
          (wcfg (cmpEnd (eqf && decide (r = k)))
            ⟨some .sep, eqf && decide (r = k), hit || (eqf && decide (r = k))⟩
            (wsk q (p.reverse ++ kc) rest ((recSyms r).reverse ++ rc) cd cb)) := by
  intro r
  induction r with
  | nil =>
    intro k kc rc rest eqf sym
    cases k with
    | nil =>
      refine ⟨2, [], [], by omega, rfl, ?_⟩
      have h1 := step_cmp_nil ⟨sym, eqf, hit⟩ kc (WSym.sep :: rest) rc cd cb
      have h2 := step_kend_sep ⟨none, eqf, hit⟩ [] kc rest rc cd cb
      have hrun := RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)
      simp only [keySyms, List.map_nil, recSyms, List.nil_append, List.reverse_cons,
        List.reverse_nil, cmpEnd, decide_true, Bool.and_true] at hrun ⊢
      cases heq : eqf with
      | false => simpa [heq] using hrun
      | true => simpa [heq] using hrun
    | cons a k =>
      refine ⟨2, [WSym.tok a], keySyms k, by
        simp only [List.length_nil, List.length_cons]; omega, rfl, ?_⟩
      have h1 := step_cmp_cons ⟨sym, eqf, hit⟩ (WSym.tok a) (keySyms k) kc
        (WSym.sep :: rest) rc cd cb
      have h2 := step_srd_sep ⟨some (.tok a), eqf, hit⟩ (keySyms k) (WSym.tok a :: kc) rest
        rc cd cb
      have hrun := RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)
      simp only [keySyms, List.map_cons, recSyms, List.map_nil, List.nil_append,
        List.reverse_singleton, cmpEnd] at hrun ⊢
      simpa using hrun
  | cons b r ih =>
    intro k kc rc rest eqf sym
    cases k with
    | nil =>
      have hb1 : 2 + (r.length + 1)
          ≤ 2 * (b :: r).length + 2 * ([] : List Tok).length + 2 := by
        simp only [List.length_nil, List.length_cons]
        omega
      have hb2 : ([] : List WSym) ++ [] = keySyms ([] : List Tok) := by
        simp only [keySyms, List.map_nil, List.append_nil]
      refine ⟨2 + (r.length + 1), [], [], hb1, hb2, ?_⟩
      have h1 := step_cmp_nil ⟨sym, eqf, hit⟩ kc
        (recSyms (b :: r) ++ rest) rc cd cb
      have hstr : recSyms (b :: r) ++ rest
          = WSym.tok b :: (r.map WSym.tok ++ WSym.sep :: rest) := by
        simp only [recSyms, List.map_cons, List.cons_append, List.append_assoc,
          List.nil_append]
      rw [hstr] at h1
      have h2 := step_kend_tok ⟨none, eqf, hit⟩ b [] kc
        (r.map WSym.tok ++ WSym.sep :: rest) rc cd cb
      have h3 := skip_run (keySyms ([] : List Tok)) kc rest cd cb hit r
        (WSym.tok b :: rc) (some (.tok b))
      have hchain := RunsTo.trans (RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)) h3
      have hsb : WSym.sep :: (r.map WSym.tok).reverse ++ (WSym.tok b :: rc)
          = (recSyms (b :: r)).reverse ++ rc := by
        simp only [recSyms, List.map_cons, List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.cons_append,
          List.append_assoc]
      simp only [keySyms, List.map_nil] at hchain
      rw [hsb] at hchain
      rw [show (2 : Nat) + (r.length + 1) = 1 + 1 + (r.length + 1) from by omega, hstr]
      simp only [cmpEnd, keySyms, List.map_nil, List.reverse_nil, List.nil_append,
        reduceCtorEq, decide_false,
        Bool.and_false, Bool.or_false]
      exact hchain
    | cons a k =>
      obtain ⟨j, p, q, hj, hpq, hrun⟩ := ih k (WSym.tok a :: kc) (WSym.tok b :: rc) rest
        (eqf && (some (WSym.tok a) == some (WSym.tok b))) (some (.tok b))
      refine ⟨2 + j, WSym.tok a :: p, q, by
        simp only [List.length_cons]; omega, by
        simp only [List.cons_append, hpq, keySyms, List.map_cons], ?_⟩
      have h1 := step_cmp_cons ⟨sym, eqf, hit⟩ (WSym.tok a) (keySyms k) kc
        (recSyms (b :: r) ++ rest) rc cd cb
      have hstr : recSyms (b :: r) ++ rest = WSym.tok b :: (recSyms r ++ rest) := by
        simp only [recSyms, List.map_cons, List.cons_append]
      rw [hstr] at h1
      have h2 := step_srd_tok ⟨some (.tok a), eqf, hit⟩ b (keySyms k) (WSym.tok a :: kc)
        (recSyms r ++ rest) rc cd cb
      have hchain := RunsTo.trans (RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)) hrun
      have hbeq : ((some (WSym.tok a) == some (WSym.tok b))) = ((decide (a = b))) := by
        by_cases hab : a = b
        · subst hab
          simp
        · have hne : ¬ (some (WSym.tok a) = some (WSym.tok b)) := by
            intro hc
            simp only [Option.some.injEq, WSym.tok.injEq] at hc
            exact hab hc
          simp only [beq_eq_false_iff_ne, ne_eq, hne, not_false_eq_true, decide_false,
            hab]
      have hcons : ((decide (b :: r = a :: k))) = ((decide (a = b) && decide (r = k))) := by
        by_cases hab : a = b
        · subst hab
          by_cases hrk : r = k
          · subst hrk
            simp
          · simp [hrk]
        · have h' : ¬ (b :: r = a :: k) := by
            intro hc
            exact hab (List.head_eq_of_cons_eq hc).symm
          simp [hab, h']
      have hcond : ((eqf && (some (WSym.tok a) == some (WSym.tok b))) && decide (r = k))
          = ((eqf && decide (b :: r = a :: k))) := by
        rw [hbeq, hcons, Bool.and_assoc]
      have hsb : (recSyms r).reverse ++ (WSym.tok b :: rc)
          = (recSyms (b :: r)).reverse ++ rc := by
        simp only [recSyms, List.map_cons, List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.cons_append, List.append_assoc,
]
      have hkb : (p.reverse ++ (WSym.tok a :: kc)) = ((WSym.tok a :: p).reverse ++ kc) := by
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [hcond, hsb, hkb] at hchain
      rw [show (2 : Nat) + j = 1 + 1 + j from by omega, hstr]
      simp only [keySyms, List.map_cons] at hchain ⊢
      exact hchain

/-- **One record of the store that is not the key**: the record is moved aside, the key is put
back whole, and the machine is at the next record's comparison — exactly the configuration it
was in one record earlier. -/
theorem rec_miss (cd cb : List WSym) (r k : List Tok) (rest rc : List WSym) (hit : Bool)
    (hrk : r ≠ k) :
    ∃ (j : Nat), j ≤ recCost r.length k.length ∧
      RunsTo wProgram j
        (wcfg .cmp ⟨none, true, hit⟩ (wsk (keySyms k) [] (recSyms r ++ rest) rc cd cb))
        (wcfg .cmp ⟨none, true, hit⟩
          (wsk (keySyms k) [] rest ((recSyms r).reverse ++ rc) cd cb)) := by
  obtain ⟨j, p, q, hj, hpq, hrun⟩ := lock_run cd cb hit r k [] rc rest true none
  simp only [hrk, decide_false, Bool.and_false, cmpEnd, Bool.or_false,
    List.append_nil] at hrun
  have hnk := xfer_run (src := WStk.kbk) (dst := WStk.key) (self := WLbl.nkey)
    (cont := WLbl.cmp) (upd := fun w => ⟨none, true, w.hit⟩) rfl (by decide)
    p.reverse ⟨some .sep, false, hit⟩
    (wsk q p.reverse rest ((recSyms r).reverse ++ rc) cd cb) rfl
  simp only [wsk_at_key, wsk_kbk, wsk_key, List.reverse_reverse] at hnk
  rw [hpq] at hnk
  refine ⟨j + (p.reverse.length + 1), ?_, RunsTo.trans hrun hnk⟩
  have hple : p.length ≤ (keySyms k).length := by
    rw [← hpq, List.length_append]
    omega
  have hk : (keySyms k).length = k.length := by
    simp only [keySyms, List.length_map]
  rw [List.length_reverse, recCost]
  omega

/-- **The key's own record**: the scan stops, with the key split into what the finish will put
back and the rest of the store untouched. -/
theorem rec_hit (cd cb : List WSym) (k : List Tok) (rest rc : List WSym) (hit : Bool) :
    ∃ (j : Nat) (p q : List WSym), j ≤ recCost k.length k.length ∧ p ++ q = keySyms k ∧
      RunsTo wProgram j
        (wcfg .cmp ⟨none, true, hit⟩ (wsk (keySyms k) [] (recSyms k ++ rest) rc cd cb))
        (wcfg .fkey ⟨some .sep, true, true⟩
          (wsk q p.reverse rest ((recSyms k).reverse ++ rc) cd cb)) := by
  obtain ⟨j, p, q, hj, hpq, hrun⟩ := lock_run cd cb hit k k [] rc rest true none
  refine ⟨j, p, q, by rw [recCost]; omega, hpq, ?_⟩
  simp only [decide_true, Bool.and_true, cmpEnd, Bool.or_true,
    List.append_nil] at hrun
  exact hrun

/-! ## The store, scanned

One record at a time, with a record that is not the key leaving the machine one record further
along and nothing else changed. -/

theorem storeSyms_cons (r : List Tok) (rs : List (List Tok)) :
    storeSyms (r :: rs) = recSyms r ++ storeSyms rs := by
  simp only [storeSyms, List.flatMap_cons]

theorem recSyms_length (r : List Tok) : (recSyms r).length = r.length + 1 := by
  simp only [recSyms, List.length_append, List.length_map, List.length_singleton]

theorem keySyms_length (r : List Tok) : (keySyms r).length = r.length := by
  simp only [keySyms, List.length_map]

/-- **The scan.** Either the key's record is found — and the scan stops there, with the rest of
the store untouched — or the store runs out; in both cases the state's `hit` is the key's
membership, the key is split into what the finish will put back, and the scanned part of the
store is on the backup stack, reversed. -/
theorem scan_run (k : List Tok) (cd cb : List WSym) :
    ∀ (rs : List (List Tok)) (sb : List WSym) (hit : Bool),
      ∃ (j : Nat) (p q sc un : List WSym) (e : Bool) (sy : Option WSym),
        j ≤ 3 * (storeSyms rs).length + rs.length * (3 * k.length + 5) + 2 ∧
        p ++ q = keySyms k ∧ sc ++ un = storeSyms rs ∧
        RunsTo wProgram j
          (wcfg .cmp ⟨none, true, hit⟩ (wsk (keySyms k) [] (storeSyms rs) sb cd cb))
          (wcfg .fkey ⟨sy, e, hit || decide (k ∈ rs)⟩
            (wsk q p.reverse un (sc.reverse ++ sb) cd cb)) := by
  intro rs
  induction rs with
  | nil =>
    intro sb hit
    cases k with
    | nil =>
      refine ⟨2, [], [], [], [], true, none, by omega, rfl, rfl, ?_⟩
      have h1 := step_cmp_nil ⟨none, true, hit⟩ [] [] sb cd cb
      have h2 := step_srd_nil ⟨none, true, hit⟩ [] [] sb cd cb
      have h2' := step_kend_nil ⟨none, true, hit⟩ [] [] sb cd cb
      simp only [storeSyms, List.flatMap_nil, keySyms, List.map_nil, List.reverse_nil,
        List.nil_append, List.not_mem_nil, decide_false, Bool.or_false]
      exact RunsTo.trans (RunsTo.one h1) (RunsTo.one h2')
    | cons a k' =>
      refine ⟨2, [WSym.tok a], keySyms k', [], [], true, none, by omega, rfl, rfl, ?_⟩
      have h1 := step_cmp_cons ⟨none, true, hit⟩ (WSym.tok a) (keySyms k') [] [] sb cd cb
      have h2 := step_srd_nil ⟨some (.tok a), true, hit⟩ (keySyms k') [WSym.tok a] sb cd cb
      simp only [storeSyms, List.flatMap_nil, keySyms, List.map_cons, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.not_mem_nil, decide_false, Bool.or_false]
      exact RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)
  | cons r rs ih =>
    intro sb hit
    by_cases hrk : r = k
    · subst hrk
      obtain ⟨j, p, q, hj, hpq, hrun⟩ := rec_hit cd cb r (storeSyms rs) sb hit
      refine ⟨j, p, q, recSyms r, storeSyms rs, true, some .sep, ?_, hpq, ?_, ?_⟩
      · rw [recCost] at hj
        have h1 : (storeSyms (r :: rs)).length
            = r.length + 1 + (storeSyms rs).length := by
          rw [storeSyms_cons, List.length_append, recSyms_length]
        have hprod : 3 * r.length + 5 ≤ (rs.length + 1) * (3 * r.length + 5) :=
          Nat.le_mul_of_pos_left _ (by omega)
        simp only [List.length_cons]
        omega
      · rw [storeSyms_cons]
      · rw [storeSyms_cons]
        simp only [List.mem_cons, true_or, decide_true, Bool.or_true]
        exact hrun
    · obtain ⟨j1, hj1, hrun1⟩ := rec_miss cd cb r k (storeSyms rs) sb hit hrk
      obtain ⟨j2, p, q, sc, un, e, sy, hj2, hpq, hsc, hrun2⟩ :=
        ih ((recSyms r).reverse ++ sb) hit
      refine ⟨j1 + j2, p, q, recSyms r ++ sc, un, e, sy, ?_, hpq, ?_, ?_⟩
      · rw [recCost] at hj1
        have h1 : (storeSyms (r :: rs)).length
            = r.length + 1 + (storeSyms rs).length := by
          rw [storeSyms_cons, List.length_append, recSyms_length]
        have h3 : rs.length * (3 * k.length + 5) + (3 * k.length + 5)
            = (rs.length + 1) * (3 * k.length + 5) := (Nat.succ_mul ..).symm
        simp only [List.length_cons]
        omega
      · rw [storeSyms_cons, List.append_assoc, hsc]
      · have hmem : (k ∈ r :: rs) ↔ (k ∈ rs) := by
          simp only [List.mem_cons, or_iff_right_iff_imp]
          intro h
          exact absurd h.symm hrk
        rw [storeSyms_cons]
        simp only [decide_eq_decide.2 hmem]
        have hsbk : sc.reverse ++ ((recSyms r).reverse ++ sb)
            = (recSyms r ++ sc).reverse ++ sb := by
          rw [List.reverse_append, List.append_assoc]
        rw [← hsbk]
        exact RunsTo.trans hrun1 hrun2

/-! ## The lookup and the append

`find_run` is the verified lookup: the answer is the key's membership and the store and the key
come back **exactly** as they were. `insert_run` adds the append, and the store it leaves is
`insertRec`'s — the table the next operation reads. -/

/-- **The lookup.** The answer is the key's membership, and the store and the key come back
exactly as they were — so a lookup composes with whatever reads the table next. -/
theorem find_run (r : List Tok) (rs : List (List Tok)) (cd cb : List WSym) :
    ∃ (j : Nat) (e : Bool) (sy : Option WSym),
      j ≤ findBound (storeSyms rs).length r.length rs.length ∧
      RunsTo wProgram j
        (wcfg .cmp wStart (wsk (keySyms r) [] (storeSyms rs) [] cd cb))
        (wcfg .ans ⟨sy, e, decide (r ∈ rs)⟩ (wsk (keySyms r) [] (storeSyms rs) [] cd cb)) := by
  obtain ⟨j, p, q, sc, un, e, sy, hj, hpq, hsc, hrun⟩ := scan_run r cd cb rs [] false
  simp only [Bool.false_or, List.append_nil] at hrun
  have hk := xfer_run (src := WStk.kbk) (dst := WStk.key) (self := WLbl.fkey)
    (cont := WLbl.fstr) (upd := fun w => { w with sym := none }) rfl (by decide)
    p.reverse ⟨sy, e, decide (r ∈ rs)⟩ (wsk q p.reverse un sc.reverse cd cb) rfl
  simp only [wsk_at_key, wsk_kbk, wsk_key, List.reverse_reverse,
    List.length_reverse] at hk
  rw [hpq] at hk
  have hs := xfer_run (src := WStk.sbk) (dst := WStk.str) (self := WLbl.fstr)
    (cont := WLbl.ans) (upd := fun w => { w with sym := none }) rfl (by decide)
    sc.reverse ⟨none, e, decide (r ∈ rs)⟩
    (wsk (keySyms r) [] un sc.reverse cd cb) rfl
  simp only [wsk_at_str, wsk_sbk, wsk_str, List.reverse_reverse,
    List.length_reverse] at hs
  rw [hsc] at hs
  refine ⟨j + (p.length + 1) + (sc.length + 1), e, none, ?_, ?_⟩
  · have hple : p.length ≤ r.length := by
      have h' : p.length ≤ (keySyms r).length := by
        rw [← hpq, List.length_append]
        omega
      rw [keySyms_length] at h'
      omega
    have hscle : sc.length ≤ (storeSyms rs).length := by
      have h' : sc.length ≤ (sc ++ un).length := by
        rw [List.length_append]
        omega
      rw [hsc] at h'
      omega
    rw [findBound]
    omega
  · exact RunsTo.trans (RunsTo.trans hrun hk) hs

/-- **Append-if-absent.** The store the machine leaves is `insertRec`'s, with the key still in
place: the next operation reads the table this one changed. -/
theorem insert_run (r : List Tok) (rs : List (List Tok)) (cd cb : List WSym) :
    ∃ (j : Nat) (e : Bool) (sy : Option WSym),
      j ≤ insertBound (storeSyms rs).length r.length rs.length ∧
      RunsTo wProgram j
        (wcfg .cmp wStart (wsk (keySyms r) [] (storeSyms rs) [] cd cb))
        (wcfg .loop ⟨sy, e, decide (r ∈ rs)⟩
          (wsk (keySyms r) [] (storeSyms (insertRec r rs)) [] cd cb)) := by
  obtain ⟨j, e, sy, hj, hrun⟩ := find_run r rs cd cb
  by_cases hmem : r ∈ rs
  · refine ⟨j + 1, e, sy, by rw [insertBound]; omega, ?_⟩
    have h1 := step_ans_hit ⟨sy, e, decide (r ∈ rs)⟩ (wsk (keySyms r) [] (storeSyms rs) [] cd cb)
      (by simp only [hmem, decide_true])
    rw [show insertRec r rs = rs from by simp [insertRec, hmem]]
    exact RunsTo.trans hrun (RunsTo.one h1)
  · have h1 := step_ans_miss ⟨sy, e, decide (r ∈ rs)⟩
      (wsk (keySyms r) [] (storeSyms rs) [] cd cb) (by simp only [hmem, decide_false])
    have h2 := step_sep0 ⟨sy, e, decide (r ∈ rs)⟩ (keySyms r) [] (storeSyms rs) [] cd cb
    have h3 := xfer_run (src := WStk.key) (dst := WStk.kbk) (self := WLbl.mv1)
      (cont := WLbl.mv2) (upd := fun w => { w with sym := none }) rfl (by decide)
      (keySyms r) ⟨sy, e, decide (r ∈ rs)⟩
      (wsk (keySyms r) [] (WSym.sep :: storeSyms rs) [] cd cb) rfl
    simp only [wsk_at_kbk, wsk_key, wsk_kbk, List.append_nil] at h3
    have h4 := xfer2_run (src := WStk.kbk) (d1 := WStk.str) (d2 := WStk.key)
      (self := WLbl.mv2) (cont := WLbl.loop) (upd := fun w => { w with sym := none }) rfl
      (by decide) (by decide) (by decide) (keySyms r).reverse ⟨none, e, decide (r ∈ rs)⟩
      (wsk [] (keySyms r).reverse (WSym.sep :: storeSyms rs) [] cd cb) rfl
    simp only [wsk_at_str, wsk_at_key, wsk_kbk, wsk_str, wsk_key,
      List.reverse_reverse, List.append_nil] at h4
    have hstore : keySyms r ++ WSym.sep :: storeSyms rs = storeSyms (insertRec r rs) := by
      rw [show insertRec r rs = r :: rs from by simp [insertRec, hmem], storeSyms_cons,
        recSyms, keySyms, List.append_assoc, List.singleton_append]
    rw [hstore] at h4
    refine ⟨j + 1 + 1 + ((keySyms r).length + 1) + ((keySyms r).reverse.length + 1), e, none,
      ?_, ?_⟩
    · rw [List.length_reverse, keySyms_length, insertBound]
      omega
    · exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans hrun (RunsTo.one h1))
        (RunsTo.one h2)) h3) h4

/-! ## The candidate loop

One `insert` per candidate record, the record moved onto the key by the same two-stack
reversal that appends it. The store the loop leaves is `insertAllRec`'s — and since the store
is the machine's output stack, that is the table a further operation reads. -/

/-- One candidate record, moved aside. -/
theorem scanRec_run (ks kc st sb : List WSym) (eqf hit : Bool) :
    ∀ (c : List Tok) (rest cb : List WSym) (sym : Option WSym),
      RunsTo wProgram (c.length + 1)
        (wcfg .next ⟨sym, eqf, hit⟩
          (wsk ks kc st sb (c.map WSym.tok ++ WSym.sep :: rest) cb))
        (wcfg .cp2 ⟨some .sep, eqf, hit⟩
          (wsk ks kc st sb rest ((c.map WSym.tok).reverse ++ cb))) := by
  intro c
  induction c with
  | nil =>
    intro rest cb sym
    have h := RunsTo.one (step_next_sep ⟨sym, eqf, hit⟩ ks kc st sb rest cb)
    simpa using h
  | cons t c ih =>
    intro rest cb sym
    have h1 := step_next_tok ⟨sym, eqf, hit⟩ t ks kc st sb
      (c.map WSym.tok ++ WSym.sep :: rest) cb
    have h2 := ih rest (WSym.tok t :: cb) (some (.tok t))
    have hchain := RunsTo.trans (RunsTo.one h1) h2
    rw [show (t :: c).length + 1 = 1 + (c.length + 1) from by
      simp only [List.length_cons]; omega]
    simpa only [List.map_cons, List.cons_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.nil_append] using hchain

theorem storeSyms_length_le (W : Nat) :
    ∀ (rs : List (List Tok)), (∀ r ∈ rs, r.length ≤ W) →
      (storeSyms rs).length ≤ rs.length * (W + 1) := by
  intro rs
  induction rs with
  | nil => intro _; simp [storeSyms]
  | cons r rs ih =>
    intro h
    have h1 := ih (fun x hx => h x (List.mem_cons_of_mem r hx))
    have h2 : r.length ≤ W := h r (List.mem_cons_self ..)
    have h3 : (storeSyms (r :: rs)).length = r.length + 1 + (storeSyms rs).length := by
      rw [storeSyms_cons, List.length_append, recSyms_length]
    have h4 : (rs.length + 1) * (W + 1) = rs.length * (W + 1) + (W + 1) := Nat.succ_mul ..
    rw [h3, List.length_cons, h4]
    omega

theorem findBound_mono {S K N S' N' : Nat} (hS : S ≤ S') (hN : N ≤ N') :
    findBound S K N ≤ findBound S' K N' := by
  have h : N * (3 * K + 5) ≤ N' * (3 * K + 5) := Nat.mul_le_mul_right _ hN
  rw [findBound, findBound]
  omega

theorem insertBound_mono {S K N S' N' : Nat} (hS : S ≤ S') (hN : N ≤ N') :
    insertBound S K N ≤ insertBound S' K N' := by
  have h := findBound_mono (K := K) hS hN
  rw [insertBound, insertBound]
  omega

theorem stepBound_mono {S W N S' N' : Nat} (hS : S ≤ S') (hN : N ≤ N') :
    stepBound S W N ≤ stepBound S' W N' := by
  have h := insertBound_mono (K := W) hS hN
  rw [stepBound, stepBound]
  omega

theorem insertRec_length (c : List Tok) (rs : List (List Tok)) :
    (insertRec c rs).length ≤ rs.length + 1 := by
  rw [insertRec]
  split
  · omega
  · rw [List.length_cons]

theorem insertRec_width (W : Nat) (c : List Tok) (rs : List (List Tok))
    (hrs : ∀ r ∈ rs, r.length ≤ W) (hc : c.length ≤ W) :
    ∀ r ∈ insertRec c rs, r.length ≤ W := by
  intro r hr
  rw [insertRec] at hr
  split at hr
  · exact hrs r hr
  · rcases List.mem_cons.1 hr with h | h
    · rw [h]; exact hc
    · exact hrs r h

/-- **The candidate loop.** One `insert` per candidate, and the store the machine halts with
denotes `insertAllRec` — the table **changed** and available to whatever runs next, with the
candidate stack consumed. -/
theorem union_run (W : Nat) {tl after : List WSym} (hm : StopMark tl after) :
    ∀ (cs rs : List (List Tok)) (ky : List WSym) (w : WSt), (∀ r ∈ rs, r.length ≤ W) →
      (∀ c ∈ cs, c.length ≤ W) → ky.length ≤ W →
      ∃ (j : Nat) (w' : WSt), j ≤ unionBound W rs.length cs.length ∧
        RunsTo wProgram j
          (wcfg .loop w (wsk ky [] (storeSyms rs) [] (storeSyms cs ++ tl) []))
          (wcfg .over w' (wsk [] [] (storeSyms (insertAllRec cs rs)) [] after [])) := by
  intro cs
  induction cs with
  | nil =>
    intro rs ky w _ _ hky
    have h1 := drain_run (src := WStk.key) (self := WLbl.loop) (cont := WLbl.next) rfl
      ky w (wsk ky [] (storeSyms rs) [] (storeSyms [] ++ tl) []) rfl
    simp only [wsk_key] at h1
    simp only [insertAllRec, List.foldl_nil, storeSyms, List.flatMap_nil,
      List.nil_append] at h1 ⊢
    rcases hm with _ | _
    · have h2 := step_next_nil ⟨none, w.eq, w.hit⟩ [] [] (storeSyms rs) [] []
      refine ⟨ky.length + 1 + 1, ⟨none, w.eq, w.hit⟩, ?_, ?_⟩
      · rw [unionBound]
        omega
      · exact RunsTo.trans h1 (RunsTo.one h2)
    · have h2 := step_next_ssep ⟨none, w.eq, w.hit⟩ [] [] (storeSyms rs) [] after []
      refine ⟨ky.length + 1 + 1, ⟨some .ssep, w.eq, w.hit⟩, ?_, ?_⟩
      · rw [unionBound]
        omega
      · exact RunsTo.trans h1 (RunsTo.one h2)
  | cons c cs ih =>
    intro rs ky w hrs hcs hky
    have hc : c.length ≤ W := hcs c (List.mem_cons_self ..)
    -- the key is dropped and the next candidate takes its place
    have h1 := drain_run (src := WStk.key) (self := WLbl.loop) (cont := WLbl.next) rfl
      ky w (wsk ky [] (storeSyms rs) [] (storeSyms (c :: cs) ++ tl) []) rfl
    simp only [wsk_key] at h1
    have hcand : storeSyms (c :: cs) ++ tl
        = c.map WSym.tok ++ WSym.sep :: (storeSyms cs ++ tl) := by
      rw [storeSyms_cons, recSyms, List.append_assoc, List.append_assoc, List.singleton_append]
    rw [hcand] at h1
    have h2 := scanRec_run [] [] (storeSyms rs) [] w.eq w.hit c (storeSyms cs ++ tl) [] none
    simp only [List.append_nil] at h2
    have h3 := xfer_run (src := WStk.cbk) (dst := WStk.key) (self := WLbl.cp2)
      (cont := WLbl.cmp) (upd := fun _ => wStart) rfl (by decide)
      (c.map WSym.tok).reverse ⟨some .sep, w.eq, w.hit⟩
      (wsk [] [] (storeSyms rs) [] (storeSyms cs ++ tl) (c.map WSym.tok).reverse) rfl
    simp only [wsk_at_key, wsk_cbk, wsk_key, List.reverse_reverse, List.append_nil,
      List.length_reverse] at h3
    -- the insert, and the rest of the candidates
    obtain ⟨j4, e4, sy4, hj4, h4⟩ := insert_run c rs (storeSyms cs ++ tl) []
    simp only [keySyms] at h4
    obtain ⟨j5, w5, hj5, h5⟩ := ih (insertRec c rs) (keySyms c) ⟨sy4, e4, decide (c ∈ rs)⟩
      (insertRec_width W c rs hrs hc) (fun x hx => hcs x (List.mem_cons_of_mem c hx))
      (by rw [keySyms_length]; exact hc)
    simp only [keySyms] at h5
    have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans h1 h2) h3) h4) h5
    refine ⟨ky.length + 1 + (c.length + 1) + ((c.map WSym.tok).length + 1) + j4 + j5,
      w5, ?_, ?_⟩
    · -- the per-iteration cost, at the largest the store ever gets
      have hS : (storeSyms rs).length ≤ (rs.length + (cs.length + 1)) * (W + 1) := by
        have h := storeSyms_length_le W rs hrs
        have h' : rs.length * (W + 1) ≤ (rs.length + (cs.length + 1)) * (W + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hins : insertBound (storeSyms rs).length c.length rs.length
          ≤ insertBound ((rs.length + (cs.length + 1)) * (W + 1)) W
            (rs.length + (cs.length + 1)) := by
        have h := insertBound_mono (K := c.length) hS
          (show rs.length ≤ rs.length + (cs.length + 1) by omega)
        have h2' : insertBound ((rs.length + (cs.length + 1)) * (W + 1)) c.length
              (rs.length + (cs.length + 1))
            ≤ insertBound ((rs.length + (cs.length + 1)) * (W + 1)) W
              (rs.length + (cs.length + 1)) := by
          rw [insertBound, insertBound, findBound, findBound]
          have h3' : (rs.length + (cs.length + 1)) * (3 * c.length + 5)
              ≤ (rs.length + (cs.length + 1)) * (3 * W + 5) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        omega
      have hstep : insertBound ((rs.length + (cs.length + 1)) * (W + 1)) W
            (rs.length + (cs.length + 1)) + (3 * W + 4)
          = stepBound ((rs.length + (cs.length + 1)) * (W + 1)) W
            (rs.length + (cs.length + 1)) := by
        rw [stepBound]
      have hmono : cs.length * stepBound
            (((insertRec c rs).length + cs.length) * (W + 1)) W
            ((insertRec c rs).length + cs.length)
          ≤ cs.length * stepBound ((rs.length + (cs.length + 1)) * (W + 1)) W
            (rs.length + (cs.length + 1)) := by
        refine Nat.mul_le_mul_left _ (stepBound_mono ?_ ?_)
        · refine Nat.mul_le_mul_right _ ?_
          have := insertRec_length c rs
          omega
        · have := insertRec_length c rs
          omega
      have hjs : j5 ≤ cs.length * stepBound
            (((insertRec c rs).length + cs.length) * (W + 1)) W
            ((insertRec c rs).length + cs.length) + (W + 3) := by
        rw [unionBound] at hj5
        exact hj5
      have hlen : (c.map WSym.tok).length = c.length := List.length_map ..
      have hsucc : (cs.length + 1) * stepBound ((rs.length + (cs.length + 1)) * (W + 1)) W
            (rs.length + (cs.length + 1))
          = cs.length * stepBound ((rs.length + (cs.length + 1)) * (W + 1)) W
            (rs.length + (cs.length + 1))
            + stepBound ((rs.length + (cs.length + 1)) * (W + 1)) W
              (rs.length + (cs.length + 1)) := Nat.succ_mul ..
      rw [unionBound, List.length_cons, hlen]
      omega
    · rw [hcand, show insertAllRec (c :: cs) rs = insertAllRec cs (insertRec c rs) from by
        simp only [insertAllRec, List.foldl_cons]]
      exact hchain

/-! ## The records are edges

A record is an edge's encoding, so the store denotes a list of **edges** — and because the
encoding is injective, the machine's lookup is edge membership and its append is
`insertEdge`. -/

/-- The edge encoding is injective, because it decodes. -/
theorem encEdge_inj {e e' : Edge (Nat ⊕ Nat) Nat} (h : encEdge e = encEdge e') : e = e' := by
  have h1 := Silmaril.Proofs.Computability.Pds.Encode.decEdge_encEdge e ([] : List Tok)
  have h2 := Silmaril.Proofs.Computability.Pds.Encode.decEdge_encEdge e' ([] : List Tok)
  rw [h] at h1
  have h3 : some (e, ([] : List Tok)) = some (e', ([] : List Tok)) := h1.symm.trans h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h3
  exact h3.1

/-- So a record's membership in the store is its edge's. -/
theorem mem_map_encEdge (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)) :
    (encEdge e ∈ es.map encEdge) ↔ e ∈ es := by
  constructor
  · intro h
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
    rw [← encEdge_inj hxe]
    exact hx
  · intro h
    exact List.mem_map_of_mem h

/-- And the store's append is the edge list's. -/
theorem insertRec_map (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)) :
    insertRec (encEdge e) (es.map encEdge) = (insertEdge e es).map encEdge := by
  by_cases h : e ∈ es
  · rw [insertRec, insertEdge, ite_eq_left h, ite_eq_left ((mem_map_encEdge e es).2 h)]
  · have h' : ¬ (encEdge e ∈ es.map encEdge) := fun hc => h ((mem_map_encEdge e es).1 hc)
    rw [insertRec, insertEdge, ite_eq_right h, ite_eq_right h', List.map_cons]

theorem insertAllRec_map :
    ∀ (cs es : List (Edge (Nat ⊕ Nat) Nat)),
      insertAllRec (cs.map encEdge) (es.map encEdge) = (insertAll cs es).map encEdge := by
  intro cs
  induction cs with
  | nil => intro es; rfl
  | cons c cs ih =>
    intro es
    rw [List.map_cons, insertAllRec, List.foldl_cons, insertRec_map, ← insertAllRec,
      ih (insertEdge c es), insertAll, insertAll, List.foldl_cons]

theorem edgeStore_eq (es : List (Edge (Nat ⊕ Nat) Nat)) :
    edgeStore es = storeSyms (es.map encEdge) := rfl

theorem edgeKey_eq (e : Edge (Nat ⊕ Nat) Nat) : edgeKey e = keySyms (encEdge e) := rfl

/-- **The lookup, on edges.** -/
theorem find_edge (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat))
    (cd cb : List WSym) :
    ∃ (j : Nat) (b : Bool) (sy : Option WSym),
      j ≤ findBound (edgeStore es).length (encEdge e).length es.length ∧
      RunsTo wProgram j
        (wcfg .cmp wStart (wsk (edgeKey e) [] (edgeStore es) [] cd cb))
        (wcfg .ans ⟨sy, b, decide (e ∈ es)⟩ (wsk (edgeKey e) [] (edgeStore es) [] cd cb)) := by
  obtain ⟨j, b, sy, hj, hrun⟩ := find_run (encEdge e) (es.map encEdge) cd cb
  rw [List.length_map] at hj
  rw [decide_eq_decide.2 (mem_map_encEdge e es)] at hrun
  exact ⟨j, b, sy, hj, hrun⟩

/-- **Append-if-absent, on edges**: the store the machine leaves denotes `insertEdge`'s list,
and the key is still in place. -/
theorem insert_edge (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat))
    (cd cb : List WSym) :
    ∃ (j : Nat) (b : Bool) (sy : Option WSym),
      j ≤ insertBound (edgeStore es).length (encEdge e).length es.length ∧
      RunsTo wProgram j
        (wcfg .cmp wStart (wsk (edgeKey e) [] (edgeStore es) [] cd cb))
        (wcfg .loop ⟨sy, b, decide (e ∈ es)⟩
          (wsk (edgeKey e) [] (edgeStore (insertEdge e es)) [] cd cb)) := by
  obtain ⟨j, b, sy, hj, hrun⟩ := insert_run (encEdge e) (es.map encEdge) cd cb
  rw [List.length_map] at hj
  rw [decide_eq_decide.2 (mem_map_encEdge e es), insertRec_map] at hrun
  exact ⟨j, b, sy, hj, hrun⟩

/-- **The candidate loop, on edges.** -/
theorem union_edges (W : Nat) (cs es : List (Edge (Nat ⊕ Nat) Nat))
    (hes : ∀ x ∈ es, (encEdge x).length ≤ W) (hcs : ∀ x ∈ cs, (encEdge x).length ≤ W) :
    ∃ (j : Nat) (w' : WSt), j ≤ unionBound W es.length cs.length ∧
      RunsTo wProgram j
        (wcfg .loop wStart (wsk [] [] (edgeStore es) [] (edgeStore cs) []))
        (wcfg .over w' (wsk [] [] (edgeStore (insertAll cs es)) [] [] [])) := by
  obtain ⟨j, w', hj, hrun⟩ := union_run W StopMark.nil (cs.map encEdge) (es.map encEdge) []
    wStart
    (by
      intro r hr
      obtain ⟨x, hx, hxr⟩ := List.mem_map.1 hr
      rw [← hxr]
      exact hes x hx)
    (by
      intro r hr
      obtain ⟨x, hx, hxr⟩ := List.mem_map.1 hr
      rw [← hxr]
      exact hcs x hx)
    (by simp)
  rw [List.length_map, List.length_map] at hj
  rw [insertAllRec_map, List.append_nil] at hrun
  exact ⟨j, w', hj, hrun⟩

/-! ## The simulation

What the loop leaves on the store is the saturation round's edge set, member for member. The
machine's table and `Saturation.satStep` agree on every edge — which is all the model's
theorems use, since `Automaton.Accepts` depends on the edge list only through membership. -/

theorem insertEdge_mem (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat))
    (x : Edge (Nat ⊕ Nat) Nat) : x ∈ insertEdge e es ↔ (x = e ∨ x ∈ es) := by
  by_cases h : e ∈ es
  · rw [insertEdge, ite_eq_left h]
    constructor
    · intro hx
      exact Or.inr hx
    · intro hx
      rcases hx with hx | hx
      · rw [hx]; exact h
      · exact hx
  · rw [insertEdge, ite_eq_right h, List.mem_cons]

theorem insertAll_mem :
    ∀ (cs es : List (Edge (Nat ⊕ Nat) Nat)) (x : Edge (Nat ⊕ Nat) Nat),
      x ∈ insertAll cs es ↔ (x ∈ cs ∨ x ∈ es) := by
  intro cs
  induction cs with
  | nil =>
    intro es x
    simp only [insertAll, List.foldl_nil, List.not_mem_nil, false_or]
  | cons c cs ih =>
    intro es x
    rw [insertAll, List.foldl_cons, ← insertAll, ih (insertEdge c es) x, insertEdge_mem,
      List.mem_cons]
    constructor
    · intro h
      rcases h with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · intro h
      rcases h with h | h
      · rcases h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      · exact Or.inr (Or.inr h)

theorem insertEdge_nodup {e : Edge (Nat ⊕ Nat) Nat} {es : List (Edge (Nat ⊕ Nat) Nat)}
    (h : es.Nodup) : (insertEdge e es).Nodup := by
  by_cases hm : e ∈ es
  · rw [insertEdge, ite_eq_left hm]
    exact h
  · rw [insertEdge, ite_eq_right hm]
    exact List.nodup_cons.2 ⟨hm, h⟩

/-- **The table stays duplicate-free**, which is what makes it a set. -/
theorem insertAll_nodup :
    ∀ (cs : List (Edge (Nat ⊕ Nat) Nat)) {es : List (Edge (Nat ⊕ Nat) Nat)}, es.Nodup →
      (insertAll cs es).Nodup := by
  intro cs
  induction cs with
  | nil => intro es h; exact h
  | cons c cs ih =>
    intro es h
    rw [insertAll, List.foldl_cons, ← insertAll]
    exact ih (insertEdge_nodup h)

/-- **The round, simulated**: inserting the round's candidates into the table gives
`Saturation.satStep`'s edge set, member for member. -/
theorem insertAll_satStep (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (x : Edge (Nat ⊕ Nat) Nat) :
    x ∈ insertAll (Saturation.satCandidates states sys A) A.edges ↔
      x ∈ (Saturation.satStep states sys A).edges := by
  rw [insertAll_mem, Saturation.satStep]
  show _ ↔ x ∈ Saturation.satCandidates states sys A ∪ A.edges
  rw [List.mem_union_iff]

/-- **The saturation round on the machine's store.** The loop is run with the round's
candidates on the candidate stack and the automaton's edges as the table; the table it halts
with denotes exactly `satStep`'s edges, and it is duplicate-free whenever the input table
was. -/
theorem satStep_run (W : Nat) (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat)
    (hes : ∀ x ∈ A.edges, (encEdge x).length ≤ W)
    (hcs : ∀ x ∈ Saturation.satCandidates states sys A, (encEdge x).length ≤ W) :
    ∃ (j : Nat) (w' : WSt) (es : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ unionBound W A.edges.length (Saturation.satCandidates states sys A).length ∧
      RunsTo wProgram j
        (wcfg .loop wStart
          (wsk [] [] (edgeStore A.edges) []
            (edgeStore (Saturation.satCandidates states sys A)) []))
        (wcfg .over w' (wsk [] [] (edgeStore es) [] [] [])) ∧
      (∀ x, x ∈ es ↔ x ∈ (Saturation.satStep states sys A).edges) ∧
      (A.edges.Nodup → es.Nodup) := by
  obtain ⟨j, w', hj, hrun⟩ := union_edges W (Saturation.satCandidates states sys A) A.edges
    hes hcs
  refine ⟨j, w', insertAll (Saturation.satCandidates states sys A) A.edges, hj, hrun,
    fun x => insertAll_satStep states sys A x, fun h => insertAll_nodup _ h⟩

/-- Appending the same edge twice adds it once: the second append reads the table the first
one changed. -/
theorem insertEdge_idem (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)) :
    insertEdge e (insertEdge e es) = insertEdge e es := by
  have hmem : e ∈ insertEdge e es := (insertEdge_mem e es e).2 (Or.inl rfl)
  rw [insertEdge, ite_eq_left hmem]

/-- **Duplicate suppression, through the machine**: the candidate list `[e, e]` leaves the same
table as `[e]`, because the second iteration finds the record the first one appended. -/
theorem insertAll_dup (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)) :
    insertAll [e, e] es = insertEdge e es := by
  simp only [insertAll, List.foldl_cons, List.foldl_nil]
  exact insertEdge_idem e es

/-! ## Against the charged cost model

#7474 charges the saturation round's union one edge at a time (`Cost.unionC`). The machine's
table is that union, member for member — so the operation the cost model pays for is the one
the machine performs. -/

theorem unionC_mem (cmp : Nat) (es : List (Edge (Nat ⊕ Nat) Nat)) :
    ∀ (cs : List (Edge (Nat ⊕ Nat) Nat)) (x : Edge (Nat ⊕ Nat) Nat),
      x ∈ (Cost.unionC cmp es cs).value ↔ (x ∈ cs ∨ x ∈ es) := by
  intro cs
  induction cs with
  | nil =>
    intro x
    simp only [Cost.unionC, List.not_mem_nil, false_or]
  | cons c cs ih =>
    intro x
    have hval : (Cost.unionC cmp es (c :: cs)).value
        = if (Cost.memEdgesC cmp c (Cost.unionC cmp es cs).value).value then
            (Cost.unionC cmp es cs).value else c :: (Cost.unionC cmp es cs).value := rfl
    rw [hval]
    split
    · rename_i hb
      have hm : c ∈ (Cost.unionC cmp es cs).value := by
        have he := Cost.memEdgesC_value cmp c (Cost.unionC cmp es cs).value
        rw [hb] at he
        exact of_decide_eq_true he.symm
      rw [ih x, List.mem_cons]
      constructor
      · intro h
        rcases h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · intro h
        rcases h with h | h
        · rcases h with h | h
          · subst h
            exact (ih x).1 hm
          · exact Or.inl h
        · exact Or.inr h
    · rw [List.mem_cons, ih x, List.mem_cons]
      constructor
      · intro h
        rcases h with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · intro h
        rcases h with h | h
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

/-- **The machine's table is the charged union.** -/
theorem insertAll_unionC (cmp : Nat) (cs es : List (Edge (Nat ⊕ Nat) Nat))
    (x : Edge (Nat ⊕ Nat) Nat) :
    x ∈ insertAll cs es ↔ x ∈ (Cost.unionC cmp es cs).value := by
  rw [insertAll_mem, unionC_mem]

/-! ## Moving a record

The generation scan moves each record of the frozen table aside as it reads it, so the table can
be put back exactly — and when a record's head matched, it **copies** the record's tail at the
same time, in the same transition. -/

theorem step_moveRec_nil {src dst : WStk} {self cont done L : WLbl}
    (hL : wProgram L = moveRec src dst self cont done) (w : WSt) (s : WStk → List WSym)
    (h : s src = []) :
    TM2.step wProgram (wcfg L w s) = some (wcfg done { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, moveRec]
  simp only [TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_moveRec_sep {src dst : WStk} {self cont done L : WLbl}
    (hL : wProgram L = moveRec src dst self cont done) (hne : src ≠ dst) (w : WSt)
    (s : WStk → List WSym) (xs : List WSym) (h : s src = WSym.sep :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg cont { w with sym := some .sep }
          (Function.update (Function.update s src xs) dst (WSym.sep :: s dst))) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, moveRec]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rw [Function.update_of_ne (Ne.symm hne)]
  rfl

theorem step_moveRec_tok {src dst : WStk} {self cont done L : WLbl}
    (hL : wProgram L = moveRec src dst self cont done) (hne : src ≠ dst) (w : WSt)
    (s : WStk → List WSym) (t : Tok) (xs : List WSym) (h : s src = WSym.tok t :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg self { w with sym := some (.tok t) }
          (Function.update (Function.update s src xs) dst (WSym.tok t :: s dst))) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, moveRec]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rw [Function.update_of_ne (Ne.symm hne)]
  rfl

theorem step_moveRec2_nil {src d1 d2 : WStk} {self cont done L : WLbl}
    (hL : wProgram L = moveRec2 src d1 d2 self cont done) (w : WSt) (s : WStk → List WSym)
    (h : s src = []) :
    TM2.step wProgram (wcfg L w s) = some (wcfg done { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, moveRec2]
  simp only [TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_moveRec2_sep {src d1 d2 : WStk} {self cont done L : WLbl}
    (hL : wProgram L = moveRec2 src d1 d2 self cont done) (h1 : src ≠ d1) (w : WSt)
    (s : WStk → List WSym) (xs : List WSym) (h : s src = WSym.sep :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg cont { w with sym := some .sep }
          (Function.update (Function.update s src xs) d1 (WSym.sep :: s d1))) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, moveRec2]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rw [Function.update_of_ne (Ne.symm h1)]
  rfl

theorem step_moveRec2_tok {src d1 d2 : WStk} {self cont done L : WLbl}
    (hL : wProgram L = moveRec2 src d1 d2 self cont done) (h1 : src ≠ d1) (h2 : src ≠ d2)
    (h12 : d1 ≠ d2) (w : WSt) (s : WStk → List WSym) (t : Tok) (xs : List WSym)
    (h : s src = WSym.tok t :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg self { w with sym := some (.tok t) }
          (Function.update (Function.update (Function.update s src xs) d1
            (WSym.tok t :: s d1)) d2 (WSym.tok t :: s d2))) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, moveRec2]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rw [Function.update_of_ne (Ne.symm h12), Function.update_of_ne (Ne.symm h2),
    Function.update_of_ne (Ne.symm h1)]
  rfl

/-- **One record, moved aside**, separator and all: `|record| + 1` transitions. -/
theorem moveRec_run {src dst : WStk} {self cont done : WLbl}
    (hL : wProgram self = moveRec src dst self cont done) (hne : src ≠ dst) :
    ∀ (ts : List Tok) (rest : List WSym) (w : WSt) (s : WStk → List WSym),
      s src = ts.map WSym.tok ++ WSym.sep :: rest →
      ∃ (w' : WSt), RunsTo wProgram (ts.length + 1) (wcfg self w s)
        (wcfg cont w' (Function.update (Function.update s src rest) dst
          ((recSyms ts).reverse ++ s dst))) := by
  intro ts
  induction ts with
  | nil =>
    intro rest w s hs
    refine ⟨{ w with sym := some .sep }, ?_⟩
    have h := RunsTo.one (step_moveRec_sep hL hne w s rest (by simpa using hs))
    simpa [recSyms] using h
  | cons t ts ih =>
    intro rest w s hs
    have h1 := step_moveRec_tok hL hne w s t (ts.map WSym.tok ++ WSym.sep :: rest)
      (by simpa using hs)
    set s' := Function.update (Function.update s src (ts.map WSym.tok ++ WSym.sep :: rest)) dst
      (WSym.tok t :: s dst) with hs'def
    have hsrc' : s' src = ts.map WSym.tok ++ WSym.sep :: rest := by
      rw [hs'def, Function.update_of_ne hne, Function.update_self]
    have hdst' : s' dst = WSym.tok t :: s dst := by rw [hs'def, Function.update_self]
    obtain ⟨w', h2⟩ := ih rest { w with sym := some (.tok t) } s' hsrc'
    rw [hdst'] at h2
    have heq : Function.update (Function.update s' src rest) dst
          ((recSyms ts).reverse ++ (WSym.tok t :: s dst))
        = Function.update (Function.update s src rest) dst
          ((recSyms (t :: ts)).reverse ++ s dst) := by
      funext y
      by_cases hy1 : y = dst
      · subst hy1
        simp [recSyms, List.reverse_cons]
      · by_cases hy2 : y = src
        · subst hy2
          simp [hy1, hs'def]
        · simp [hy1, hy2, hs'def]
    rw [heq] at h2
    refine ⟨w', ?_⟩
    rw [show (t :: ts).length + 1 = 1 + (ts.length + 1) from by
      simp only [List.length_cons]; omega]
    exact RunsTo.trans (RunsTo.one h1) h2

/-- **One record, moved aside and copied**: the copy gets the record's symbols without its
separator — the tail a generated record is built from. -/
theorem moveRec2_run {src d1 d2 : WStk} {self cont done : WLbl}
    (hL : wProgram self = moveRec2 src d1 d2 self cont done) (h1 : src ≠ d1) (h2 : src ≠ d2)
    (h12 : d1 ≠ d2) :
    ∀ (ts : List Tok) (rest : List WSym) (w : WSt) (s : WStk → List WSym),
      s src = ts.map WSym.tok ++ WSym.sep :: rest →
      ∃ (w' : WSt), RunsTo wProgram (ts.length + 1) (wcfg self w s)
        (wcfg cont w' (Function.update (Function.update (Function.update s src rest) d1
          ((recSyms ts).reverse ++ s d1)) d2 ((ts.map WSym.tok).reverse ++ s d2))) := by
  intro ts
  induction ts with
  | nil =>
    intro rest w s hs
    refine ⟨{ w with sym := some .sep }, ?_⟩
    have h := RunsTo.one (step_moveRec2_sep hL h1 w s rest (by simpa using hs))
    have hd2 : Function.update (Function.update (Function.update s src rest) d1
          (WSym.sep :: s d1)) d2 (s d2) = Function.update (Function.update s src rest) d1
          (WSym.sep :: s d1) := by
      have : (Function.update (Function.update s src rest) d1 (WSym.sep :: s d1)) d2 = s d2 := by
        rw [Function.update_of_ne (Ne.symm h12), Function.update_of_ne (Ne.symm h2)]
      rw [← this, upd_id]
    simpa [recSyms, hd2] using h
  | cons t ts ih =>
    intro rest w s hs
    have hstep := step_moveRec2_tok hL h1 h2 h12 w s t (ts.map WSym.tok ++ WSym.sep :: rest)
      (by simpa using hs)
    set s' := Function.update (Function.update (Function.update s src
      (ts.map WSym.tok ++ WSym.sep :: rest)) d1 (WSym.tok t :: s d1)) d2
      (WSym.tok t :: s d2) with hs'def
    have hsrc' : s' src = ts.map WSym.tok ++ WSym.sep :: rest := by
      rw [hs'def, Function.update_of_ne h2, Function.update_of_ne h1, Function.update_self]
    have hd1' : s' d1 = WSym.tok t :: s d1 := by
      rw [hs'def, Function.update_of_ne h12, Function.update_self]
    have hd2' : s' d2 = WSym.tok t :: s d2 := by rw [hs'def, Function.update_self]
    obtain ⟨w', hrun⟩ := ih rest { w with sym := some (.tok t) } s' hsrc'
    rw [hd1', hd2'] at hrun
    have heq : Function.update (Function.update (Function.update s' src rest) d1
          ((recSyms ts).reverse ++ (WSym.tok t :: s d1))) d2
          ((ts.map WSym.tok).reverse ++ (WSym.tok t :: s d2))
        = Function.update (Function.update (Function.update s src rest) d1
          ((recSyms (t :: ts)).reverse ++ s d1)) d2
          (((t :: ts).map WSym.tok).reverse ++ s d2) := by
      funext y
      by_cases hy2 : y = d2
      · subst hy2
        simp [List.reverse_cons]
      · by_cases hy1 : y = d1
        · subst hy1
          simp [hy2, recSyms, List.reverse_cons, hs'def]
        · by_cases hy0 : y = src
          · subst hy0
            simp [hy1, hy2, hs'def]
          · simp [hy0, hy1, hy2, hs'def]
    rw [heq] at hrun
    refine ⟨w', ?_⟩
    rw [show (t :: ts).length + 1 = 1 + (ts.length + 1) from by
      simp only [List.length_cons]; omega]
    exact RunsTo.trans (RunsTo.one hstep) hrun

/-! ## The generation scan's transitions -/

theorem step_gcmp_nil (w : WSt) (s : WStk → List WSym) (h : s .key = []) :
    TM2.step wProgram (wcfg .gcmp w s) = some (wcfg .gend { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .gcmp) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_gcmp_cons (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .key = x :: xs) :
    TM2.step wProgram (wcfg .gcmp w s)
      = some (wcfg .gsrd { w with sym := some x }
          (Function.update (Function.update s .key xs) .kbk (x :: s .kbk))) := by
  show some (TM2.stepAux (wProgram .gcmp) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rw [Function.update_of_ne (by decide : WStk.kbk ≠ WStk.key)]
  rfl

theorem step_gsrd_nil (w : WSt) (s : WStk → List WSym) (h : s .str = []) :
    TM2.step wProgram (wcfg .gsrd w s) = some (wcfg .gfkey { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .gsrd) w s) = _
  simp only [wProgram, TM2.stepAux, gsrdUpd, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_gsrd_sep (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .str = WSym.sep :: xs) :
    TM2.step wProgram (wcfg .gsrd w s)
      = some (wcfg .gnext ⟨some .sep, w.sym == some .sep, w.hit⟩
          (Function.update (Function.update s .str xs) .sbk (WSym.sep :: s .sbk))) := by
  show some (TM2.stepAux (wProgram .gsrd) w s) = _
  simp only [wProgram, TM2.stepAux, gsrdUpd, h, List.head?_cons, List.tail_cons,
    Option.isNone_some, Bool.cond_false, Option.getD_some, beq_self_eq_true, Bool.cond_true]
  rw [Function.update_of_ne (by decide : WStk.sbk ≠ WStk.str)]
  rfl

theorem step_gsrd_match (w : WSt) (s : WStk → List WSym) (t : Tok) (xs : List WSym)
    (h : s .str = WSym.tok t :: xs) (heq : w.sym = some (.tok t)) :
    TM2.step wProgram (wcfg .gsrd w s)
      = some (wcfg .gcmp ⟨some (.tok t), true, w.hit⟩
          (Function.update (Function.update s .str xs) .sbk (WSym.tok t :: s .sbk))) := by
  show some (TM2.stepAux (wProgram .gsrd) w s) = _
  simp only [wProgram, TM2.stepAux, gsrdUpd, h, List.head?_cons, List.tail_cons, heq,
    beq_self_eq_true, Option.isNone_some, Bool.cond_false, Option.getD_some, Bool.cond_true,
]
  rw [Function.update_of_ne (by decide : WStk.sbk ≠ WStk.str)]
  rfl

theorem step_gsrd_miss (w : WSt) (s : WStk → List WSym) (t : Tok) (xs : List WSym)
    (h : s .str = WSym.tok t :: xs) (hne : ¬ (w.sym = some (.tok t))) :
    TM2.step wProgram (wcfg .gsrd w s)
      = some (wcfg .gskip ⟨some (.tok t), false, w.hit⟩
          (Function.update (Function.update s .str xs) .sbk (WSym.tok t :: s .sbk))) := by
  show some (TM2.stepAux (wProgram .gsrd) w s) = _
  have hb : (w.sym == some (WSym.tok t)) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact hne
  simp only [wProgram, TM2.stepAux, gsrdUpd, h, List.head?_cons, List.tail_cons, hb,
    Option.isNone_some, Bool.cond_false, Option.getD_some]
  rw [Function.update_of_ne (by decide : WStk.sbk ≠ WStk.str)]
  rfl

theorem step_gsep (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg .gsep w s)
      = some (wcfg .gtail w (Function.update s .out (WSym.sep :: s .out))) := by
  show some (TM2.stepAux (wProgram .gsep) w s) = _
  simp only [wProgram, TM2.stepAux]
  rfl

/-! ## One record of the frozen table

The head is matched symbol by symbol; a record whose head matches has its tail copied and is
given the new head, and a record whose head does not is simply moved aside. Either way the
machine comes back to the next record's comparison with the head restored — the table is
**frozen**: it is put back exactly, and the generated records accumulate on their own stack. -/

/-- The head, matched: two transitions a symbol, and one to find the head exhausted. -/
theorem glock_match (cd cb ou np pb : List WSym) :
    ∀ (k : List Tok) (kb sb st : List WSym) (w : WSt),
      ∃ (w' : WSt), RunsTo wProgram (2 * k.length + 1)
        (wcfg .gcmp w (wska (keySyms k) kb (keySyms k ++ st) sb cd cb ou [] np pb))
        (wcfg .gend w' (wska [] ((keySyms k).reverse ++ kb) st ((keySyms k).reverse ++ sb)
          cd cb ou [] np pb)) := by
  intro k
  induction k with
  | nil =>
    intro kb sb st w
    refine ⟨{ w with sym := none }, ?_⟩
    have h := RunsTo.one (step_gcmp_nil w (wska [] kb st sb cd cb ou [] np pb) (by simp []))
    simpa [keySyms] using h
  | cons a k ih =>
    intro kb sb st w
    have h1 := step_gcmp_cons w (wska (keySyms (a :: k)) kb (keySyms (a :: k) ++ st) sb cd cb
      ou [] np pb) (WSym.tok a) (keySyms k) (by simp [keySyms])
    simp only [wska_at_kbk, wska_key, wska_kbk] at h1
    have h2 := step_gsrd_match { w with sym := some (WSym.tok a) }
      (wska (keySyms k) (WSym.tok a :: kb) (keySyms (a :: k) ++ st) sb cd cb ou [] np pb) a
      (keySyms k ++ st) (by simp [keySyms]) rfl
    simp only [wska_at_sbk, wska_str, wska_sbk] at h2
    obtain ⟨w', h3⟩ := ih (WSym.tok a :: kb) (WSym.tok a :: sb) st
      ⟨some (WSym.tok a), true, w.hit⟩
    refine ⟨w', ?_⟩
    have hk : (keySyms (a :: k)).reverse ++ kb = (keySyms k).reverse ++ (WSym.tok a :: kb) := by
      simp only [keySyms, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append]
    have hs : (keySyms (a :: k)).reverse ++ sb = (keySyms k).reverse ++ (WSym.tok a :: sb) := by
      simp only [keySyms, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append]
    rw [hk, hs, show 2 * (a :: k).length + 1 = 1 + 1 + (2 * k.length + 1) from by
      simp only [List.length_cons]; omega]
    exact RunsTo.trans (RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)) h3

/-- A record whose head does not match, moved aside with the head put back. -/
theorem genRec_miss (cd cb ou np pb : List WSym) :
    ∀ (k r : List Tok) (kb sb rest : List WSym) (w : WSt), ¬ (k.isPrefixOf r) →
      ∃ (j : Nat) (w' : WSt), j ≤ 3 * r.length + 2 * k.length + kb.length + 4 ∧
        RunsTo wProgram j
          (wcfg .gcmp w (wska (keySyms k) kb (recSyms r ++ rest) sb cd cb ou [] np pb))
          (wcfg .gcmp w' (wska (kb.reverse ++ keySyms k) [] rest ((recSyms r).reverse ++ sb)
            cd cb ou [] np pb)) := by
  intro k
  induction k with
  | nil =>
    intro r kb sb rest w hp
    exact absurd (by simp [List.isPrefixOf]) hp
  | cons a k ih =>
    intro r kb sb rest w hp
    have hkey : keySyms (a :: k) = WSym.tok a :: keySyms k := by
      simp only [keySyms, List.map_cons]
    cases r with
    | nil =>
      -- the record ends where the head still has symbols
      have h1 := step_gcmp_cons w (wska (keySyms (a :: k)) kb (recSyms [] ++ rest) sb cd cb
        ou [] np pb) (WSym.tok a) (keySyms k) (by rw [wska_at_key, hkey])
      simp only [wska_at_kbk, wska_key, wska_kbk] at h1
      have h2 := step_gsrd_sep { w with sym := some (WSym.tok a) }
        (wska (keySyms k) (WSym.tok a :: kb) (recSyms [] ++ rest) sb cd cb ou [] np pb) rest
        (by simp [recSyms])
      simp only [wska_at_sbk, wska_str, wska_sbk] at h2
      have h3 := xfer_run (src := WStk.kbk) (dst := WStk.key) (self := WLbl.gnext)
        (cont := WLbl.gcmp) (upd := fun w => { w with sym := none }) rfl (by decide)
        (WSym.tok a :: kb) ⟨some .sep, (some (WSym.tok a) == some WSym.sep), w.hit⟩
        (wska (keySyms k) (WSym.tok a :: kb) rest (WSym.sep :: sb) cd cb ou [] np pb) rfl
      simp only [wska_at_key, wska_kbk, wska_key] at h3
      have hk : (WSym.tok a :: kb).reverse ++ keySyms k = kb.reverse ++ keySyms (a :: k) := by
        rw [hkey]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [hk] at h3
      have hsb : (recSyms ([] : List Tok)).reverse ++ sb = WSym.sep :: sb := by
        simp [recSyms]
      have hchain := RunsTo.trans (RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)) h3
      rw [← hsb] at hchain
      refine ⟨_, _, ?_, hchain⟩
      simp only [List.length_cons, List.length_nil]
      omega
    | cons b r =>
      have hrec : recSyms (b :: r) ++ rest = WSym.tok b :: (recSyms r ++ rest) := by
        simp only [recSyms, List.map_cons, List.cons_append]
      have h1 := step_gcmp_cons w (wska (keySyms (a :: k)) kb (recSyms (b :: r) ++ rest) sb cd cb
        ou [] np pb) (WSym.tok a) (keySyms k) (by rw [wska_at_key, hkey])
      simp only [wska_at_kbk, wska_key, wska_kbk] at h1
      by_cases hab : a = b
      · -- the symbols agree, so the head's tail must disagree
        subst hab
        have hp' : ¬ (k.isPrefixOf r) := by
          intro hc
          exact hp (by simp [List.isPrefixOf, hc])
        have h2 := step_gsrd_match { w with sym := some (WSym.tok a) }
          (wska (keySyms k) (WSym.tok a :: kb) (recSyms (a :: r) ++ rest) sb cd cb ou [] np pb)
          a (recSyms r ++ rest) (by rw [wska_at_str, hrec]) rfl
        simp only [wska_at_sbk, wska_str, wska_sbk] at h2
        obtain ⟨j, w', hj, h3⟩ := ih r (WSym.tok a :: kb) (WSym.tok a :: sb) rest
          ⟨some (WSym.tok a), true, w.hit⟩ hp'
        have hk : (WSym.tok a :: kb).reverse ++ keySyms k
            = kb.reverse ++ keySyms (a :: k) := by
          rw [hkey]
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        have hsb : (recSyms r).reverse ++ (WSym.tok a :: sb)
            = (recSyms (a :: r)).reverse ++ sb := by
          simp only [recSyms, List.map_cons, List.reverse_cons, List.reverse_append,
            List.append_assoc, List.cons_append, List.reverse_nil,
            List.nil_append]
        rw [hk, hsb] at h3
        have hchain := RunsTo.trans (RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)) h3
        refine ⟨_, _, ?_, hchain⟩
        simp only [List.length_cons] at hj ⊢
        omega
      · -- the symbols differ: the rest of the record is moved aside
        have h2 := step_gsrd_miss { w with sym := some (WSym.tok a) }
          (wska (keySyms k) (WSym.tok a :: kb) (recSyms (b :: r) ++ rest) sb cd cb ou [] np pb)
          b (recSyms r ++ rest) (by rw [wska_at_str, hrec]) (by
            intro hc
            simp only [Option.some.injEq, WSym.tok.injEq] at hc
            exact hab hc)
        simp only [wska_at_sbk, wska_str, wska_sbk] at h2
        obtain ⟨w2, h3⟩ := moveRec_run (src := WStk.str) (dst := WStk.sbk) (self := WLbl.gskip)
          (cont := WLbl.gnext) (done := WLbl.gfkey) rfl (by decide) r rest
          ⟨some (WSym.tok b), false, w.hit⟩
          (wska (keySyms k) (WSym.tok a :: kb) (recSyms r ++ rest) (WSym.tok b :: sb) cd cb
            ou [] np pb) (by simp [recSyms])
        simp only [wska_at_sbk, wska_str, wska_sbk] at h3
        have h4 := xfer_run (src := WStk.kbk) (dst := WStk.key) (self := WLbl.gnext)
          (cont := WLbl.gcmp) (upd := fun w => { w with sym := none }) rfl (by decide)
          (WSym.tok a :: kb) w2
          (wska (keySyms k) (WSym.tok a :: kb) rest
            ((recSyms r).reverse ++ (WSym.tok b :: sb)) cd cb ou [] np pb) rfl
        simp only [wska_at_key, wska_kbk, wska_key] at h4
        have hk : (WSym.tok a :: kb).reverse ++ keySyms k = kb.reverse ++ keySyms (a :: k) := by
          rw [hkey]
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        rw [hk] at h4
        have hsb : (recSyms r).reverse ++ (WSym.tok b :: sb)
            = (recSyms (b :: r)).reverse ++ sb := by
          simp only [recSyms, List.map_cons, List.reverse_cons, List.reverse_append,
            List.append_assoc, List.cons_append, List.reverse_nil,
            List.nil_append]
        have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.one h1)
          (RunsTo.one h2)) h3) h4
        rw [hsb] at hchain
        refine ⟨_, _, ?_, hchain⟩
        simp only [List.length_cons]
        omega

/-- **A record whose head matches**, with the record moved aside, its tail copied, and the new
head written: the generated record lands on the output stack and the machine is at the next
record's comparison with the head and the new head both restored. -/
theorem genRec_match (cd cb : List WSym) (k tail p : List Tok) (sb ou rest : List WSym)
    (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j = 3 * k.length + 2 * tail.length + 2 * p.length + 7 ∧
      RunsTo wProgram j
        (wcfg .gcmp w (wska (keySyms k) [] (recSyms (k ++ tail) ++ rest) sb cd cb ou []
          (keySyms p).reverse []))
        (wcfg .gcmp w' (wska (keySyms k) [] rest ((recSyms (k ++ tail)).reverse ++ sb) cd cb
          (recSyms (p ++ tail) ++ ou) [] (keySyms p).reverse [])) := by
  have hsplit : recSyms (k ++ tail) ++ rest
      = keySyms k ++ (tail.map WSym.tok ++ WSym.sep :: rest) := by
    simp only [recSyms, keySyms, List.map_append, List.append_assoc, List.singleton_append]
  obtain ⟨w1, h1⟩ := glock_match cd cb ou (keySyms p).reverse [] k [] sb
    (tail.map WSym.tok ++ WSym.sep :: rest) w
  simp only [List.append_nil] at h1
  obtain ⟨w2, h2⟩ := moveRec2_run (src := WStk.str) (d1 := WStk.sbk) (d2 := WStk.obk)
    (self := WLbl.gend) (cont := WLbl.gsep) (done := WLbl.gfkey) rfl (by decide) (by decide)
    (by decide) tail rest w1
    (wska [] (keySyms k).reverse (tail.map WSym.tok ++ WSym.sep :: rest)
      ((keySyms k).reverse ++ sb) cd cb ou [] (keySyms p).reverse []) rfl
  simp only [wska_at_sbk, wska_at_obk, wska_str, wska_sbk, wska_obk, List.append_nil] at h2
  have h3 := step_gsep w2 (wska [] (keySyms k).reverse rest
    ((recSyms tail).reverse ++ ((keySyms k).reverse ++ sb)) cd cb ou
    (tail.map WSym.tok).reverse (keySyms p).reverse [])
  simp only [wska_at_out, wska_out] at h3
  have h4 := xfer_run (src := WStk.obk) (dst := WStk.out) (self := WLbl.gtail)
    (cont := WLbl.ghead) (upd := fun w => { w with sym := none }) rfl (by decide)
    (tail.map WSym.tok).reverse w2
    (wska [] (keySyms k).reverse rest ((recSyms tail).reverse ++ ((keySyms k).reverse ++ sb))
      cd cb (WSym.sep :: ou) (tail.map WSym.tok).reverse (keySyms p).reverse []) rfl
  simp only [wska_at_out, wska_obk, wska_out, List.reverse_reverse,
    List.length_reverse] at h4
  have h5 := xfer2_run (src := WStk.npre) (d1 := WStk.out) (d2 := WStk.pbk)
    (self := WLbl.ghead) (cont := WLbl.gnpr) (upd := fun w => { w with sym := none }) rfl
    (by decide) (by decide) (by decide) (keySyms p).reverse { w2 with sym := none }
    (wska [] (keySyms k).reverse rest ((recSyms tail).reverse ++ ((keySyms k).reverse ++ sb))
      cd cb (tail.map WSym.tok ++ WSym.sep :: ou) [] (keySyms p).reverse []) rfl
  simp only [wska_at_out, wska_at_pbk, wska_npre, wska_out, wska_pbk,
    List.reverse_reverse, List.length_reverse, List.append_nil] at h5
  have h6 := xfer_run (src := WStk.pbk) (dst := WStk.npre) (self := WLbl.gnpr)
    (cont := WLbl.gnext) (upd := fun w => { w with sym := none }) rfl (by decide)
    (keySyms p) { w2 with sym := none }
    (wska [] (keySyms k).reverse rest ((recSyms tail).reverse ++ ((keySyms k).reverse ++ sb))
      cd cb (keySyms p ++ (tail.map WSym.tok ++ WSym.sep :: ou)) [] [] (keySyms p)) rfl
  simp only [wska_at_npre, wska_pbk, wska_npre, List.append_nil] at h6
  have h7 := xfer_run (src := WStk.kbk) (dst := WStk.key) (self := WLbl.gnext)
    (cont := WLbl.gcmp) (upd := fun w => { w with sym := none }) rfl (by decide)
    (keySyms k).reverse { w2 with sym := none }
    (wska [] (keySyms k).reverse rest ((recSyms tail).reverse ++ ((keySyms k).reverse ++ sb))
      cd cb (keySyms p ++ (tail.map WSym.tok ++ WSym.sep :: ou)) [] (keySyms p).reverse []) rfl
  simp only [wska_at_key, wska_kbk, wska_key, List.reverse_reverse,
    List.length_reverse, List.append_nil] at h7
  have hsb : (recSyms tail).reverse ++ ((keySyms k).reverse ++ sb)
      = (recSyms (k ++ tail)).reverse ++ sb := by
    simp only [recSyms, keySyms, List.map_append, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.append_assoc, List.singleton_append]
  have hout : keySyms p ++ (tail.map WSym.tok ++ WSym.sep :: ou)
      = recSyms (p ++ tail) ++ ou := by
    simp only [recSyms, keySyms, List.map_append, List.append_assoc, List.singleton_append]
  rw [hsplit]
  have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
    (RunsTo.trans h1 h2) (RunsTo.one h3)) h4) h5) h6) h7
  rw [hsb, hout] at hchain
  refine ⟨_, _, ?_, hchain⟩
  simp only [keySyms, List.length_map]
  omega

/-! ## The whole scan

One record at a time, with the frozen table moved aside and put back: the generated records are
`genRecs`, newest first, which is the order a stack produces. -/

theorem storeSyms_append (l m : List (List Tok)) :
    storeSyms (l ++ m) = storeSyms l ++ storeSyms m := by
  simp only [storeSyms, List.flatMap_append]

theorem genRecs_nil (k p : List Tok) : genRecs k p [] = [] := by
  simp only [genRecs, List.filter_nil, List.map_nil]

theorem genRecs_cons_match (k p r : List Tok) (rs : List (List Tok))
    (h : k.isPrefixOf r = true) :
    genRecs k p (r :: rs) = (p ++ r.drop k.length) :: genRecs k p rs := by
  simp only [genRecs, List.filter_cons, h, ite_true, List.map_cons]

theorem genRecs_cons_miss (k p r : List Tok) (rs : List (List Tok))
    (h : k.isPrefixOf r = false) : genRecs k p (r :: rs) = genRecs k p rs := by
  simp only [genRecs, List.filter_cons, h, Bool.false_eq_true, ite_false]

/-- **The generation scan.** Every record of the frozen table is read once; the table and the
head are left for the finish to restore, and the output stack holds one record per match. -/
theorem genScan_run (W : Nat) (k p : List Tok) (cd cb : List WSym) (hK : k.length ≤ W)
    (_hP : p.length ≤ W) :
    ∀ (rs : List (List Tok)) (sb ou : List WSym) (w : WSt), (∀ r ∈ rs, r.length ≤ W) →
      ∃ (j : Nat) (w' : WSt) (pa q : List WSym),
        j ≤ rs.length * genStep W k.length p.length + 2 ∧ pa ++ q = keySyms k ∧
        RunsTo wProgram j
          (wcfg .gcmp w (wska (keySyms k) [] (storeSyms rs) sb cd cb ou []
            (keySyms p).reverse []))
          (wcfg .gfkey w' (wska q pa.reverse [] ((storeSyms rs).reverse ++ sb) cd cb
            (storeSyms (genRecs k p rs).reverse ++ ou) [] (keySyms p).reverse [])) := by
  intro rs
  induction rs with
  | nil =>
    intro sb ou w _
    simp only [storeSyms, List.flatMap_nil, List.reverse_nil, List.nil_append,
      genRecs_nil, List.length_nil, Nat.zero_mul, Nat.zero_add]
    cases k with
    | nil =>
      have h1 := step_gcmp_nil w (wska (keySyms ([] : List Tok)) [] [] sb cd cb ou []
        (keySyms p).reverse []) (by simp [keySyms])
      have h2 := step_moveRec2_nil (L := WLbl.gend) (src := WStk.str) (d1 := WStk.sbk)
        (d2 := WStk.obk) (self := WLbl.gend) (cont := WLbl.gsep) (done := WLbl.gfkey) rfl
        { w with sym := none } (wska (keySyms ([] : List Tok)) [] [] sb cd cb ou []
          (keySyms p).reverse []) rfl
      have hrun : RunsTo wProgram 2
          (wcfg .gcmp w (wska (keySyms ([] : List Tok)) [] [] sb cd cb ou []
            (keySyms p).reverse []))
          (wcfg .gfkey ⟨none, w.eq, w.hit⟩
            (wska ([] : List WSym) ([] : List WSym).reverse [] sb cd cb ou []
              (keySyms p).reverse [])) := by
        simpa [keySyms] using RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)
      exact ⟨2, _, [], [], le_rfl, rfl, hrun⟩
    | cons a k' =>
      have h1 := step_gcmp_cons w (wska (keySyms (a :: k')) [] [] sb cd cb ou []
        (keySyms p).reverse []) (WSym.tok a) (keySyms k') (by simp [keySyms])
      simp only [wska_at_kbk, wska_key, wska_kbk] at h1
      have h2 := step_gsrd_nil { w with sym := some (WSym.tok a) }
        (wska (keySyms k') [WSym.tok a] [] sb cd cb ou [] (keySyms p).reverse []) rfl
      have hrun : RunsTo wProgram 2
          (wcfg .gcmp w (wska (keySyms (a :: k')) [] [] sb cd cb ou []
            (keySyms p).reverse []))
          (wcfg .gfkey ⟨none, w.eq, w.hit⟩
            (wska (keySyms k') [WSym.tok a].reverse [] sb cd cb ou []
              (keySyms p).reverse [])) := by
        simpa using RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)
      exact ⟨2, _, [WSym.tok a], keySyms k', le_rfl, by simp [keySyms], hrun⟩
  | cons r rs ih =>
    intro sb ou w hw
    have hr : r.length ≤ W := hw r (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, x.length ≤ W := fun x hx => hw x (List.mem_cons_of_mem r hx)
    have hmul : rs.length * genStep W k.length p.length + genStep W k.length p.length
        = (rs.length + 1) * genStep W k.length p.length := (Nat.succ_mul ..).symm
    rw [storeSyms_cons]
    by_cases hp : k.isPrefixOf r = true
    · obtain ⟨tail, htail⟩ : ∃ tail, r = k ++ tail := by
        obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hp
        exact ⟨t, ht.symm⟩
      obtain ⟨j1, w1, hj1, h1⟩ := genRec_match cd cb k tail p sb ou (storeSyms rs) w
      rw [← htail] at h1
      obtain ⟨j2, w2, pa, q, hj2, hpq, h2⟩ := ih ((recSyms r).reverse ++ sb)
        (recSyms (p ++ tail) ++ ou) w1 hrs
      have hdrop : r.drop k.length = tail := by
        rw [htail, List.drop_left]
      have hgen : storeSyms (genRecs k p (r :: rs)).reverse
          = storeSyms (genRecs k p rs).reverse ++ recSyms (p ++ tail) := by
        rw [genRecs_cons_match k p r rs hp, hdrop, List.reverse_cons, storeSyms_append]
        simp only [storeSyms, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine ⟨j1 + j2, w2, pa, q, ?_, hpq, ?_⟩
      · have htl : tail.length ≤ W := by
          rw [htail, List.length_append] at hr
          omega
        have hstep : j1 ≤ genStep W k.length p.length := by
          rw [hj1, genStep]
          omega
        rw [List.length_cons]
        omega
      · simp only [hgen, List.reverse_append, List.append_assoc]
        exact RunsTo.trans h1 h2
    · have hpf : k.isPrefixOf r = false := by
        cases hpc : k.isPrefixOf r with
        | false => rfl
        | true => exact absurd hpc hp
      obtain ⟨j1, w1, hj1, h1⟩ := genRec_miss cd cb ou (keySyms p).reverse [] k r [] sb
        (storeSyms rs) w (by rw [hpf]; simp)
      simp only [List.reverse_nil, List.nil_append, List.length_nil] at h1 hj1
      obtain ⟨j2, w2, pa, q, hj2, hpq, h2⟩ := ih ((recSyms r).reverse ++ sb) ou w1 hrs
      refine ⟨j1 + j2, w2, pa, q, ?_, hpq, ?_⟩
      · have hstep : j1 ≤ genStep W k.length p.length := by
          rw [genStep]
          omega
        rw [List.length_cons]
        omega
      · simp only [genRecs_cons_miss k p r rs hpf, List.reverse_append, List.append_assoc]
        exact RunsTo.trans h1 h2

/-! ## The generation operation, and the round it starts

`gen_run` is the operation: from a **frozen** table it produces one record per match, with the
table and both heads restored. `genMove_run` hands those records to the candidate stack, and
`round_run` composes the two with `union_run` — a whole machine round for the rules the
generation step covers. -/

/-- **The generation operation.** The table is put back exactly as it was found, so the snapshot
the scan read is still the snapshot afterwards; what it produced is on the output stack. -/
theorem gen_run (W : Nat) (k p : List Tok) (rs : List (List Tok)) (cd cb : List WSym)
    (hK : k.length ≤ W) (hP : p.length ≤ W) (hW : ∀ r ∈ rs, r.length ≤ W) :
    ∃ (j : Nat) (w' : WSt), j ≤ genBound W k.length p.length rs.length ∧
      RunsTo wProgram j
        (wcfg .gcmp wStart
          (wska (keySyms k) [] (storeSyms rs) [] cd cb [] [] (keySyms p).reverse []))
        (wcfg .gmv w' (wska (keySyms k) [] (storeSyms rs) [] cd cb
          (storeSyms (genRecs k p rs).reverse) [] (keySyms p).reverse [])) := by
  obtain ⟨j, w1, pa, q, hj, hpq, hrun⟩ := genScan_run W k p cd cb hK hP rs [] [] wStart hW
  simp only [List.append_nil] at hrun
  have hk := xfer_run (src := WStk.kbk) (dst := WStk.key) (self := WLbl.gfkey)
    (cont := WLbl.gfstr) (upd := fun w => { w with sym := none }) rfl (by decide)
    pa.reverse w1
    (wska q pa.reverse [] (storeSyms rs).reverse cd cb (storeSyms (genRecs k p rs).reverse) []
      (keySyms p).reverse []) rfl
  simp only [wska_at_key, wska_kbk, wska_key, List.reverse_reverse, List.length_reverse] at hk
  rw [hpq] at hk
  have hs := xfer_run (src := WStk.sbk) (dst := WStk.str) (self := WLbl.gfstr)
    (cont := WLbl.gmv) (upd := fun w => { w with sym := none }) rfl (by decide)
    (storeSyms rs).reverse { w1 with sym := none }
    (wska (keySyms k) [] [] (storeSyms rs).reverse cd cb
      (storeSyms (genRecs k p rs).reverse) [] (keySyms p).reverse []) rfl
  simp only [wska_at_str, wska_sbk, wska_str, List.reverse_reverse, List.length_reverse,
    List.append_nil] at hs
  have hsl : (storeSyms rs).length ≤ rs.length * (W + 1) := storeSyms_length_le W rs hW
  have hpal : pa.length ≤ k.length := by
    have h' : pa.length ≤ (keySyms k).length := by
      rw [← hpq, List.length_append]
      omega
    rw [keySyms_length] at h'
    omega
  refine ⟨j + (pa.length + 1) + ((storeSyms rs).length + 1), _, ?_, RunsTo.trans
    (RunsTo.trans hrun hk) hs⟩
  rw [genBound]
  omega

/-- The handover's dispatch: with the slot builder's mark absent, the handover is taken. -/
theorem step_gmv_pass (w : WSt) (s : WStk → List WSym)
    (hcd : ∀ x ∈ (s .cand).head?, x ≠ WSym.gmark) :
    ∃ (w' : WSt), TM2.step wProgram (wcfg .gmv w s) = some (wcfg .gmv0 w' s) := by
  cases hc : s .cand with
  | nil =>
    refine ⟨{ w with sym := none }, ?_⟩
    show some (TM2.stepAux (wProgram .gmv) w s) = _
    simp only [wProgram, TM2.stepAux, hc, List.head?_nil, List.tail_nil]
    rw [upd_self hc]
    rfl
  | cons x xs =>
    have hx : x ≠ WSym.gmark := hcd x (by rw [hc]; simp)
    have hb : ((some x == some WSym.gmark) = false) := by
      simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
      exact hx
    refine ⟨{ w with sym := some x }, ?_⟩
    show some (TM2.stepAux (wProgram .gmv) w s) = _
    simp only [wProgram, TM2.stepAux, hc, List.head?_cons, List.tail_cons, hb, Bool.cond_false,
      Option.isNone_some, Option.getD_some, Function.update_idem, Function.update_self]
    rw [← hc, upd_id]
    rfl

/-- **The handover**: the generated records are moved twice, so their symbols keep their order,
and the new head is dropped — the candidate loop is entered with nothing but the table and the
candidates. The slot builder's mark is absent, so the handover is taken. -/
theorem genMove_run (ky st cd ou np : List WSym) (w : WSt)
    (hcd : ∀ x ∈ cd.head?, x ≠ WSym.gmark) :
    ∃ (w' : WSt), RunsTo wProgram (1 + (ou.length + 1) + (ou.length + 1) + (np.length + 1))
      (wcfg .gmv w (wska ky [] st [] cd [] ou [] np []))
      (wcfg .loop w' (wsk ky [] st [] (ou ++ cd) [])) := by
  obtain ⟨w0, h0⟩ := step_gmv_pass w (wska ky [] st [] cd [] ou [] np [])
    (by rw [wska_at_cand]; exact hcd)
  have h1 := xfer_run (src := WStk.out) (dst := WStk.obk) (self := WLbl.gmv0)
    (cont := WLbl.gmv2) (upd := fun w => { w with sym := none }) rfl (by decide) ou w0
    (wska ky [] st [] cd [] ou [] np []) rfl
  simp only [wska_at_obk, wska_out, wska_obk, List.append_nil] at h1
  have h2 := xfer_run (src := WStk.obk) (dst := WStk.cand) (self := WLbl.gmv2)
    (cont := WLbl.gclr) (upd := fun w => { w with sym := none }) rfl (by decide) ou.reverse
    { w0 with sym := none } (wska ky [] st [] cd [] [] ou.reverse np []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h2
  have h3 := drain_run (src := WStk.npre) (self := WLbl.gclr) (cont := WLbl.loop) rfl np
    { sym := none, eq := w0.eq, hit := w0.hit }
    (wska ky [] st [] (ou ++ cd) [] [] [] np []) rfl
  simp only [wska_npre] at h3
  have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.one h0) h1) h2) h3
  exact ⟨_, by rw [wsk_eq]; exact hchain⟩

theorem genRecs_length (k p : List Tok) (rs : List (List Tok)) :
    (genRecs k p rs).length ≤ rs.length := by
  rw [genRecs, List.length_map]
  exact List.length_filter_le _ _

theorem genRecs_width (W P : Nat) (k p : List Tok) (rs : List (List Tok))
    (hW : ∀ r ∈ rs, r.length ≤ W) (hP : p.length ≤ P) :
    ∀ c ∈ genRecs k p rs, c.length ≤ W + P := by
  intro c hc
  rw [genRecs] at hc
  obtain ⟨r, hr, hrc⟩ := List.mem_map.1 hc
  have hrmem : r ∈ rs := List.mem_of_mem_filter hr
  have hrl : r.length ≤ W := hW r hrmem
  have : c.length = p.length + (r.drop k.length).length := by
    rw [← hrc, List.length_append]
  have hd : (r.drop k.length).length ≤ r.length := by
    rw [List.length_drop]
    omega
  omega

/-- **One machine round** for a rule the generation step covers: generate from the frozen table,
hand the candidates over, and union them in. The table the machine halts with is the old table
with the generated records inserted — duplicates suppressed by `insert`. -/
theorem round_run (W : Nat) (k p : List Tok) (rs : List (List Tok))
    (hK : k.length ≤ W) (hP : p.length ≤ W) (hW : ∀ r ∈ rs, r.length ≤ W) :
    ∃ (j : Nat) (w' : WSt), j ≤ roundBound W k.length p.length rs.length ∧
      RunsTo wProgram j
        (wcfg .gcmp wStart
          (wska (keySyms k) [] (storeSyms rs) [] [] [] [] [] (keySyms p).reverse []))
        (wcfg .over w'
          (wsk [] [] (storeSyms (insertAllRec (genRecs k p rs).reverse rs)) [] [] [])) := by
  obtain ⟨j1, w1, hj1, h1⟩ := gen_run W k p rs [] [] hK hP hW
  obtain ⟨w2, h2⟩ := genMove_run (keySyms k) (storeSyms rs) []
    (storeSyms (genRecs k p rs).reverse) (keySyms p).reverse w1 (by simp)
  simp only [List.append_nil] at h2
  obtain ⟨j3, w3, hj3, h3⟩ := union_run (W + p.length) StopMark.nil
    (genRecs k p rs).reverse rs (keySyms k) w2
    (fun r hr => by
      have := hW r hr
      omega)
    (fun c hc => genRecs_width W p.length k p rs hW le_rfl c (List.mem_reverse.1 hc))
    (by rw [keySyms_length]; omega)
  simp only [List.append_nil] at h3
  have hlen : (storeSyms (genRecs k p rs).reverse).length
      ≤ rs.length * (W + p.length + 1) := by
    have h := storeSyms_length_le (W + p.length) (genRecs k p rs).reverse
      (fun c hc => genRecs_width W p.length k p rs hW le_rfl c (List.mem_reverse.1 hc))
    have h2' : (genRecs k p rs).reverse.length ≤ rs.length := by
      rw [List.length_reverse]
      exact genRecs_length k p rs
    have h3' : (genRecs k p rs).reverse.length * (W + p.length + 1)
        ≤ rs.length * (W + p.length + 1) := Nat.mul_le_mul_right _ h2'
    omega
  have hul : (genRecs k p rs).reverse.length ≤ rs.length := by
    rw [List.length_reverse]
    exact genRecs_length k p rs
  have humono : unionBound (W + p.length) rs.length (genRecs k p rs).reverse.length
      ≤ unionBound (W + p.length) rs.length rs.length := by
    rw [unionBound, unionBound]
    have hs : (rs.length + (genRecs k p rs).reverse.length) * (W + p.length + 1)
        ≤ (rs.length + rs.length) * (W + p.length + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h := stepBound_mono (W := W + p.length) hs
      (show rs.length + (genRecs k p rs).reverse.length ≤ rs.length + rs.length by omega)
    have h2' : (genRecs k p rs).reverse.length
        * stepBound ((rs.length + (genRecs k p rs).reverse.length) * (W + p.length + 1))
          (W + p.length) (rs.length + (genRecs k p rs).reverse.length)
        ≤ rs.length * stepBound ((rs.length + rs.length) * (W + p.length + 1))
          (W + p.length) (rs.length + rs.length) :=
      Nat.le_trans (Nat.mul_le_mul_right _ hul) (Nat.mul_le_mul_left _ h)
    omega
  refine ⟨j1 + (1 + ((storeSyms (genRecs k p rs).reverse).length + 1)
      + ((storeSyms (genRecs k p rs).reverse).length + 1) + ((keySyms p).reverse.length + 1))
      + j3, w3, ?_, RunsTo.trans (RunsTo.trans h1 h2) h3⟩
  rw [roundBound, genMoveBound]
  rw [List.length_reverse, keySyms_length] at *
  omega

/-! ## The generation step, on edges

A record's head is its edge's source and letter, so the scan's prefix match **is**
`Obligation.edgesFrom`, and the rehead replaces exactly the source and the letter. -/

/-- Matching an edge record's head decides the edge's source and letter — because the head's two
fields decode. -/
theorem edgeHead_prefix_iff (q : Nat ⊕ Nat) (γ : Nat) (e : Edge (Nat ⊕ Nat) Nat) :
    (edgeHead q γ).isPrefixOf (encEdge e) = true ↔ (e.source = q ∧ e.letter = γ) := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 h
    rw [edgeHead, List.append_assoc] at ht
    have h1 : decState (encEdge e) = some (q, encNat γ ++ t) := by
      rw [← ht, Silmaril.Proofs.Computability.Pds.Encode.decState_encState]
    have h2 : decState (encEdge e)
        = some (e.source, encNat e.letter ++ encListWith encState e.targets) := by
      rw [encEdge, List.append_assoc,
        Silmaril.Proofs.Computability.Pds.Encode.decState_encState]
    rw [h1] at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    have h3 : decNat (encNat γ ++ t) = some (γ, t) :=
      Silmaril.Proofs.Computability.Pds.Encode.decNat_encNat γ t
    rw [h2.2, Silmaril.Proofs.Computability.Pds.Encode.decNat_encNat] at h3
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    exact ⟨h2.1.symm, h3.1⟩
  · intro ⟨hs, hl⟩
    refine List.isPrefixOf_iff_prefix.2 ⟨encListWith encState e.targets, ?_⟩
    rw [edgeHead, encEdge, hs, hl, List.append_assoc]

theorem edgeHead_prefix (q : Nat ⊕ Nat) (γ : Nat) (e : Edge (Nat ⊕ Nat) Nat) :
    ((edgeHead q γ).isPrefixOf (encEdge e)) = (e.source == q && e.letter == γ) := by
  cases h : (edgeHead q γ).isPrefixOf (encEdge e) with
  | true =>
    obtain ⟨h1, h2⟩ := (edgeHead_prefix_iff q γ e).1 h
    rw [h1, h2]
    simp
  | false =>
    have hnot : ¬ (e.source = q ∧ e.letter = γ) := by
      intro hc
      rw [(edgeHead_prefix_iff q γ e).2 hc] at h
      exact absurd h (by simp)
    by_cases hs : e.source = q
    · by_cases hl : e.letter = γ
      · exact absurd ⟨hs, hl⟩ hnot
      · simp [hl]
    · simp [hs]


/-- And on a match, dropping the head leaves the obligation list's encoding — so writing a new
head makes the record of the edge with a new source and letter and the **same** obligations. -/
theorem edgeHead_drop (q : Nat ⊕ Nat) (γ : Nat) (src pop : Nat) (e : Edge (Nat ⊕ Nat) Nat)
    (hs : e.source = q) (hl : e.letter = γ) :
    edgeHead (Sum.inl src) pop ++ (encEdge e).drop (edgeHead q γ).length
      = encEdge ⟨Sum.inl src, pop, e.targets⟩ := by
  have henc : encEdge e = edgeHead q γ ++ encListWith encState e.targets := by
    rw [encEdge, edgeHead, hs, hl, List.append_assoc]
  rw [henc, List.drop_left, edgeHead, encEdge, List.append_assoc]

/-- **The generation step is `edgesFrom` with a rehead.** -/
theorem genRecs_edges (q : Nat ⊕ Nat) (γ : Nat) (src pop : Nat)
    (es : List (Edge (Nat ⊕ Nat) Nat)) :
    genRecs (edgeHead q γ) (edgeHead (Sum.inl src) pop) (es.map encEdge)
      = (genEdges q γ src pop es).map encEdge := by
  rw [genRecs, genEdges, List.filter_map, List.map_map, List.map_map]
  have hfil : (fun r => (edgeHead q γ).isPrefixOf r) ∘ encEdge
      = fun e => e.source == q && e.letter == γ := by
    funext e
    show (edgeHead q γ).isPrefixOf (encEdge e) = _
    rw [edgeHead_prefix]
  rw [hfil]
  refine List.map_congr_left ?_
  intro e he
  have hmem := List.of_mem_filter he
  simp only [Bool.and_eq_true, beq_iff_eq] at hmem
  show edgeHead (Sum.inl src) pop ++ (encEdge e).drop (edgeHead q γ).length = _
  exact edgeHead_drop q γ src pop e hmem.1 hmem.2

/-! ## Against the saturation round

For a rule with one target whose replacement word is one letter, `satCandidates` is exactly
what the generation step produces: the lead sets of a one-letter word are the obligation lists
of the edges that read it, and on a table of **canonical** obligation lists — which the
validator decides — the canonicalization is the identity. -/

/-- Choosing one lead set per target of a one-letter word: there is exactly one choice, the
targets themselves. -/
theorem sections_base (A : Automaton (Nat ⊕ Nat) Nat) :
    ∀ (ts : List (Nat ⊕ Nat)),
      ((ts.map fun s => leadSets A s ([] : List Nat)).sections).map List.flatten = [ts] := by
  intro ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have hbase : leadSets A t ([] : List Nat) = [[t]] := rfl
    rw [List.map_cons, hbase, List.sections]
    have h1 : ((ts.map fun s => leadSets A s ([] : List Nat)).sections).flatMap
          (fun s => ([[t]] : List (List (Nat ⊕ Nat))).map fun a => a :: s)
        = ((ts.map fun s => leadSets A s ([] : List Nat)).sections).map fun s => [t] :: s := by
      simp only [List.map_cons, List.map_nil]
      induction (ts.map fun s => leadSets A s ([] : List Nat)).sections with
      | nil => rfl
      | cons x xs ih2 => simpa using ih2
    rw [h1, List.map_map]
    have h2 : (List.flatten ∘ fun s : List (List (Nat ⊕ Nat)) => [t] :: s)
        = (fun l : List (Nat ⊕ Nat) => t :: l) ∘ List.flatten := by
      funext s
      simp
    rw [h2, ← List.map_map, ih]
    rfl

theorem flatMap_singleton_map {α β : Type} (f : α → β) :
    ∀ (l : List α), l.flatMap (fun a => [f a]) = l.map f := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- The lead sets of a one-letter word are the obligation lists of the edges reading it. -/
theorem leadSets_single (A : Automaton (Nat ⊕ Nat) Nat) (q : Nat ⊕ Nat) (γ : Nat) :
    leadSets A q [γ] = (Obligation.edgesFrom A q γ).map Edge.targets := by
  have hbody : (fun e : Edge (Nat ⊕ Nat) Nat =>
      ((e.targets.map fun s => leadSets A s ([] : List Nat)).sections).map List.flatten)
      = fun e : Edge (Nat ⊕ Nat) Nat => [e.targets] := by
    funext e
    exact sections_base A e.targets
  rw [leadSets, hbody, Obligation.edgesFrom]
  exact flatMap_singleton_map Edge.targets _

/-- **The round's candidates for a one-target, one-letter rule**: one per edge of the table out
of the target's location reading its letter, with the rule's source and popped symbol and the
edge's own obligations, canonicalized. -/
theorem satCandidates_single (states : List (Nat ⊕ Nat)) (src pop loc γ : Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) :
    satCandidates states ⟨[⟨src, pop, [⟨loc, [γ]⟩]⟩]⟩ A
      = (Obligation.edgesFrom A (Sum.inl loc) γ).map
          fun e => ⟨Sum.inl src, pop, canon states e.targets⟩ := by
  have hsec : (([leadSets A (Sum.inl loc) [γ]] : List (List (List (Nat ⊕ Nat)))).sections)
      = (leadSets A (Sum.inl loc) [γ]).map fun T => [T] := by
    rw [List.sections, List.sections]
    simp
  simp only [satCandidates, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_cons, List.map_nil]
  rw [hsec, List.map_map, leadSets_single, List.map_map]
  refine List.map_congr_left ?_
  intro e _
  simp only [Function.comp_apply, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- **The generation step is the round**, for the rules it covers: with the stored obligation
lists canonical — which the validator decides — what the machine generates is `satCandidates`
itself. -/
theorem genEdges_satCandidates (states : List (Nat ⊕ Nat)) (src pop loc γ : Nat)
    (A : Automaton (Nat ⊕ Nat) Nat)
    (hcanon : ∀ e ∈ A.edges, e.targets = canon states e.targets) :
    genEdges (Sum.inl loc) γ src pop A.edges
      = satCandidates states ⟨[⟨src, pop, [⟨loc, [γ]⟩]⟩]⟩ A := by
  rw [satCandidates_single]
  have hfil : A.edges.filter (fun e => e.source == Sum.inl loc && e.letter == γ)
      = Obligation.edgesFrom A (Sum.inl loc) γ := by
    rw [Obligation.edgesFrom]
    refine List.filter_congr (fun e _ => ?_)
    have h1 : (e.source == Sum.inl loc) = (decide (e.source = Sum.inl loc)) := by
      cases h : e.source == Sum.inl loc with
      | true => simp [eq_of_beq h]
      | false =>
        have : ¬ (e.source = Sum.inl loc) := by
          intro hc
          rw [hc] at h
          simp at h
        simp [this]
    have h2 : (@BEq.beq (Nat ⊕ Nat) instBEqOfDecidableEq e.source (Sum.inl loc))
        = (decide (e.source = Sum.inl loc)) := rfl
    rw [h1, ← h2]
  have hg : genEdges (Sum.inl loc) γ src pop A.edges
      = (Obligation.edgesFrom A (Sum.inl loc) γ).map
        fun e => (⟨Sum.inl src, pop, e.targets⟩ : Edge (Nat ⊕ Nat) Nat) := by
    rw [genEdges, hfil]
  rw [hg]
  refine List.map_congr_left (fun e he => ?_)
  rw [Obligation.edgesFrom] at he
  rw [← hcanon e (List.mem_of_mem_filter he)]

/-! ## One round on the machine, on edges

The generation step reads a frozen snapshot of the table and the candidate loop inserts what it
produced — so the two together are a saturation round for the rules the step covers, with the
table it halts with holding exactly `satStep`'s edges. -/

/-- The table of an edge list, as the scan sees it. -/
theorem edgeStore_storeSyms (es : List (Edge (Nat ⊕ Nat) Nat)) :
    edgeStore es = storeSyms (es.map encEdge) := rfl

/-- **One machine round for a one-target, one-letter rule.** The snapshot stays frozen while the
candidates are produced; then they are inserted, duplicates suppressed. The table the machine
halts with has exactly `Saturation.satStep`'s members. -/
theorem round_edges (W : Nat) (states : List (Nat ⊕ Nat)) (src pop loc γ : Nat)
    (A : Automaton (Nat ⊕ Nat) Nat)
    (hcanon : ∀ e ∈ A.edges, e.targets = canon states e.targets)
    (hW : ∀ e ∈ A.edges, (encEdge e).length ≤ W)
    (hK : (edgeHead (Sum.inl loc) γ).length ≤ W)
    (hP : (edgeHead (Sum.inl src) pop).length ≤ W) :
    ∃ (j : Nat) (w' : WSt) (es : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ roundBound W (edgeHead (Sum.inl loc) γ).length
        (edgeHead (Sum.inl src) pop).length A.edges.length ∧
      RunsTo wProgram j
        (wcfg .gcmp wStart
          (wska (keySyms (edgeHead (Sum.inl loc) γ)) [] (edgeStore A.edges) [] [] [] [] []
            (keySyms (edgeHead (Sum.inl src) pop)).reverse []))
        (wcfg .over w' (wsk [] [] (edgeStore es) [] [] [])) ∧
      (∀ x, x ∈ es ↔ x ∈ (satStep states ⟨[⟨src, pop, [⟨loc, [γ]⟩]⟩]⟩ A).edges) := by
  obtain ⟨j, w', hj, hrun⟩ := round_run W (edgeHead (Sum.inl loc) γ)
    (edgeHead (Sum.inl src) pop) (A.edges.map encEdge) hK hP
    (by
      intro r hr
      obtain ⟨e, he, hre⟩ := List.mem_map.1 hr
      rw [← hre]
      exact hW e he)
  rw [List.length_map] at hj
  refine ⟨j, w', insertAll (genEdges (Sum.inl loc) γ src pop A.edges).reverse A.edges, hj, ?_,
    ?_⟩
  · have hgen : (genRecs (edgeHead (Sum.inl loc) γ) (edgeHead (Sum.inl src) pop)
        (A.edges.map encEdge)).reverse
      = ((genEdges (Sum.inl loc) γ src pop A.edges).reverse).map encEdge := by
      rw [genRecs_edges, ← List.map_reverse]
    rw [hgen, insertAllRec_map] at hrun
    exact hrun
  · intro x
    rw [insertAll_mem, List.mem_reverse, genEdges_satCandidates states src pop loc γ A hcanon,
      satStep]
    show _ ↔ x ∈ satCandidates states ⟨[⟨src, pop, [⟨loc, [γ]⟩]⟩]⟩ A ∪ A.edges
    rw [List.mem_union_iff]

/-! ## Moving one record, generically

`scanRec`'s run lemma over an arbitrary stack function: the join's outer loop reads the first
store's alternatives with it. -/

theorem step_scanRec_nil {src dst : WStk} {self cont done L : WLbl}
    (hL : wProgram L = scanRec src dst self cont done) (w : WSt) (s : WStk → List WSym)
    (h : s src = []) :
    TM2.step wProgram (wcfg L w s) = some (wcfg done { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, scanRec]
  simp only [TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_scanRec_sep {src dst : WStk} {self cont done L : WLbl}
    (hL : wProgram L = scanRec src dst self cont done) (w : WSt) (s : WStk → List WSym)
    (xs : List WSym) (h : s src = WSym.sep :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg cont { w with sym := some .sep } (Function.update s src xs)) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, scanRec]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rfl

theorem step_scanRec_tok {src dst : WStk} {self cont done L : WLbl}
    (hL : wProgram L = scanRec src dst self cont done) (hne : src ≠ dst) (w : WSt)
    (s : WStk → List WSym) (t : Tok) (xs : List WSym) (h : s src = WSym.tok t :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg self { w with sym := some (.tok t) }
          (Function.update (Function.update s src xs) dst (WSym.tok t :: s dst))) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, scanRec]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rw [Function.update_of_ne (Ne.symm hne)]
  rfl

/-- **One record, moved aside with its separator dropped**, over an arbitrary stack
function. -/
theorem scanRecG_run {src dst : WStk} {self cont done : WLbl}
    (hL : wProgram self = scanRec src dst self cont done) (hne : src ≠ dst) :
    ∀ (ts : List Tok) (rest : List WSym) (w : WSt) (s : WStk → List WSym),
      s src = ts.map WSym.tok ++ WSym.sep :: rest →
      ∃ (w' : WSt), RunsTo wProgram (ts.length + 1) (wcfg self w s)
        (wcfg cont w' (Function.update (Function.update s src rest) dst
          ((ts.map WSym.tok).reverse ++ s dst))) := by
  intro ts
  induction ts with
  | nil =>
    intro rest w s hs
    refine ⟨{ w with sym := some .sep }, ?_⟩
    have h := RunsTo.one (step_scanRec_sep hL w s rest (by simpa using hs))
    have hd : Function.update (Function.update s src rest) dst (s dst)
        = Function.update s src rest := by
      have hval : (Function.update s src rest) dst = s dst :=
        Function.update_of_ne (Ne.symm hne) _ _
      rw [← hval, upd_id]
    simpa [hd] using h
  | cons t ts ih =>
    intro rest w s hs
    have h1 := step_scanRec_tok hL hne w s t (ts.map WSym.tok ++ WSym.sep :: rest)
      (by simpa using hs)
    set s' := Function.update (Function.update s src (ts.map WSym.tok ++ WSym.sep :: rest)) dst
      (WSym.tok t :: s dst) with hs'def
    have hsrc' : s' src = ts.map WSym.tok ++ WSym.sep :: rest := by
      rw [hs'def, Function.update_of_ne hne, Function.update_self]
    have hdst' : s' dst = WSym.tok t :: s dst := by rw [hs'def, Function.update_self]
    obtain ⟨w', h2⟩ := ih rest { w with sym := some (.tok t) } s' hsrc'
    rw [hdst'] at h2
    have heq : Function.update (Function.update s' src rest) dst
          ((ts.map WSym.tok).reverse ++ (WSym.tok t :: s dst))
        = Function.update (Function.update s src rest) dst
          (((t :: ts).map WSym.tok).reverse ++ s dst) := by
      funext y
      by_cases hy1 : y = dst
      · subst hy1
        simp [List.reverse_cons]
      · by_cases hy2 : y = src
        · subst hy2
          simp [hy1, hs'def]
        · simp [hy1, hy2, hs'def]
    rw [heq] at h2
    refine ⟨w', ?_⟩
    rw [show (t :: ts).length + 1 = 1 + (ts.length + 1) from by
      simp only [List.length_cons]; omega]
    exact RunsTo.trans (RunsTo.one h1) h2

/-! ## The binary join of two stores of alternatives

A canonical obligation set is `states.filter (· ∈ T)`, so it is one bit per declaration and the
union of two of them is the **bitwise or** of their masks. The join runs on masks: one lockstep
pass per pair writes the union, the record goes to the candidate stack, and the candidate loop
deduplicates — which is what caps a fold's accumulator at `2 ^ states.length` however many pairs
were enumerated on the way. -/

/-- A mask bit, as a symbol. -/
theorem maskSyms_eq (m : List Bool) : maskSyms m = m.map bitSym := by
  simp only [maskSyms, maskToks, List.map_map, Function.comp_def]
  rfl

theorem maskSyms_cons (b : Bool) (m : List Bool) :
    maskSyms (b :: m) = bitSym b :: maskSyms m := by
  simp only [maskSyms_eq, List.map_cons]

theorem maskSyms_nil : maskSyms [] = [] := rfl

theorem bitSym_beq (b : Bool) : (bitSym b == WSym.tok Tok.s) = b := by
  cases b <;> rfl

theorem recSyms_maskToks (m : List Bool) :
    recSyms (maskToks m) = maskSyms m ++ [WSym.sep] := by
  simp only [recSyms, maskSyms]

/-! ### The join's transitions -/

theorem step_ji0_nil (w : WSt) (s : WStk → List WSym) (h : s .npre = []) :
    TM2.step wProgram (wcfg .ji0 w s)
      = some (wcfg .jb1 ⟨none, w.eq, false⟩ s) := by
  show some (TM2.stepAux (wProgram .ji0) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_ji0_sep (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .npre = WSym.sep :: xs) :
    TM2.step wProgram (wcfg .ji0 w s)
      = some (wcfg .je1 ⟨some .sep, w.eq, false⟩
          (Function.update (Function.update s .npre xs) .pbk (WSym.sep :: s .pbk))) := by
  show some (TM2.stepAux (wProgram .ji0) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rw [Function.update_of_ne (by decide : WStk.pbk ≠ WStk.npre)]
  rfl

theorem step_ji0_bit (w : WSt) (s : WStk → List WSym) (b : Bool) (xs : List WSym)
    (h : s .npre = bitSym b :: xs) :
    TM2.step wProgram (wcfg .ji0 w s)
      = some (wcfg .ji1 ⟨some (bitSym b), w.eq, b⟩
          (Function.update (Function.update s .npre xs) .pbk (bitSym b :: s .pbk))) := by
  show some (TM2.stepAux (wProgram .ji0) w s) = _
  have hb : ((some (bitSym b)) == some (WSym.tok Tok.s)) = b := by
    cases b <;> rfl
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, hb]
  rw [Function.update_of_ne (by decide : WStk.pbk ≠ WStk.npre)]
  cases b <;> rfl

theorem step_ji1_nil (w : WSt) (s : WStk → List WSym) (h : s .key = []) :
    TM2.step wProgram (wcfg .ji1 w s) = some (wcfg .ji0 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .ji1) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_ji1_bit (w : WSt) (s : WStk → List WSym) (a : Bool) (xs : List WSym)
    (h : s .key = bitSym a :: xs) :
    TM2.step wProgram (wcfg .ji1 w s)
      = some (wcfg .ji0 ⟨some (bitSym a), w.eq, w.hit⟩
          (Function.update (Function.update (Function.update s .key xs) .kbk
            (bitSym a :: s .kbk)) .obk (bitSym (w.hit || a) :: s .obk))) := by
  show some (TM2.stepAux (wProgram .ji1) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rw [Function.update_of_ne (by decide : WStk.obk ≠ WStk.kbk),
    Function.update_of_ne (by decide : WStk.obk ≠ WStk.key),
    Function.update_of_ne (by decide : WStk.kbk ≠ WStk.key)]
  have hor : orSym w.hit (some (bitSym a)) = bitSym (w.hit || a) := by
    cases w.hit <;> cases a <;> rfl
  rw [hor]
  rfl

theorem step_je1 (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg .je1 w s)
      = some (wcfg .je2 w (Function.update s .cand (WSym.sep :: s .cand))) := by
  show some (TM2.stepAux (wProgram .je1) w s) = _
  simp only [wProgram, TM2.stepAux]
  rfl

/-! ### One pair of alternatives

Two transitions a bit: the second store's bit is read and backed up, then the bit of the
alternative in hand is read, backed up, and their union pushed. -/

theorem orMask_nil_left (b : List Bool) : orMask [] b = [] := rfl

theorem orMask_cons (x y : Bool) (a b : List Bool) :
    orMask (x :: a) (y :: b) = (x || y) :: orMask a b := rfl

theorem maskSyms_length (m : List Bool) : (maskSyms m).length = m.length := by
  simp only [maskSyms, maskToks, List.length_map]

theorem orMask_length : ∀ (a b : List Bool), a.length = b.length →
    (orMask a b).length = a.length := by
  intro a
  induction a with
  | nil => intro b _; simp [orMask]
  | cons x a ih =>
    intro b hlen
    cases b with
    | nil => simp at hlen
    | cons y b =>
      have hlen' : a.length = b.length := by
        simp only [List.length_cons] at hlen
        omega
      simp only [orMask_cons, List.length_cons, ih b hlen']

/-- The lockstep: the bits of two alternatives of equal width, or-ed. -/
theorem lockOr_run (st sb cb jA cnd : List WSym) :
    ∀ (a b : List Bool), a.length = b.length →
      ∀ (K O P rest : List WSym) (w : WSt),
      ∃ (w' : WSt), RunsTo wProgram (2 * a.length)
        (wcfg .ji0 w (wska (maskSyms a) K st sb cnd cb jA O
          (maskSyms b ++ WSym.sep :: rest) P))
        (wcfg .ji0 w' (wska [] ((maskSyms a).reverse ++ K) st sb cnd cb jA
          ((maskSyms (orMask a b)).reverse ++ O) (WSym.sep :: rest)
          ((maskSyms b).reverse ++ P))) := by
  intro a
  induction a with
  | nil =>
    intro b hlen K O P rest w
    have hb : b = [] := by
      cases b with
      | nil => rfl
      | cons y b => simp at hlen
    subst hb
    refine ⟨w, ?_⟩
    simp only [List.length_nil, Nat.mul_zero, maskSyms_nil, List.reverse_nil, List.nil_append,
      orMask, List.nil_append]
    exact RunsTo.refl wProgram _
  | cons x a ih =>
    intro b hlen K O P rest w
    cases b with
    | nil => simp at hlen
    | cons y b =>
      have hlen' : a.length = b.length := by
        simp only [List.length_cons] at hlen
        omega
      have h1 := step_ji0_bit w (wska (maskSyms (x :: a)) K st sb cnd cb jA O
        (maskSyms (y :: b) ++ WSym.sep :: rest) P) y (maskSyms b ++ WSym.sep :: rest)
        (by rw [wska_at_npre, maskSyms_cons, List.cons_append])
      simp only [wska_at_pbk, wska_npre, wska_pbk] at h1
      have h2 := step_ji1_bit ⟨some (bitSym y), w.eq, y⟩
        (wska (maskSyms (x :: a)) K st sb cnd cb jA O (maskSyms b ++ WSym.sep :: rest)
          (bitSym y :: P)) x (maskSyms a)
        (by rw [wska_at_key, maskSyms_cons])
      simp only [wska_at_kbk, wska_at_obk, wska_key, wska_kbk, wska_obk] at h2
      obtain ⟨w', h3⟩ := ih b hlen' (bitSym x :: K) (bitSym (y || x) :: O) (bitSym y :: P) rest
        ⟨some (bitSym x), w.eq, y⟩
      refine ⟨w', ?_⟩
      have hk : (maskSyms (x :: a)).reverse ++ K = (maskSyms a).reverse ++ (bitSym x :: K) := by
        rw [maskSyms_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      have hp : (maskSyms (y :: b)).reverse ++ P = (maskSyms b).reverse ++ (bitSym y :: P) := by
        rw [maskSyms_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      have ho : (maskSyms (orMask (x :: a) (y :: b))).reverse ++ O
          = (maskSyms (orMask a b)).reverse ++ (bitSym (y || x) :: O) := by
        rw [orMask_cons, maskSyms_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append, Bool.or_comm x y]
      rw [hk, hp, ho, show 2 * (x :: a).length = 1 + 1 + 2 * a.length from by
        simp only [List.length_cons]; omega]
      have hchain := RunsTo.trans (RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)) h3
      rw [maskSyms_cons x a] at hchain ⊢
      exact hchain

/-- **One pair**: the union's record goes to the candidate stack and the alternative in hand is
put back for the next pair. -/
theorem pair_run (st sb cb jA : List WSym) (a b : List Bool) (hlen : a.length = b.length)
    (cnd P rest : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt), j ≤ pairCost a.length ∧
      RunsTo wProgram j
        (wcfg .ji0 w (wska (maskSyms a) [] st sb cnd cb jA [] (maskSyms b ++ WSym.sep :: rest)
          P))
        (wcfg .ji0 w' (wska (maskSyms a) [] st sb (recSyms (maskToks (orMask a b)) ++ cnd) cb
          jA [] rest (WSym.sep :: ((maskSyms b).reverse ++ P)))) := by
  obtain ⟨w1, h1⟩ := lockOr_run st sb cb jA cnd a b hlen [] [] P rest w
  simp only [List.append_nil] at h1
  have h2 := step_ji0_sep w1 (wska [] (maskSyms a).reverse st sb cnd cb jA
    (maskSyms (orMask a b)).reverse (WSym.sep :: rest) ((maskSyms b).reverse ++ P)) rest
    rfl
  simp only [wska_at_pbk, wska_npre, wska_pbk] at h2
  have h3 := step_je1 ⟨some .sep, w1.eq, false⟩ (wska [] (maskSyms a).reverse st sb cnd cb jA
    (maskSyms (orMask a b)).reverse rest (WSym.sep :: ((maskSyms b).reverse ++ P)))
  simp only [wska_at_cand, wska_cand] at h3
  have h4 := xfer_run (src := WStk.obk) (dst := WStk.cand) (self := WLbl.je2)
    (cont := WLbl.je3) (upd := fun w => { w with sym := none }) rfl (by decide)
    (maskSyms (orMask a b)).reverse ⟨some .sep, w1.eq, false⟩
    (wska [] (maskSyms a).reverse st sb (WSym.sep :: cnd) cb jA
      (maskSyms (orMask a b)).reverse rest (WSym.sep :: ((maskSyms b).reverse ++ P))) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h4
  have h5 := xfer_run (src := WStk.kbk) (dst := WStk.key) (self := WLbl.je3)
    (cont := WLbl.ji0) (upd := fun w => { w with sym := none }) rfl (by decide)
    (maskSyms a).reverse ⟨none, w1.eq, false⟩
    (wska [] (maskSyms a).reverse st sb (maskSyms (orMask a b) ++ WSym.sep :: cnd) cb jA []
      rest (WSym.sep :: ((maskSyms b).reverse ++ P))) rfl
  simp only [wska_at_key, wska_kbk, wska_key, List.reverse_reverse,
    List.length_reverse, List.append_nil] at h5
  have hcnd : maskSyms (orMask a b) ++ WSym.sep :: cnd
      = recSyms (maskToks (orMask a b)) ++ cnd := by
    rw [recSyms_maskToks, List.append_assoc, List.singleton_append]
  rw [hcnd] at h4 h5
  have hmaskl : (maskSyms a).length = a.length := by
    simp only [maskSyms, maskToks, List.length_map]
  have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans h1 (RunsTo.one h2))
    (RunsTo.one h3)) h4) h5
  refine ⟨_, _, ?_, hchain⟩
  rw [pairCost, maskSyms_length, maskSyms_length, orMask_length a b hlen]
  omega

/-! ### The two loops

The inner loop runs the pair step once per alternative of the second store, then puts that store
back; the outer loop runs the inner one once per alternative of the first store, which it
consumes. -/

/-- **One alternative against the whole second store.** -/
theorem inner_run (st sb cb jA : List WSym) (a : List Bool) :
    ∀ (bs : List (List Bool)), (∀ b ∈ bs, b.length = a.length) →
      ∀ (cnd P : List WSym) (w : WSt),
      ∃ (j : Nat) (w' : WSt),
        j ≤ bs.length * (pairCost a.length + (a.length + 1)) + (P.length + a.length + 3) ∧
        RunsTo wProgram j
          (wcfg .ji0 w (wska (maskSyms a) [] st sb cnd cb jA [] (storeSyms (bs.map maskToks))
            P))
          (wcfg .jo1 w' (wska [] [] st sb
            (storeSyms (((bs.map (orMask a)).reverse).map maskToks) ++ cnd) cb jA []
            (P.reverse ++ storeSyms (bs.map maskToks)) [])) := by
  intro bs
  induction bs with
  | nil =>
    intro _ cnd P w
    have h1 := step_ji0_nil w (wska (maskSyms a) [] st sb cnd cb jA [] [] P) rfl
    have h2 := xfer_run (src := WStk.pbk) (dst := WStk.npre) (self := WLbl.jb1)
      (cont := WLbl.jb2) (upd := fun w => { w with sym := none }) rfl (by decide) P
      ⟨none, w.eq, false⟩ (wska (maskSyms a) [] st sb cnd cb jA [] [] P) rfl
    simp only [wska_at_npre, wska_pbk, wska_npre, List.append_nil] at h2
    have h3 := drain_run (src := WStk.key) (self := WLbl.jb2) (cont := WLbl.jo1) rfl
      (maskSyms a) ⟨none, w.eq, false⟩
      (wska (maskSyms a) [] st sb cnd cb jA [] P.reverse []) rfl
    simp only [wska_key] at h3
    have hchain := RunsTo.trans (RunsTo.trans (RunsTo.one h1) h2) h3
    simp only [List.map_nil, storeSyms, List.flatMap_nil, List.reverse_nil, List.nil_append,
      List.append_nil, List.length_nil, Nat.zero_mul, Nat.zero_add] at hchain ⊢
    refine ⟨_, _, ?_, hchain⟩
    rw [maskSyms_length]
    omega
  | cons b bs ih =>
    intro hw cnd P w
    have hb : b.length = a.length := hw b (List.mem_cons_self ..)
    have hbs : ∀ x ∈ bs, x.length = a.length := fun x hx => hw x (List.mem_cons_of_mem b hx)
    have hnpre : storeSyms ((b :: bs).map maskToks)
        = maskSyms b ++ WSym.sep :: storeSyms (bs.map maskToks) := by
      rw [List.map_cons, storeSyms_cons, recSyms_maskToks, List.append_assoc,
        List.singleton_append]
    rw [hnpre]
    obtain ⟨j1, w1, hj1, h1⟩ := pair_run st sb cb jA a b hb.symm cnd P
      (storeSyms (bs.map maskToks)) w
    obtain ⟨j2, w2, hj2, h2⟩ := ih hbs (recSyms (maskToks (orMask a b)) ++ cnd)
      (WSym.sep :: ((maskSyms b).reverse ++ P)) w1
    refine ⟨j1 + j2, w2, ?_, ?_⟩
    · have hp : (WSym.sep :: ((maskSyms b).reverse ++ P)).length = P.length + a.length + 1 := by
        rw [List.length_cons, List.length_append, List.length_reverse, maskSyms_length, hb]
        omega
      rw [hp] at hj2
      rw [List.length_cons]
      have hmul : bs.length * (pairCost a.length + (a.length + 1))
            + (pairCost a.length + (a.length + 1))
          = (bs.length + 1) * (pairCost a.length + (a.length + 1)) := (Nat.succ_mul ..).symm
      omega
    · have hout : storeSyms ((((b :: bs).map (orMask a)).reverse).map maskToks)
          = storeSyms (((bs.map (orMask a)).reverse).map maskToks)
            ++ recSyms (maskToks (orMask a b)) := by
        rw [List.map_cons, List.reverse_cons, List.map_append, storeSyms_append]
        simp only [List.map_cons, List.map_nil, storeSyms, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
      have hnp : (WSym.sep :: ((maskSyms b).reverse ++ P)).reverse
            ++ storeSyms (bs.map maskToks)
          = P.reverse ++ (maskSyms b ++ WSym.sep :: storeSyms (bs.map maskToks)) := by
        simp only [List.reverse_cons, List.reverse_append, List.reverse_reverse,
          List.append_assoc, List.singleton_append]
      rw [hnp] at h2
      rw [hout, List.append_assoc]
      exact RunsTo.trans h1 h2

/-- **The outer loop**: one inner pass per alternative of the first store, which it consumes. -/
theorem outer_run (W : Nat) (st sb cb : List WSym) :
    ∀ (as : List (List Bool)), (∀ a ∈ as, a.length = W) →
      ∀ (bs : List (List Bool)), (∀ b ∈ bs, b.length = W) →
      ∀ (cnd : List WSym) (w : WSt),
      ∃ (j : Nat) (w' : WSt), j ≤ as.length * (innerCost W bs.length + (2 * W + 4)) + 1 ∧
        RunsTo wProgram j
          (wcfg .jo1 w (wska [] [] st sb cnd cb (storeSyms (as.map maskToks)) []
            (storeSyms (bs.map maskToks)) []))
          (wcfg .jdone w' (wska [] [] st sb
            (storeSyms ((joinPairs as bs).reverse.map maskToks) ++ cnd) cb [] []
            (storeSyms (bs.map maskToks)) [])) := by
  intro as
  induction as with
  | nil =>
    intro _ bs _ cnd w
    have h2 := step_scanRec_nil (L := WLbl.jo1) (src := WStk.out) (dst := WStk.kbk)
      (self := WLbl.jo1) (cont := WLbl.jo2) (done := WLbl.jdone) rfl w
      (wska [] [] st sb cnd cb [] [] (storeSyms (bs.map maskToks)) []) rfl
    have hrun : RunsTo wProgram 1
        (wcfg .jo1 w (wska [] [] st sb cnd cb [] [] (storeSyms (bs.map maskToks)) []))
        (wcfg .jdone ⟨none, w.eq, w.hit⟩
          (wska [] [] st sb cnd cb [] [] (storeSyms (bs.map maskToks)) [])) := RunsTo.one h2
    simp only [List.map_nil, storeSyms, List.flatMap_nil, joinPairs, List.reverse_nil,
      List.map_nil, List.nil_append]
    exact ⟨1, _, by omega, hrun⟩
  | cons a as ih =>
    intro hw bs hbs cnd w
    have ha : a.length = W := hw a (List.mem_cons_self ..)
    have has : ∀ x ∈ as, x.length = W := fun x hx => hw x (List.mem_cons_of_mem a hx)
    have hjA : storeSyms ((a :: as).map maskToks)
        = (maskToks a).map WSym.tok ++ WSym.sep :: storeSyms (as.map maskToks) := by
      rw [List.map_cons, storeSyms_cons, recSyms, List.append_assoc, List.singleton_append]
    rw [hjA]
    obtain ⟨w1, h1⟩ := scanRecG_run (src := WStk.out) (dst := WStk.kbk) (self := WLbl.jo1)
      (cont := WLbl.jo2) (done := WLbl.jdone) rfl (by decide) (maskToks a)
      (storeSyms (as.map maskToks)) w
      (wska [] [] st sb cnd cb ((maskToks a).map WSym.tok ++ WSym.sep ::
        storeSyms (as.map maskToks)) [] (storeSyms (bs.map maskToks)) []) rfl
    simp only [wska_at_kbk, wska_out, wska_kbk, List.append_nil] at h1
    have h2 := xfer_run (src := WStk.kbk) (dst := WStk.key) (self := WLbl.jo2)
      (cont := WLbl.ji0) (upd := fun w => { w with sym := none }) rfl (by decide)
      ((maskToks a).map WSym.tok).reverse w1
      (wska [] ((maskToks a).map WSym.tok).reverse st sb cnd cb
        (storeSyms (as.map maskToks)) [] (storeSyms (bs.map maskToks)) []) rfl
    simp only [wska_at_key, wska_kbk, wska_key, List.reverse_reverse,
      List.length_reverse, List.append_nil] at h2
    obtain ⟨j3, w3, hj3, h3⟩ := inner_run st sb cb (storeSyms (as.map maskToks)) a bs
      (fun b hb => by rw [hbs b hb, ha]) cnd [] { w1 with sym := none }
    simp only [List.length_nil, List.reverse_nil, List.nil_append] at hj3 h3
    obtain ⟨j4, w4, hj4, h4⟩ := ih has bs hbs
      (storeSyms (((bs.map (orMask a)).reverse).map maskToks) ++ cnd) w3
    have hmask : maskSyms a = (maskToks a).map WSym.tok := rfl
    rw [← hmask] at h1 h2
    refine ⟨((maskToks a).length + 1) + (((maskToks a).map WSym.tok).length + 1) + j3 + j4,
      w4, ?_, ?_⟩
    · have hml : (maskToks a).length = W := by
        rw [maskToks, List.length_map, ha]
      have hml2 : ((maskToks a).map WSym.tok).length = W := by
        rw [List.length_map, hml]
      have hin : j3 ≤ innerCost W bs.length := by
        rw [innerCost]
        rw [ha] at hj3
        omega
      have hmul : as.length * (innerCost W bs.length + (2 * W + 4))
            + (innerCost W bs.length + (2 * W + 4))
          = (as.length + 1) * (innerCost W bs.length + (2 * W + 4)) := (Nat.succ_mul ..).symm
      rw [List.length_cons, hml, hml2]
      omega
    · have hjp : storeSyms ((joinPairs (a :: as) bs).reverse.map maskToks)
          = storeSyms ((joinPairs as bs).reverse.map maskToks)
            ++ storeSyms (((bs.map (orMask a)).reverse).map maskToks) := by
        rw [joinPairs, List.flatMap_cons, ← joinPairs, List.reverse_append, List.map_append,
          storeSyms_append]
      rw [hjp, List.append_assoc]
      exact RunsTo.trans (RunsTo.trans (RunsTo.trans h1 h2) h3) h4

theorem joinPairs_length (as bs : List (List Bool)) :
    (joinPairs as bs).length = as.length * bs.length := by
  induction as with
  | nil => simp [joinPairs]
  | cons a as ih =>
    rw [joinPairs, List.flatMap_cons, ← joinPairs, List.length_append, List.length_map, ih,
      List.length_cons, Nat.succ_mul]
    omega

/-- **The binary join.** Both stores of alternatives are consumed and the candidate stack holds
one record per pair — so the configuration the candidate loop is handed has nothing on it but
the accumulator and those records. -/
theorem join_run (W : Nat) (as bs : List (List Bool)) (ha : ∀ a ∈ as, a.length = W)
    (hb : ∀ b ∈ bs, b.length = W) (st sb cb cnd : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt), j ≤ joinBound W as.length bs.length ∧
      RunsTo wProgram j
        (wcfg .jo1 w (wska [] [] st sb cnd cb (storeSyms (as.map maskToks)) []
          (storeSyms (bs.map maskToks)) []))
        (wcfg .loop w' (wska [] [] st sb
          (storeSyms ((joinPairs as bs).reverse.map maskToks) ++ cnd) cb [] [] [] [])) := by
  obtain ⟨j1, w1, hj1, h1⟩ := outer_run W st sb cb as ha bs hb cnd w
  have h2 := drain_run (src := WStk.npre) (self := WLbl.jdone) (cont := WLbl.loop) rfl
    (storeSyms (bs.map maskToks)) w1
    (wska [] [] st sb (storeSyms ((joinPairs as bs).reverse.map maskToks) ++ cnd) cb [] []
      (storeSyms (bs.map maskToks)) []) rfl
  simp only [wska_npre] at h2
  have hbl : (storeSyms (bs.map maskToks)).length ≤ bs.length * (W + 1) := by
    have h := storeSyms_length_le W (bs.map maskToks) (by
      intro r hr
      obtain ⟨b, hbm, hbr⟩ := List.mem_map.1 hr
      rw [← hbr, maskToks, List.length_map, hb b hbm])
    rw [List.length_map] at h
    exact h
  refine ⟨j1 + ((storeSyms (bs.map maskToks)).length + 1), _, ?_, RunsTo.trans h1 h2⟩
  rw [joinBound]
  omega

/-- **One fold step**: the join, then the candidate loop that deduplicates its records into the
accumulator. -/
theorem joinStep_run (W : Nat) (as bs : List (List Bool)) (acc : List (List Tok))
    (ha : ∀ a ∈ as, a.length = W) (hb : ∀ b ∈ bs, b.length = W)
    (hacc : ∀ r ∈ acc, r.length ≤ W) :
    ∃ (j : Nat) (w' : WSt), j ≤ joinStepBound W as.length bs.length acc.length ∧
      RunsTo wProgram j
        (wcfg .jo1 wStart (wska [] [] (storeSyms acc) [] [] [] (storeSyms (as.map maskToks)) []
          (storeSyms (bs.map maskToks)) []))
        (wcfg .over w' (wsk [] [] (storeSyms
          (insertAllRec ((joinPairs as bs).reverse.map maskToks) acc)) [] [] [])) := by
  obtain ⟨j1, w1, hj1, h1⟩ := join_run W as bs ha hb (storeSyms acc) [] [] [] wStart
  simp only [List.append_nil] at h1
  have hwidth : ∀ c ∈ ((joinPairs as bs).reverse.map maskToks), c.length ≤ W := by
    intro c hc
    obtain ⟨m, hm, hmc⟩ := List.mem_map.1 hc
    have hm' : m ∈ joinPairs as bs := List.mem_reverse.1 hm
    rw [joinPairs, List.mem_flatMap] at hm'
    obtain ⟨a, hain, hb'⟩ := hm'
    obtain ⟨b, hbin, hor⟩ := List.mem_map.1 hb'
    rw [← hmc, maskToks, List.length_map, ← hor, orMask_length a b (by
      rw [ha a hain, hb b hbin]), ha a hain]
  obtain ⟨j2, w2, hj2, h2⟩ := union_run W StopMark.nil
    ((joinPairs as bs).reverse.map maskToks) acc [] w1 hacc hwidth (by simp)
  simp only [List.append_nil] at h2
  have hlen : ((joinPairs as bs).reverse.map maskToks).length = as.length * bs.length := by
    rw [List.length_map, List.length_reverse, joinPairs_length]
  rw [hlen] at hj2
  refine ⟨j1 + j2, w2, ?_, ?_⟩
  · rw [joinStepBound]
    omega
  · rw [wsk_eq] at h2 ⊢
    exact RunsTo.trans h1 h2

/-! ## Masks are canonical sets

The bridge back to `Obligation.joinStep`: the or of two masks is the mask of the union, and a
mask denotes the canonical set of the declarations whose bit is set. -/

theorem maskFor_length (states T : List (Nat ⊕ Nat)) :
    (maskFor states T).length = states.length := List.length_map ..

theorem maskToks_length (m : List Bool) : (maskToks m).length = m.length := List.length_map ..

theorem toMask_maskToks (m : List Bool) : toMask (maskToks m) = m := by
  rw [toMask, maskToks, List.map_map]
  induction m with
  | nil => rfl
  | cons b m ih =>
    rw [List.map_cons, ih]
    cases b <;> rfl

/-- **The or of two masks is the mask of the union.** -/
theorem orMask_maskFor (states T U : List (Nat ⊕ Nat)) :
    orMask (maskFor states T) (maskFor states U) = maskFor states (T ++ U) := by
  rw [maskFor, maskFor, maskFor]
  induction states with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, orMask_cons, ih]
    congr 1
    by_cases h : q ∈ T
    · simp [h]
    · by_cases h' : q ∈ U
      · simp [h, h']
      · simp [h, h', List.mem_append]

/-- **A mask denotes the canonical set of the declarations whose bit is set.** -/
theorem maskOf_maskFor (states T : List (Nat ⊕ Nat)) :
    maskOf states (maskFor states T) = Saturation.canon states T := by
  induction states with
  | nil => rfl
  | cons q qs ih =>
    have hm : maskFor (q :: qs) T = decide (q ∈ T) :: maskFor qs T := by
      rw [maskFor, maskFor, List.map_cons]
    rw [hm, Saturation.canon, List.filter_cons]
    by_cases h : q ∈ T
    · simp only [h, decide_true, ite_true, maskOf, ih, Saturation.canon]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, maskOf, ih,
        Saturation.canon]

theorem mem_joinPairs (as bs : List (List Bool)) (m : List Bool) :
    m ∈ joinPairs as bs ↔ ∃ a ∈ as, ∃ b ∈ bs, m = orMask a b := by
  rw [joinPairs, List.mem_flatMap]
  constructor
  · intro ⟨a, ha, hb⟩
    obtain ⟨b, hbm, hor⟩ := List.mem_map.1 hb
    exact ⟨a, ha, b, hbm, hor.symm⟩
  · intro ⟨a, ha, b, hb, hor⟩
    exact ⟨a, ha, List.mem_map.2 ⟨b, hb, hor.symm⟩⟩

/-- **The join is `Obligation.joinStep`, member for member.** The machine enumerates the masks
of exactly the canonical unions the fold step calls for. -/
theorem joinStep_masks (states : List (Nat ⊕ Nat)) (accSets optSets : List (List (Nat ⊕ Nat)))
    (T : List (Nat ⊕ Nat)) :
    T ∈ Obligation.joinStep states accSets optSets ↔
      ∃ m ∈ joinPairs (accSets.map (maskFor states)) (optSets.map (maskFor states)),
        T = maskOf states m := by
  rw [Obligation.mem_joinStep_iff]
  constructor
  · intro ⟨a, ha, o, ho, hT⟩
    refine ⟨orMask (maskFor states a) (maskFor states o), ?_, ?_⟩
    · exact (mem_joinPairs _ _ _).2 ⟨maskFor states a, List.mem_map_of_mem ha,
        maskFor states o, List.mem_map_of_mem ho, rfl⟩
    · rw [orMask_maskFor, maskOf_maskFor, hT]
  · intro ⟨m, hm, hT⟩
    obtain ⟨a', ha', b', hb', hm'⟩ := (mem_joinPairs _ _ _).1 hm
    obtain ⟨a, ha, hae⟩ := List.mem_map.1 ha'
    obtain ⟨o, ho, hoe⟩ := List.mem_map.1 hb'
    refine ⟨a, ha, o, ho, ?_⟩
    rw [hT, hm', ← hae, ← hoe, orMask_maskFor, maskOf_maskFor]

/-! ## The accumulator's cap

A deduplicated store of masks denotes a deduplicated list of canonical sets, so
`Obligation.length_le_two_pow` caps it: **however many pairs the join enumerated**, what a fold
carries from one step to the next is at most `2 ^ states.length` records. -/

theorem maskFor_canon (states T : List (Nat ⊕ Nat)) :
    maskFor states (Saturation.canon states T) = maskFor states T := by
  rw [maskFor, maskFor]
  refine List.map_congr_left (fun q hq => ?_)
  rw [Saturation.canon]
  simp only [decide_eq_decide, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨hq, h⟩

/-- **The cap.** -/
theorem join_length_le_two_pow (states : List (Nat ⊕ Nat)) (l : List (List Tok))
    (hnodup : l.Nodup) (hmask : ∀ r ∈ l, ∃ T, r = maskToks (maskFor states T)) :
    l.length ≤ 2 ^ states.length := by
  have hinj : ∀ r₁ ∈ l, ∀ r₂ ∈ l,
      maskOf states (toMask r₁) = maskOf states (toMask r₂) → r₁ = r₂ := by
    intro r₁ h₁ r₂ h₂ heq
    obtain ⟨T₁, hT₁⟩ := hmask r₁ h₁
    obtain ⟨T₂, hT₂⟩ := hmask r₂ h₂
    rw [hT₁, hT₂, toMask_maskToks, toMask_maskToks, maskOf_maskFor, maskOf_maskFor] at heq
    rw [hT₁, hT₂, ← maskFor_canon states T₁, ← maskFor_canon states T₂, heq]
  have hmap : (l.map (fun r => maskOf states (toMask r))).Nodup :=
    List.Nodup.map_on (fun r₁ h₁ r₂ h₂ h => hinj r₁ h₁ r₂ h₂ h) hnodup
  have hcanon : ∀ T ∈ l.map (fun r => maskOf states (toMask r)),
      T = Saturation.canon states T := by
    intro T hT
    obtain ⟨r, hr, hrT⟩ := List.mem_map.1 hT
    obtain ⟨T', hT'⟩ := hmask r hr
    rw [← hrT, hT', toMask_maskToks, maskOf_maskFor]
    exact (Obligation.canon_idem states T').symm
  have h := Obligation.length_le_two_pow (states := states) hmap hcanon
  rw [List.length_map] at h
  exact h

/-! ## One fold step, against the set model

With the accumulator store empty, what the fold step leaves is exactly
`Obligation.joinStep`'s list: the machine enumerates the pairs, the candidate loop deduplicates
them, and the canonical-mask invariant caps the result at `2 ^ states.length` — which is what a
fold carries to its next step. -/

theorem insertRec_mem (r : List Tok) (rs : List (List Tok)) (x : List Tok) :
    x ∈ insertRec r rs ↔ (x = r ∨ x ∈ rs) := by
  by_cases h : r ∈ rs
  · rw [insertRec, ite_eq_left h]
    constructor
    · intro hx
      exact Or.inr hx
    · intro hx
      rcases hx with hx | hx
      · rw [hx]; exact h
      · exact hx
  · rw [insertRec, ite_eq_right h, List.mem_cons]

theorem insertAllRec_mem :
    ∀ (cs rs : List (List Tok)) (x : List Tok),
      x ∈ insertAllRec cs rs ↔ (x ∈ cs ∨ x ∈ rs) := by
  intro cs
  induction cs with
  | nil =>
    intro rs x
    simp only [insertAllRec, List.foldl_nil, List.not_mem_nil, false_or]
  | cons c cs ih =>
    intro rs x
    rw [insertAllRec, List.foldl_cons, ← insertAllRec, ih (insertRec c rs) x, insertRec_mem,
      List.mem_cons]
    constructor
    · intro h
      rcases h with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · intro h
      rcases h with h | h
      · rcases h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      · exact Or.inr (Or.inr h)

theorem insertRec_nodup {r : List Tok} {rs : List (List Tok)} (h : rs.Nodup) :
    (insertRec r rs).Nodup := by
  by_cases hm : r ∈ rs
  · rw [insertRec, ite_eq_left hm]
    exact h
  · rw [insertRec, ite_eq_right hm]
    exact List.nodup_cons.2 ⟨hm, h⟩

theorem insertAllRec_nodup :
    ∀ (cs : List (List Tok)) {rs : List (List Tok)}, rs.Nodup → (insertAllRec cs rs).Nodup := by
  intro cs
  induction cs with
  | nil => intro rs h; exact h
  | cons c cs ih =>
    intro rs h
    rw [insertAllRec, List.foldl_cons, ← insertAllRec]
    exact ih (insertRec_nodup h)

/-- **One fold step of the canonical join, on the machine.** The two stores of alternatives are
the masks of two lists of canonical sets; what the machine halts with denotes
`Obligation.joinStep` member for member, is duplicate-free, and has at most `2 ^ states.length`
records however many pairs were enumerated. -/
theorem joinStep_machine (states : List (Nat ⊕ Nat))
    (accSets optSets : List (List (Nat ⊕ Nat))) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Tok)),
      j ≤ joinStepBound states.length accSets.length optSets.length 0 ∧
      RunsTo wProgram j
        (wcfg .jo1 wStart (wska [] [] [] [] [] []
          (storeSyms ((accSets.map (maskFor states)).map maskToks)) []
          (storeSyms ((optSets.map (maskFor states)).map maskToks)) []))
        (wcfg .over w' (wsk [] [] (storeSyms res) [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinStep states accSets optSets
        ↔ ∃ r ∈ res, T = maskOf states (toMask r)) ∧
      res.Nodup ∧ res.length ≤ 2 ^ states.length := by
  have hA : ∀ a ∈ accSets.map (maskFor states), a.length = states.length := by
    intro a ha
    obtain ⟨T, _, hT⟩ := List.mem_map.1 ha
    rw [← hT, maskFor_length]
  have hB : ∀ b ∈ optSets.map (maskFor states), b.length = states.length := by
    intro b hb
    obtain ⟨T, _, hT⟩ := List.mem_map.1 hb
    rw [← hT, maskFor_length]
  obtain ⟨j, w', hj, hrun⟩ := joinStep_run states.length (accSets.map (maskFor states))
    (optSets.map (maskFor states)) [] hA hB (by simp)
  rw [List.length_map, List.length_map] at hj
  refine ⟨j, w', insertAllRec
    ((joinPairs (accSets.map (maskFor states)) (optSets.map (maskFor states))).reverse.map
      maskToks) [], hj, hrun, ?_, ?_, ?_⟩
  · intro T
    rw [joinStep_masks states accSets optSets T]
    constructor
    · intro ⟨m, hm, hT⟩
      refine ⟨maskToks m, ?_, ?_⟩
      · rw [insertAllRec_mem]
        exact Or.inl (List.mem_map_of_mem (List.mem_reverse.2 hm))
      · rw [toMask_maskToks]
        exact hT
    · intro ⟨r, hr, hT⟩
      rw [insertAllRec_mem] at hr
      rcases hr with hr | hr
      · obtain ⟨m, hm, hmr⟩ := List.mem_map.1 hr
        refine ⟨m, List.mem_reverse.1 hm, ?_⟩
        rw [hT, ← hmr, toMask_maskToks]
      · exact absurd hr (by simp)
  · exact insertAllRec_nodup _ List.nodup_nil
  · refine join_length_le_two_pow states _ (insertAllRec_nodup _ List.nodup_nil) ?_
    intro r hr
    rw [insertAllRec_mem] at hr
    rcases hr with hr | hr
    · obtain ⟨m, hm, hmr⟩ := List.mem_map.1 hr
      have hm' : m ∈ joinPairs (accSets.map (maskFor states)) (optSets.map (maskFor states)) :=
        List.mem_reverse.1 hm
      obtain ⟨a, ha, b, hb, hor⟩ := (mem_joinPairs _ _ _).1 hm'
      obtain ⟨T, _, hTa⟩ := List.mem_map.1 ha
      obtain ⟨U, _, hUb⟩ := List.mem_map.1 hb
      exact ⟨T ++ U, by rw [← hmr, hor, ← hTa, ← hUb, orMask_maskFor]⟩
    · exact absurd hr (by simp)

/-! ## The fold

`Obligation.joinAll` as a machine loop: the accumulator becomes the join's first operand, the
next option store its second, the binary step runs, and the deduplicated result is the next
iteration's accumulator. The sequence of option stores rides **below the candidates** on the
stack every operation frames, so the binary step needs no re-proving — and the loop head is the
candidate loop's own exit, which halts exactly when the sequence is spent. -/

theorem step_over_nil (w : WSt) (s : WStk → List WSym) (h : s .cand = []) :
    TM2.step wProgram (wcfg .over w s) = some (whlt { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .over) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_over_cons (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .cand = x :: xs) (hx : x ≠ WSym.esep) (hk : x ≠ WSym.kmark) (hq : x ≠ WSym.qmark)
    (hbm : x ≠ WSym.bmark) (hom : x ≠ WSym.omark) (him : x ≠ WSym.imark) :
    TM2.step wProgram (wcfg .over w s) = some (wcfg .f1 { w with sym := some x } s) := by
  show some (TM2.stepAux (wProgram .over) w s) = _
  have hb : ((some x == some WSym.esep) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  have hb2 : ((some x == some WSym.kmark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hk
  have hb3 : ((some x == some WSym.qmark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hq
  have hb4 : ((some x == some WSym.bmark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hbm
  have hb5 : ((some x == some WSym.omark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hom
  have hb6 : ((some x == some WSym.imark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact him
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, Function.update_self, Function.update_idem, hb, hb2, hb3,
    hb4, hb5, hb6]
  rw [← h, upd_id]
  rfl

/-- The **continuation** mark: the fold's loop head routes to the merge phase, consuming it. -/
theorem step_over_kmark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.kmark :: xs) :
    TM2.step wProgram (wcfg .over w s)
      = some (wcfg .m1 { w with sym := some WSym.kmark } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .over) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false]
  rfl

/-- The per-state loop's own mark: the loop head, with the mark **pushed back** for the next
iteration. -/
theorem step_over_qmark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.qmark :: xs) :
    TM2.step wProgram (wcfg .over w s)
      = some (wcfg .q0 { w with sym := some WSym.qmark } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .over) w s) = _
  have hb : ((some WSym.qmark == some WSym.esep) = false) := by decide
  have hb2 : ((some WSym.qmark == some WSym.kmark) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, hb2, beq_self_eq_true, Bool.cond_true]
  rfl

/-- **The target loop's own mark**: the fold's loop head hands over to the loop, which drops the
spent suffix table and reads the rule's count — instead of halting. -/
theorem step_over_omark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.omark :: xs) :
    TM2.step wProgram (wcfg .over w s)
      = some (wcfg .lpz { w with sym := some WSym.omark } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .over) w s) = _
  have hb : ((some WSym.omark == some WSym.esep) = false) := by decide
  have hb2 : ((some WSym.omark == some WSym.kmark) = false) := by decide
  have hb3 : ((some WSym.omark == some WSym.qmark) = false) := by decide
  have hb4 : ((some WSym.omark == some WSym.bmark) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, hb2, hb3, hb4, beq_self_eq_true, Bool.cond_true]
  rfl

/-- **The iteration's mark**: the union loop's exit carries the round's table back to the round
entry, instead of the exit halting. The mark is consumed. -/
theorem step_over_imark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.imark :: xs) :
    TM2.step wProgram (wcfg .over w s)
      = some (wcfg .it0 { w with sym := some WSym.imark }
          (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .over) w s) = _
  have hb : ((some WSym.imark == some WSym.esep) = false) := by decide
  have hb2 : ((some WSym.imark == some WSym.kmark) = false) := by decide
  have hb3 : ((some WSym.imark == some WSym.qmark) = false) := by decide
  have hb4 : ((some WSym.imark == some WSym.bmark) = false) := by decide
  have hb5 : ((some WSym.imark == some WSym.omark) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, hb2, hb3, hb4, hb5, beq_self_eq_true, Bool.cond_true]
  rfl

/-- And the sequence's **end marker**: the fold halts, leaving everything below it. -/
theorem step_over_esep (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.esep :: xs) :
    TM2.step wProgram (wcfg .over w s)
      = some (whlt { w with sym := some WSym.esep } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .over) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some]
  rfl

theorem step_f3b (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg .f3b w s)
      = some (wcfg .f4 w (Function.update s .cand (WSym.ssep :: s .cand))) := by
  show some (TM2.stepAux (wProgram .f3b) w s) = _
  simp only [wProgram, TM2.stepAux]
  rfl

theorem step_scanStore_nil {src dst : WStk} {self cont L : WLbl}
    (hL : wProgram L = scanStore src dst self cont) (w : WSt) (s : WStk → List WSym)
    (h : s src = []) :
    TM2.step wProgram (wcfg L w s) = some (wcfg cont { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, scanStore]
  simp only [TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_scanStore_ssep {src dst : WStk} {self cont L : WLbl}
    (hL : wProgram L = scanStore src dst self cont) (w : WSt) (s : WStk → List WSym)
    (xs : List WSym) (h : s src = WSym.ssep :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg cont { w with sym := some .ssep } (Function.update s src xs)) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, scanStore]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rfl

theorem step_scanStore_other {src dst : WStk} {self cont L : WLbl}
    (hL : wProgram L = scanStore src dst self cont) (hne : src ≠ dst) (w : WSt)
    (s : WStk → List WSym) (x : WSym) (hx : x ≠ WSym.ssep) (xs : List WSym)
    (h : s src = x :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg self { w with sym := some x }
          (Function.update (Function.update s src xs) dst (x :: s dst))) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  have hb : ((some x) == some WSym.ssep) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  rw [hL, scanStore]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons, hb, Option.isNone_some,
    Bool.cond_false, Option.getD_some]
  rw [Function.update_of_ne (Ne.symm hne)]
  rfl

/-- **One store of the sequence, taken off**: its symbols move to the scratch stack and the
store separator is consumed. -/
theorem scanStore_run {src dst : WStk} {self cont : WLbl}
    (hL : wProgram self = scanStore src dst self cont) (hne : src ≠ dst) :
    ∀ (xs : List WSym), (∀ x ∈ xs, x ≠ WSym.ssep) →
      ∀ (rest : List WSym) (w : WSt) (s : WStk → List WSym),
      s src = xs ++ WSym.ssep :: rest →
      ∃ (w' : WSt), RunsTo wProgram (xs.length + 1) (wcfg self w s)
        (wcfg cont w' (Function.update (Function.update s src rest) dst
          (xs.reverse ++ s dst))) := by
  intro xs
  induction xs with
  | nil =>
    intro _ rest w s hs
    refine ⟨{ w with sym := some .ssep }, ?_⟩
    have h := RunsTo.one (step_scanStore_ssep hL w s rest (by simpa using hs))
    have hd : Function.update (Function.update s src rest) dst (s dst)
        = Function.update s src rest := by
      have hval : (Function.update s src rest) dst = s dst :=
        Function.update_of_ne (Ne.symm hne) _ _
      rw [← hval, upd_id]
    simpa [hd] using h
  | cons x xs ih =>
    intro hxs rest w s hs
    have hx : x ≠ WSym.ssep := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ y ∈ xs, y ≠ WSym.ssep := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    have h1 := step_scanStore_other hL hne w s x hx (xs ++ WSym.ssep :: rest)
      (by simpa using hs)
    set s' := Function.update (Function.update s src (xs ++ WSym.ssep :: rest)) dst
      (x :: s dst) with hs'def
    have hsrc' : s' src = xs ++ WSym.ssep :: rest := by
      rw [hs'def, Function.update_of_ne hne, Function.update_self]
    have hdst' : s' dst = x :: s dst := by rw [hs'def, Function.update_self]
    obtain ⟨w', h2⟩ := ih hxs' rest { w with sym := some x } s' hsrc'
    rw [hdst'] at h2
    have heq : Function.update (Function.update s' src rest) dst (xs.reverse ++ (x :: s dst))
        = Function.update (Function.update s src rest) dst ((x :: xs).reverse ++ s dst) := by
      funext y
      by_cases hy1 : y = dst
      · subst hy1
        simp [List.reverse_cons]
      · by_cases hy2 : y = src
        · subst hy2
          simp [hy1, hs'def]
        · simp [hy1, hy2, hs'def]
    rw [heq] at h2
    refine ⟨w', ?_⟩
    rw [show (x :: xs).length + 1 = 1 + (xs.length + 1) from by
      simp only [List.length_cons]; omega]
    exact RunsTo.trans (RunsTo.one h1) h2

theorem storeSyms_no_mark :
    ∀ (rs : List (List Tok)), ∀ x ∈ storeSyms rs,
      x ≠ WSym.esep ∧ x ≠ WSym.kmark ∧ x ≠ WSym.qmark ∧ x ≠ WSym.bmark
        ∧ x ≠ WSym.omark ∧ x ≠ WSym.imark := by
  intro rs
  induction rs with
  | nil => intro x hx; simp [storeSyms] at hx
  | cons r rs ih =>
    intro x hx
    rw [storeSyms_cons] at hx
    rcases List.mem_append.1 hx with h | h
    · rw [recSyms] at h
      rcases List.mem_append.1 h with h' | h'
      · obtain ⟨t, _, ht⟩ := List.mem_map.1 h'
        rw [← ht]
        exact ⟨fun hc => by simp at hc, fun hc => by simp at hc, fun hc => by simp at hc,
          fun hc => by simp at hc, fun hc => by simp at hc, fun hc => by simp at hc⟩
      · rw [List.mem_singleton] at h'
        rw [h']
        exact ⟨fun hc => by simp at hc, fun hc => by simp at hc, fun hc => by simp at hc,
          fun hc => by simp at hc, fun hc => by simp at hc, fun hc => by simp at hc⟩
    · exact ih x h

theorem storeSyms_no_esep :
    ∀ (rs : List (List Tok)), ∀ x ∈ storeSyms rs, x ≠ WSym.esep := by
  intro rs
  induction rs with
  | nil => intro x hx; simp [storeSyms] at hx
  | cons r rs ih =>
    intro x hx
    rw [storeSyms_cons] at hx
    rcases List.mem_append.1 hx with h | h
    · rw [recSyms] at h
      rcases List.mem_append.1 h with h' | h'
      · obtain ⟨t, _, ht⟩ := List.mem_map.1 h'
        rw [← ht]
        exact fun hc => by simp at hc
      · rw [List.mem_singleton] at h'
        rw [h']
        exact fun hc => by simp at hc
    · exact ih x h

theorem storeSyms_no_ssep :
    ∀ (rs : List (List Tok)), ∀ x ∈ storeSyms rs, x ≠ WSym.ssep := by
  intro rs
  induction rs with
  | nil => intro x hx; simp [storeSyms] at hx
  | cons r rs ih =>
    intro x hx
    rw [storeSyms_cons] at hx
    rcases List.mem_append.1 hx with h | h
    · rw [recSyms] at h
      rcases List.mem_append.1 h with h' | h'
      · obtain ⟨t, _, ht⟩ := List.mem_map.1 h'
        rw [← ht]
        exact fun hc => by simp at hc
      · rw [List.mem_singleton] at h'
        rw [h']
        exact fun hc => by simp at hc
    · exact ih x h

/-- **One iteration of the fold.** The accumulator becomes the join's first operand, the next
option store its second, the binary step runs, and the deduplicated result is on the store stack
with the rest of the sequence still below the candidates. -/
theorem foldStep_run (W : Nat) (accM optM : List (List Bool)) (rest : List WSym)
    (hacc : ∀ a ∈ accM, a.length = W) (hopt : ∀ b ∈ optM, b.length = W) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ joinStepBound W accM.length optM.length 0
        + 2 * (accM.length * (W + 1)) + 2 * (optM.length * (W + 1)) + 6 ∧
      RunsTo wProgram j
        (wcfg .over w (wska [] [] (storeSyms (accM.map maskToks)) []
          (storeSyms (optM.map maskToks) ++ WSym.ssep :: rest) [] [] [] [] []))
        (wcfg .over w' (wska [] [] (storeSyms
          (insertAllRec ((joinPairs accM optM).reverse.map maskToks) [])) [] rest [] [] [] []
          [])) := by
  have hwidthA : ∀ r ∈ accM.map maskToks, r.length ≤ W := by
    intro r hr
    obtain ⟨m, hm, hmr⟩ := List.mem_map.1 hr
    rw [← hmr, maskToks_length, hacc m hm]
  have hwidthB : ∀ r ∈ optM.map maskToks, r.length ≤ W := by
    intro r hr
    obtain ⟨m, hm, hmr⟩ := List.mem_map.1 hr
    rw [← hmr, maskToks_length, hopt m hm]
  have hlenA : (storeSyms (accM.map maskToks)).length ≤ accM.length * (W + 1) := by
    have h := storeSyms_length_le W (accM.map maskToks) hwidthA
    rw [List.length_map] at h
    exact h
  have hlenB : (storeSyms (optM.map maskToks)).length ≤ optM.length * (W + 1) := by
    have h := storeSyms_length_le W (optM.map maskToks) hwidthB
    rw [List.length_map] at h
    exact h
  obtain ⟨x, xs, hcons, hxe, hxk, hxq, hxb, hxo, hxi⟩ : ∃ x xs,
      storeSyms (optM.map maskToks) ++ WSym.ssep :: rest = x :: xs ∧ x ≠ WSym.esep
        ∧ x ≠ WSym.kmark ∧ x ≠ WSym.qmark ∧ x ≠ WSym.bmark ∧ x ≠ WSym.omark
        ∧ x ≠ WSym.imark := by
    cases hst : storeSyms (optM.map maskToks) with
    | nil =>
      exact ⟨WSym.ssep, rest, by simp, by decide, by decide, by decide, by decide, by decide,
        by decide⟩
    | cons y ys =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := storeSyms_no_mark (optM.map maskToks) y
        (by rw [hst]; exact List.mem_cons_self ..)
      exact ⟨y, ys ++ WSym.ssep :: rest, by simp, h1, h2, h3, h4, h5, h6⟩
  have h1 := step_over_cons w (wska [] [] (storeSyms (accM.map maskToks)) []
    (storeSyms (optM.map maskToks) ++ WSym.ssep :: rest) [] [] [] [] []) x xs
    (by rw [wska_at_cand, hcons]) hxe hxk hxq hxb hxo hxi
  have h2 := xfer_run (src := WStk.str) (dst := WStk.cbk) (self := WLbl.f1) (cont := WLbl.f2)
    (upd := fun w => { w with sym := none }) rfl (by decide)
    (storeSyms (accM.map maskToks)) { w with sym := some x }
    (wska [] [] (storeSyms (accM.map maskToks)) []
      (storeSyms (optM.map maskToks) ++ WSym.ssep :: rest) [] [] [] [] []) rfl
  simp only [wska_at_cbk, wska_str, wska_cbk, List.append_nil] at h2
  have h3 := xfer_run (src := WStk.cbk) (dst := WStk.out) (self := WLbl.f2) (cont := WLbl.f3)
    (upd := fun w => { w with sym := none }) rfl (by decide)
    (storeSyms (accM.map maskToks)).reverse ⟨none, w.eq, w.hit⟩
    (wska [] [] [] [] (storeSyms (optM.map maskToks) ++ WSym.ssep :: rest)
      (storeSyms (accM.map maskToks)).reverse [] [] [] []) rfl
  simp only [wska_at_out, wska_cbk, wska_out, List.reverse_reverse, List.length_reverse,
    List.append_nil] at h3
  obtain ⟨w4, h4⟩ := scanStore_run (src := WStk.cand) (dst := WStk.cbk) (self := WLbl.f3)
    (cont := WLbl.f3b) rfl (by decide) (storeSyms (optM.map maskToks))
    (storeSyms_no_ssep _) rest ⟨none, w.eq, w.hit⟩
    (wska [] [] [] [] (storeSyms (optM.map maskToks) ++ WSym.ssep :: rest) []
      (storeSyms (accM.map maskToks)) [] [] []) rfl
  simp only [wska_at_cbk, wska_cand, wska_cbk, List.append_nil] at h4
  have h5 := step_f3b w4 (wska [] [] [] [] rest (storeSyms (optM.map maskToks)).reverse
    (storeSyms (accM.map maskToks)) [] [] [])
  simp only [wska_at_cand, wska_cand] at h5
  have h6 := xfer_run (src := WStk.cbk) (dst := WStk.npre) (self := WLbl.f4)
    (cont := WLbl.jo1) (upd := fun w => { w with sym := none }) rfl (by decide)
    (storeSyms (optM.map maskToks)).reverse w4
    (wska [] [] [] [] (WSym.ssep :: rest) (storeSyms (optM.map maskToks)).reverse
      (storeSyms (accM.map maskToks)) [] [] []) rfl
  simp only [wska_at_npre, wska_cbk, wska_npre, List.reverse_reverse, List.length_reverse,
    List.append_nil] at h6
  obtain ⟨j7, w7, hj7, h7⟩ := join_run W accM optM hacc hopt [] [] [] (WSym.ssep :: rest)
    ⟨none, w4.eq, w4.hit⟩
  have hwidthP : ∀ c ∈ ((joinPairs accM optM).reverse.map maskToks), c.length ≤ W := by
    intro c hc
    obtain ⟨m, hm, hmc⟩ := List.mem_map.1 hc
    have hm' : m ∈ joinPairs accM optM := List.mem_reverse.1 hm
    rw [joinPairs, List.mem_flatMap] at hm'
    obtain ⟨a, hain, hb'⟩ := hm'
    obtain ⟨b, hbin, hor⟩ := List.mem_map.1 hb'
    rw [← hmc, maskToks_length, ← hor, orMask_length a b (by
      rw [hacc a hain, hopt b hbin]), hacc a hain]
  obtain ⟨j8, w8, hj8, h8⟩ := union_run W (StopMark.mark rest)
    ((joinPairs accM optM).reverse.map maskToks) [] [] w7 (by simp) hwidthP (by simp)
  simp only [storeSyms, List.flatMap_nil] at h8
  rw [← wsk_eq] at h7
  rw [wsk_eq] at h8
  have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
    (RunsTo.trans (RunsTo.trans (RunsTo.one h1) h2) h3) h4) (RunsTo.one h5)) h6) h7) h8
  refine ⟨_, _, ?_, hchain⟩
  rw [joinStepBound]
  have hmul : ((joinPairs accM optM).reverse.map maskToks).length
      = accM.length * optM.length := by
    rw [List.length_map, List.length_reverse, joinPairs_length]
  rw [hmul] at hj8
  simp only [List.length_nil] at hj8
  omega

/-! ### Masks, deduplicated

The candidate loop's dedup on records is a dedup on masks, because the record of a mask
determines it. -/

theorem maskToks_inj {m m' : List Bool} (h : maskToks m = maskToks m') : m = m' := by
  have h1 := toMask_maskToks m
  have h2 := toMask_maskToks m'
  rw [h] at h1
  rw [h2] at h1
  exact h1.symm

theorem insertMask_mask (c : List Bool) (ms : List (List Bool)) :
    insertRec (maskToks c) (ms.map maskToks) = (insertMask c ms).map maskToks := by
  by_cases h : c ∈ ms
  · rw [insertRec, insertMask, ite_eq_left h, ite_eq_left (List.mem_map_of_mem h)]
  · have h' : ¬ (maskToks c ∈ ms.map maskToks) := by
      intro hc
      obtain ⟨m, hm, hmc⟩ := List.mem_map.1 hc
      exact h (by rw [← maskToks_inj hmc]; exact hm)
    rw [insertRec, insertMask, ite_eq_right h, ite_eq_right h', List.map_cons]

theorem insertAllRec_mask :
    ∀ (cs ms : List (List Bool)),
      insertAllRec (cs.map maskToks) (ms.map maskToks) = (insertAllMask cs ms).map maskToks := by
  intro cs
  induction cs with
  | nil => intro ms; rfl
  | cons c cs ih =>
    intro ms
    rw [List.map_cons, insertAllRec, List.foldl_cons, insertMask_mask, ← insertAllRec,
      ih (insertMask c ms), insertAllMask, insertAllMask, List.foldl_cons]

theorem insertAllMask_mem :
    ∀ (cs ms : List (List Bool)) (x : List Bool),
      x ∈ insertAllMask cs ms ↔ (x ∈ cs ∨ x ∈ ms) := by
  intro cs
  induction cs with
  | nil =>
    intro ms x
    simp only [insertAllMask, List.foldl_nil, List.not_mem_nil, false_or]
  | cons c cs ih =>
    intro ms x
    have hstep : insertAllMask (c :: cs) ms = insertAllMask cs (insertMask c ms) := by
      rw [insertAllMask, List.foldl_cons, insertAllMask]
    rw [hstep, ih (insertMask c ms) x, insertMask]
    by_cases h : c ∈ ms
    · rw [ite_eq_left h, List.mem_cons]
      constructor
      · intro hx
        rcases hx with hx | hx
        · exact Or.inl (Or.inr hx)
        · exact Or.inr hx
      · intro hx
        rcases hx with hx | hx
        · rcases hx with hx | hx
          · rw [hx]; exact Or.inr h
          · exact Or.inl hx
        · exact Or.inr hx
    · rw [ite_eq_right h, List.mem_cons, List.mem_cons]
      constructor
      · intro hx
        rcases hx with hx | hx | hx
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl hx)
        · exact Or.inr hx
      · intro hx
        rcases hx with hx | hx
        · rcases hx with hx | hx
          · exact Or.inr (Or.inl hx)
          · exact Or.inl hx
        · exact Or.inr (Or.inr hx)

theorem insertMask_nodup {c : List Bool} {ms : List (List Bool)} (h : ms.Nodup) :
    (insertMask c ms).Nodup := by
  by_cases hm : c ∈ ms
  · rw [insertMask, ite_eq_left hm]
    exact h
  · rw [insertMask, ite_eq_right hm]
    exact List.nodup_cons.2 ⟨hm, h⟩

theorem insertAllMask_nodup :
    ∀ (cs : List (List Bool)) {ms : List (List Bool)}, ms.Nodup →
      (insertAllMask cs ms).Nodup := by
  intro cs
  induction cs with
  | nil => intro ms h; exact h
  | cons c cs ih =>
    intro ms h
    have hstep : insertAllMask (c :: cs) ms = insertAllMask cs (insertMask c ms) := by
      rw [insertAllMask, List.foldl_cons, insertAllMask]
    rw [hstep]
    exact ih (insertMask_nodup h)

/-- **The cap, on masks**: a duplicate-free list of canonical masks has at most `2 ^ |states|`
entries. -/
theorem maskList_length_le_two_pow (states : List (Nat ⊕ Nat)) (ms : List (List Bool))
    (hnodup : ms.Nodup) (hm : ∀ m ∈ ms, ∃ T, m = maskFor states T) :
    ms.length ≤ 2 ^ states.length := by
  have hnd : (ms.map maskToks).Nodup :=
    List.Nodup.map (fun _ _ h => maskToks_inj h) hnodup
  have hmask : ∀ r ∈ ms.map maskToks, ∃ T, r = maskToks (maskFor states T) := by
    intro r hr
    obtain ⟨m, hmm, hmr⟩ := List.mem_map.1 hr
    obtain ⟨T, hT⟩ := hm m hmm
    exact ⟨T, by rw [← hmr, hT]⟩
  have h := join_length_le_two_pow states (ms.map maskToks) hnd hmask
  rw [List.length_map] at h
  exact h

/-! ### One step, against `Obligation.joinStep`

The step's membership, stated for **any** mask lists denoting the two operands — which is what
the fold's induction needs, since its accumulator is whatever the last step left. -/

theorem canon_append_canon (states X Y : List (Nat ⊕ Nat)) :
    Saturation.canon states (Saturation.canon states X ++ Saturation.canon states Y)
      = Saturation.canon states (X ++ Y) := by
  refine Obligation.canon_eq_of_mem_iff (fun q hq => ?_)
  rw [List.mem_append, List.mem_append, Saturation.canon, Saturation.canon, List.mem_filter,
    List.mem_filter]
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
  · intro h
    rcases h with h | h
    · exact Or.inl ⟨hq, h⟩
    · exact Or.inr ⟨hq, h⟩

theorem joinStep_masks_gen (states : List (Nat ⊕ Nat)) (D optSets : List (List (Nat ⊕ Nat)))
    (as bs : List (List Bool))
    (hA : ∀ T, T ∈ D ↔ ∃ a ∈ as, T = maskOf states a)
    (hAm : ∀ a ∈ as, ∃ T, a = maskFor states T)
    (hB : ∀ T, T ∈ optSets ↔ ∃ b ∈ bs, T = maskOf states b)
    (hBm : ∀ b ∈ bs, ∃ T, b = maskFor states T) (T : List (Nat ⊕ Nat)) :
    T ∈ Obligation.joinStep states D optSets ↔ ∃ m ∈ joinPairs as bs, T = maskOf states m := by
  rw [Obligation.mem_joinStep_iff]
  constructor
  · intro ⟨a, ha, o, ho, hT⟩
    obtain ⟨ma, hma, hae⟩ := (hA a).1 ha
    obtain ⟨mb, hmb, hoe⟩ := (hB o).1 ho
    obtain ⟨Ta, hTa⟩ := hAm ma hma
    obtain ⟨Tb, hTb⟩ := hBm mb hmb
    refine ⟨orMask ma mb, (mem_joinPairs _ _ _).2 ⟨ma, hma, mb, hmb, rfl⟩, ?_⟩
    rw [hT, hae, hoe, hTa, hTb, maskOf_maskFor, maskOf_maskFor, orMask_maskFor,
      maskOf_maskFor, canon_append_canon]
  · intro ⟨m, hm, hT⟩
    obtain ⟨ma, hma, mb, hmb, hor⟩ := (mem_joinPairs _ _ _).1 hm
    obtain ⟨Ta, hTa⟩ := hAm ma hma
    obtain ⟨Tb, hTb⟩ := hBm mb hmb
    refine ⟨maskOf states ma, (hA _).2 ⟨ma, hma, rfl⟩, maskOf states mb,
      (hB _).2 ⟨mb, hmb, rfl⟩, ?_⟩
    rw [hT, hor, hTa, hTb, orMask_maskFor, maskOf_maskFor, maskOf_maskFor, maskOf_maskFor,
      canon_append_canon]

/-! ### The bounds are monotone

A fold step is charged at the largest its operands can be: the accumulator at the cap, each
option store at `NB`. -/

theorem unionBound_mono {W NACC M M' : Nat} (hM : M ≤ M') :
    unionBound W NACC M ≤ unionBound W NACC M' := by
  have hs : stepBound ((NACC + M) * (W + 1)) W (NACC + M)
      ≤ stepBound ((NACC + M') * (W + 1)) W (NACC + M') :=
    stepBound_mono (Nat.mul_le_mul (by omega) (le_refl _)) (by omega)
  have h := Nat.mul_le_mul hM hs
  simp only [unionBound]
  omega

theorem innerCost_mono {W NB NB' : Nat} (h : NB ≤ NB') : innerCost W NB ≤ innerCost W NB' := by
  have h1 : NB * (pairCost W + (W + 1)) ≤ NB' * (pairCost W + (W + 1)) :=
    Nat.mul_le_mul h (le_refl _)
  simp only [innerCost]
  omega

theorem joinBound_mono {W NA NA' NB NB' : Nat} (hA : NA ≤ NA') (hB : NB ≤ NB') :
    joinBound W NA NB ≤ joinBound W NA' NB' := by
  have h1 : NA * (innerCost W NB + (2 * W + 4)) ≤ NA' * (innerCost W NB' + (2 * W + 4)) :=
    Nat.mul_le_mul hA (by have := innerCost_mono (W := W) hB; omega)
  have h2 : NB * (W + 1) ≤ NB' * (W + 1) := Nat.mul_le_mul hB (le_refl _)
  simp only [joinBound]
  omega

theorem joinStepBound_mono {W NA NA' NB NB' NACC : Nat} (hA : NA ≤ NA') (hB : NB ≤ NB') :
    joinStepBound W NA NB NACC ≤ joinStepBound W NA' NB' NACC := by
  have h1 := joinBound_mono (W := W) hA hB
  have h2 : unionBound W NACC (NA * NB) ≤ unionBound W NACC (NA' * NB') :=
    unionBound_mono (Nat.mul_le_mul hA hB)
  simp only [joinStepBound]
  omega

/-! ### The whole fold, on the machine

One iteration per option store, the accumulator carried from each step to the next, halting on
the actual end of the framed sequence. -/

theorem fold_run_gen (states : List (Nat ⊕ Nat)) (NB : Nat) (tl : List WSym) (jb : Nat)
    (exitOf : List WSym → WSt → TM2.Cfg wAlph WLbl WSt)
    (hbase : ∀ (w : WSt) (acc : List WSym), ∃ (w' : WSt),
      RunsTo wProgram jb (wcfg .over w (wska [] [] acc [] tl [] [] [] [] [])) (exitOf acc w')) :
    ∀ (optStores : List (List (List Bool))) (accM : List (List Bool))
      (D : List (List (Nat ⊕ Nat))) (w : WSt),
      (∀ a ∈ accM, ∃ T, a = maskFor states T) → accM.Nodup →
      (∀ T, T ∈ D ↔ ∃ a ∈ accM, T = maskOf states a) →
      (∀ opts ∈ optStores, (∀ b ∈ opts, ∃ T, b = maskFor states T) ∧ opts.length ≤ NB) →
      ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
        j ≤ optStores.length * foldStepBound states.length NB + jb ∧
        RunsTo wProgram j
          (wcfg .over w (wska [] [] (storeSyms (accM.map maskToks)) []
            (seqSyms (optStores.map (fun opts => opts.map maskToks)) ++ tl) [] [] [] [] []))
          (exitOf (storeSyms (res.map maskToks)) w') ∧
        (∀ T, T ∈ Obligation.joinAll states id
            (optStores.map (fun ms => ms.map (maskOf states))) D
          ↔ ∃ m ∈ res, T = maskOf states m) ∧
        res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
        res.length ≤ 2 ^ states.length := by
  intro optStores
  induction optStores with
  | nil =>
    intro accM D w hmask hnodup hden _
    obtain ⟨w', hrun⟩ := hbase w (storeSyms (accM.map maskToks))
    refine ⟨jb, w', accM, by omega, ?_, ?_, hnodup, hmask,
      maskList_length_le_two_pow states accM hnodup hmask⟩
    · simpa only [List.map_nil, seqSyms, List.flatMap_nil, List.nil_append] using hrun
    · intro T
      simp only [List.map_nil, Obligation.joinAll]
      exact hden T
  | cons optM rest ih =>
    intro accM D w hmask hnodup hden hopts
    have hoptM := hopts optM (List.mem_cons_self ..)
    -- widths
    have hwacc : ∀ a ∈ accM, a.length = states.length := by
      intro a ha
      obtain ⟨T, hT⟩ := hmask a ha
      rw [hT, maskFor_length]
    have hwopt : ∀ b ∈ optM, b.length = states.length := by
      intro b hb
      obtain ⟨T, hT⟩ := hoptM.1 b hb
      rw [hT, maskFor_length]
    -- the sequence, split at the next store's separator
    have hseq : seqSyms ((optM :: rest).map (fun opts => opts.map maskToks)) ++ tl
        = storeSyms (optM.map maskToks) ++ WSym.ssep
            :: (seqSyms (rest.map (fun opts => opts.map maskToks)) ++ tl) := by
      rw [List.map_cons, seqSyms, List.flatMap_cons, ← seqSyms, List.append_assoc,
        List.append_assoc, List.singleton_append]
    obtain ⟨j1, w1, hj1, hrun1⟩ := foldStep_run states.length accM optM
      (seqSyms (rest.map (fun opts => opts.map maskToks)) ++ tl) hwacc hwopt w
    -- the next accumulator, as masks
    set accM' := insertAllMask (joinPairs accM optM).reverse [] with haccM'
    have hres : insertAllRec ((joinPairs accM optM).reverse.map maskToks) []
        = accM'.map maskToks := by
      have h := insertAllRec_mask (joinPairs accM optM).reverse []
      simpa only [List.map_nil] using h
    rw [hres] at hrun1
    -- its invariants
    have hmem' : ∀ m, m ∈ accM' ↔ m ∈ joinPairs accM optM := by
      intro m
      rw [haccM', insertAllMask_mem, List.mem_reverse]
      simp only [List.not_mem_nil, or_false]
    have hmask' : ∀ a ∈ accM', ∃ T, a = maskFor states T := by
      intro a ha
      obtain ⟨x, hx, y, hy, hor⟩ := (mem_joinPairs _ _ _).1 ((hmem' a).1 ha)
      obtain ⟨Tx, hTx⟩ := hmask x hx
      obtain ⟨Ty, hTy⟩ := hoptM.1 y hy
      exact ⟨Tx ++ Ty, by rw [hor, hTx, hTy, orMask_maskFor]⟩
    have hnodup' : accM'.Nodup := insertAllMask_nodup _ List.nodup_nil
    have hden' : ∀ T, T ∈ Obligation.joinStep states D (optM.map (maskOf states))
        ↔ ∃ a ∈ accM', T = maskOf states a := by
      intro T
      have hB : ∀ U, U ∈ optM.map (maskOf states) ↔ ∃ b ∈ optM, U = maskOf states b := by
        intro U
        rw [List.mem_map]
        exact ⟨fun ⟨b, hb, h⟩ => ⟨b, hb, h.symm⟩, fun ⟨b, hb, h⟩ => ⟨b, hb, h.symm⟩⟩
      rw [joinStep_masks_gen states D (optM.map (maskOf states)) accM optM hden hmask hB
        hoptM.1 T]
      exact ⟨fun ⟨m, hm, h⟩ => ⟨m, (hmem' m).2 hm, h⟩, fun ⟨m, hm, h⟩ => ⟨m, (hmem' m).1 hm, h⟩⟩
    obtain ⟨j2, w2, res, hj2, hrun2, hsem2, hnd2, hmk2, hcap2⟩ :=
      ih accM' (Obligation.joinStep states D (optM.map (maskOf states))) w1 hmask' hnodup' hden'
        (fun o ho => hopts o (List.mem_cons_of_mem _ ho))
    refine ⟨j1 + j2, w2, res, ?_, ?_, ?_, hnd2, hmk2, hcap2⟩
    · -- one iteration, charged at the cap
      have hcap : accM.length ≤ 2 ^ states.length :=
        maskList_length_le_two_pow states accM hnodup hmask
      have hstep : joinStepBound states.length accM.length optM.length 0
          ≤ joinStepBound states.length (2 ^ states.length) NB 0 :=
        joinStepBound_mono hcap hoptM.2
      have hA : 2 * (accM.length * (states.length + 1))
          ≤ 2 * (2 ^ states.length * (states.length + 1)) :=
        Nat.mul_le_mul (le_refl 2) (Nat.mul_le_mul hcap (le_refl _))
      have hB : 2 * (optM.length * (states.length + 1)) ≤ 2 * (NB * (states.length + 1)) :=
        Nat.mul_le_mul (le_refl 2) (Nat.mul_le_mul hoptM.2 (le_refl _))
      have hj1' : j1 ≤ foldStepBound states.length NB := by
        simp only [foldStepBound]
        omega
      have hlen : (optM :: rest).length * foldStepBound states.length NB
          = foldStepBound states.length NB + rest.length * foldStepBound states.length NB := by
        rw [List.length_cons, Nat.succ_mul]
        omega
      omega
    · rw [hseq]
      exact RunsTo.trans hrun1 hrun2
    · intro T
      rw [List.map_cons, Obligation.joinAll]
      exact hsem2 T


/-- **The fold that halts**: at the end of the stack, or at the sequence marker, leaving
everything below it. -/
theorem fold_run (states : List (Nat ⊕ Nat)) (NB : Nat) {tl after : List WSym}
    (hend : SeqEnd tl after) (optStores : List (List (List Bool))) (accM : List (List Bool))
    (D : List (List (Nat ⊕ Nat))) (w : WSt)
    (hmask : ∀ a ∈ accM, ∃ T, a = maskFor states T) (hnodup : accM.Nodup)
    (hden : ∀ T, T ∈ D ↔ ∃ a ∈ accM, T = maskOf states a)
    (hopts : ∀ opts ∈ optStores, (∀ b ∈ opts, ∃ T, b = maskFor states T) ∧ opts.length ≤ NB) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ optStores.length * foldStepBound states.length NB + 1 ∧
      RunsTo wProgram j
        (wcfg .over w (wska [] [] (storeSyms (accM.map maskToks)) []
          (seqSyms (optStores.map (fun opts => opts.map maskToks)) ++ tl) [] [] [] [] []))
        (whlt w' (wska [] [] (storeSyms (res.map maskToks)) [] after [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states id
          (optStores.map (fun ms => ms.map (maskOf states))) D
        ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length :=
  fold_run_gen states NB tl 1
    (fun acc w' => whlt w' (wska [] [] acc [] after [] [] [] [] []))
    (by
      intro w acc
      rcases hend with _ | _
      · refine ⟨{ w with sym := none }, ?_⟩
        exact RunsTo.one (step_over_nil w (wska [] [] acc [] [] [] [] [] [] [])
          (wska_at_cand ..))
      · refine ⟨{ w with sym := some WSym.esep }, ?_⟩
        have h := step_over_esep w (wska [] [] acc [] (WSym.esep :: after) [] [] [] [] [])
          after (wska_at_cand ..)
        rw [wska_cand] at h
        exact RunsTo.one h)
    optStores accM D w hmask hnodup hden hopts

/-- **The fold that continues**: the sequence ends at a continuation mark, and the machine goes
on to the merge phase with its output on the store stack. -/
theorem fold_run_cont (states : List (Nat ⊕ Nat)) (NB : Nat) (rest : List WSym)
    (optStores : List (List (List Bool))) (accM : List (List Bool))
    (D : List (List (Nat ⊕ Nat))) (w : WSt)
    (hmask : ∀ a ∈ accM, ∃ T, a = maskFor states T) (hnodup : accM.Nodup)
    (hden : ∀ T, T ∈ D ↔ ∃ a ∈ accM, T = maskOf states a)
    (hopts : ∀ opts ∈ optStores, (∀ b ∈ opts, ∃ T, b = maskFor states T) ∧ opts.length ≤ NB) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ optStores.length * foldStepBound states.length NB + 1 ∧
      RunsTo wProgram j
        (wcfg .over w (wska [] [] (storeSyms (accM.map maskToks)) []
          (seqSyms (optStores.map (fun opts => opts.map maskToks)) ++ WSym.kmark :: rest)
          [] [] [] [] []))
        (wcfg .m1 w' (wska [] [] (storeSyms (res.map maskToks)) [] rest [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states id
          (optStores.map (fun ms => ms.map (maskOf states))) D
        ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length :=
  fold_run_gen states NB (WSym.kmark :: rest) 1
    (fun acc w' => wcfg .m1 w' (wska [] [] acc [] rest [] [] [] [] []))
    (by
      intro w acc
      refine ⟨{ w with sym := some WSym.kmark }, ?_⟩
      have h := step_over_kmark w (wska [] [] acc [] (WSym.kmark :: rest) [] [] [] [] [])
        rest (wska_at_cand ..)
      rw [wska_cand] at h
      exact RunsTo.one h)
    optStores accM D w hmask hnodup hden hopts

/-- **The fold, handing over to the target loop.** The same fold, with the sequence terminated by
the **loop's** own mark: instead of halting, the machine arrives at the loop's re-entry with the
joined accumulator on the store stack and the frame below the mark untouched. -/
theorem fold_run_ocont (states : List (Nat ⊕ Nat)) (NB : Nat) (rest : List WSym)
    (optStores : List (List (List Bool))) (accM : List (List Bool))
    (D : List (List (Nat ⊕ Nat))) (w : WSt)
    (hmask : ∀ a ∈ accM, ∃ T, a = maskFor states T) (hnodup : accM.Nodup)
    (hden : ∀ T, T ∈ D ↔ ∃ a ∈ accM, T = maskOf states a)
    (hopts : ∀ opts ∈ optStores, (∀ b ∈ opts, ∃ T, b = maskFor states T) ∧ opts.length ≤ NB) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ optStores.length * foldStepBound states.length NB + 1 ∧
      RunsTo wProgram j
        (wcfg .over w (wska [] [] (storeSyms (accM.map maskToks)) []
          (seqSyms (optStores.map (fun opts => opts.map maskToks)) ++ WSym.omark :: rest)
          [] [] [] [] []))
        (wcfg .lpz w' (wska [] [] (storeSyms (res.map maskToks)) [] rest [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states id
          (optStores.map (fun ms => ms.map (maskOf states))) D
        ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length :=
  fold_run_gen states NB (WSym.omark :: rest) 1
    (fun acc w' => wcfg .lpz w' (wska [] [] acc [] rest [] [] [] [] []))
    (by
      intro w acc
      refine ⟨{ w with sym := some WSym.omark }, ?_⟩
      have h := step_over_omark w (wska [] [] acc [] (WSym.omark :: rest) [] [] [] [] [])
        rest (wska_at_cand ..)
      rw [wska_cand] at h
      exact RunsTo.one h)
    optStores accM D w hmask hnodup hden hopts

/-- **`Obligation.joinAll` on the machine.** The fold starts from the singleton zero mask — the
one empty obligation set, which is `Obligation.joinStart` — and halts on the actual end of the
framed sequence with the deduplicated accumulator on the store stack. The option stores are
**supplied**: nothing here computes them. -/
theorem joinAll_machine (states : List (Nat ⊕ Nat)) (NB : Nat)
    (optStores : List (List (List Bool)))
    (hm : ∀ opts ∈ optStores, ∀ b ∈ opts, ∃ T, b = maskFor states T)
    (hNB : ∀ opts ∈ optStores, opts.length ≤ NB) (w : WSt) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ joinAllBound states.length NB optStores.length ∧
      RunsTo wProgram j
        (wcfg .over w (wska [] [] (storeSyms [maskToks (maskFor states [])]) []
          (seqSyms (optStores.map (fun opts => opts.map maskToks))) [] [] [] [] []))
        (whlt w' (wska [] [] (storeSyms (res.map maskToks)) [] [] [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states id
          (optStores.map (fun ms => ms.map (maskOf states))) (Obligation.joinStart states)
        ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length := by
  have hden : ∀ T, T ∈ Obligation.joinStart states
      ↔ ∃ a ∈ [maskFor states []], T = maskOf states a := by
    intro T
    rw [Obligation.joinStart, List.mem_singleton]
    constructor
    · intro h
      exact ⟨maskFor states [], List.mem_singleton_self _, by rw [maskOf_maskFor]; exact h⟩
    · intro ⟨a, ha, hT⟩
      rw [List.mem_singleton] at ha
      rw [hT, ha, maskOf_maskFor]
  obtain ⟨j, w', res, hj, hrun, hsem, hnd, hmk, hcap⟩ :=
    fold_run states NB SeqEnd.nil optStores [maskFor states []] (Obligation.joinStart states) w
      (fun a ha => ⟨[], by rw [List.mem_singleton] at ha; exact ha⟩) (List.nodup_singleton _)
      hden (fun o ho => ⟨hm o ho, hNB o ho⟩)
  refine ⟨j, w', res, ?_, ?_, hsem, hnd, hmk, hcap⟩
  · rw [joinAllBound]
    exact hj
  · simpa only [List.map_cons, List.map_nil, List.append_nil] using hrun

/-- **The fold's bound at the cap.** When the supplied option stores already obey the canonical
cap — as the deduplicated output of a previous fold or layer does — the whole fold's charge is a
single exponential in the declaration count, times the number of stores. -/
theorem joinAllBound_cap {W NB : Nat} (M : Nat) (h : NB ≤ 2 ^ W) :
    joinAllBound W NB M ≤ joinAllBound W (2 ^ W) M := by
  have h1 : joinStepBound W (2 ^ W) NB 0 ≤ joinStepBound W (2 ^ W) (2 ^ W) 0 :=
    joinStepBound_mono (le_refl _) h
  have h2 : 2 * (NB * (W + 1)) ≤ 2 * (2 ^ W * (W + 1)) :=
    Nat.mul_le_mul (le_refl 2) (Nat.mul_le_mul h (le_refl _))
  have h3 : foldStepBound W NB ≤ foldStepBound W (2 ^ W) := by
    simp only [foldStepBound]
    omega
  have := Nat.mul_le_mul (le_refl M) h3
  simp only [joinAllBound]
  omega

/-- **Peak serialized work, one iteration.** What a step holds at once: the accumulator, capped
by canonicality; the option store it was handed; and the pairs it enumerates, one record each.
Nothing multiplies across iterations, because the accumulator the next step reads is the
deduplicated one. -/
theorem foldStep_work_le (states : List (Nat ⊕ Nat)) (NB : Nat) (accM optM : List (List Bool))
    (hacc : ∀ a ∈ accM, ∃ T, a = maskFor states T) (hnodup : accM.Nodup)
    (hopt : ∀ b ∈ optM, ∃ T, b = maskFor states T) (hNB : optM.length ≤ NB) :
    (storeSyms (accM.map maskToks)).length ≤ 2 ^ states.length * (states.length + 1) ∧
      (storeSyms (optM.map maskToks)).length ≤ NB * (states.length + 1) ∧
      (storeSyms ((joinPairs accM optM).map maskToks)).length
        ≤ 2 ^ states.length * NB * (states.length + 1) := by
  have hwidth : ∀ (ms : List (List Bool)), (∀ m ∈ ms, ∃ T, m = maskFor states T) →
      ∀ r ∈ ms.map maskToks, r.length ≤ states.length := by
    intro ms hms r hr
    obtain ⟨m, hmm, hmr⟩ := List.mem_map.1 hr
    obtain ⟨T, hT⟩ := hms m hmm
    rw [← hmr, maskToks_length, hT, maskFor_length]
  have hpair : ∀ m ∈ joinPairs accM optM, ∃ T, m = maskFor states T := by
    intro m hm
    obtain ⟨a, ha, b, hb, hor⟩ := (mem_joinPairs _ _ _).1 hm
    obtain ⟨Ta, hTa⟩ := hacc a ha
    obtain ⟨Tb, hTb⟩ := hopt b hb
    exact ⟨Ta ++ Tb, by rw [hor, hTa, hTb, orMask_maskFor]⟩
  have hcap : accM.length ≤ 2 ^ states.length :=
    maskList_length_le_two_pow states accM hnodup hacc
  refine ⟨?_, ?_, ?_⟩
  · have h := storeSyms_length_le states.length (accM.map maskToks) (hwidth accM hacc)
    rw [List.length_map] at h
    exact Nat.le_trans h (Nat.mul_le_mul hcap (le_refl _))
  · have h := storeSyms_length_le states.length (optM.map maskToks) (hwidth optM hopt)
    rw [List.length_map] at h
    exact Nat.le_trans h (Nat.mul_le_mul hNB (le_refl _))
  · have h := storeSyms_length_le states.length ((joinPairs accM optM).map maskToks)
      (hwidth _ hpair)
    rw [List.length_map, joinPairs_length] at h
    exact Nat.le_trans h (Nat.mul_le_mul (Nat.mul_le_mul hcap hNB) (le_refl _))

/-! ### The gather

One pass over a frozen layer: the obligation mask's bits select stores, the layer goes aside and
comes back, and the selected stores come out in declaration order — in front of the end marker
the fold stops at, so the layer below it is untouched. -/

theorem step_sl0 (w : WSt) (s : WStk → List WSym) (hp : s .pbk = []) :
    TM2.step wProgram (wcfg .sl0 w s)
      = some (wcfg .sl1 { w with sym := none }
          (Function.update s .str (WSym.sep :: s .str))) := by
  show some (TM2.stepAux (wProgram .sl0) w s) = _
  simp only [wProgram, TM2.stepAux, hp, List.head?_nil, List.tail_nil]
  rw [upd_self hp]
  rfl

/-- **The gather's initialization, bypassed.** With the carry flag on the backup the identity
accumulator is **not** written: the store stack keeps what it was handed, and the flag is put
back for the bit loop. -/
theorem step_sl0_acc (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (hp : s .pbk = x :: xs) :
    TM2.step wProgram (wcfg .sl0 w s)
      = some (wcfg .sl1 { w with sym := some x } s) := by
  show some (TM2.stepAux (wProgram .sl0) w s) = _
  simp only [wProgram, TM2.stepAux, hp, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, Function.update_self]
  rw [Function.update_idem, ← hp, Function.update_eq_self]
  rfl

theorem step_sl1_nil (w : WSt) (s : WStk → List WSym) (h : s .key = []) (hp : s .pbk = []) :
    TM2.step wProgram (wcfg .sl1 w s)
      = some (wcfg .sl3 { sym := none, eq := w.eq, hit := false } s) := by
  show some (TM2.stepAux (wProgram .sl1) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  simp only [hp, List.head?_nil, List.tail_nil]
  rw [upd_self hp]
  rfl

/-- And with the carry flag: the mask spent, the flag consumed, and the accumulator fetched off
the frame instead of the identity. -/
theorem step_sl1_nil_acc (w : WSt) (s : WStk → List WSym) (h : s .key = []) (x : WSym)
    (xs : List WSym) (hp : s .pbk = x :: xs) :
    TM2.step wProgram (wcfg .sl1 w s)
      = some (wcfg .ac0 { sym := some x, eq := w.eq, hit := false }
          (Function.update s .pbk xs)) := by
  show some (TM2.stepAux (wProgram .sl1) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  simp only [hp, List.head?_cons, List.tail_cons, Option.isNone_some, Bool.cond_false]
  rfl

theorem step_sl1_cons (w : WSt) (s : WStk → List WSym) (b : WSym) (bs : List WSym)
    (h : s .key = b :: bs) (hp : s .pbk = []) :
    TM2.step wProgram (wcfg .sl1 w s)
      = some (wcfg .sl2 { sym := none, eq := w.eq, hit := b == WSym.tok Tok.s }
          (Function.update (Function.update s .key bs) .str (WSym.tok Tok.u :: s .str))) := by
  show some (TM2.stepAux (wProgram .sl1) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false]
  have hpk : (Function.update s .key bs) .pbk = [] := by
    rw [Function.update_of_ne (by decide : WStk.pbk ≠ WStk.key)]; exact hp
  have hstr : (Function.update s .key bs) .str = s .str :=
    Function.update_of_ne (by decide : WStk.str ≠ WStk.key) bs s
  simp only [hpk, List.head?_nil, List.tail_nil]
  rw [upd_self hpk]
  simp only [Option.isNone_none, Bool.cond_true, hstr]
  rfl

/-- One bit of the mask read with the carry flag set: the layer's store is still taken, but no
clear bit is added to the accumulator the fold will read. -/
theorem step_sl1_cons_acc (w : WSt) (s : WStk → List WSym) (b : WSym) (bs : List WSym)
    (h : s .key = b :: bs) (x : WSym) (xs : List WSym) (hp : s .pbk = x :: xs) :
    TM2.step wProgram (wcfg .sl1 w s)
      = some (wcfg .sl2 { sym := some x, eq := w.eq, hit := b == WSym.tok Tok.s }
          (Function.update s .key bs)) := by
  show some (TM2.stepAux (wProgram .sl1) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false]
  have hpk : (Function.update s .key bs) .pbk = x :: xs := by
    rw [Function.update_of_ne (by decide : WStk.pbk ≠ WStk.key)]; exact hp
  simp only [hpk, List.head?_cons, List.tail_cons, Option.isNone_some, Bool.cond_false,
    Option.getD_some, Function.update_self]
  rw [Function.update_idem, ← hpk, Function.update_eq_self]
  rfl

theorem step_sl2_nil (w : WSt) (s : WStk → List WSym) (h : s .cand = []) :
    TM2.step wProgram (wcfg .sl2 w s) = some (wcfg .sl3 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .sl2) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_sl2_hit (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .cand = x :: xs) (hh : w.hit = true) :
    TM2.step wProgram (wcfg .sl2 w s)
      = some (wcfg (if x = WSym.ssep then .sl1 else .sl2) { w with sym := some x }
          (Function.update (Function.update (Function.update s .cand xs) .cbk
            (x :: s .cbk)) .obk (x :: s .obk))) := by
  show some (TM2.stepAux (wProgram .sl2) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, hh, Bool.cond_true]
  by_cases hx : x = WSym.ssep
  · subst hx
    simp only [ite_true, beq_self_eq_true, Bool.cond_true]
    rfl
  · have hb : ((some x == some WSym.ssep) = false) := by
      simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
      exact hx
    simp only [hx, ite_false, hb, Bool.cond_false]
    rfl

theorem step_sl2_miss (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .cand = x :: xs) (hh : w.hit = false) :
    TM2.step wProgram (wcfg .sl2 w s)
      = some (wcfg (if x = WSym.ssep then .sl1 else .sl2) { w with sym := some x }
          (Function.update (Function.update s .cand xs) .cbk (x :: s .cbk))) := by
  show some (TM2.stepAux (wProgram .sl2) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, hh]
  by_cases hx : x = WSym.ssep
  · subst hx
    simp only [ite_true, beq_self_eq_true, Bool.cond_true]
    rfl
  · have hb : ((some x == some WSym.ssep) = false) := by
      simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
      exact hx
    simp only [hx, ite_false, hb, Bool.cond_false]
    rfl

/-- **One store, moved aside and copied out**, its bit having been set: one transition per
symbol and one for the store separator. The layer's symbols land on the backup in reverse,
which is what lets them be put back exactly, and on the output in reverse too, which is what
puts the gathered sequence back in order. -/
theorem sl2_run_hit :
    ∀ (body : List WSym) (ky st cb ob rest pb : List WSym) (w : WSt),
      (∀ x ∈ body, x ≠ WSym.ssep) → w.hit = true →
      ∃ (w' : WSt), w'.hit = true ∧ w'.eq = w.eq ∧ RunsTo wProgram (body.length + 1)
        (wcfg .sl2 w (wska ky [] st [] (body ++ WSym.ssep :: rest) cb [] ob [] pb))
        (wcfg .sl1 w' (wska ky [] st [] rest (WSym.ssep :: (body.reverse ++ cb)) []
          (WSym.ssep :: (body.reverse ++ ob)) [] pb)) := by
  intro body
  induction body with
  | nil =>
    intro ky st cb ob rest pb w _ hh
    refine ⟨{ w with sym := some WSym.ssep }, hh, rfl, ?_⟩
    have h := step_sl2_hit w (wska ky [] st [] (WSym.ssep :: rest) cb [] ob [] pb)
      WSym.ssep rest (wska_at_cand ..) hh
    simp only [ite_true, wska_at_cbk, wska_at_obk, wska_cand, wska_cbk,
      wska_obk] at h
    simpa only [List.length_nil, List.nil_append, List.reverse_nil, Nat.zero_add]
      using RunsTo.one h
  | cons x body ih =>
    intro ky st cb ob rest pb w hns hh
    have hx : x ≠ WSym.ssep := hns x (List.mem_cons_self ..)
    have h1 := step_sl2_hit w
      (wska ky [] st [] (x :: (body ++ WSym.ssep :: rest)) cb [] ob [] pb) x
      (body ++ WSym.ssep :: rest) (wska_at_cand ..) hh
    simp only [hx, ite_false, wska_at_cbk, wska_at_obk, wska_cand, wska_cbk,
      wska_obk] at h1
    obtain ⟨w', hw', hwe, h2⟩ := ih ky st (x :: cb) (x :: ob) rest pb { w with sym := some x }
      (fun y hy => hns y (List.mem_cons_of_mem x hy)) hh
    refine ⟨w', hw', hwe, ?_⟩
    have hchain := RunsTo.trans (RunsTo.one h1) h2
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append,
      Nat.add_comm 1 (body.length + 1), Nat.add_assoc] using hchain

/-- And with its bit clear: the same pass, the output untouched. -/
theorem sl2_run_miss :
    ∀ (body : List WSym) (ky st cb ob rest pb : List WSym) (w : WSt),
      (∀ x ∈ body, x ≠ WSym.ssep) → w.hit = false →
      ∃ (w' : WSt), w'.hit = false ∧ w'.eq = w.eq ∧ RunsTo wProgram (body.length + 1)
        (wcfg .sl2 w (wska ky [] st [] (body ++ WSym.ssep :: rest) cb [] ob [] pb))
        (wcfg .sl1 w' (wska ky [] st [] rest (WSym.ssep :: (body.reverse ++ cb)) [] ob
          [] pb)) := by
  intro body
  induction body with
  | nil =>
    intro ky st cb ob rest pb w _ hh
    refine ⟨{ w with sym := some WSym.ssep }, hh, rfl, ?_⟩
    have h := step_sl2_miss w (wska ky [] st [] (WSym.ssep :: rest) cb [] ob [] pb)
      WSym.ssep rest (wska_at_cand ..) hh
    simp only [ite_true, wska_at_cbk, wska_cand, wska_cbk] at h
    simpa only [List.length_nil, List.nil_append, List.reverse_nil, Nat.zero_add]
      using RunsTo.one h
  | cons x body ih =>
    intro ky st cb ob rest pb w hns hh
    have hx : x ≠ WSym.ssep := hns x (List.mem_cons_self ..)
    have h1 := step_sl2_miss w
      (wska ky [] st [] (x :: (body ++ WSym.ssep :: rest)) cb [] ob [] pb) x
      (body ++ WSym.ssep :: rest) (wska_at_cand ..) hh
    simp only [hx, ite_false, wska_at_cbk, wska_cand, wska_cbk] at h1
    obtain ⟨w', hw', hwe, h2⟩ := ih ky st (x :: cb) ob rest pb { w with sym := some x }
      (fun y hy => hns y (List.mem_cons_of_mem x hy)) hh
    refine ⟨w', hw', hwe, ?_⟩
    have hchain := RunsTo.trans (RunsTo.one h1) h2
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append,
      Nat.add_comm 1 (body.length + 1), Nat.add_assoc] using hchain

/-! ### The layer's serialization -/

theorem layerSyms_nil : layerSyms [] = [] := rfl

theorem layerSyms_cons (ms : List (List Bool)) (rest : List (List (List Bool))) :
    layerSyms (ms :: rest)
      = storeSyms (ms.map maskToks) ++ WSym.ssep :: layerSyms rest := by
  rw [layerSyms, List.map_cons, seqSyms, List.flatMap_cons, ← seqSyms, ← layerSyms,
    List.append_assoc, List.singleton_append]

theorem layerSyms_cons_length (ms : List (List Bool)) (rest : List (List (List Bool))) :
    (layerSyms (ms :: rest)).length
      = (storeSyms (ms.map maskToks)).length + 1 + (layerSyms rest).length := by
  rw [layerSyms_cons, List.length_append, List.length_cons]
  omega

theorem layerSyms_cons_reverse (ms : List (List Bool)) (rest : List (List (List Bool)))
    (cb : List WSym) :
    (layerSyms (ms :: rest)).reverse ++ cb
      = (layerSyms rest).reverse
          ++ WSym.ssep :: ((storeSyms (ms.map maskToks)).reverse ++ cb) := by
  rw [layerSyms_cons, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.append_assoc, List.cons_append, List.nil_append]

theorem selectStores_nil_right (bits : List Bool) : selectStores bits [] = [] := by
  cases bits <;> rfl

theorem selectStores_cons (b : Bool) (bs : List Bool) (ms : List (List Bool))
    (stores : List (List (List Bool))) :
    selectStores (b :: bs) (ms :: stores)
      = if b then ms :: selectStores bs stores else selectStores bs stores := rfl

theorem replicate_tok_cons (n : Nat) (st : List WSym) :
    List.replicate n (WSym.tok Tok.u) ++ WSym.tok Tok.u :: st
      = List.replicate (n + 1) (WSym.tok Tok.u) ++ st := by
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

/-- **The gather's pass.** One transition per mask bit and one per layer symbol: the layer ends
up reversed on the backup — so it can be put back exactly — the selected stores reversed on the
output, and the accumulator the fold starts from is written one clear bit at a time, to the
**mask's own width**. -/
theorem gather_run :
    ∀ (bits : List Bool) (stores : List (List (List Bool))) (st cb ob rest : List WSym)
      (w : WSt), bits.length = stores.length →
      ∃ (w' : WSt), w'.eq = w.eq ∧
        RunsTo wProgram ((layerSyms stores).length + bits.length + 1)
          (wcfg .sl1 w (wska (maskSyms bits) [] st [] (layerSyms stores ++ rest) cb [] ob
            [] []))
          (wcfg .sl3 w' (wska [] [] (List.replicate bits.length (WSym.tok Tok.u) ++ st) [] rest
            ((layerSyms stores).reverse ++ cb) []
            ((layerSyms (selectStores bits stores)).reverse ++ ob) [] [])) := by
  intro bits
  induction bits with
  | nil =>
    intro stores st cb ob rest w hlen
    have hst : stores = [] := by
      simp only [List.length_nil] at hlen
      exact List.eq_nil_of_length_eq_zero hlen.symm
    subst hst
    refine ⟨{ sym := none, eq := w.eq, hit := false }, rfl, ?_⟩
    have h := step_sl1_nil w (wska [] [] st [] rest cb [] ob [] []) (wska_at_key ..)
      (wska_at_pbk ..)
    simpa only [maskSyms_nil, layerSyms_nil, List.nil_append, List.reverse_nil,
      List.length_nil, List.replicate_zero, selectStores, Nat.zero_add] using RunsTo.one h
  | cons b bits ih =>
    intro stores st cb ob rest w hlen
    obtain ⟨ms, stores, rfl⟩ : ∃ ms st', stores = ms :: st' := by
      cases stores with
      | nil => exact absurd hlen (by simp)
      | cons ms st' => exact ⟨ms, st', rfl⟩
    have hlen' : bits.length = stores.length := by
      simp only [List.length_cons] at hlen; omega
    have h1 := step_sl1_cons w
      (wska (maskSyms (b :: bits)) [] st [] (layerSyms (ms :: stores) ++ rest) cb [] ob [] [])
      (bitSym b) (maskSyms bits)
      (by rw [wska_at_key, maskSyms_cons]) (wska_at_pbk ..)
    simp only [wska_at_str, wska_key, wska_str, bitSym_beq] at h1
    rw [layerSyms_cons, List.append_assoc, List.cons_append] at h1
    have hcount : (layerSyms (ms :: stores)).length + (b :: bits).length + 1
        = 1 + ((storeSyms (ms.map maskToks)).length + 1)
            + ((layerSyms stores).length + bits.length + 1) := by
      rw [layerSyms_cons_length, List.length_cons]
      omega
    rw [hcount, List.length_cons, layerSyms_cons_reverse, selectStores_cons,
      ← replicate_tok_cons,
      show layerSyms (ms :: stores) ++ rest
          = storeSyms (ms.map maskToks) ++ WSym.ssep :: (layerSyms stores ++ rest) from by
        rw [layerSyms_cons, List.append_assoc, List.cons_append]]
    cases b with
    | true =>
      obtain ⟨w2, hw2, hw2e, h2⟩ := sl2_run_hit (storeSyms (ms.map maskToks)) (maskSyms bits)
        (WSym.tok Tok.u :: st) cb ob (layerSyms stores ++ rest) []
        { sym := none, eq := w.eq, hit := true }
        (storeSyms_no_ssep _) rfl
      obtain ⟨w3, hw3e, h3⟩ := ih stores (WSym.tok Tok.u :: st)
        (WSym.ssep :: ((storeSyms (ms.map maskToks)).reverse ++ cb))
        (WSym.ssep :: ((storeSyms (ms.map maskToks)).reverse ++ ob)) rest w2 hlen'
      refine ⟨w3, by rw [hw3e, hw2e], ?_⟩
      have hchain := RunsTo.trans (RunsTo.trans (RunsTo.one h1) h2) h3
      simp only [ite_true]
      rw [layerSyms_cons_reverse ms (selectStores bits stores) ob]
      exact hchain
    | false =>
      obtain ⟨w2, hw2, hw2e, h2⟩ := sl2_run_miss (storeSyms (ms.map maskToks)) (maskSyms bits)
        (WSym.tok Tok.u :: st) cb ob (layerSyms stores ++ rest) []
        { sym := none, eq := w.eq, hit := false }
        (storeSyms_no_ssep _) rfl
      obtain ⟨w3, hw3e, h3⟩ := ih stores (WSym.tok Tok.u :: st)
        (WSym.ssep :: ((storeSyms (ms.map maskToks)).reverse ++ cb)) ob rest w2 hlen'
      refine ⟨w3, by rw [hw3e, hw2e], ?_⟩
      have hchain := RunsTo.trans (RunsTo.trans (RunsTo.one h1) h2) h3
      simpa only [Bool.false_eq_true, reduceIte] using hchain

theorem markOf_congr {w w' : WSt} (h : w.eq = w'.eq) : markOf w = markOf w' := by
  simp only [markOf, h]

theorem step_sl4 (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg .sl4 w s)
      = some (wcfg .sl5 w (Function.update s .cand (markOf w :: s .cand))) := by
  show some (TM2.stepAux (wProgram .sl4) w s) = _
  simp only [wProgram, TM2.stepAux]
  rfl

/-- The accumulator a fold starts from, serialized: one clear bit per declaration, then the
record's separator — which is exactly what the gather writes. A **zero-width** declaration list
gives the one-record store `[sep]`, not the empty store. -/
theorem zeroStore_syms (states : List (Nat ⊕ Nat)) :
    storeSyms [maskToks (maskFor states [])]
      = List.replicate states.length (WSym.tok Tok.u) ++ [WSym.sep] := by
  rw [storeSyms, List.flatMap_cons, List.flatMap_nil, List.append_nil, recSyms]
  congr 1
  induction states with
  | nil => rfl
  | cons q qs ih =>
    rw [maskFor, List.map_cons, ← maskFor, maskToks, List.map_cons, ← maskToks, List.map_cons,
      List.length_cons, List.replicate_succ]
    rw [maskToks, List.map_map] at ih
    rw [maskToks, List.map_map]
    simp only [List.not_mem_nil, decide_false, Bool.false_eq_true, ite_false, ih]

theorem layerSyms_select_length_le :
    ∀ (bits : List Bool) (stores : List (List (List Bool))),
      (layerSyms (selectStores bits stores)).length ≤ (layerSyms stores).length := by
  intro bits
  induction bits with
  | nil => intro stores; simp only [selectStores, layerSyms_nil, List.length_nil]; omega
  | cons b bits ih =>
    intro stores
    cases stores with
    | nil => simp only [selectStores_nil_right, layerSyms_nil, List.length_nil]; omega
    | cons ms stores =>
      have h := ih stores
      rw [selectStores_cons, layerSyms_cons_length]
      cases b with
      | true => simp only [reduceIte]; rw [layerSyms_cons_length]; omega
      | false => simp only [Bool.false_eq_true, reduceIte]; omega

theorem selectStores_length_le :
    ∀ (bits : List Bool) (stores : List (List (List Bool))),
      (selectStores bits stores).length ≤ bits.length := by
  intro bits
  induction bits with
  | nil => intro stores; simp only [selectStores, List.length_nil]; omega
  | cons b bits ih =>
    intro stores
    cases stores with
    | nil => simp only [selectStores_nil_right, List.length_nil, List.length_cons]; omega
    | cons ms stores =>
      have h := ih stores
      rw [selectStores_cons, List.length_cons]
      cases b with
      | true => simp only [reduceIte, List.length_cons]; omega
      | false => simp only [Bool.false_eq_true, reduceIte]; omega

theorem selectStores_mem :
    ∀ (bits : List Bool) (stores : List (List (List Bool))) (x : List (List Bool)),
      x ∈ selectStores bits stores → x ∈ stores := by
  intro bits
  induction bits with
  | nil => intro stores x hx; simp only [selectStores, List.not_mem_nil] at hx
  | cons b bits ih =>
    intro stores x hx
    cases stores with
    | nil => rw [selectStores_nil_right] at hx; simp at hx
    | cons ms stores =>
      rw [selectStores_cons] at hx
      cases b with
      | true =>
        simp only [reduceIte, List.mem_cons] at hx
        rcases hx with hx | hx
        · exact hx ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih stores x hx)
      | false =>
        simp only [Bool.false_eq_true, reduceIte] at hx
        exact List.mem_cons_of_mem _ (ih stores x hx)

/-- **The gather, as one run**: the layer read, put back exactly, and the selected stores laid
in front of the sequence marker — so the fold that follows stops at the marker and leaves the
layer alone. -/
theorem gather_whole (stores : List (List (List Bool))) (bits : List Bool) (rest : List WSym)
    (w : WSt) (hlen : bits.length = stores.length) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ gatherBound (layerSyms stores).length bits.length ∧
      RunsTo wProgram j
        (wcfg .sl0 w (wska (maskSyms bits) [] [] [] (layerSyms stores ++ rest) [] [] [] [] []))
        (wcfg .over w' (wska [] [] (List.replicate bits.length (WSym.tok Tok.u) ++ [WSym.sep])
          [] (layerSyms (selectStores bits stores) ++ markOf w :: (layerSyms stores ++ rest))
          [] [] [] [] [])) := by
  have h1 := step_sl0 w (wska (maskSyms bits) [] [] [] (layerSyms stores ++ rest) [] [] []
    [] []) (wska_at_pbk ..)
  simp only [wska_at_str, wska_str] at h1
  obtain ⟨w2, hw2e, h2⟩ := gather_run bits stores [WSym.sep] [] [] rest
    { w with sym := none } hlen
  simp only [List.append_nil] at h2
  have h3 := xfer_run (src := WStk.cbk) (dst := WStk.cand) (self := WLbl.sl3)
    (cont := WLbl.sl4) (upd := fun w => { w with sym := none }) rfl (by decide)
    (layerSyms stores).reverse w2
    (wska [] [] (List.replicate bits.length (WSym.tok Tok.u) ++ [WSym.sep]) [] rest
      (layerSyms stores).reverse [] (layerSyms (selectStores bits stores)).reverse [] []) rfl
  simp only [wska_at_cand, wska_cbk, wska_cand, List.reverse_reverse] at h3
  have h4 := step_sl4 { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] (List.replicate bits.length (WSym.tok Tok.u) ++ [WSym.sep]) []
      (layerSyms stores ++ rest) [] [] (layerSyms (selectStores bits stores)).reverse [] [])
  rw [show markOf { sym := none, eq := w2.eq, hit := w2.hit } = markOf w from
    markOf_congr hw2e] at h4
  simp only [wska_at_cand, wska_cand] at h4
  have h5 := xfer_run (src := WStk.obk) (dst := WStk.cand) (self := WLbl.sl5)
    (cont := WLbl.over) (upd := fun w => { w with sym := none }) rfl (by decide)
    (layerSyms (selectStores bits stores)).reverse { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] (List.replicate bits.length (WSym.tok Tok.u) ++ [WSym.sep]) []
      (markOf w :: (layerSyms stores ++ rest)) [] []
      (layerSyms (selectStores bits stores)).reverse [] []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse] at h5
  have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.one h1) h2)
    h3) (RunsTo.one h4)) h5
  refine ⟨_, _, ?_, hchain⟩
  have hsel := layerSyms_select_length_le bits stores
  simp only [gatherBound, List.length_reverse]
  omega

/-! ### The gather with a carried accumulator

The gather's bit loop also **writes** the accumulator a fold starts from — one clear bit per
declaration, which denotes the one empty obligation set. That is right for a rule's first target
and wrong for every later one: an accumulator already in hand would be unioned with `{∅}`, which
denotes `D ∪ {∅}` and not `D`.

So the initialization is dispatched on a flag the caller leaves on the head's backup: absent, the
identity is written exactly as before; present, the store stack keeps what it was handed and the
bit loop writes nothing. The pass over the layer is the same pass, at the same cost; what follows
it is the accumulator lifted off the frame, where the route parked it. -/

/-- **The gather's pass, with the carry flag set.** The layer is read and put back exactly as
before and the selected stores come out in declaration order — and the store stack is left
alone. -/
theorem gather_acc_run :
    ∀ (bits : List Bool) (stores : List (List (List Bool))) (st cb ob rest : List WSym)
      (w : WSt), bits.length = stores.length →
      ∃ (w' : WSt), w'.eq = w.eq ∧
        RunsTo wProgram ((layerSyms stores).length + bits.length + 1)
          (wcfg .sl1 w (wska (maskSyms bits) [] st [] (layerSyms stores ++ rest) cb [] ob
            [] [WSym.amark]))
          (wcfg .ac0 w' (wska [] [] st [] rest ((layerSyms stores).reverse ++ cb) []
            ((layerSyms (selectStores bits stores)).reverse ++ ob) [] [])) := by
  intro bits
  induction bits with
  | nil =>
    intro stores st cb ob rest w hlen
    have hst : stores = [] := by
      simp only [List.length_nil] at hlen
      exact List.eq_nil_of_length_eq_zero hlen.symm
    subst hst
    refine ⟨{ sym := some WSym.amark, eq := w.eq, hit := false }, rfl, ?_⟩
    have h := step_sl1_nil_acc w (wska [] [] st [] rest cb [] ob [] [WSym.amark])
      (wska_at_key ..) WSym.amark [] (wska_at_pbk ..)
    simp only [wska_pbk] at h
    simpa only [maskSyms_nil, layerSyms_nil, List.nil_append, List.reverse_nil,
      List.length_nil, selectStores, Nat.zero_add] using RunsTo.one h
  | cons b bits ih =>
    intro stores st cb ob rest w hlen
    obtain ⟨ms, stores, rfl⟩ : ∃ ms st', stores = ms :: st' := by
      cases stores with
      | nil => exact absurd hlen (by simp)
      | cons ms st' => exact ⟨ms, st', rfl⟩
    have hlen' : bits.length = stores.length := by
      simp only [List.length_cons] at hlen; omega
    have h1 := step_sl1_cons_acc w
      (wska (maskSyms (b :: bits)) [] st [] (layerSyms (ms :: stores) ++ rest) cb [] ob []
        [WSym.amark])
      (bitSym b) (maskSyms bits)
      (by rw [wska_at_key, maskSyms_cons]) WSym.amark [] (wska_at_pbk ..)
    simp only [wska_key, bitSym_beq] at h1
    rw [layerSyms_cons, List.append_assoc, List.cons_append] at h1
    have hcount : (layerSyms (ms :: stores)).length + (b :: bits).length + 1
        = 1 + ((storeSyms (ms.map maskToks)).length + 1)
            + ((layerSyms stores).length + bits.length + 1) := by
      rw [layerSyms_cons_length, List.length_cons]
      omega
    rw [hcount, layerSyms_cons_reverse, selectStores_cons,
      show layerSyms (ms :: stores) ++ rest
          = storeSyms (ms.map maskToks) ++ WSym.ssep :: (layerSyms stores ++ rest) from by
        rw [layerSyms_cons, List.append_assoc, List.cons_append]]
    cases b with
    | true =>
      obtain ⟨w2, hw2, hw2e, h2⟩ := sl2_run_hit (storeSyms (ms.map maskToks)) (maskSyms bits)
        st cb ob (layerSyms stores ++ rest) [WSym.amark]
        { sym := some WSym.amark, eq := w.eq, hit := true }
        (storeSyms_no_ssep _) rfl
      obtain ⟨w3, hw3e, h3⟩ := ih stores st
        (WSym.ssep :: ((storeSyms (ms.map maskToks)).reverse ++ cb))
        (WSym.ssep :: ((storeSyms (ms.map maskToks)).reverse ++ ob)) rest w2 hlen'
      refine ⟨w3, by rw [hw3e, hw2e], ?_⟩
      have hchain := RunsTo.trans (RunsTo.trans (RunsTo.one h1) h2) h3
      simp only [ite_true]
      rw [layerSyms_cons_reverse ms (selectStores bits stores) ob]
      exact hchain
    | false =>
      obtain ⟨w2, hw2, hw2e, h2⟩ := sl2_run_miss (storeSyms (ms.map maskToks)) (maskSyms bits)
        st cb ob (layerSyms stores ++ rest) [WSym.amark]
        { sym := some WSym.amark, eq := w.eq, hit := false }
        (storeSyms_no_ssep _) rfl
      obtain ⟨w3, hw3e, h3⟩ := ih stores st
        (WSym.ssep :: ((storeSyms (ms.map maskToks)).reverse ++ cb)) ob rest w2 hlen'
      refine ⟨w3, by rw [hw3e, hw2e], ?_⟩
      have hchain := RunsTo.trans (RunsTo.trans (RunsTo.one h1) h2) h3
      simpa only [Bool.false_eq_true, reduceIte] using hchain

theorem step_ac3 (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg .ac3 w s)
      = some (wcfg .ac4 w (Function.update s .cand (WSym.omark :: s .cand))) := by
  show some (TM2.stepAux (wProgram .ac3) w s) = _
  simp only [wProgram, TM2.stepAux]
  rfl

/-- **The gather, end to end, from a carried accumulator.** The layer is read and put back
exactly as it was; the accumulator the fold will read is the one the frame carried, with **no
identity record added**; and the gathered sequence is terminated by the **loop's** own mark, so
the fold hands over to the target loop instead of halting. -/
theorem gather_acc_whole (stores : List (List (List Bool))) (bits : List Bool)
    (acc rest : List WSym) (w : WSt) (hlen : bits.length = stores.length)
    (hacc : ∀ x ∈ acc, x ≠ WSym.ssep) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ gatherBound (layerSyms stores).length bits.length + (2 * acc.length + 2) ∧
      RunsTo wProgram j
        (wcfg .sl0 w (wska (maskSyms bits) [] [] []
          (layerSyms stores ++ (acc ++ WSym.ssep :: rest)) [] [] [] [] [WSym.amark]))
        (wcfg .over w' (wska [] [] acc []
          (layerSyms (selectStores bits stores) ++ WSym.omark :: (layerSyms stores ++ rest))
          [] [] [] [] [])) := by
  have h1 := step_sl0_acc w (wska (maskSyms bits) [] [] []
    (layerSyms stores ++ (acc ++ WSym.ssep :: rest)) [] [] [] [] [WSym.amark]) WSym.amark []
    (wska_at_pbk ..)
  obtain ⟨w2, hw2e, h2⟩ := gather_acc_run bits stores [] [] [] (acc ++ WSym.ssep :: rest)
    { w with sym := some WSym.amark } hlen
  simp only [List.append_nil] at h2
  obtain ⟨w3, h3⟩ := scanStore_run (src := WStk.cand) (dst := WStk.npre) (self := WLbl.ac0)
    (cont := WLbl.ac1) rfl (by decide) acc hacc rest w2
    (wska [] [] [] [] (acc ++ WSym.ssep :: rest) (layerSyms stores).reverse []
      (layerSyms (selectStores bits stores)).reverse [] []) rfl
  simp only [wska_at_npre, wska_cand, wska_npre, List.append_nil] at h3
  have h4 := xfer_run (src := WStk.npre) (dst := WStk.str) (self := WLbl.ac1)
    (cont := WLbl.ac2) (upd := fun w => { w with sym := none }) rfl
    (by decide) acc.reverse w3
    (wska [] [] [] [] rest (layerSyms stores).reverse []
      (layerSyms (selectStores bits stores)).reverse acc.reverse []) rfl
  simp only [wska_at_str, wska_npre, wska_str, List.reverse_reverse, List.length_reverse,
    List.append_nil] at h4
  have h5 := xfer_run (src := WStk.cbk) (dst := WStk.cand) (self := WLbl.ac2)
    (cont := WLbl.ac3) (upd := fun w => { w with sym := none }) rfl (by decide)
    (layerSyms stores).reverse { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] [] acc [] rest (layerSyms stores).reverse []
      (layerSyms (selectStores bits stores)).reverse [] []) rfl
  simp only [wska_at_cand, wska_cbk, wska_cand, List.reverse_reverse] at h5
  have h6 := step_ac3 { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] [] acc [] (layerSyms stores ++ rest) [] []
      (layerSyms (selectStores bits stores)).reverse [] [])
  simp only [wska_at_cand, wska_cand] at h6
  have h7 := xfer_run (src := WStk.obk) (dst := WStk.cand) (self := WLbl.ac4)
    (cont := WLbl.over) (upd := fun w => { w with sym := none })
    rfl (by decide) (layerSyms (selectStores bits stores)).reverse
    { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] [] acc [] (WSym.omark :: (layerSyms stores ++ rest)) [] []
      (layerSyms (selectStores bits stores)).reverse [] []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse] at h7
  refine ⟨_, _, ?_, RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
    (RunsTo.trans (RunsTo.trans (RunsTo.one h1) h2) h3) h4) h5) (RunsTo.one h6)) h7⟩
  have hsel := layerSyms_select_length_le bits stores
  simp only [gatherBound, List.length_reverse]
  omega

/-! ### The layer's keyed semantics

A positional layer is a table read by **position**. Three facts make that an honest key:
a table built over the declaration list answers every declared state with its own entry
(`tableLookup_map`), **however often that state is declared**; off the declared domain it
answers `[]` (`tableLookup_not_mem`), which is the empty store — no choices; and the positions a
mask selects are exactly the declarations it denotes (`selectStores_map`). -/

theorem tableLookup_map (g : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) :
    ∀ (states : List (Nat ⊕ Nat)) (q : Nat ⊕ Nat), q ∈ states →
      Obligation.tableLookup (states.map fun p => (p, g p)) q = g q := by
  intro states
  induction states with
  | nil => intro q hq; simp at hq
  | cons p ps ih =>
    intro q hq
    rw [List.map_cons, Obligation.tableLookup]
    by_cases h : p = q
    · rw [ite_eq_left h, h]
    · rw [ite_eq_right h]
      rcases List.mem_cons.1 hq with hq' | hq'
      · exact absurd hq'.symm h
      · exact ih q hq'

theorem tableLookup_not_mem (g : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) :
    ∀ (states : List (Nat ⊕ Nat)) (q : Nat ⊕ Nat), q ∉ states →
      Obligation.tableLookup (states.map fun p => (p, g p)) q = [] := by
  intro states
  induction states with
  | nil => intro q _; rfl
  | cons p ps ih =>
    intro q hq
    rw [List.mem_cons] at hq
    rw [List.map_cons, Obligation.tableLookup, ite_eq_right (fun hc => hq (Or.inl hc.symm))]
    exact ih q (fun hc => hq (Or.inr hc))

theorem selectStores_map (g : (Nat ⊕ Nat) → List (List Bool)) :
    ∀ (states : List (Nat ⊕ Nat)) (bits : List Bool), bits.length = states.length →
      selectStores bits (states.map g) = (maskOf states bits).map g := by
  intro states
  induction states with
  | nil =>
    intro bits hlen
    have : bits = [] := by
      simp only [List.length_nil] at hlen
      exact List.eq_nil_of_length_eq_zero hlen
    subst this
    rfl
  | cons q qs ih =>
    intro bits hlen
    cases bits with
    | nil => exact absurd hlen (by simp)
    | cons b bs =>
      have hlen' : bs.length = qs.length := by
        simp only [List.length_cons] at hlen; omega
      rw [List.map_cons, selectStores_cons, maskOf, ih bs hlen']
      cases b <;> simp only [reduceIte, Bool.false_eq_true, List.map_cons]

theorem joinAll_map {α : Type} (states : List (Nat ⊕ Nat))
    (f : α → List (List (Nat ⊕ Nat))) :
    ∀ (ks : List α) (acc : List (List (Nat ⊕ Nat))),
      Obligation.joinAll states id (ks.map f) acc = Obligation.joinAll states f ks acc := by
  intro ks
  induction ks with
  | nil => intro acc; rfl
  | cons k ks ih =>
    intro acc
    rw [List.map_cons, Obligation.joinAll, Obligation.joinAll, ih]
    rfl

theorem map_self_of_canon (states : List (Nat ⊕ Nat)) :
    ∀ (l : List (List (Nat ⊕ Nat))), (∀ T ∈ l, T = Saturation.canon states T) →
      l.map (Saturation.canon states) = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons T l ih =>
    intro h
    rw [List.map_cons, ih (fun U hU => h U (List.mem_cons_of_mem T hU)),
      ← h T (List.mem_cons_self ..)]

/-- **`joinAll`'s membership depends on its operands only through *their* membership.** So a
layer that differs from another in order — or in duplicates — folds to the same set of
alternatives, which is what makes the layer run re-entrant on its own output. -/
theorem joinAll_mem_congr (states : List (Nat ⊕ Nat))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) :
    ∀ (ks : List (Nat ⊕ Nat)) (ls : List (List (List (Nat ⊕ Nat)))),
      List.Forall₂ (fun q l => ∀ T, T ∈ ent q ↔ T ∈ l) ks ls →
      ∀ (acc acc' : List (List (Nat ⊕ Nat))), (∀ T, T ∈ acc ↔ T ∈ acc') →
        ∀ T, (T ∈ Obligation.joinAll states ent ks acc
          ↔ T ∈ Obligation.joinAll states id ls acc') := by
  intro ks
  induction ks with
  | nil =>
    intro ls hall acc acc' hacc T
    cases hall
    exact hacc T
  | cons q ks ih =>
    intro ls hall acc acc' hacc T
    cases hall with
    | cons hq hrest =>
      rename_i l ls'
      have hstep : ∀ U, U ∈ Obligation.joinStep states acc (ent q)
          ↔ U ∈ Obligation.joinStep states acc' (id l) := by
        intro U
        rw [Obligation.mem_joinStep_iff, Obligation.mem_joinStep_iff]
        constructor
        · intro ⟨a, ha, o, ho, hU⟩
          exact ⟨a, (hacc a).1 ha, o, (hq o).1 ho, hU⟩
        · intro ⟨a, ha, o, ho, hU⟩
          exact ⟨a, (hacc a).2 ha, o, (hq o).2 ho, hU⟩
      rw [Obligation.joinAll, Obligation.joinAll]
      exact ih ls' hrest _ _ hstep T

/-- **The stores a mask selects denote the entries of the declarations it denotes**, position by
position. -/
theorem selectStores_denote (states : List (Nat ⊕ Nat))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) :
    ∀ (qs : List (Nat ⊕ Nat)) (sts : List (List (List Bool))),
      List.Forall₂ (fun q ms => ∀ T, T ∈ ent q ↔ ∃ b ∈ ms, T = maskOf states b) qs sts →
      ∀ (bits : List Bool), bits.length = sts.length →
      List.Forall₂ (fun q l => ∀ T, T ∈ ent q ↔ T ∈ l)
        (maskOf qs bits) ((selectStores bits sts).map (fun ms => ms.map (maskOf states))) := by
  intro qs sts hall
  induction hall with
  | nil =>
    intro bits hlen
    have hb : bits = [] := by
      simp only [List.length_nil] at hlen
      exact List.eq_nil_of_length_eq_zero hlen
    subst hb
    simp only [maskOf, selectStores, List.map_nil]
    exact List.Forall₂.nil
  | cons hq hrest ih =>
    rename_i q ms qs' sts'
    intro bits hlen
    cases bits with
    | nil => exact absurd hlen (by simp)
    | cons b bs =>
      have hlen' : bs.length = sts'.length := by
        simp only [List.length_cons] at hlen
        omega
      have hih := ih bs hlen'
      rw [maskOf, selectStores_cons]
      cases b with
      | true =>
        simp only [reduceIte, List.map_cons]
        refine List.Forall₂.cons ?_ hih
        intro T
        rw [hq T, List.mem_map]
        exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩
      | false =>
        simp only [Bool.false_eq_true, reduceIte]
        exact hih

/-- A table's own layer denotes it, provided its entries are canonical. -/
theorem layerStores_den (states : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat))
    (hcanon : ∀ q, ∀ T ∈ Obligation.tableLookup tab q, T = Saturation.canon states T) :
    LayerDen states (layerStores states tab) (Obligation.tableLookup tab) := by
  rw [LayerDen, layerStores]
  refine List.forall₂_map_right_iff.2 ?_
  refine List.forall₂_same.2 ?_
  intro q _ T
  constructor
  · intro h
    refine ⟨maskFor states T, List.mem_map.2 ⟨T, h, rfl⟩, ?_⟩
    rw [maskOf_maskFor]
    exact hcanon q T h
  · intro ⟨b, hb, hT⟩
    obtain ⟨U, hU, hbU⟩ := List.mem_map.1 hb
    rw [hT, ← hbU, maskOf_maskFor, ← hcanon q U hU]
    exact hU

/-- A table's own layer is made of canonical masks, boundedly many. -/
theorem layerStores_ok (states : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat))
    (NB : Nat) (hNB : ∀ q, (Obligation.tableLookup tab q).length ≤ NB) :
    LayerOK states (layerStores states tab) NB := by
  intro ms hms
  rw [layerStores, List.mem_map] at hms
  obtain ⟨q, _, hq⟩ := hms
  refine ⟨?_, ?_⟩
  · intro b hb
    rw [← hq, List.mem_map] at hb
    obtain ⟨T, _, hT⟩ := hb
    exact ⟨T, hT.symm⟩
  · rw [← hq, List.length_map]
    exact hNB q

/-- The option stores a gather selects out of a **table's own** layer, as the sets they
denote. -/
theorem select_layerStores_denote (states : List (Nat ⊕ Nat))
    (tab : Obligation.Table (Nat ⊕ Nat)) (bits : List Bool) (hlen : bits.length = states.length)
    (hcanon : ∀ q, ∀ T ∈ Obligation.tableLookup tab q, T = Saturation.canon states T) :
    (selectStores bits (layerStores states tab)).map (fun ms => ms.map (maskOf states))
      = (maskOf states bits).map (Obligation.tableLookup tab) := by
  rw [layerStores, selectStores_map _ states bits hlen, List.map_map]
  congr 1
  funext q
  simp only [Function.comp_apply, List.map_map]
  rw [show (maskOf states ∘ maskFor states) = Saturation.canon states from by
    funext T; exact maskOf_maskFor states T]
  exact map_self_of_canon states _ (fun T hT => hcanon q T hT)

/-- The option stores a gather selects out of a table's layer: masks, and no more than the
table's own bound on each entry. -/
theorem layerStores_opts (states : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat))
    (NB : Nat) (bits : List Bool) (hNB : ∀ q, (Obligation.tableLookup tab q).length ≤ NB) :
    ∀ opts ∈ selectStores bits (layerStores states tab),
      (∀ b ∈ opts, ∃ T, b = maskFor states T) ∧ opts.length ≤ NB := by
  intro opts hopts
  have hmem := selectStores_mem bits (layerStores states tab) opts hopts
  rw [layerStores, List.mem_map] at hmem
  obtain ⟨q, _, hq⟩ := hmem
  refine ⟨?_, ?_⟩
  · intro b hb
    rw [← hq, List.mem_map] at hb
    obtain ⟨T, _, hT⟩ := hb
    exact ⟨T, hT.symm⟩
  · rw [← hq, List.length_map]
    exact hNB q

/-- The accumulator a fold starts from denotes `Obligation.joinStart`. -/
theorem joinStart_den (states : List (Nat ⊕ Nat)) :
    ∀ T, T ∈ Obligation.joinStart states
      ↔ ∃ a ∈ [maskFor states []], T = maskOf states a := by
  intro T
  rw [Obligation.joinStart, List.mem_singleton]
  constructor
  · intro h
    exact ⟨maskFor states [], List.mem_singleton_self _, by rw [maskOf_maskFor]; exact h⟩
  · intro ⟨a, ha, hT⟩
    rw [List.mem_singleton] at ha
    rw [hT, ha, maskOf_maskFor]

/-- **Gather and fold, continuing.** The same program as `gatherJoin_machine`, with the
continuation mark: instead of halting, the machine arrives at the merge phase with the fold's
output on the store stack and the layer back on the candidate stack. -/
theorem gatherJoin_cont (states : List (Nat ⊕ Nat))
    (stores : List (List (List Bool))) (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat)))
    (NB : Nat) (bits : List Bool) (rest : List WSym) (w : WSt)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent)
    (hlen : bits.length = states.length) (heq : w.eq = false) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ gatherJoinBound states.length NB states.length (layerSyms stores).length ∧
      RunsTo wProgram j
        (wcfg .sl0 w (wska (maskSyms bits) [] [] [] (layerSyms stores ++ rest) [] [] [] [] []))
        (wcfg .m1 w' (wska [] [] (storeSyms (res.map maskToks)) []
          (layerSyms stores ++ rest) [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states ent (maskOf states bits)
          (Obligation.joinStart states) ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length := by
  obtain ⟨j1, w1, hj1, hrun1⟩ := gather_whole stores bits rest w (by rw [hlenS]; exact hlen)
  rw [hlen, ← zeroStore_syms states,
    show markOf w = WSym.kmark from by simp only [markOf, heq, Bool.false_eq_true,
      reduceIte]] at hrun1
  obtain ⟨j2, w2, res, hj2, hrun2, hsem2, hnd2, hmk2, hcap2⟩ :=
    fold_run_cont states NB (layerSyms stores ++ rest)
      (selectStores bits stores) [maskFor states []]
      (Obligation.joinStart states) w1
      (fun a ha => ⟨[], by rw [List.mem_singleton] at ha; exact ha⟩) (List.nodup_singleton _)
      (joinStart_den states)
      (fun opts hopts => hok opts (selectStores_mem bits stores opts hopts))
  simp only [List.map_cons, List.map_nil] at hrun2
  refine ⟨j1 + j2, w2, res, ?_, RunsTo.trans hrun1 hrun2, ?_, hnd2, hmk2, hcap2⟩
  · have hM : (selectStores bits stores).length ≤ states.length := by
      have h := selectStores_length_le bits stores
      omega
    have hmul : (selectStores bits stores).length * foldStepBound states.length NB
          ≤ states.length * foldStepBound states.length NB :=
      Nat.mul_le_mul hM (le_refl _)
    rw [gatherJoinBound, joinAllBound]
    rw [hlen] at hj1
    omega
  · intro T
    rw [← hsem2 T]
    exact joinAll_mem_congr states ent (maskOf states bits)
      ((selectStores bits stores).map (fun ms => ms.map (maskOf states)))
      (selectStores_denote states ent states stores hden bits (by rw [hlenS]; exact hlen))
      (Obligation.joinStart states) (Obligation.joinStart states) (fun _ => Iff.rfl) T

/-- **The gather and the fold, as one machine program.** The obligation mask selects stores out
of a frozen layer, the machine lays them in front of the sequence marker, and the fold consumes
them — with the **layer left exactly as it was**, so the next edge can be gathered from it. No
option sequence is computed outside the machine. -/
theorem gatherJoin_machine (states : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat))
    (NB : Nat) (bits : List Bool) (rest : List WSym) (w : WSt)
    (hlen : bits.length = states.length) (heq : w.eq = true)
    (hcanon : ∀ q, ∀ T ∈ Obligation.tableLookup tab q, T = Saturation.canon states T)
    (hNB : ∀ q, (Obligation.tableLookup tab q).length ≤ NB) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ gatherJoinBound states.length NB states.length
            (layerSyms (layerStores states tab)).length ∧
      RunsTo wProgram j
        (wcfg .sl0 w (wska (maskSyms bits) [] [] []
          (layerSyms (layerStores states tab) ++ rest) [] [] [] [] []))
        (whlt w' (wska [] [] (storeSyms (res.map maskToks)) []
          (layerSyms (layerStores states tab) ++ rest) [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states (Obligation.tableLookup tab) (maskOf states bits)
          (Obligation.joinStart states) ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length := by
  have hlenS : bits.length = (layerStores states tab).length := by
    rw [layerStores, List.length_map]; exact hlen
  obtain ⟨j1, w1, hj1, hrun1⟩ := gather_whole (layerStores states tab) bits rest w hlenS
  rw [hlen, ← zeroStore_syms states,
    show markOf w = WSym.esep from by simp only [markOf, heq, ite_true]] at hrun1
  -- the selected stores are the table's entries, as masks
  have hopts : ∀ opts ∈ selectStores bits (layerStores states tab),
      (∀ b ∈ opts, ∃ T, b = maskFor states T) ∧ opts.length ≤ NB := by
    intro opts hopts
    have hmem := selectStores_mem bits (layerStores states tab) opts hopts
    rw [layerStores, List.mem_map] at hmem
    obtain ⟨q, _, hq⟩ := hmem
    refine ⟨?_, ?_⟩
    · intro b hb
      rw [← hq, List.mem_map] at hb
      obtain ⟨T, _, hT⟩ := hb
      exact ⟨T, hT.symm⟩
    · rw [← hq, List.length_map]
      exact hNB q
  have hden : ∀ T, T ∈ Obligation.joinStart states
      ↔ ∃ a ∈ [maskFor states []], T = maskOf states a := by
    intro T
    rw [Obligation.joinStart, List.mem_singleton]
    constructor
    · intro h
      exact ⟨maskFor states [], List.mem_singleton_self _, by rw [maskOf_maskFor]; exact h⟩
    · intro ⟨a, ha, hT⟩
      rw [List.mem_singleton] at ha
      rw [hT, ha, maskOf_maskFor]
  obtain ⟨j2, w2, res, hj2, hrun2, hsem2, hnd2, hmk2, hcap2⟩ :=
    fold_run states NB (SeqEnd.mark (layerSyms (layerStores states tab) ++ rest))
      (selectStores bits (layerStores states tab)) [maskFor states []]
      (Obligation.joinStart states) w1
      (fun a ha => ⟨[], by rw [List.mem_singleton] at ha; exact ha⟩) (List.nodup_singleton _)
      hden hopts
  simp only [List.map_cons, List.map_nil] at hrun2
  rw [← layerSyms] at hrun2
  refine ⟨j1 + j2, w2, res, ?_, RunsTo.trans hrun1 hrun2, ?_, hnd2, hmk2, hcap2⟩
  · -- the gather, then one fold iteration per selected store
    have hM : (selectStores bits (layerStores states tab)).length ≤ states.length := by
      have h := selectStores_length_le bits (layerStores states tab)
      omega
    have hmul : (selectStores bits (layerStores states tab)).length
        * foldStepBound states.length NB
          ≤ states.length * foldStepBound states.length NB :=
      Nat.mul_le_mul hM (le_refl _)
    rw [gatherJoinBound, joinAllBound]
    rw [hlen] at hj1
    omega
  · intro T
    rw [select_layerStores_denote states tab bits hlen hcanon,
      joinAll_map states (Obligation.tableLookup tab)] at hsem2
    exact hsem2 T

/-- **The gather and the fold, from a carried accumulator.** The obligation mask selects the
stores out of a frozen layer and the fold joins them into the accumulator **the frame carried**,
not into the identity: what the machine halts with denotes
`Obligation.joinAll states ent (maskOf states bits) D` member for member, where `D` is what the
carried masks denote. The layer is left exactly as it was, and nothing is supplied but the
accumulator itself. -/
theorem gatherJoin_acc (states : List (Nat ⊕ Nat)) (stores : List (List (List Bool)))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (NB : Nat) (bits : List Bool)
    (accM : List (List Bool)) (D : List (List (Nat ⊕ Nat))) (rest : List WSym) (w : WSt)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent) (hlen : bits.length = states.length)
    (hmask : ∀ a ∈ accM, ∃ T, a = maskFor states T) (hnodup : accM.Nodup)
    (hDden : ∀ T, T ∈ D ↔ ∃ a ∈ accM, T = maskOf states a) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ gatherJoinBound states.length NB states.length (layerSyms stores).length
            + (2 * (storeSyms (accM.map maskToks)).length + 2) ∧
      RunsTo wProgram j
        (wcfg .sl0 w (wska (maskSyms bits) [] [] []
          (layerSyms stores ++ (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest))
          [] [] [] [] [WSym.amark]))
        (wcfg .lpz w' (wska [] [] (storeSyms (res.map maskToks)) []
          (layerSyms stores ++ rest) [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states ent (maskOf states bits) D
        ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length := by
  obtain ⟨j1, w1, hj1, hrun1⟩ := gather_acc_whole stores bits
    (storeSyms (accM.map maskToks)) rest w (by rw [hlenS]; exact hlen) (storeSyms_no_ssep _)
  obtain ⟨j2, w2, res, hj2, hrun2, hsem2, hnd2, hmk2, hcap2⟩ :=
    fold_run_ocont states NB (layerSyms stores ++ rest)
      (selectStores bits stores) accM D w1 hmask hnodup hDden
      (fun opts hopts => hok opts (selectStores_mem bits stores opts hopts))
  rw [← layerSyms] at hrun2
  refine ⟨j1 + j2, w2, res, ?_, RunsTo.trans hrun1 hrun2, ?_, hnd2, hmk2, hcap2⟩
  · have hM : (selectStores bits stores).length ≤ states.length := by
      have h := selectStores_length_le bits stores
      omega
    have hmul : (selectStores bits stores).length * foldStepBound states.length NB
          ≤ states.length * foldStepBound states.length NB :=
      Nat.mul_le_mul hM (le_refl _)
    rw [gatherJoinBound, joinAllBound]
    rw [hlen] at hj1
    omega
  · intro T
    rw [← hsem2 T]
    exact joinAll_mem_congr states ent (maskOf states bits)
      ((selectStores bits stores).map (fun ms => ms.map (maskOf states)))
      (selectStores_denote states ent states stores hden bits (by rw [hlenS]; exact hlen))
      D D (fun _ => Iff.rfl) T

/-- **One edge's obligations, gathered and folded.** The mask is the edge's canonical target
set, so what the machine halts with denotes exactly the fold
`Obligation.joinAll states (tableLookup tab) e.targets (joinStart states)` — the subexpression a
suffix layer's entry is the deduplicated union of, over the edges out of a state. -/
theorem edge_targets_machine (states : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat))
    (NB : Nat) (targets : List (Nat ⊕ Nat)) (rest : List WSym) (w : WSt)
    (hcan : targets = Saturation.canon states targets) (heq : w.eq = true)
    (hcanon : ∀ q, ∀ T ∈ Obligation.tableLookup tab q, T = Saturation.canon states T)
    (hNB : ∀ q, (Obligation.tableLookup tab q).length ≤ NB) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ gatherJoinBound states.length NB states.length
            (layerSyms (layerStores states tab)).length ∧
      RunsTo wProgram j
        (wcfg .sl0 w (wska (maskSyms (maskFor states targets)) [] [] []
          (layerSyms (layerStores states tab) ++ rest) [] [] [] [] []))
        (whlt w' (wska [] [] (storeSyms (res.map maskToks)) []
          (layerSyms (layerStores states tab) ++ rest) [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states (Obligation.tableLookup tab) targets
          (Obligation.joinStart states) ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length := by
  obtain ⟨j, w', res, hj, hrun, hsem, hnd, hmk, hcap⟩ :=
    gatherJoin_machine states tab NB (maskFor states targets) rest w (maskFor_length ..) heq
      hcanon hNB
  refine ⟨j, w', res, hj, hrun, ?_, hnd, hmk, hcap⟩
  rw [maskOf_maskFor, ← hcan] at hsem
  exact hsem

/-! ### Against the suffix layer's entry

`Obligation.layer` gives each declared state the deduplicated union, over its edges, of exactly
the fold above. So the machine computes a layer entry's **summand**, one edge at a time, from a
layer it leaves intact — and `layer_entry_mem` places that summand in the entry. -/

theorem layer_entry_eq (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (tab : Obligation.Table (Nat ⊕ Nat)) (γ : Nat) (q : Nat ⊕ Nat) (hq : q ∈ states) :
    Obligation.tableLookup (Obligation.layer states A tab γ) q
      = ((Obligation.edgesFrom A q γ).flatMap fun e =>
          Obligation.joinAll states (Obligation.tableLookup tab) e.targets
            (Obligation.joinStart states)).dedup := by
  rw [Obligation.layer,
    tableLookup_map (fun p => ((Obligation.edgesFrom A p γ).flatMap fun e =>
      Obligation.joinAll states (Obligation.tableLookup tab) e.targets
        (Obligation.joinStart states)).dedup) states q hq]

theorem layer_entry_mem (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (tab : Obligation.Table (Nat ⊕ Nat)) (γ : Nat) (q : Nat ⊕ Nat) (hq : q ∈ states)
    (e : Edge (Nat ⊕ Nat) Nat) (he : e ∈ Obligation.edgesFrom A q γ)
    (T : List (Nat ⊕ Nat))
    (hT : T ∈ Obligation.joinAll states (Obligation.tableLookup tab) e.targets
      (Obligation.joinStart states)) :
    T ∈ Obligation.tableLookup (Obligation.layer states A tab γ) q := by
  rw [layer_entry_eq states A tab γ q hq, List.mem_dedup, List.mem_flatMap]
  exact ⟨e, he, hT⟩

/-! ### The gather's storage and its charge -/

theorem layerSyms_length_le (W NB : Nat) :
    ∀ (stores : List (List (List Bool))),
      (∀ ms ∈ stores, ms.length ≤ NB ∧ ∀ m ∈ ms, m.length ≤ W) →
      (layerSyms stores).length ≤ stores.length * (NB * (W + 1) + 1) := by
  intro stores
  induction stores with
  | nil => intro _; simp only [layerSyms_nil, List.length_nil, List.length_nil]; omega
  | cons ms stores ih =>
    intro h
    have h1 := ih (fun x hx => h x (List.mem_cons_of_mem ms hx))
    have h2 := h ms (List.mem_cons_self ..)
    have h3 : (storeSyms (ms.map maskToks)).length ≤ NB * (W + 1) := by
      have h4 : ∀ r ∈ ms.map maskToks, r.length ≤ W := by
        intro r hr
        obtain ⟨m, hm, hmr⟩ := List.mem_map.1 hr
        rw [← hmr, maskToks_length]
        exact h2.2 m hm
      have h5 := storeSyms_length_le W (ms.map maskToks) h4
      rw [List.length_map] at h5
      exact Nat.le_trans h5 (Nat.mul_le_mul h2.1 (le_refl _))
    rw [layerSyms_cons_length, List.length_cons, Nat.succ_mul]
    omega

/-- The serialized layer of a table, under the canonical caps: at most one store per
declaration, each at most `NB` masks of `states.length` bits. -/
theorem layerStores_length_le (states : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat))
    (NB : Nat) (hNB : ∀ q, (Obligation.tableLookup tab q).length ≤ NB) :
    (layerSyms (layerStores states tab)).length
      ≤ states.length * (NB * (states.length + 1) + 1) := by
  have h := layerSyms_length_le states.length NB (layerStores states tab) ?_
  · rw [layerStores, List.length_map] at h
    exact h
  · intro ms hms
    rw [layerStores, List.mem_map] at hms
    obtain ⟨q, _, hq⟩ := hms
    refine ⟨?_, ?_⟩
    · rw [← hq, List.length_map]
      exact hNB q
    · intro m hm
      rw [← hq, List.mem_map] at hm
      obtain ⟨T, _, hT⟩ := hm
      rw [← hT, maskFor_length]

theorem foldStepBound_mono {W NB NB' : Nat} (h : NB ≤ NB') :
    foldStepBound W NB ≤ foldStepBound W NB' := by
  have h1 : joinStepBound W (2 ^ W) NB 0 ≤ joinStepBound W (2 ^ W) NB' 0 :=
    joinStepBound_mono (le_refl _) h
  have h2 : 2 * (NB * (W + 1)) ≤ 2 * (NB' * (W + 1)) :=
    Nat.mul_le_mul (le_refl 2) (Nat.mul_le_mul h (le_refl _))
  simp only [foldStepBound]
  omega

theorem gatherJoinBound_mono {W NB NB' M M' S S' : Nat} (hNB : NB ≤ NB') (hM : M ≤ M')
    (hS : S ≤ S') : gatherJoinBound W NB M S ≤ gatherJoinBound W NB' M' S' := by
  have h1 : M * foldStepBound W NB ≤ M' * foldStepBound W NB' :=
    Nat.mul_le_mul hM (foldStepBound_mono hNB)
  have h2 : 3 * S ≤ 3 * S' := Nat.mul_le_mul (le_refl 3) hS
  simp only [gatherJoinBound, gatherBound, joinAllBound]
  omega

/-- **Single exponential in the declarations.** With the table's entries inside the canonical
cap — which is what every fold and every layer leaves — a gather and its fold are charged a
bound single-exponential in the declaration count: the layer it reads is at most
`W * (2 ^ W * (W + 1) + 1)` symbols, and the fold runs at most `W` iterations. -/
theorem gatherJoinBound_cap {W NB M S : Nat} (hNB : NB ≤ 2 ^ W) (hM : M ≤ W)
    (hS : S ≤ W * (2 ^ W * (W + 1) + 1)) :
    gatherJoinBound W NB M S
      ≤ gatherJoinBound W (2 ^ W) W (W * (2 ^ W * (W + 1) + 1)) :=
  gatherJoinBound_mono hNB hM hS

/-! ### Moving a framed sequence, and taking one record off a framed store

Two reusable passes the per-state loop needs: parking a whole gathered-from layer (it ends at
the sequence mark), and taking the next edge mask off the framed store of them (it ends at the
store mark). -/

theorem step_scanSeq_nil {src dst : WStk} {self cont L : WLbl}
    (hL : wProgram L = scanSeq src dst self cont) (w : WSt) (s : WStk → List WSym)
    (h : s src = []) :
    TM2.step wProgram (wcfg L w s) = some (wcfg cont { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, scanSeq]
  simp only [TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_scanSeq_esep {src dst : WStk} {self cont L : WLbl}
    (hL : wProgram L = scanSeq src dst self cont) (w : WSt) (s : WStk → List WSym)
    (xs : List WSym) (h : s src = WSym.esep :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg cont { w with sym := some .esep } (Function.update s src xs)) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, scanSeq]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rfl

theorem step_scanSeq_other {src dst : WStk} {self cont L : WLbl}
    (hL : wProgram L = scanSeq src dst self cont) (hne : src ≠ dst) (w : WSt)
    (s : WStk → List WSym) (x : WSym) (hx : x ≠ WSym.esep) (xs : List WSym)
    (h : s src = x :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg self { w with sym := some x }
          (Function.update (Function.update s src xs) dst (x :: s dst))) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  have hb : ((some x) == some WSym.esep) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  rw [hL, scanSeq]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons, hb, Option.isNone_some,
    Bool.cond_false, Option.getD_some, Function.update_of_ne (Ne.symm hne)]
  rfl

theorem scanSeq_run {src dst : WStk} {self cont : WLbl}
    (hL : wProgram self = scanSeq src dst self cont) (hne : src ≠ dst) :
    ∀ (xs : List WSym), (∀ x ∈ xs, x ≠ WSym.esep) →
      ∀ (rest : List WSym) (w : WSt) (s : WStk → List WSym),
      s src = xs ++ WSym.esep :: rest →
      ∃ (w' : WSt), RunsTo wProgram (xs.length + 1) (wcfg self w s)
        (wcfg cont w' (Function.update (Function.update s src rest) dst
          (xs.reverse ++ s dst))) := by
  intro xs
  induction xs with
  | nil =>
    intro _ rest w s hs
    refine ⟨{ w with sym := some .esep }, ?_⟩
    have h := RunsTo.one (step_scanSeq_esep hL w s rest (by simpa using hs))
    have hd : Function.update (Function.update s src rest) dst (s dst)
        = Function.update s src rest := by
      have hval : (Function.update s src rest) dst = s dst :=
        Function.update_of_ne (Ne.symm hne) _ _
      rw [← hval, upd_id]
    simpa [hd] using h
  | cons x xs ih =>
    intro hxs rest w s hs
    have hx : x ≠ WSym.esep := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ y ∈ xs, y ≠ WSym.esep := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    have h1 := step_scanSeq_other hL hne w s x hx (xs ++ WSym.esep :: rest)
      (by simpa using hs)
    set s' := Function.update (Function.update s src (xs ++ WSym.esep :: rest)) dst
      (x :: s dst) with hs'def
    have hsrc' : s' src = xs ++ WSym.esep :: rest := by
      rw [hs'def, Function.update_of_ne hne, Function.update_self]
    have hdst' : s' dst = x :: s dst := by rw [hs'def, Function.update_self]
    obtain ⟨w', h2⟩ := ih hxs' rest { w with sym := some x } s' hsrc'
    rw [hdst'] at h2
    have heq : Function.update (Function.update s' src rest) dst (xs.reverse ++ (x :: s dst))
        = Function.update (Function.update s src rest) dst ((x :: xs).reverse ++ s dst) := by
      funext y
      by_cases hy1 : y = dst
      · subst hy1
        simp [List.reverse_cons]
      · by_cases hy2 : y = src
        · subst hy2
          simp [hy1, hs'def]
        · simp [hy1, hy2, hs'def]
    rw [heq] at h2
    refine ⟨w', ?_⟩
    rw [show (x :: xs).length + 1 = 1 + (xs.length + 1) from by
      simp only [List.length_cons]; omega]
    exact RunsTo.trans (RunsTo.one h1) h2

theorem step_scanRecS_nil {src dst : WStk} {self cont done L : WLbl}
    (hL : wProgram L = scanRecS src dst self cont done) (w : WSt) (s : WStk → List WSym)
    (h : s src = []) :
    TM2.step wProgram (wcfg L w s) = some (wcfg done { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, scanRecS]
  simp only [TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_scanRecS_ssep {src dst : WStk} {self cont done L : WLbl}
    (hL : wProgram L = scanRecS src dst self cont done) (w : WSt) (s : WStk → List WSym)
    (xs : List WSym) (h : s src = WSym.ssep :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg done { w with sym := some .ssep } (Function.update s src xs)) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, scanRecS]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rfl

theorem step_scanRecS_sep {src dst : WStk} {self cont done L : WLbl}
    (hL : wProgram L = scanRecS src dst self cont done) (w : WSt) (s : WStk → List WSym)
    (xs : List WSym) (h : s src = WSym.sep :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg cont { w with sym := some .sep } (Function.update s src xs)) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, scanRecS]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rfl

theorem step_scanRecS_tok {src dst : WStk} {self cont done L : WLbl}
    (hL : wProgram L = scanRecS src dst self cont done) (hne : src ≠ dst) (w : WSt)
    (s : WStk → List WSym) (t : Tok) (xs : List WSym) (h : s src = WSym.tok t :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg self { w with sym := some (WSym.tok t) }
          (Function.update (Function.update s src xs) dst (WSym.tok t :: s dst))) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, scanRecS]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, Function.update_of_ne (Ne.symm hne)]
  rfl

/-- **One record off a framed store**: the record's tokens moved aside and its separator
dropped. -/
theorem scanRecS_run {src dst : WStk} {self cont done : WLbl}
    (hL : wProgram self = scanRecS src dst self cont done) (hne : src ≠ dst) :
    ∀ (ts : List Tok) (rest : List WSym) (w : WSt) (s : WStk → List WSym),
      s src = ts.map WSym.tok ++ WSym.sep :: rest →
      ∃ (w' : WSt), RunsTo wProgram (ts.length + 1) (wcfg self w s)
        (wcfg cont w' (Function.update (Function.update s src rest) dst
          ((ts.map WSym.tok).reverse ++ s dst))) := by
  intro ts
  induction ts with
  | nil =>
    intro rest w s hs
    refine ⟨{ w with sym := some .sep }, ?_⟩
    have h := RunsTo.one (step_scanRecS_sep hL w s rest (by simpa using hs))
    have hd : Function.update (Function.update s src rest) dst (s dst)
        = Function.update s src rest := by
      have hval : (Function.update s src rest) dst = s dst :=
        Function.update_of_ne (Ne.symm hne) _ _
      rw [← hval, upd_id]
    simpa [hd] using h
  | cons t ts ih =>
    intro rest w s hs
    have h1 := step_scanRecS_tok hL hne w s t (ts.map WSym.tok ++ WSym.sep :: rest)
      (by simpa using hs)
    set s' := Function.update (Function.update s src (ts.map WSym.tok ++ WSym.sep :: rest)) dst
      (WSym.tok t :: s dst) with hs'def
    have hsrc' : s' src = ts.map WSym.tok ++ WSym.sep :: rest := by
      rw [hs'def, Function.update_of_ne hne, Function.update_self]
    have hdst' : s' dst = WSym.tok t :: s dst := by rw [hs'def, Function.update_self]
    obtain ⟨w', h2⟩ := ih rest { w with sym := some (WSym.tok t) } s' hsrc'
    rw [hdst'] at h2
    have heq : Function.update (Function.update s' src rest) dst
          ((ts.map WSym.tok).reverse ++ (WSym.tok t :: s dst))
        = Function.update (Function.update s src rest) dst
            (((t :: ts).map WSym.tok).reverse ++ s dst) := by
      funext y
      by_cases hy1 : y = dst
      · subst hy1
        simp [List.reverse_cons]
      · by_cases hy2 : y = src
        · subst hy2
          simp [hy1, hs'def]
        · simp [hy1, hy2, hs'def]
    rw [heq] at h2
    refine ⟨w', ?_⟩
    rw [show (t :: ts).length + 1 = 1 + (ts.length + 1) from by
      simp only [List.length_cons]; omega]
    exact RunsTo.trans (RunsTo.one h1) h2

/-! ### The per-state loop's two framing passes

The gather needs the layer on top of the candidate stack; the candidate loop needs its
candidates there. So one pass prepares the gather — parking the layer, taking the next edge
mask, and putting the accumulator into the frame the gather rides above — and one pass rebuilds
the frame afterwards, with the accumulator on top as the candidates to deduplicate into the
fold's output. Both are pure stack plumbing, so both are stated on symbols. -/

theorem step_pushc {k : WStk} {x : WSym} {L L' : WLbl}
    (hL : wProgram L = TM2.Stmt.push k (fun _ => x) (TM2.Stmt.goto fun _ => L'))
    (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg L w s) = some (wcfg L' w (Function.update s k (x :: s k))) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL]
  simp only [TM2.stepAux]
  rfl

theorem layerSyms_no_esep (stores : List (List (List Bool))) :
    ∀ x ∈ layerSyms stores, x ≠ WSym.esep := by
  intro x hx
  rw [layerSyms, seqSyms, List.mem_flatMap] at hx
  obtain ⟨st, _, hxst⟩ := hx
  rcases List.mem_append.1 hxst with h | h
  · exact (storeSyms_no_mark st x h).1
  · rw [List.mem_singleton] at h
    rw [h]
    exact fun hc => by simp at hc

/-- **Preparing a gather.** The layer is parked, the next edge mask goes in hand, and the
accumulator goes into the frame below the masks still to read. -/
theorem entryQ_run (L : List WSym) (m : List Bool) (msyms accsyms tl : List WSym) (w : WSt)
    (hLe : ∀ x ∈ L, x ≠ WSym.esep) (hms : ∀ x ∈ msyms, x ≠ WSym.ssep) :
    ∃ (w' : WSt), w'.eq = false ∧
      RunsTo wProgram
        (2 * L.length + 2 * (maskToks m).length + 2 * msyms.length + 2 * accsyms.length + 11)
        (wcfg .q0 w (wska [] [] accsyms []
          (L ++ WSym.esep :: ((maskToks m).map WSym.tok ++ WSym.sep
            :: (msyms ++ WSym.ssep :: tl))) [] [] [] [] []))
        (wcfg .sl0 w' (wska (maskSyms m) [] [] []
          (L ++ WSym.esep :: (msyms ++ WSym.ssep :: (accsyms ++ WSym.ssep :: tl)))
          [] [] [] [] [])) := by
  obtain ⟨w1, h1⟩ := scanSeq_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.q0)
    (cont := WLbl.q1) rfl (by decide) L hLe
    ((maskToks m).map WSym.tok ++ WSym.sep :: (msyms ++ WSym.ssep :: tl)) w
    (wska [] [] accsyms [] (L ++ WSym.esep :: ((maskToks m).map WSym.tok ++ WSym.sep
      :: (msyms ++ WSym.ssep :: tl))) [] [] [] [] []) rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h1
  obtain ⟨w2, h2⟩ := scanRecS_run (src := WStk.cand) (dst := WStk.cbk) (self := WLbl.q1)
    (cont := WLbl.q2) (done := WLbl.x1) rfl (by decide) (maskToks m)
    (msyms ++ WSym.ssep :: tl) w1
    (wska [] [] accsyms L.reverse ((maskToks m).map WSym.tok ++ WSym.sep
      :: (msyms ++ WSym.ssep :: tl)) [] [] [] [] []) rfl
  simp only [wska_at_cbk, wska_cand, wska_cbk, List.append_nil] at h2
  have h3 := xfer_run (src := WStk.cbk) (dst := WStk.key) (self := WLbl.q2) (cont := WLbl.q3)
    (upd := fun w => { w with sym := none }) rfl (by decide)
    ((maskToks m).map WSym.tok).reverse w2
    (wska [] [] accsyms L.reverse (msyms ++ WSym.ssep :: tl)
      ((maskToks m).map WSym.tok).reverse [] [] [] []) rfl
  simp only [wska_at_key, wska_cbk, wska_key, List.reverse_reverse, List.append_nil] at h3
  obtain ⟨w4, h4⟩ := scanStore_run (src := WStk.cand) (dst := WStk.pbk) (self := WLbl.q3)
    (cont := WLbl.q4) rfl (by decide) msyms hms tl
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska ((maskToks m).map WSym.tok) [] accsyms L.reverse (msyms ++ WSym.ssep :: tl) []
      [] [] [] []) rfl
  simp only [wska_at_pbk, wska_cand, wska_pbk, List.append_nil] at h4
  have h5 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.q4) (L' := WLbl.q5) rfl
    w4 (wska ((maskToks m).map WSym.tok) [] accsyms L.reverse tl [] [] [] [] msyms.reverse)
  simp only [wska_at_cand, wska_cand] at h5
  have h6 := xfer_run (src := WStk.str) (dst := WStk.kbk) (self := WLbl.q5) (cont := WLbl.q6)
    (upd := fun w => { w with sym := none }) rfl (by decide) accsyms w4
    (wska ((maskToks m).map WSym.tok) [] accsyms L.reverse (WSym.ssep :: tl) [] [] [] []
      msyms.reverse) rfl
  simp only [wska_at_kbk, wska_str, wska_kbk, List.append_nil] at h6
  have h7 := xfer_run (src := WStk.kbk) (dst := WStk.cand) (self := WLbl.q6) (cont := WLbl.q7)
    (upd := fun w => { w with sym := none }) rfl (by decide) accsyms.reverse
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska ((maskToks m).map WSym.tok) accsyms.reverse [] L.reverse (WSym.ssep :: tl) [] []
      [] [] msyms.reverse) rfl
  simp only [wska_at_cand, wska_kbk, wska_cand, List.reverse_reverse] at h7
  have h8 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.q7) (L' := WLbl.q8) rfl
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska ((maskToks m).map WSym.tok) [] [] L.reverse (accsyms ++ WSym.ssep :: tl) [] [] []
      [] msyms.reverse)
  simp only [wska_at_cand, wska_cand] at h8
  have h9 := xfer_run (src := WStk.pbk) (dst := WStk.cand) (self := WLbl.q8) (cont := WLbl.q9)
    (upd := fun w => { w with sym := none }) rfl (by decide) msyms.reverse
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska ((maskToks m).map WSym.tok) [] [] L.reverse
      (WSym.ssep :: (accsyms ++ WSym.ssep :: tl)) [] [] [] [] msyms.reverse) rfl
  simp only [wska_at_cand, wska_pbk, wska_cand, List.reverse_reverse] at h9
  have h10 := step_pushc (k := WStk.cand) (x := WSym.esep) (L := WLbl.q9) (L' := WLbl.q10) rfl
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska ((maskToks m).map WSym.tok) [] [] L.reverse
      (msyms ++ WSym.ssep :: (accsyms ++ WSym.ssep :: tl)) [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h10
  have h11 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.q10)
    (cont := WLbl.sl0) (upd := fun w => { sym := none, eq := false, hit := w.hit }) rfl
    (by decide) L.reverse { sym := none, eq := w4.eq, hit := w4.hit }
    (wska ((maskToks m).map WSym.tok) [] [] L.reverse
      (WSym.esep :: (msyms ++ WSym.ssep :: (accsyms ++ WSym.ssep :: tl))) [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse] at h11
  refine ⟨{ sym := none, eq := false, hit := w4.hit }, rfl, ?_⟩
  have c1 := RunsTo.trans h1 h2
  have c2 := RunsTo.trans c1 h3
  have c3 := RunsTo.trans c2 h4
  have c4 := RunsTo.trans c3 (RunsTo.one h5)
  have c5 := RunsTo.trans c4 h6
  have c6 := RunsTo.trans c5 h7
  have c7 := RunsTo.trans c6 (RunsTo.one h8)
  have c8 := RunsTo.trans c7 h9
  have c9 := RunsTo.trans c8 (RunsTo.one h10)
  have hchain := RunsTo.trans c9 h11
  have hcount : L.length + 1 + ((maskToks m).length + 1)
      + (((maskToks m).map WSym.tok).reverse.length + 1) + (msyms.length + 1) + 1
      + (accsyms.length + 1) + (accsyms.reverse.length + 1) + 1
      + (msyms.reverse.length + 1) + 1 + (L.reverse.length + 1)
      = 2 * L.length + 2 * (maskToks m).length + 2 * msyms.length + 2 * accsyms.length
          + 11 := by
    simp only [List.length_reverse, List.length_map]
    omega
  rw [← hcount]
  simpa only [maskSyms] using hchain

/-- **Rebuilding the frame.** The layer, the masks still to read and the accumulator come off the
frame; the frame the next iteration reads is laid down again, with the loop's own mark and the
candidate loop's stop above it, and the accumulator on top — as the candidates to deduplicate
into the fold's output, which is already the store. -/
theorem entryM_run (L : List WSym) (msyms accsyms outsyms tl : List WSym) (w : WSt)
    (hLe : ∀ x ∈ L, x ≠ WSym.esep) (hms : ∀ x ∈ msyms, x ≠ WSym.ssep)
    (hacc : ∀ x ∈ accsyms, x ≠ WSym.ssep) :
    ∃ (w' : WSt),
      RunsTo wProgram (2 * L.length + 2 * msyms.length + 2 * accsyms.length + 10)
        (wcfg .m1 w (wska [] [] outsyms []
          (L ++ WSym.esep :: (msyms ++ WSym.ssep :: (accsyms ++ WSym.ssep :: tl)))
          [] [] [] [] []))
        (wcfg .loop w' (wska [] [] outsyms []
          (accsyms ++ WSym.ssep
            :: WSym.qmark :: (L ++ WSym.esep :: (msyms ++ WSym.ssep :: tl))) [] [] [] [] [])) := by
  obtain ⟨w1, h1⟩ := scanSeq_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.m1)
    (cont := WLbl.m2) rfl (by decide) L hLe
    (msyms ++ WSym.ssep :: (accsyms ++ WSym.ssep :: tl)) w
    (wska [] [] outsyms [] (L ++ WSym.esep :: (msyms ++ WSym.ssep :: (accsyms ++ WSym.ssep
      :: tl))) [] [] [] [] []) rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h1
  obtain ⟨w2, h2⟩ := scanStore_run (src := WStk.cand) (dst := WStk.pbk) (self := WLbl.m2)
    (cont := WLbl.m3) rfl (by decide) msyms hms (accsyms ++ WSym.ssep :: tl) w1
    (wska [] [] outsyms L.reverse (msyms ++ WSym.ssep :: (accsyms ++ WSym.ssep :: tl)) []
      [] [] [] []) rfl
  simp only [wska_at_pbk, wska_cand, wska_pbk, List.append_nil] at h2
  obtain ⟨w3, h3⟩ := scanStore_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.m3)
    (cont := WLbl.m4) rfl (by decide) accsyms hacc tl w2
    (wska [] [] outsyms L.reverse (accsyms ++ WSym.ssep :: tl) [] [] [] [] msyms.reverse) rfl
  simp only [wska_at_kbk, wska_cand, wska_kbk, List.append_nil] at h3
  have h4 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.m4) (L' := WLbl.m5) rfl
    w3 (wska [] accsyms.reverse outsyms L.reverse tl [] [] [] [] msyms.reverse)
  simp only [wska_at_cand, wska_cand] at h4
  have h5 := xfer_run (src := WStk.pbk) (dst := WStk.cand) (self := WLbl.m5) (cont := WLbl.m6)
    (upd := fun w => { w with sym := none }) rfl (by decide) msyms.reverse w3
    (wska [] accsyms.reverse outsyms L.reverse (WSym.ssep :: tl) [] [] [] []
      msyms.reverse) rfl
  simp only [wska_at_cand, wska_pbk, wska_cand, List.reverse_reverse] at h5
  have h6 := step_pushc (k := WStk.cand) (x := WSym.esep) (L := WLbl.m6) (L' := WLbl.m7) rfl
    { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] accsyms.reverse outsyms L.reverse (msyms ++ WSym.ssep :: tl) [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h6
  have h7 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.m7) (cont := WLbl.m8)
    (upd := fun w => { w with sym := none }) rfl (by decide) L.reverse
    { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] accsyms.reverse outsyms L.reverse
      (WSym.esep :: (msyms ++ WSym.ssep :: tl)) [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse] at h7
  have h8 := step_pushc (k := WStk.cand) (x := WSym.qmark) (L := WLbl.m8) (L' := WLbl.m9) rfl
    { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] accsyms.reverse outsyms [] (L ++ WSym.esep :: (msyms ++ WSym.ssep :: tl)) []
      [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h8
  have h9 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.m9) (L' := WLbl.m10) rfl
    { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] accsyms.reverse outsyms []
      (WSym.qmark :: (L ++ WSym.esep :: (msyms ++ WSym.ssep :: tl))) [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h9
  have h10 := xfer_run (src := WStk.kbk) (dst := WStk.cand) (self := WLbl.m10)
    (cont := WLbl.loop) (upd := fun w => { w with sym := none }) rfl (by decide)
    accsyms.reverse { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] accsyms.reverse outsyms []
      (WSym.ssep :: WSym.qmark :: (L ++ WSym.esep :: (msyms ++ WSym.ssep :: tl))) [] [] []
      [] []) rfl
  simp only [wska_at_cand, wska_kbk, wska_cand, List.reverse_reverse] at h10
  refine ⟨{ sym := none, eq := w3.eq, hit := w3.hit }, ?_⟩
  have c1 := RunsTo.trans h1 h2
  have c2 := RunsTo.trans c1 h3
  have c3 := RunsTo.trans c2 (RunsTo.one h4)
  have c4 := RunsTo.trans c3 h5
  have c5 := RunsTo.trans c4 (RunsTo.one h6)
  have c6 := RunsTo.trans c5 h7
  have c7 := RunsTo.trans c6 (RunsTo.one h8)
  have c8 := RunsTo.trans c7 (RunsTo.one h9)
  have hchain := RunsTo.trans c8 h10
  have hcount : L.length + 1 + (msyms.length + 1) + (accsyms.length + 1) + 1
      + (msyms.reverse.length + 1) + 1 + (L.reverse.length + 1) + 1 + 1
      + (accsyms.reverse.length + 1)
      = 2 * L.length + 2 * msyms.length + 2 * accsyms.length + 10 := by
    simp only [List.length_reverse]
    omega
  rw [← hcount]
  exact hchain

theorem unionBound_mono2 {W N N' M M' : Nat} (hN : N ≤ N') (hM : M ≤ M') :
    unionBound W N M ≤ unionBound W N' M' := by
  have hs : stepBound ((N + M) * (W + 1)) W (N + M)
      ≤ stepBound ((N' + M') * (W + 1)) W (N' + M') :=
    stepBound_mono (Nat.mul_le_mul (by omega) (le_refl _)) (by omega)
  have h := Nat.mul_le_mul hM hs
  simp only [unionBound]
  omega

/-- **One iteration of the per-state loop.** One edge mask is read off the frame, its
obligations are gathered out of the frozen layer and folded, and the candidate loop
deduplicates the fold's output into the accumulator — leaving the frame the next iteration
reads, with the layer and the masks still to read exactly as they were. -/
theorem entryStep_run (states : List (Nat ⊕ Nat)) (stores : List (List (List Bool)))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (NB : Nat)
    (m : List Bool) (ms ACC : List (List Bool)) (tl : List WSym) (w : WSt)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent)
    (hm : m.length = states.length)
    (hACC : ∀ a ∈ ACC, ∃ T, a = maskFor states T) (hACCnd : ACC.Nodup) :
    ∃ (j : Nat) (w' : WSt) (out : List (List Bool)),
      j ≤ entryStepBound states.length NB (layerSyms stores).length
            (storeSyms ((m :: ms).map maskToks)).length
            (storeSyms (ACC.map maskToks)).length ∧
      RunsTo wProgram j
        (wcfg .q0 w (wska [] [] (storeSyms (ACC.map maskToks)) []
          (layerSyms stores ++ WSym.esep
            :: (storeSyms ((m :: ms).map maskToks) ++ WSym.ssep :: tl)) [] [] [] [] []))
        (wcfg .q0 w' (wska [] [] (storeSyms ((insertAllMask ACC out).map maskToks)) []
          (layerSyms stores ++ WSym.esep
            :: (storeSyms (ms.map maskToks) ++ WSym.ssep :: tl)) [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states ent (maskOf states m)
          (Obligation.joinStart states) ↔ ∃ x ∈ out, T = maskOf states x) ∧
      out.Nodup ∧ (∀ x ∈ out, ∃ T, x = maskFor states T) ∧
      out.length ≤ 2 ^ states.length := by
  have hsplit : storeSyms ((m :: ms).map maskToks)
      = (maskToks m).map WSym.tok ++ WSym.sep :: storeSyms (ms.map maskToks) := by
    rw [List.map_cons, storeSyms_cons, recSyms, List.append_assoc, List.singleton_append]
  have hwACC : ∀ r ∈ ACC.map maskToks, r.length ≤ states.length := by
    intro r hr
    obtain ⟨a, ha, har⟩ := List.mem_map.1 hr
    obtain ⟨T, hT⟩ := hACC a ha
    rw [← har, maskToks_length, hT, maskFor_length]
  -- prepare the gather
  obtain ⟨w1, hw1eq, h1⟩ := entryQ_run (layerSyms stores) m
    (storeSyms (ms.map maskToks)) (storeSyms (ACC.map maskToks)) tl w
    (layerSyms_no_esep _) (storeSyms_no_ssep _)
  have hsplit2 : storeSyms ((m :: ms).map maskToks) ++ WSym.ssep :: tl
      = (maskToks m).map WSym.tok ++ WSym.sep
        :: (storeSyms (ms.map maskToks) ++ WSym.ssep :: tl) := by
    rw [hsplit, List.append_assoc, List.cons_append]
  rw [← hsplit2] at h1
  -- gather and fold
  obtain ⟨j2, w2, out, hj2, h2, hsem, hnd, hmk, hcap⟩ :=
    gatherJoin_cont states stores ent NB m
      (WSym.esep :: (storeSyms (ms.map maskToks) ++ WSym.ssep
        :: (storeSyms (ACC.map maskToks) ++ WSym.ssep :: tl))) w1 hlenS hok hden hm hw1eq
  -- rebuild the frame
  obtain ⟨w3, h3⟩ := entryM_run (layerSyms stores)
    (storeSyms (ms.map maskToks)) (storeSyms (ACC.map maskToks))
    (storeSyms (out.map maskToks)) tl w2
    (layerSyms_no_esep _) (storeSyms_no_ssep _) (storeSyms_no_ssep _)
  -- deduplicate the fold's output into the accumulator
  have hwout : ∀ r ∈ out.map maskToks, r.length ≤ states.length := by
    intro r hr
    obtain ⟨a, ha, har⟩ := List.mem_map.1 hr
    obtain ⟨T, hT⟩ := hmk a ha
    rw [← har, maskToks_length, hT, maskFor_length]
  obtain ⟨j4, w4, hj4, h4⟩ := union_run states.length
    (StopMark.mark (WSym.qmark :: (layerSyms stores ++ WSym.esep
      :: (storeSyms (ms.map maskToks) ++ WSym.ssep :: tl))))
    (ACC.map maskToks) (out.map maskToks) [] w3 hwout hwACC (by simp)
  rw [wsk_eq] at h4
  rw [insertAllRec_mask] at h4
  have h5 := step_over_qmark w4
    (wska [] [] (storeSyms ((insertAllMask ACC out).map maskToks)) []
      (WSym.qmark :: (layerSyms stores ++ WSym.esep
        :: (storeSyms (ms.map maskToks) ++ WSym.ssep :: tl))) [] [] [] [] [])
    (layerSyms stores ++ WSym.esep
      :: (storeSyms (ms.map maskToks) ++ WSym.ssep :: tl)) (wska_at_cand ..)
  rw [wska_cand] at h5
  have c1 := RunsTo.trans h1 h2
  have c2 := RunsTo.trans c1 h3
  have c3 := RunsTo.trans c2 h4
  have hchain := RunsTo.trans c3 (RunsTo.one h5)
  refine ⟨_, _, out, ?_, hchain, hsem, hnd, hmk, hcap⟩
  -- the charge, at the cap
  have hcapACC : ACC.length ≤ 2 ^ states.length :=
    maskList_length_le_two_pow states ACC hACCnd hACC
  have hunion : unionBound states.length (out.map maskToks).length (ACC.map maskToks).length
      ≤ unionBound states.length (2 ^ states.length) (2 ^ states.length) := by
    rw [List.length_map, List.length_map]
    exact unionBound_mono2 hcap hcapACC
  have hmlen : (maskToks m).length = states.length := by rw [maskToks_length, hm]
  have hsm : (storeSyms ((m :: ms).map maskToks)).length
      = states.length + 1 + (storeSyms (ms.map maskToks)).length := by
    rw [hsplit, List.length_append, List.length_cons, List.length_map, hmlen]
    omega
  simp only [entryStepBound, hmlen, hsm]
  omega

/-- The per-state loop's exit reads what follows the state's masks: the driver's mark, or the
end of the run. -/
theorem step_x1_nil (w : WSt) (s : WStk → List WSym) (h : s .cand = []) :
    TM2.step wProgram (wcfg .x1 w s) = some (wcfg .x2 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .x1) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_x1_dmark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.dmark :: xs) :
    TM2.step wProgram (wcfg .x1 w s)
      = some (wcfg .d0 { w with sym := some WSym.dmark } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .x1) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false]
  rfl

theorem step_x1_other (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .cand = x :: xs) (hx : x ≠ WSym.dmark) :
    TM2.step wProgram (wcfg .x1 w s) = some (wcfg .x2 { w with sym := some x } s) := by
  show some (TM2.stepAux (wProgram .x1) w s) = _
  have hb : ((some x == some WSym.dmark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, Option.getD_some, Function.update_idem, Function.update_self]
  rw [← h, upd_id]
  rfl

/-- The loop's halt. -/
theorem step_x3 (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg .x3 w s) = some (whlt w s) := by
  show some (TM2.stepAux (wProgram .x3) w s) = _
  simp only [wProgram, TM2.stepAux]
  rfl

/-- **The layer run's own look**: nothing below the layer in the frame, so the layer is what was
asked for and the frozen one goes back. -/
theorem step_x2d_nil (w : WSt) (s : WStk → List WSym) (h : s .cand = []) :
    TM2.step wProgram (wcfg .x2d w s) = some (wcfg .x2 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .x2d) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

/-- The same look with the word driver's mark below the layer: the next letter is to be run, and
the mark is spent. -/
theorem step_x2d_wmark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.wmark :: xs) :
    TM2.step wProgram (wcfg .x2d w s)
      = some (wcfg .g0 { w with sym := some WSym.wmark } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .x2d) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, beq_self_eq_true, Bool.cond_true]
  rfl

/-- And with anything else there, the frame is put back exactly and the layer is kept. -/
theorem step_x2d_other (w : WSt) (s : WStk → List WSym) (x : WSym) (hx : x ≠ WSym.wmark)
    (xs : List WSym) (h : s .cand = x :: xs) :
    TM2.step wProgram (wcfg .x2d w s) = some (wcfg .x2 { w with sym := some x } s) := by
  show some (TM2.stepAux (wProgram .x2d) w s) = _
  have hb : ((some x == some WSym.wmark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, hb, Option.isNone_some,
    Bool.cond_false, Option.getD_some, Function.update_idem, Function.update_self]
  rw [← h, upd_id]
  rfl

/-- The driver's look: another declaration, or the end of the sequence. -/
theorem step_d5_esep (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.esep :: xs) :
    TM2.step wProgram (wcfg .d5 w s)
      = some (wcfg .z0 { w with sym := some WSym.esep } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .d5) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false]
  rfl

theorem step_d5_other (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .cand = x :: xs) (hx : x ≠ WSym.esep) :
    TM2.step wProgram (wcfg .d5 w s) = some (wcfg .d6 { w with sym := some x } s) := by
  show some (TM2.stepAux (wProgram .d5) w s) = _
  have hb : ((some x == some WSym.esep) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, Option.getD_some, Function.update_idem, Function.update_self]
  rw [← h, upd_id]
  rfl

theorem step_d5_nil (w : WSt) (s : WStk → List WSym) (h : s .cand = []) :
    TM2.step wProgram (wcfg .d5 w s) = some (wcfg .z0 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .d5) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem entryStepBound_mono {W NB SL SM SM' SA SA' : Nat} (hM : SM ≤ SM') (hA : SA ≤ SA') :
    entryStepBound W NB SL SM SA ≤ entryStepBound W NB SL SM' SA' := by
  simp only [entryStepBound]
  omega

/-- **One whole entry, with its exit parameterized.** One gather-and-fold per edge mask, each
deduplicated into the accumulator; when the masks are spent the layer is still parked on the
backup and the continuation decides what happens next — a halt, or the layer driver's next
declaration. Membership is an equivalence, so the entry's order is free. -/
theorem entry_run_gen (states : List (Nat ⊕ Nat)) (stores : List (List (List Bool)))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (NB K : Nat)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent)
    (tl : List WSym) (jb : Nat) (exitOf : List WSym → WSt → TM2.Cfg wAlph WLbl WSt)
    (hbase : ∀ (w : WSt) (acc : List WSym), ∃ (w' : WSt),
      RunsTo wProgram jb
        (wcfg .x1 w (wska [] [] acc (layerSyms stores).reverse tl [] [] [] [] []))
        (exitOf acc w')) :
    ∀ (masks ACC : List (List Bool)) (D : List (List (Nat ⊕ Nat))) (w : WSt),
      (∀ m ∈ masks, m.length = states.length) → masks.length ≤ K →
      (∀ a ∈ ACC, ∃ T, a = maskFor states T) → ACC.Nodup →
      (∀ T, T ∈ D ↔ ∃ a ∈ ACC, T = maskOf states a) →
      ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
        j ≤ masks.length * entryStepBound states.length NB (layerSyms stores).length
              (K * (states.length + 1)) (2 ^ states.length * (states.length + 1))
            + ((layerSyms stores).length + jb + 2) ∧
        RunsTo wProgram j
          (wcfg .q0 w (wska [] [] (storeSyms (ACC.map maskToks)) []
            (layerSyms stores ++ WSym.esep
              :: (storeSyms (masks.map maskToks) ++ WSym.ssep :: tl)) [] [] [] [] []))
          (exitOf (storeSyms (res.map maskToks)) w') ∧
        (∀ T, (∃ x ∈ res, T = maskOf states x) ↔ (T ∈ D ∨ ∃ m ∈ masks,
            T ∈ Obligation.joinAll states ent (maskOf states m)
              (Obligation.joinStart states))) ∧
        res.Nodup ∧ (∀ x ∈ res, ∃ T, x = maskFor states T) ∧
        res.length ≤ 2 ^ states.length := by
  intro masks
  induction masks with
  | nil =>
    intro ACC D w _ _ hACC hnd hden'
    -- the masks are spent: the continuation takes over, the layer still parked
    obtain ⟨w1, h1⟩ := scanSeq_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.q0)
      (cont := WLbl.q1) rfl (by decide) (layerSyms stores)
      (layerSyms_no_esep _) (WSym.ssep :: tl) w
      (wska [] [] (storeSyms (ACC.map maskToks)) []
        (layerSyms stores ++ WSym.esep :: (WSym.ssep :: tl)) [] [] [] [] []) rfl
    simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h1
    have h2 := step_scanRecS_ssep (src := WStk.cand) (dst := WStk.cbk) (self := WLbl.q1)
      (cont := WLbl.q2) (done := WLbl.x1) (L := WLbl.q1) rfl w1
      (wska [] [] (storeSyms (ACC.map maskToks)) (layerSyms stores).reverse
        (WSym.ssep :: tl) [] [] [] [] []) tl (wska_at_cand ..)
    rw [wska_cand] at h2
    obtain ⟨w3, h3⟩ := hbase { sym := some WSym.ssep, eq := w1.eq, hit := w1.hit }
      (storeSyms (ACC.map maskToks))
    have c1 := RunsTo.trans h1 (RunsTo.one h2)
    have hchain := RunsTo.trans c1 h3
    refine ⟨_, _, ACC, ?_, hchain, ?_, hnd, hACC,
      maskList_length_le_two_pow states ACC hnd hACC⟩
    · simp only [List.length_nil, Nat.zero_mul]
      omega
    · intro T
      rw [hden' T]
      constructor
      · intro h; exact Or.inl h
      · intro h
        rcases h with h | h
        · exact h
        · obtain ⟨m, hm, _⟩ := h; simp at hm
  | cons m ms ih =>
    intro ACC D w hmasks hK hACC hnd hden'
    have hm : m.length = states.length := hmasks m (List.mem_cons_self ..)
    obtain ⟨j1, w1, out, hj1, h1, hsem1, hnd1, hmk1, hcap1⟩ :=
      entryStep_run states stores ent NB m ms ACC tl w hlenS hok hden hm hACC hnd
    have hACC' : ∀ a ∈ insertAllMask ACC out, ∃ T, a = maskFor states T := by
      intro a ha
      rcases (insertAllMask_mem ACC out a).1 ha with h | h
      · exact hACC a h
      · exact hmk1 a h
    have hnd' : (insertAllMask ACC out).Nodup := insertAllMask_nodup ACC hnd1
    have hden'' : ∀ T, T ∈ D ++ Obligation.joinAll states ent (maskOf states m)
        (Obligation.joinStart states)
        ↔ ∃ a ∈ insertAllMask ACC out, T = maskOf states a := by
      intro T
      rw [List.mem_append, hden' T, hsem1 T]
      constructor
      · intro h
        rcases h with ⟨a, ha, hT⟩ | ⟨x, hx, hT⟩
        · exact ⟨a, (insertAllMask_mem ACC out a).2 (Or.inl ha), hT⟩
        · exact ⟨x, (insertAllMask_mem ACC out x).2 (Or.inr hx), hT⟩
      · intro ⟨a, ha, hT⟩
        rcases (insertAllMask_mem ACC out a).1 ha with h | h
        · exact Or.inl ⟨a, h, hT⟩
        · exact Or.inr ⟨a, h, hT⟩
    obtain ⟨j2, w2, res, hj2, h2, hsem2, hnd2, hmk2, hcap2⟩ :=
      ih (insertAllMask ACC out)
        (D ++ Obligation.joinAll states ent (maskOf states m) (Obligation.joinStart states))
        w1 (fun x hx => hmasks x (List.mem_cons_of_mem m hx)) (by
          rw [List.length_cons] at hK; omega) hACC' hnd' hden''
    refine ⟨j1 + j2, w2, res, ?_, RunsTo.trans h1 h2, ?_, hnd2, hmk2, hcap2⟩
    · have hSM : (storeSyms ((m :: ms).map maskToks)).length ≤ K * (states.length + 1) := by
        have hw : ∀ r ∈ (m :: ms).map maskToks, r.length ≤ states.length := by
          intro r hr
          obtain ⟨x, hx, hxr⟩ := List.mem_map.1 hr
          rw [← hxr, maskToks_length, hmasks x hx]
        have h := storeSyms_length_le states.length ((m :: ms).map maskToks) hw
        rw [List.length_map] at h
        exact Nat.le_trans h (Nat.mul_le_mul hK (le_refl _))
      have hSA : (storeSyms (ACC.map maskToks)).length
          ≤ 2 ^ states.length * (states.length + 1) := by
        have hw : ∀ r ∈ ACC.map maskToks, r.length ≤ states.length := by
          intro r hr
          obtain ⟨a, ha, har⟩ := List.mem_map.1 hr
          obtain ⟨T, hT⟩ := hACC a ha
          rw [← har, maskToks_length, hT, maskFor_length]
        have h := storeSyms_length_le states.length (ACC.map maskToks) hw
        rw [List.length_map] at h
        exact Nat.le_trans h (Nat.mul_le_mul
          (maskList_length_le_two_pow states ACC hnd hACC) (le_refl _))
      have hmono := entryStepBound_mono (W := states.length) (NB := NB)
        (SL := (layerSyms stores).length) hSM hSA
      have hlen : (m :: ms).length * entryStepBound states.length NB
            (layerSyms stores).length (K * (states.length + 1))
            (2 ^ states.length * (states.length + 1))
          = entryStepBound states.length NB
              (layerSyms stores).length (K * (states.length + 1))
              (2 ^ states.length * (states.length + 1))
            + ms.length * entryStepBound states.length NB
              (layerSyms stores).length (K * (states.length + 1))
              (2 ^ states.length * (states.length + 1)) := by
        rw [List.length_cons, Nat.succ_mul]
        omega
      omega
    · intro T
      rw [hsem2 T, List.mem_append]
      constructor
      · intro h
        rcases h with h | h
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨m, List.mem_cons_self .., h⟩
        · obtain ⟨m', hm', hT⟩ := h
          exact Or.inr ⟨m', List.mem_cons_of_mem m hm', hT⟩
      · intro h
        rcases h with h | h
        · exact Or.inl (Or.inl h)
        · obtain ⟨m', hm', hT⟩ := h
          rcases List.mem_cons.1 hm' with h' | h'
          · exact Or.inl (Or.inr (by rw [h'] at hT; exact hT))
          · exact Or.inr ⟨m', h', hT⟩

/-- **One whole entry, halting**: the layer goes back and the machine halts with the entry on
the store stack. -/
theorem entry_run (states : List (Nat ⊕ Nat)) (stores : List (List (List Bool)))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (NB K : Nat)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent) (tl : List WSym)
    (htl : ∀ x ∈ tl.head?, x ≠ WSym.dmark)
    (masks ACC : List (List Bool)) (D : List (List (Nat ⊕ Nat))) (w : WSt)
    (hmasks : ∀ m ∈ masks, m.length = states.length) (hK : masks.length ≤ K)
    (hACC : ∀ a ∈ ACC, ∃ T, a = maskFor states T) (hnd : ACC.Nodup)
    (hdenD : ∀ T, T ∈ D ↔ ∃ a ∈ ACC, T = maskOf states a) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ masks.length * entryStepBound states.length NB (layerSyms stores).length
            (K * (states.length + 1)) (2 ^ states.length * (states.length + 1))
          + (2 * (layerSyms stores).length + 5) ∧
      RunsTo wProgram j
        (wcfg .q0 w (wska [] [] (storeSyms (ACC.map maskToks)) []
          (layerSyms stores ++ WSym.esep
            :: (storeSyms (masks.map maskToks) ++ WSym.ssep :: tl)) [] [] [] [] []))
        (whlt w' (wska [] [] (storeSyms (res.map maskToks)) []
          (layerSyms stores ++ tl) [] [] [] [] [])) ∧
      (∀ T, (∃ x ∈ res, T = maskOf states x) ↔ (T ∈ D ∨ ∃ m ∈ masks,
          T ∈ Obligation.joinAll states ent (maskOf states m)
            (Obligation.joinStart states))) ∧
      res.Nodup ∧ (∀ x ∈ res, ∃ T, x = maskFor states T) ∧
      res.length ≤ 2 ^ states.length := by
  obtain ⟨j, w', res, hj, hrun, hsem, hnd', hmk, hcap⟩ :=
    entry_run_gen states stores ent NB K hlenS hok hden tl ((layerSyms stores).length + 3)
      (fun acc w' => whlt w' (wska [] [] acc [] (layerSyms stores ++ tl) [] [] [] [] []))
      (by
        intro w acc
        obtain ⟨w1, h1⟩ : ∃ w1, TM2.step wProgram
            (wcfg .x1 w (wska [] [] acc (layerSyms stores).reverse tl [] [] [] [] []))
            = some (wcfg .x2 w1
              (wska [] [] acc (layerSyms stores).reverse tl [] [] [] [] [])) := by
          cases tl with
          | nil =>
            refine ⟨{ w with sym := none }, ?_⟩
            exact step_x1_nil w _ (wska_at_cand ..)
          | cons x xs =>
            refine ⟨{ w with sym := some x }, ?_⟩
            exact step_x1_other w _ x xs (wska_at_cand ..) (htl x (by simp))
        have h2 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.x2)
          (cont := WLbl.x3) (upd := fun w => { w with sym := none }) rfl (by decide)
          (layerSyms stores).reverse w1
          (wska [] [] acc (layerSyms stores).reverse tl [] [] [] [] []) rfl
        simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse] at h2
        have h3 := step_x3 { sym := none, eq := w1.eq, hit := w1.hit }
          (wska [] [] acc [] (layerSyms stores ++ tl) [] [] [] [] [])
        have c1 := RunsTo.trans (RunsTo.one h1) h2
        have hchain := RunsTo.trans c1 (RunsTo.one h3)
        rw [show 1 + ((layerSyms stores).reverse.length + 1) + 1
            = (layerSyms stores).length + 3 from by
          simp only [List.length_reverse]; omega] at hchain
        exact ⟨_, hchain⟩)
      masks ACC D w hmasks hK hACC hnd hdenD
  refine ⟨j, w', res, ?_, hrun, hsem, hnd', hmk, hcap⟩
  omega

/-- **One whole entry, continuing**: the driver's mark follows the state's masks, so the machine
goes on to the driver with the entry on the store stack and the layer still parked. -/
theorem entry_run_cont (states : List (Nat ⊕ Nat)) (stores : List (List (List Bool)))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (NB K : Nat)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent) (rest : List WSym)
    (masks ACC : List (List Bool)) (D : List (List (Nat ⊕ Nat))) (w : WSt)
    (hmasks : ∀ m ∈ masks, m.length = states.length) (hK : masks.length ≤ K)
    (hACC : ∀ a ∈ ACC, ∃ T, a = maskFor states T) (hnd : ACC.Nodup)
    (hdenD : ∀ T, T ∈ D ↔ ∃ a ∈ ACC, T = maskOf states a) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ masks.length * entryStepBound states.length NB (layerSyms stores).length
            (K * (states.length + 1)) (2 ^ states.length * (states.length + 1))
          + ((layerSyms stores).length + 3) ∧
      RunsTo wProgram j
        (wcfg .q0 w (wska [] [] (storeSyms (ACC.map maskToks)) []
          (layerSyms stores ++ WSym.esep
            :: (storeSyms (masks.map maskToks) ++ WSym.ssep :: WSym.dmark :: rest))
          [] [] [] [] []))
        (wcfg .d0 w' (wska [] [] (storeSyms (res.map maskToks))
          (layerSyms stores).reverse rest [] [] [] [] [])) ∧
      (∀ T, (∃ x ∈ res, T = maskOf states x) ↔ (T ∈ D ∨ ∃ m ∈ masks,
          T ∈ Obligation.joinAll states ent (maskOf states m)
            (Obligation.joinStart states))) ∧
      res.Nodup ∧ (∀ x ∈ res, ∃ T, x = maskFor states T) ∧
      res.length ≤ 2 ^ states.length := by
  obtain ⟨j, w', res, hj, hrun, hsem, hnd', hmk, hcap⟩ :=
    entry_run_gen states stores ent NB K hlenS hok hden (WSym.dmark :: rest) 1
      (fun acc w' => wcfg .d0 w'
        (wska [] [] acc (layerSyms stores).reverse rest [] [] [] [] []))
      (by
        intro w acc
        have h := step_x1_dmark w
          (wska [] [] acc (layerSyms stores).reverse (WSym.dmark :: rest) [] [] [] [] [])
          rest (wska_at_cand ..)
        rw [wska_cand] at h
        exact ⟨_, RunsTo.one h⟩)
      masks ACC D w hmasks hK hACC hnd hdenD
  refine ⟨j, w', res, ?_, hrun, hsem, hnd', hmk, hcap⟩
  omega

/-! ### Against `Obligation.layer`'s entry

The masks a state's edges are pre-indexed by are exactly `Obligation.edgesFrom`'s canonical
target sets, so the entry the machine halts with has exactly the members
`Obligation.layer` gives that state. -/

theorem edgeMasks_length (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (q : Nat ⊕ Nat) (γ : Nat) :
    ∀ m ∈ edgeMasks states A q γ, m.length = states.length := by
  intro m hm
  obtain ⟨e, _, hme⟩ := List.mem_map.1 hm
  rw [← hme, maskFor_length]

/-- **A whole layer entry, as one machine run.** One gather-and-fold per outgoing edge of a
declared state, each deduplicated into the accumulator: what the machine halts with denotes
exactly the union over those edges of their folds — `Obligation.layer`'s entry, by
`layer_entry_eq` — is duplicate-free, and obeys the canonical cap. The frozen layer it read is
left exactly as it was. -/
theorem layer_entry_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (stores : List (List (List Bool))) (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat)))
    (γ : Nat) (q : Nat ⊕ Nat) (NB K : Nat) (tl : List WSym) (w : WSt)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent) (htl : ∀ x ∈ tl.head?, x ≠ WSym.dmark)
    (hcan : ∀ e ∈ Obligation.edgesFrom A q γ, e.targets = Saturation.canon states e.targets)
    (hK : (Obligation.edgesFrom A q γ).length ≤ K) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ entryBound states.length NB (layerSyms stores).length K ∧
      RunsTo wProgram j
        (wcfg .q0 w (wska [] [] [] []
          (layerSyms stores ++ WSym.esep
            :: (storeSyms ((edgeMasks states A q γ).map maskToks) ++ WSym.ssep :: tl))
          [] [] [] [] []))
        (whlt w' (wska [] [] (storeSyms (res.map maskToks)) []
          (layerSyms stores ++ tl) [] [] [] [] [])) ∧
      (∀ T, (∃ x ∈ res, T = maskOf states x)
        ↔ ∃ e ∈ Obligation.edgesFrom A q γ,
            T ∈ Obligation.joinAll states ent e.targets (Obligation.joinStart states)) ∧
      res.Nodup ∧ (∀ x ∈ res, ∃ T, x = maskFor states T) ∧
      res.length ≤ 2 ^ states.length := by
  obtain ⟨j, w', res, hj, hrun, hsem, hnd, hmk, hcap⟩ :=
    entry_run states stores ent NB K hlenS hok hden tl htl (edgeMasks states A q γ) [] [] w
      (edgeMasks_length states A q γ) (by rw [edgeMasks, List.length_map]; exact hK)
      (by intro a ha; simp at ha) List.nodup_nil (by intro T; simp)
  refine ⟨j, w', res, ?_, ?_, ?_, hnd, hmk, hcap⟩
  · rw [entryBound]
    have hlen : (edgeMasks states A q γ).length ≤ K := by
      rw [edgeMasks, List.length_map]; exact hK
    have hmul : (edgeMasks states A q γ).length * entryStepBound states.length NB
          (layerSyms stores).length (K * (states.length + 1))
          (2 ^ states.length * (states.length + 1))
        ≤ K * entryStepBound states.length NB
          (layerSyms stores).length (K * (states.length + 1))
          (2 ^ states.length * (states.length + 1)) :=
      Nat.mul_le_mul hlen (le_refl _)
    omega
  · simpa only [List.map_nil, storeSyms, List.flatMap_nil] using hrun
  · intro T
    rw [hsem T]
    constructor
    · intro h
      rcases h with h | h
      · exact absurd h (by simp)
      · obtain ⟨m, hm, hT⟩ := h
        obtain ⟨e, he, hme⟩ := List.mem_map.1 hm
        refine ⟨e, he, ?_⟩
        rw [← hme, maskOf_maskFor, ← hcan e he] at hT
        exact hT
    · intro ⟨e, he, hT⟩
      refine Or.inr ⟨maskFor states e.targets, List.mem_map.2 ⟨e, he, rfl⟩, ?_⟩
      rw [maskOf_maskFor, ← hcan e he]
      exact hT

/-- And against `Obligation.layer` itself, for a layer a table gives. -/
theorem layer_entry_table (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (tab : Obligation.Table (Nat ⊕ Nat)) (γ : Nat) (q : Nat ⊕ Nat) (NB K : Nat)
    (tl : List WSym) (w : WSt) (hq : q ∈ states)
    (htl : ∀ x ∈ tl.head?, x ≠ WSym.dmark)
    (hcan : ∀ e ∈ Obligation.edgesFrom A q γ, e.targets = Saturation.canon states e.targets)
    (hcanon : ∀ p, ∀ T ∈ Obligation.tableLookup tab p, T = Saturation.canon states T)
    (hNB : ∀ p, (Obligation.tableLookup tab p).length ≤ NB)
    (hK : (Obligation.edgesFrom A q γ).length ≤ K) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ entryBound states.length NB (layerSyms (layerStores states tab)).length K ∧
      RunsTo wProgram j
        (wcfg .q0 w (wska [] [] [] []
          (layerSyms (layerStores states tab) ++ WSym.esep
            :: (storeSyms ((edgeMasks states A q γ).map maskToks) ++ WSym.ssep :: tl))
          [] [] [] [] []))
        (whlt w' (wska [] [] (storeSyms (res.map maskToks)) []
          (layerSyms (layerStores states tab) ++ tl) [] [] [] [] [])) ∧
      (∀ T, (∃ x ∈ res, T = maskOf states x)
        ↔ T ∈ Obligation.tableLookup (Obligation.layer states A tab γ) q) ∧
      res.Nodup ∧ (∀ x ∈ res, ∃ T, x = maskFor states T) ∧
      res.length ≤ 2 ^ states.length := by
  obtain ⟨j, w', res, hj, hrun, hsem, hnd, hmk, hcap⟩ :=
    layer_entry_machine states A (layerStores states tab) (Obligation.tableLookup tab) γ q
      NB K tl w (by rw [layerStores, List.length_map]) (layerStores_ok states tab NB hNB)
      (layerStores_den states tab hcanon) htl hcan hK
  refine ⟨j, w', res, hj, hrun, ?_, hnd, hmk, hcap⟩
  intro T
  rw [hsem T, layer_entry_eq states A tab γ q hq, List.mem_dedup, List.mem_flatMap]

/-! ### The layer driver

One per-state run per declaration, in declaration order, with the frozen layer parked on the
backup between them and each finished entry emitted into the layer being built — which rides at
the bottom of the candidate stack, **reversed**, so that one pass at the end lays it on the store
stack in order. -/

theorem maskSeqSyms_nil : maskSeqSyms [] = [] := rfl

theorem maskSeqSyms_cons (ms : List (List Bool)) (rest : List (List (List Bool))) :
    maskSeqSyms (ms :: rest)
      = storeSyms (ms.map maskToks) ++ WSym.ssep :: WSym.dmark :: maskSeqSyms rest := by
  rw [maskSeqSyms, List.flatMap_cons, ← maskSeqSyms, List.append_assoc]
  rfl

theorem maskSeqSyms_no_esep (stores : List (List (List Bool))) :
    ∀ x ∈ maskSeqSyms stores, x ≠ WSym.esep := by
  intro x hx
  rw [maskSeqSyms, List.mem_flatMap] at hx
  obtain ⟨ms, _, hxms⟩ := hx
  rcases List.mem_append.1 hxms with h | h
  · exact (storeSyms_no_mark _ x h).1
  · rcases List.mem_cons.1 h with h' | h'
    · rw [h']; exact fun hc => by simp at hc
    · rw [List.mem_singleton] at h'
      rw [h']; exact fun hc => by simp at hc

theorem maskSeqSyms_cons_length (ms : List (List Bool)) (rest : List (List (List Bool))) :
    (maskSeqSyms (ms :: rest)).length
      = (storeSyms (ms.map maskToks)).length + 2 + (maskSeqSyms rest).length := by
  rw [maskSeqSyms_cons, List.length_append, List.length_cons, List.length_cons]
  omega

/-- **A layer entry, continuing**: the driver's mark follows the state's masks, so the machine
goes on to the driver with the entry on the store stack and the frozen layer still parked. -/
theorem layer_entry_cont (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (stores : List (List (List Bool))) (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat)))
    (γ : Nat) (q : Nat ⊕ Nat) (NB K : Nat) (rest : List WSym) (w : WSt)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent)
    (hcan : ∀ e ∈ Obligation.edgesFrom A q γ, e.targets = Saturation.canon states e.targets)
    (hK : (Obligation.edgesFrom A q γ).length ≤ K) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ entryBound states.length NB (layerSyms stores).length K ∧
      RunsTo wProgram j
        (wcfg .q0 w (wska [] [] [] []
          (layerSyms stores ++ WSym.esep
            :: (storeSyms ((edgeMasks states A q γ).map maskToks) ++ WSym.ssep
              :: WSym.dmark :: rest)) [] [] [] [] []))
        (wcfg .d0 w' (wska [] [] (storeSyms (res.map maskToks))
          (layerSyms stores).reverse rest [] [] [] [] [])) ∧
      (∀ T, (∃ x ∈ res, T = maskOf states x)
        ↔ ∃ e ∈ Obligation.edgesFrom A q γ,
            T ∈ Obligation.joinAll states ent e.targets (Obligation.joinStart states)) ∧
      res.Nodup ∧ (∀ x ∈ res, ∃ T, x = maskFor states T) ∧
      res.length ≤ 2 ^ states.length := by
  obtain ⟨j, w', res, hj, hrun, hsem, hnd, hmk, hcap⟩ :=
    entry_run_cont states stores ent NB K hlenS hok hden rest (edgeMasks states A q γ) [] [] w
      (edgeMasks_length states A q γ) (by rw [edgeMasks, List.length_map]; exact hK)
      (by intro a ha; simp at ha) List.nodup_nil (by intro T; simp)
  refine ⟨j, w', res, ?_, ?_, ?_, hnd, hmk, hcap⟩
  · rw [entryBound]
    have hlen : (edgeMasks states A q γ).length ≤ K := by
      rw [edgeMasks, List.length_map]; exact hK
    have hmul : (edgeMasks states A q γ).length * entryStepBound states.length NB
          (layerSyms stores).length (K * (states.length + 1))
          (2 ^ states.length * (states.length + 1))
        ≤ K * entryStepBound states.length NB
          (layerSyms stores).length (K * (states.length + 1))
          (2 ^ states.length * (states.length + 1)) :=
      Nat.mul_le_mul hlen (le_refl _)
    omega
  · simpa only [List.map_nil, storeSyms, List.flatMap_nil] using hrun
  · intro T
    rw [hsem T]
    constructor
    · intro h
      rcases h with h | h
      · exact absurd h (by simp)
      · obtain ⟨m, hm, hT⟩ := h
        obtain ⟨e, he, hme⟩ := List.mem_map.1 hm
        refine ⟨e, he, ?_⟩
        rw [← hme, maskOf_maskFor, ← hcan e he] at hT
        exact hT
    · intro ⟨e, he, hT⟩
      refine Or.inr ⟨maskFor states e.targets, List.mem_map.2 ⟨e, he, rfl⟩, ?_⟩
      rw [maskOf_maskFor, ← hcan e he]
      exact hT

/-- **The driver's loop.** One declaration at a time, from the look that finds the next one:
each entry is built by the per-state run and emitted into the layer being built, and when the
sequence is spent that layer becomes the store and the frozen layer goes back. -/
theorem layer_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (stores : List (List (List Bool))) (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat)))
    (γ : Nat) (NB K : Nat) (SQ : Nat)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent) :
    ∀ (qs : List (Nat ⊕ Nat)) (outrev tl : List WSym) (w : WSt),
      (∀ q ∈ qs, ∀ e ∈ Obligation.edgesFrom A q γ,
        e.targets = Saturation.canon states e.targets) →
      (∀ q ∈ qs, (Obligation.edgesFrom A q γ).length ≤ K) →
      (maskSeqSyms (qs.map (fun q => edgeMasks states A q γ))).length ≤ SQ →
      (∀ x ∈ outrev, x ≠ WSym.esep) →
      ∃ (j : Nat) (w' : WSt) (res : List (List (List Bool))),
        j ≤ qs.length * layerStepBound states.length NB (layerSyms stores).length SQ K
            + (outrev.length + qs.length * (2 ^ states.length * (states.length + 1) + 1)
              + 2) ∧
        RunsTo wProgram j
          (wcfg .d5 w (wska [] [] [] (layerSyms stores).reverse
            (maskSeqSyms (qs.map (fun q => edgeMasks states A q γ)) ++ WSym.esep
              :: (outrev ++ WSym.esep :: tl)) [] [] [] [] []))
          (wcfg .x2d w' (wska [] [] (outrev.reverse ++ layerSyms res)
            (layerSyms stores).reverse tl [] [] [] [] [])) ∧
        List.Forall₂ (fun q ms => ∀ T, (∃ b ∈ ms, T = maskOf states b)
            ↔ ∃ e ∈ Obligation.edgesFrom A q γ,
                T ∈ Obligation.joinAll states ent e.targets (Obligation.joinStart states))
          qs res ∧
        (∀ ms ∈ res, ms.Nodup ∧ (∀ b ∈ ms, ∃ T, b = maskFor states T)
          ∧ ms.length ≤ 2 ^ states.length) := by
  intro qs
  induction qs with
  | nil =>
    intro outrev tl w _ _ _ hout
    -- the sequence is spent: the layer being built becomes the store
    have h1 := step_d5_esep w (wska [] [] [] (layerSyms stores).reverse
      (WSym.esep :: (outrev ++ WSym.esep :: tl)) [] [] [] [] [])
      (outrev ++ WSym.esep :: tl) (wska_at_cand ..)
    rw [wska_cand] at h1
    obtain ⟨w2, h2⟩ := scanSeq_run (src := WStk.cand) (dst := WStk.str) (self := WLbl.z0)
      (cont := WLbl.x2d) rfl (by decide) outrev hout tl
      { sym := some WSym.esep, eq := w.eq, hit := w.hit }
      (wska [] [] [] (layerSyms stores).reverse (outrev ++ WSym.esep :: tl) [] [] [] [] []) rfl
    simp only [wska_at_str, wska_cand, wska_str, List.append_nil] at h2
    have hchain := RunsTo.trans (RunsTo.one h1) h2
    have hchain' : RunsTo wProgram (1 + (outrev.length + 1))
        (wcfg .d5 w (wska [] [] [] (layerSyms stores).reverse
          (maskSeqSyms (([] : List (Nat ⊕ Nat)).map (fun q => edgeMasks states A q γ))
            ++ WSym.esep :: (outrev ++ WSym.esep :: tl)) [] [] [] [] []))
        (wcfg .x2d w2 (wska [] [] (outrev.reverse ++ layerSyms []) (layerSyms stores).reverse tl
          [] [] [] [] [])) := by
      simpa only [maskSeqSyms, List.map_nil, List.flatMap_nil, List.nil_append, layerSyms_nil,
        List.append_nil] using hchain
    refine ⟨_, _, [], ?_, hchain', List.Forall₂.nil, by intro ms hms; simp at hms⟩
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
    omega
  | cons q qs ih =>
    intro outrev tl w hcan hK hSQ hout
    have hcanq := hcan q (List.mem_cons_self ..)
    have hKq := hK q (List.mem_cons_self ..)
    -- another declaration: the layer goes back on top and its entry is built
    have hseq : maskSeqSyms ((q :: qs).map (fun p => edgeMasks states A p γ)) ++ WSym.esep
          :: (outrev ++ WSym.esep :: tl)
        = storeSyms ((edgeMasks states A q γ).map maskToks) ++ WSym.ssep :: WSym.dmark
          :: (maskSeqSyms (qs.map (fun p => edgeMasks states A p γ)) ++ WSym.esep
            :: (outrev ++ WSym.esep :: tl)) := by
      rw [List.map_cons, maskSeqSyms_cons, List.append_assoc, List.cons_append,
        List.cons_append]
    obtain ⟨x, xs, hx, hxe⟩ : ∃ x xs, maskSeqSyms ((q :: qs).map
          (fun p => edgeMasks states A p γ)) ++ WSym.esep :: (outrev ++ WSym.esep :: tl)
        = x :: xs ∧ x ≠ WSym.esep := by
      rw [hseq]
      cases hst : storeSyms ((edgeMasks states A q γ).map maskToks) with
      | nil => exact ⟨WSym.ssep, _, rfl, by decide⟩
      | cons y ys =>
        refine ⟨y, _, rfl, ?_⟩
        exact (storeSyms_no_mark ((edgeMasks states A q γ).map maskToks) y
          (by rw [hst]; exact List.mem_cons_self ..)).1
    have h1 := step_d5_other w (wska [] [] [] (layerSyms stores).reverse
      (maskSeqSyms ((q :: qs).map (fun p => edgeMasks states A p γ)) ++ WSym.esep
        :: (outrev ++ WSym.esep :: tl)) [] [] [] [] []) x xs
      (by rw [wska_at_cand, hx]) hxe
    have h2 := step_pushc (k := WStk.cand) (x := WSym.esep) (L := WLbl.d6) (L' := WLbl.d7) rfl
      { sym := some x, eq := w.eq, hit := w.hit }
      (wska [] [] [] (layerSyms stores).reverse
        (maskSeqSyms ((q :: qs).map (fun p => edgeMasks states A p γ)) ++ WSym.esep
          :: (outrev ++ WSym.esep :: tl)) [] [] [] [] [])
    simp only [wska_at_cand, wska_cand] at h2
    rw [hseq] at h1 h2
    have h3 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.d7)
      (cont := WLbl.q0) (upd := fun w => { w with sym := none }) rfl (by decide)
      (layerSyms stores).reverse { sym := some x, eq := w.eq, hit := w.hit }
      (wska [] [] [] (layerSyms stores).reverse
        (WSym.esep :: (maskSeqSyms ((q :: qs).map (fun p => edgeMasks states A p γ))
          ++ WSym.esep :: (outrev ++ WSym.esep :: tl))) [] [] [] [] []) rfl
    simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse] at h3
    rw [hseq] at h3
    obtain ⟨j4, w4, res1, hj4, h4, hsem1, hnd1, hmk1, hcap1⟩ :=
      layer_entry_cont states A stores ent γ q NB K
        (maskSeqSyms (qs.map (fun p => edgeMasks states A p γ)) ++ WSym.esep
          :: (outrev ++ WSym.esep :: tl))
        { sym := none, eq := w.eq, hit := w.hit } hlenS hok hden hcanq hKq
    -- emit the entry into the layer being built
    obtain ⟨w5, h5⟩ := scanSeq_run (src := WStk.cand) (dst := WStk.pbk) (self := WLbl.d0)
      (cont := WLbl.d1) rfl (by decide)
      (maskSeqSyms (qs.map (fun p => edgeMasks states A p γ))) (maskSeqSyms_no_esep _)
      (outrev ++ WSym.esep :: tl) w4
      (wska [] [] (storeSyms (res1.map maskToks)) (layerSyms stores).reverse
        (maskSeqSyms (qs.map (fun p => edgeMasks states A p γ)) ++ WSym.esep
          :: (outrev ++ WSym.esep :: tl)) [] [] [] [] []) rfl
    simp only [wska_at_pbk, wska_cand, wska_pbk, List.append_nil] at h5
    have h6 := xfer_run (src := WStk.str) (dst := WStk.cand) (self := WLbl.d1)
      (cont := WLbl.d2) (upd := fun w => { w with sym := none }) rfl (by decide)
      (storeSyms (res1.map maskToks)) w5
      (wska [] [] (storeSyms (res1.map maskToks)) (layerSyms stores).reverse
        (outrev ++ WSym.esep :: tl) []
        [] [] [] (maskSeqSyms (qs.map (fun p => edgeMasks states A p γ))).reverse) rfl
    simp only [wska_at_cand, wska_str, wska_cand] at h6
    have h7 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.d2) (L' := WLbl.d3) rfl
      { sym := none, eq := w5.eq, hit := w5.hit }
      (wska [] [] [] (layerSyms stores).reverse
        ((storeSyms (res1.map maskToks)).reverse ++ (outrev ++ WSym.esep :: tl)) []
        [] [] [] (maskSeqSyms (qs.map (fun p => edgeMasks states A p γ))).reverse)
    simp only [wska_at_cand, wska_cand] at h7
    have h8 := step_pushc (k := WStk.cand) (x := WSym.esep) (L := WLbl.d3) (L' := WLbl.d4) rfl
      { sym := none, eq := w5.eq, hit := w5.hit }
      (wska [] [] [] (layerSyms stores).reverse
        (WSym.ssep :: ((storeSyms (res1.map maskToks)).reverse ++ (outrev ++ WSym.esep :: tl)))
        [] [] [] [] (maskSeqSyms (qs.map (fun p => edgeMasks states A p γ))).reverse)
    simp only [wska_at_cand, wska_cand] at h8
    have h9 := xfer_run (src := WStk.pbk) (dst := WStk.cand) (self := WLbl.d4)
      (cont := WLbl.d5) (upd := fun w => { w with sym := none }) rfl (by decide)
      (maskSeqSyms (qs.map (fun p => edgeMasks states A p γ))).reverse
      { sym := none, eq := w5.eq, hit := w5.hit }
      (wska [] [] [] (layerSyms stores).reverse
        (WSym.esep :: WSym.ssep
          :: ((storeSyms (res1.map maskToks)).reverse ++ (outrev ++ WSym.esep :: tl)))
        [] [] [] [] (maskSeqSyms (qs.map (fun p => edgeMasks states A p γ))).reverse) rfl
    simp only [wska_at_cand, wska_pbk, wska_cand, List.reverse_reverse] at h9
    -- and on to the next declaration
    have houtrev' : ∀ y ∈ WSym.ssep
        :: ((storeSyms (res1.map maskToks)).reverse ++ outrev), y ≠ WSym.esep := by
      intro y hy
      rcases List.mem_cons.1 hy with h | h
      · rw [h]; exact fun hc => by simp at hc
      · rcases List.mem_append.1 h with h' | h'
        · exact (storeSyms_no_mark _ y (List.mem_reverse.1 h')).1
        · exact hout y h'
    obtain ⟨j10, w10, res, hj10, h10, hsem, hprops⟩ :=
      ih (WSym.ssep :: ((storeSyms (res1.map maskToks)).reverse ++ outrev)) tl
        { sym := none, eq := w5.eq, hit := w5.hit }
        (fun p hp => hcan p (List.mem_cons_of_mem q hp))
        (fun p hp => hK p (List.mem_cons_of_mem q hp))
        (by
          rw [List.map_cons, maskSeqSyms_cons_length] at hSQ
          omega)
        houtrev'
    have hcand : WSym.ssep :: ((storeSyms (res1.map maskToks)).reverse ++ outrev)
          ++ WSym.esep :: tl
        = WSym.ssep :: ((storeSyms (res1.map maskToks)).reverse
          ++ (outrev ++ WSym.esep :: tl)) := by
      rw [List.cons_append, List.append_assoc]
    have hstr : (WSym.ssep :: ((storeSyms (res1.map maskToks)).reverse ++ outrev)).reverse
          ++ layerSyms res
        = outrev.reverse ++ layerSyms (res1 :: res) := by
      rw [layerSyms_cons, List.reverse_cons, List.reverse_append, List.reverse_reverse,
        List.append_assoc, List.append_assoc, List.singleton_append]
    rw [hcand, hstr] at h10
    have c1 := RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)
    have c2 := RunsTo.trans c1 h3
    have c3 := RunsTo.trans c2 h4
    have c4 := RunsTo.trans c3 h5
    have c5 := RunsTo.trans c4 h6
    have c6 := RunsTo.trans c5 (RunsTo.one h7)
    have c7 := RunsTo.trans c6 (RunsTo.one h8)
    have c8 := RunsTo.trans c7 h9
    have hchain := RunsTo.trans c8 h10
    rw [← hseq] at hchain
    refine ⟨_, w10, res1 :: res, ?_, hchain, List.Forall₂.cons hsem1 hsem, ?_⟩
    · -- the charge
      have hEcap : (storeSyms (res1.map maskToks)).length
          ≤ 2 ^ states.length * (states.length + 1) := by
        have hw : ∀ r ∈ res1.map maskToks, r.length ≤ states.length := by
          intro r hr
          obtain ⟨b, hb, hbr⟩ := List.mem_map.1 hr
          obtain ⟨T, hT⟩ := hmk1 b hb
          rw [← hbr, maskToks_length, hT, maskFor_length]
        have h := storeSyms_length_le states.length (res1.map maskToks) hw
        rw [List.length_map] at h
        exact Nat.le_trans h (Nat.mul_le_mul hcap1 (le_refl _))
      have hSQ' : (maskSeqSyms (qs.map (fun p => edgeMasks states A p γ))).length ≤ SQ := by
        rw [List.map_cons, maskSeqSyms_cons_length] at hSQ
        omega
      have hstep : j4 ≤ entryBound states.length NB (layerSyms stores).length K := hj4
      simp only [List.length_cons, Nat.succ_mul, layerStepBound, List.length_reverse,
        List.length_append] at hj10 ⊢
      omega
    · intro ms hms
      rcases List.mem_cons.1 hms with h | h
      · rw [h]; exact ⟨hnd1, hmk1, hcap1⟩
      · exact hprops ms h

/-- **A whole one-letter layer, as one machine run.** The frozen previous layer and a framed
sequence of per-declaration edge-mask stores go in; one serialized entry per declaration, in
declaration order, comes out on the store stack — in the **same representation** the run reads,
with the input invariant (`LayerDen`, `LayerOK`) re-established for the output, so another
application can read it with no sorting and no re-encoding. The previous layer is returned
untouched. -/
theorem layer_cont (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (stores : List (List (List Bool))) (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat)))
    (γ : Nat) (NB K SQ : Nat) (tl : List WSym) (w : WSt)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent)
    (hcan : ∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
      e.targets = Saturation.canon states e.targets)
    (hK : ∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K)
    (hSQ : (maskSeqSyms (states.map (fun q => edgeMasks states A q γ))).length ≤ SQ) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j + ((layerSyms stores).length + 3)
        ≤ layerBound states.length NB (layerSyms stores).length SQ K states.length ∧
      RunsTo wProgram j
        (wcfg .y0 w (wska [] [] [] []
          (layerSyms stores ++ WSym.esep
            :: (maskSeqSyms (states.map (fun q => edgeMasks states A q γ))
              ++ WSym.esep :: WSym.esep :: tl)) [] [] [] [] []))
        (wcfg .x2d w' (wska [] [] (layerSyms out) (layerSyms stores).reverse tl
          [] [] [] [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (fun q => ((Obligation.edgesFrom A q γ).flatMap fun e =>
        Obligation.joinAll states ent e.targets (Obligation.joinStart states)).dedup) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) := by
  -- park the frozen layer
  obtain ⟨w1, h1⟩ := scanSeq_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.y0)
    (cont := WLbl.d5) rfl (by decide) (layerSyms stores) (layerSyms_no_esep _)
    (maskSeqSyms (states.map (fun q => edgeMasks states A q γ)) ++ WSym.esep
      :: WSym.esep :: tl) w
    (wska [] [] [] [] (layerSyms stores ++ WSym.esep
      :: (maskSeqSyms (states.map (fun q => edgeMasks states A q γ))
        ++ WSym.esep :: WSym.esep :: tl)) [] [] [] [] []) rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h1
  -- one declaration at a time
  obtain ⟨j2, w2, out, hj2, h2, hsem, hprops⟩ :=
    layer_run states A stores ent γ NB K SQ hlenS hok hden states [] tl w1 hcan hK hSQ
      (by intro x hx; simp at hx)
  simp only [List.nil_append, List.reverse_nil] at h2
  have hlenOut : out.length = states.length := (List.Forall₂.length_eq hsem).symm
  have hok' : LayerOK states out (2 ^ states.length) := by
    intro ms hms
    obtain ⟨hnd, hmk, hcap⟩ := hprops ms hms
    exact ⟨hmk, hcap⟩
  have hsize : (layerSyms out).length
      ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) := by
    have hw : ∀ ms ∈ out, ms.length ≤ 2 ^ states.length ∧ ∀ b ∈ ms, b.length ≤ states.length := by
      intro ms hms
      obtain ⟨_, hmk, hcap⟩ := hprops ms hms
      refine ⟨hcap, ?_⟩
      intro b hb
      obtain ⟨T, hT⟩ := hmk b hb
      rw [hT, maskFor_length]
    have h := layerSyms_length_le states.length (2 ^ states.length) out hw
    rw [hlenOut] at h
    exact h
  refine ⟨_, _, out, ?_, RunsTo.trans h1 h2, hlenOut, ?_, hok',
    (fun ms hms => (hprops ms hms).1), hsize⟩
  · simp only [List.length_nil, Nat.zero_add] at hj2
    simp only [layerBound]
    omega
  · rw [LayerDen]
    refine List.Forall₂.imp ?_ hsem
    intro q ms h T
    rw [List.mem_dedup, List.mem_flatMap]
    exact (h T).symm

/-- **A whole one-letter layer, as one machine run.** The same run as `layer_cont`, with nothing
below the layer in the frame: the look finds no word being read, the frozen layer goes back and
the machine halts. -/
theorem layer_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (stores : List (List (List Bool))) (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat)))
    (γ : Nat) (NB K SQ : Nat) (tl : List WSym) (w : WSt)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent)
    (hcan : ∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
      e.targets = Saturation.canon states e.targets)
    (hK : ∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K)
    (hSQ : (maskSeqSyms (states.map (fun q => edgeMasks states A q γ))).length ≤ SQ)
    (htl : ∀ x ∈ tl.head?, x ≠ WSym.wmark) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ layerBound states.length NB (layerSyms stores).length SQ K states.length ∧
      RunsTo wProgram j
        (wcfg .y0 w (wska [] [] [] []
          (layerSyms stores ++ WSym.esep
            :: (maskSeqSyms (states.map (fun q => edgeMasks states A q γ))
              ++ WSym.esep :: WSym.esep :: tl)) [] [] [] [] []))
        (whlt w' (wska [] [] (layerSyms out) [] (layerSyms stores ++ tl) [] [] [] [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (fun q => ((Obligation.edgesFrom A q γ).flatMap fun e =>
        Obligation.joinAll states ent e.targets (Obligation.joinStart states)).dedup) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) := by
  obtain ⟨j, w1, out, hj, h, hlenOut, hsem, hok', hnd, hsize⟩ :=
    layer_cont states A stores ent γ NB K SQ tl w hlenS hok hden hcan hK hSQ
  -- the look: nothing below the layer, so the frozen one goes back and the machine halts
  obtain ⟨w2, h2⟩ : ∃ (w2 : WSt), RunsTo wProgram 1
      (wcfg .x2d w1 (wska [] [] (layerSyms out) (layerSyms stores).reverse tl [] [] [] [] []))
      (wcfg .x2 w2 (wska [] [] (layerSyms out) (layerSyms stores).reverse tl
        [] [] [] [] [])) := by
    cases tl with
    | nil =>
      exact ⟨_, RunsTo.one (step_x2d_nil w1
        (wska [] [] (layerSyms out) (layerSyms stores).reverse [] [] [] [] [] []) rfl)⟩
    | cons x xs =>
      exact ⟨_, RunsTo.one (step_x2d_other w1
        (wska [] [] (layerSyms out) (layerSyms stores).reverse (x :: xs) [] [] [] [] [])
        x (htl x (by simp)) xs rfl)⟩
  have h3 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.x2)
    (cont := WLbl.x3) (upd := fun w => { w with sym := none }) rfl (by decide)
    (layerSyms stores).reverse w2
    (wska [] [] (layerSyms out) (layerSyms stores).reverse tl [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h3
  have h4 := step_x3 { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] (layerSyms out) [] (layerSyms stores ++ tl) [] [] [] [] [])
  refine ⟨_, _, out, ?_,
    RunsTo.trans (RunsTo.trans (RunsTo.trans h h2) h3) (RunsTo.one h4), hlenOut, hsem, hok',
    hnd, hsize⟩
  omega

/-- **The fold's membership depends on the entry assignment only through *its* membership.** Two
assignments with the same members at every state fold to the same alternatives — which is what
lets one letter's output layer stand for the table the next letter's run is stated against. -/
theorem joinAll_fun_congr (states : List (Nat ⊕ Nat))
    (f g : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (ks : List (Nat ⊕ Nat))
    (hfg : ∀ q ∈ ks, ∀ T, T ∈ f q ↔ T ∈ g q)
    (acc : List (List (Nat ⊕ Nat))) (T : List (Nat ⊕ Nat)) :
    T ∈ Obligation.joinAll states f ks acc ↔ T ∈ Obligation.joinAll states g ks acc := by
  have hall : ∀ (ls : List (Nat ⊕ Nat)), (∀ q ∈ ls, ∀ T, T ∈ f q ↔ T ∈ g q) →
      List.Forall₂ (fun q l => ∀ T, T ∈ f q ↔ T ∈ l) ls (ls.map g) := by
    intro ls
    induction ls with
    | nil => intro _; exact List.Forall₂.nil
    | cons k ls ih =>
      intro h
      exact List.Forall₂.cons (h k (List.mem_cons_self ..))
        (ih fun q hq => h q (List.mem_cons_of_mem k hq))
  have h := joinAll_mem_congr states f ks (ks.map g) (hall ks hfg) acc acc
    (fun _ => Iff.rfl) T
  rw [joinAll_map] at h
  exact h

/-- A layer's denotation only depends on the entry assignment through its **membership**, so the
output's invariant transfers to any assignment with the same members at the declared states. -/
theorem layerDen_congr (states : List (Nat ⊕ Nat))
    (f g : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) :
    ∀ (qs : List (Nat ⊕ Nat)) (out : List (List (List Bool))),
      (∀ q ∈ qs, ∀ T, T ∈ f q ↔ T ∈ g q) →
      List.Forall₂ (fun q ms => ∀ T, T ∈ f q ↔ ∃ b ∈ ms, T = maskOf states b) qs out →
      List.Forall₂ (fun q ms => ∀ T, T ∈ g q ↔ ∃ b ∈ ms, T = maskOf states b) qs out := by
  intro qs out hfg hall
  induction hall with
  | nil => exact List.Forall₂.nil
  | cons hq hrest ih =>
    rename_i q ms qs' out'
    refine List.Forall₂.cons ?_ (ih (fun p hp => hfg p (List.mem_cons_of_mem q hp)))
    intro T
    rw [← hfg q (List.mem_cons_self ..) T]
    exact hq T

/-- And against `Obligation.layer` itself: the entry the machine emits for each declaration has
exactly the members that layer's table gives it. -/
theorem layer_table (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (tab : Obligation.Table (Nat ⊕ Nat)) (γ : Nat) (NB K SQ : Nat) (tl : List WSym) (w : WSt)
    (hcanon : ∀ p, ∀ T ∈ Obligation.tableLookup tab p, T = Saturation.canon states T)
    (hNB : ∀ p, (Obligation.tableLookup tab p).length ≤ NB)
    (hcan : ∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
      e.targets = Saturation.canon states e.targets)
    (hK : ∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K)
    (hSQ : (maskSeqSyms (states.map (fun q => edgeMasks states A q γ))).length ≤ SQ)
    (htl : ∀ x ∈ tl.head?, x ≠ WSym.wmark) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ layerBound states.length NB (layerSyms (layerStores states tab)).length SQ K
            states.length ∧
      RunsTo wProgram j
        (wcfg .y0 w (wska [] [] [] []
          (layerSyms (layerStores states tab) ++ WSym.esep
            :: (maskSeqSyms (states.map (fun q => edgeMasks states A q γ))
              ++ WSym.esep :: WSym.esep :: tl)) [] [] [] [] []))
        (whlt w' (wska [] [] (layerSyms out) []
          (layerSyms (layerStores states tab) ++ tl) [] [] [] [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (Obligation.tableLookup (Obligation.layer states A tab γ)) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) := by
  obtain ⟨j, w', out, hj, hrun, hlenOut, hden, hok, hnd, hsize⟩ :=
    layer_machine states A (layerStores states tab) (Obligation.tableLookup tab) γ NB K SQ tl w
      (by rw [layerStores, List.length_map]) (layerStores_ok states tab NB hNB)
      (layerStores_den states tab hcanon) hcan hK hSQ htl
  refine ⟨j, w', out, hj, hrun, hlenOut, ?_, hok, hnd, hsize⟩
  rw [LayerDen] at hden ⊢
  refine layerDen_congr states _ _ states out ?_ hden
  intro q hq T
  rw [layer_entry_eq states A tab γ q hq, List.mem_dedup]

end Silmaril.Proofs.Computability.Pds.Store
