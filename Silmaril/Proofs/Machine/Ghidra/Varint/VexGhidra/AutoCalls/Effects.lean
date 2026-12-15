module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Base

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
open Vex AutoVP.PCode
variable (l : Codec.Layout) (ts ks : List Nat)

theorem pushResult {k : Code} (ih : Works l ts ks k) {f h : Frame} {t e x vs}
    (ht : TempRep (k.length+1) f t e) (hx : StackRep (k.length+1) f x vs)
    (keep : Keeps (k.length+1) f h) {w v : Nat}
    (rep : Rep k.length h (AutoCalls.slot k w) (w,v)) :
    AutoCalls.walk l ks (AutoCalls.allocate ts k t ([AutoCalls.slot k w] :: x)) h =
      run l ts ks k h.guest e h.caller ([(w,v)] :: vs) :=
  ih _ _ _ _ _ (ht.keep keep) (.cons (.cons rep .nil) (hx.keep keep))

private theorem readCheck (g : Guest) (o w : Nat) :
    match Guest.read {} o w, g.read o w with
    | .error a, .error b => a = b
    | .ok _, .ok _ => w ≠ 1
    | _,_ => False := by grind [Guest.read]

private theorem writeCheck (g : Guest) (o w v : Nat) :
    match Guest.write {} o w 0, g.write o w v with
    | .error a, .error b => a = b
    | .ok _, .ok _ => True
    | _,_ => False := by grind [Guest.write]

theorem readCase (k : Code) (ih : Works l ts ks k) (o w : Nat) :
    Works l ts ks (.inl (.read o w)::k) := by
  intro f t e x vs ht hv
  have chk := readCheck f.guest o w
  simp only [AutoCalls.allocate,run]
  cases h₁ : Guest.read {} o w <;> cases h₂ : f.guest.read o w <;> simp only [h₁,h₂] at chk
  · rw [trap_walk,chk]; rfl
  · rename_i v
    rw [AutoCalls.walk]
    simp [AutoVP.PCode.step,emit,reg,Frame.read,h₂,bind,Except.bind,pure,Except.pure]
    exact pushResult l ts ks ih ht hv (set_keeps f k v)
      (set_rep f k w v (fun h => (chk h).elim))

theorem writeCase (k : Code) (ih : Works l ts ks k) (o : Nat) :
    Works l ts ks (.inl (.write o)::k) := by
  intro f t e x vs ht hv
  rcases hv with _ | ⟨_ | ⟨a, _ | _⟩, rest⟩ <;> simp only [AutoCalls.allocate,run,trap_walk]
  rename_i node val
  have chk := writeCheck f.guest o val.1 val.2
  rw [a.bits]
  cases h₁ : Guest.write {} o val.1 0 <;> cases h₂ : f.guest.write o val.1 val.2 <;>
    simp only [h₁,h₂] at chk
  · rw [trap_walk,chk]; rfl
  · rename_i g
    rw [AutoCalls.walk]
    simp [AutoVP.PCode.step,emit,reg,a.read,arithmetic,Frame.write,h₂,
      bind,Except.bind,pure,Except.pure]
    exact ih {f with guest := g} _ _ _ _ (ht.keep (fun _ _ => rfl))
      (StackRep.keep rest (fun _ _ => rfl))

theorem ripCase (k : Code) (ih : Works l ts ks k) (pc : Nat) :
    Works l ts ks (.inl (.rip pc)::k) := by
  intro f t e x vs ht hv
  simp only [AutoCalls.allocate,run,AutoCalls.walk]
  exact ih {f with guest := {f.guest with rip := pc}} _ _ _ _
    (ht.keep (fun _ _ => rfl)) (hv.keep (fun _ _ => rfl))

theorem loadCase (k : Code) (ih : Works l ts ks k) : Works l ts ks (.inl .load::k) := by
  intro f t e x vs ht hv
  rcases hv with _ | ⟨_ | ⟨a, _ | _⟩, rest⟩ <;> simp only [AutoCalls.allocate,run,trap_walk]
  rename_i node val
  rw [AutoCalls.walk]
  simp [AutoVP.PCode.step,emit,a.read,bind,Except.bind]
  cases Codec.load l f.caller val.2 with
  | error => rfl
  | ok pair =>
    let h := { f with caller := pair.2 }
    exact pushResult l ts ks ih ht rest (set_keeps h k pair.1)
      (set_rep h k 8 pair.1 (by simp [BoolOK]))

theorem storeCase (k : Code) (ih : Works l ts ks k) : Works l ts ks (.inl .store::k) := by
  intro f t e x vs ht hv
  rcases hv with _ | ⟨_ | ⟨v, _ | _⟩, rest⟩ <;> try simp only [AutoCalls.allocate,run,trap_walk]
  rename_i node val
  rcases rest with _ | ⟨_ | ⟨a, _ | _⟩, rest⟩ <;> simp only [AutoCalls.allocate,run,trap_walk]
  rename_i addr p
  rw [v.bits]
  split
  · rw [AutoCalls.walk]
    simp [AutoVP.PCode.step,effect,a.read,v.read,v.bits,bind,Except.bind]
    cases Codec.store l f.caller p.2 (val.1 / 8) val.2 with
    | error => rfl
    | ok m =>
      exact ih {f with caller := m} _ _ _ _ (ht.keep (fun _ _ => rfl))
        (StackRep.keep rest (fun _ _ => rfl))
  · rw [trap_walk]; rfl

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
