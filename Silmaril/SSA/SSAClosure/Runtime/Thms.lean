module

public import Silmaril.SSA.SSAClosure.Runtime.Defs
import Silmaril.Proofs.SSA.SSAClosure.Runtime

/-! # Typed runtime representation and transfer -/

public section

namespace SSA.Closure

open Datum Schema

variable {M : Schema} {G : M.Ground → Type}

theorem Datum.load_store (A : M.T) (x : V G A) : (store A x).load = x :=
  Proofs.load_store A x

theorem Datum.store_load {A : M.T} (x : Datum M G A) : store A x.load = x :=
  Proofs.store_load x

theorem decode_encode (c : Call M G) : decode c.encode = c :=
  Proofs.decode_encode c

theorem encode_decode (p : V G (M.packet M.sites)) : (decode p).encode = p :=
  Proofs.encode_decode p

/-- Every first-order packet corresponds to exactly one typed source transfer. -/
@[expose] def transfers : Call M G ≃ V G (M.packet M.sites) :=
  ⟨Call.encode, decode, decode_encode, encode_decode⟩

variable (I : Runtime M)

theorem Runtime.locals_pack (E : Ctx M.sig) (v : I.ctx E) : I.locals E (I.pack E v) = v := by
  induction E with
  | nil => rfl
  | cons _ _ ih => exact Prod.ext (ih _) rfl

theorem Runtime.pack_locals (E : Ctx M.sig) (v : I.val (frame E)) : I.pack E (I.locals E v) = v := by
  induction E with
  | nil => rfl
  | cons _ _ ih => exact Prod.ext (ih _) rfl

theorem Runtime.thaw_freeze {k : M.Kind} (f : I.Binding k) : I.thaw (I.freeze f) = f := by
  obtain ⟨E, i, γ⟩ := f
  rw [Runtime.freeze, Runtime.thaw, Datum.load_store, I.locals_pack]

theorem Runtime.freeze_thaw {k : M.Kind} (f : Datum M I.ground (M.code k)) :
    I.freeze (I.thaw f) = f := by
  cases f
  rw [Runtime.thaw, Runtime.freeze, I.pack_locals, Datum.store_load]

/-- All values of a first-class label type are represented exactly by a
code position of that class and the typed tuple saved there. -/
@[expose] def Runtime.closures (k : M.Kind) : I.Binding k ≃ I.val (M.code k) :=
  ⟨I.freeze, I.thaw, I.thaw_freeze, I.freeze_thaw⟩

theorem Runtime.request_eq {k : M.Kind} (f : I.val (M.code k)) (a : I.val (M.arg k)) :
    I.pop (.request k) (f, a) = (resume f a).encode := by cases f; rfl

/-- No restriction on the types in E. They can include the class k itself. -/
theorem Runtime.request_save {k : M.Kind} {E : Ctx M.sig} (i : M.Site k E)
    (e : I.val (frame E)) (a : I.val (M.arg k)) :
    decode (I.pop (.request k) (I.pop (.save i) e, a)) = .enter i e a := by
  rw [I.request_eq, decode_encode]
  exact congrArg (fun v => Call.enter i v a) (Datum.load_store _ e)

end SSA.Closure
