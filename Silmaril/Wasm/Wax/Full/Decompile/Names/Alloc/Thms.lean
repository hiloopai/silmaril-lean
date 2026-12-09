module

public import Silmaril.Wasm.Wax.Full.Decompile.Names.Alloc.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Names.Alloc

public section

/-! # What identifier allocation guarantees

For every policy, `assign` gives one name per index. The names are valid identifiers, are
neither reserved words nor avoided names, and are pairwise distinct, so `indexOf?`
recovers each index from its name. A candidate that is free when its turn comes is kept
exactly. Labels get the same guarantees against their enclosing labels, so a branch depth
is recovered from a label name. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Names

open Proofs.Wasm.Wax.Full.Decompile.Names.Alloc in
/-- The ASCII Wax identifiers form a policy. -/
def Policy.ascii : Policy where
  valid s := asciiValidChars s.toList
  valid_suffix := asciiValid_suffix

/-! ## Freshening -/

/-- `freshen` always finds a name that is not taken. -/
theorem freshen_not_mem (c : String) (taken : List String) : freshen c taken ∉ taken :=
  Proofs.Wasm.Wax.Full.Decompile.Names.Alloc.freshen_not_mem c taken

/-- A free candidate is kept. -/
theorem freshen_eq_of_not_mem {c : String} {taken : List String} (h : c ∉ taken) :
    freshen c taken = c :=
  Proofs.Wasm.Wax.Full.Decompile.Names.Alloc.freshen_eq_of_not_mem h

/-- Freshening keeps a name valid. -/
theorem freshen_valid (P : Policy) {c : String} (taken : List String) (h : P.valid c = true) :
    P.valid (freshen c taken) = true :=
  Proofs.Wasm.Wax.Full.Decompile.Names.Alloc.freshen_valid P taken h

/-! ## One index space -/

/-- One name per index. -/
theorem length_assign (P : Policy) (k : Kind) (avoid : List String) (d : String)
    (reqs : List Request) : (assign P k avoid d reqs).length = reqs.length := by
  simp [assign, Proofs.Wasm.Wax.Full.Decompile.Names.Alloc.length_allocate]

/-- The names are pairwise distinct. -/
theorem assign_nodup (P : Policy) (k : Kind) (avoid : List String) (d : String)
    (reqs : List Request) : (assign P k avoid d reqs).Nodup :=
  Proofs.Wasm.Wax.Full.Decompile.Names.Alloc.assign_nodup P k avoid d reqs

/-- No name is reserved or avoided. -/
theorem assign_fresh (P : Policy) (k : Kind) (avoid : List String) (d : String)
    (reqs : List Request) : ∀ n ∈ assign P k avoid d reqs, n ∉ k.reserved ∧ n ∉ avoid :=
  Proofs.Wasm.Wax.Full.Decompile.Names.Alloc.assign_fresh P k avoid d reqs

/-- With a valid default, every name is valid. -/
theorem assign_valid (P : Policy) (k : Kind) (avoid : List String) {d : String}
    (hd : P.valid d = true) (reqs : List Request) :
    ∀ n ∈ assign P k avoid d reqs, P.valid n = true :=
  Proofs.Wasm.Wax.Full.Decompile.Names.Alloc.assign_valid P k avoid hd reqs

/-- Index recovery: the name of index `i` stands for `i`. -/
theorem indexOf?_assign (P : Policy) (k : Kind) (avoid : List String) (d : String)
    (reqs : List Request) (i : Nat) (hi : i < (assign P k avoid d reqs).length) :
    indexOf? (assign P k avoid d reqs) (assign P k avoid d reqs)[i] = some i :=
  Proofs.Wasm.Wax.Full.Decompile.Names.Alloc.indexOf?_getElem (assign_nodup ..) i hi

/-- `indexOf?` only answers with the index that has the name. -/
theorem getElem?_of_indexOf? {names : List String} {s : String} {i : Nat}
    (h : indexOf? names s = some i) : names[i]? = some s :=
  Proofs.Wasm.Wax.Full.Decompile.Names.Alloc.getElem?_of_indexOf? h

/-- A candidate that is free when its turn comes (not reserved, not avoided, and not given
to an earlier index) is kept exactly. -/
theorem assign_getElem_of_fresh (P : Policy) (k : Kind) (avoid : List String) (d : String)
    (reqs : List Request) (i : Nat) (hi : i < reqs.length)
    (hfree : candidate P k d reqs[i] ∉
      k.reserved ++ avoid ++ (assign P k avoid d reqs).take i) :
    (assign P k avoid d reqs)[i]'(by rw [length_assign]; exact hi) =
      candidate P k d reqs[i] := by
  have := Proofs.Wasm.Wax.Full.Decompile.Names.Alloc.allocate_getElem_of_fresh
    (k.reserved ++ avoid) (reqs.map (candidate P k d)) i (by simpa using hi) (by simpa [assign] using hfree)
  simpa [assign] using this

/-! ## Labels -/

/-- A new label differs from every enclosing label. -/
theorem push_fresh (P : Policy) (st : LabelStack) (src : Option String) :
    (st.push P src).1 ∉ st :=
  Proofs.Wasm.Wax.Full.Decompile.Names.Alloc.push_fresh P st src

/-- Label stacks built by `push` have distinct names. -/
theorem push_nodup (P : Policy) {st : LabelStack} (h : st.Nodup) (src : Option String) :
    (st.push P src).2.Nodup :=
  Proofs.Wasm.Wax.Full.Decompile.Names.Alloc.push_nodup P h src

/-- With `l` valid, every label is valid. -/
theorem push_valid (P : Policy) (hl : P.valid "l" = true) (st : LabelStack)
    (src : Option String) : P.valid (st.push P src).1 = true :=
  Proofs.Wasm.Wax.Full.Decompile.Names.Alloc.push_valid P hl st src

/-- Branch-depth recovery: in a stack of distinct labels, label `d` stands for depth `d`. -/
theorem depth?_getElem {st : LabelStack} (h : st.Nodup) (d : Nat) (hd : d < st.length) :
    st.depth? st[d] = some d :=
  Proofs.Wasm.Wax.Full.Decompile.Names.Alloc.indexOf?_getElem h d hd

end Silmaril.Wasm.Wax.Full.Decompile.Names
