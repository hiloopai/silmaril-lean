--------------------------- MODULE SqliteFileCommit ---------------------------

EXTENDS Integers, Sequences, FiniteSets, TLC, Apalache, Variants

VARIABLE
  (*
    @type: Bool;
  *)
  done

VARIABLE
  (*
    @type: Int;
  *)
  db

VARIABLE
  (*
    @type: Int;
  *)
  journal

(*
  @type: (() => Bool);
*)
init == done = FALSE /\ db = 0 /\ journal = 0

(*
  @type: (() => Bool);
*)
openJournal == ~done/\ journal = 0/\ done' := done/\ db' := db/\ journal' := 1

(*
  @type: (() => Bool);
*)
writeDb ==
  \E image \in { 1, 2 }:
    ~done
      /\ journal = 1
      /\ done' := done
      /\ db' := image
      /\ journal' := journal

(*
  @type: (() => Bool);
*)
commit ==
  ~done
    /\ journal = 1
    /\ db = 2
    /\ done' := TRUE
    /\ db' := db
    /\ journal' := 0

(*
  @type: (() => Bool);
*)
step == openJournal \/ writeDb \/ commit

(*
  @type: (() => Bool);
*)
q_init == init

(*
  @type: (() => Bool);
*)
q_step == step

================================================================================
