// One participant of the per-file rollback protocol `FileStep` in
// Silmaril/Formats/Sqlite/Commit/Defs.lean, with index type `Unit` and every
// file participating. Scalar encoding of `FState Unit`:
//   done    : the volatile `done ()` flag
//   db      : `db ()`,      0 = old, 1 = torn, 2 = new
//   journal : `journal ()`, 0 = absent, 1 = hot, 2 = linked
module SqliteFileCommit {
  var done: bool
  var db: int
  var journal: int

  action init = all {
    done' = false,
    db' = 0,
    journal' = 0,
  }

  // FileStep.openJournal
  action openJournal = all {
    not(done),
    journal == 0,
    done' = done,
    db' = db,
    journal' = 1,
  }

  // FileStep.writeDb: any image other than old, only under a hot journal
  action writeDb = {
    nondet image = Set(1, 2).oneOf()
    all {
      not(done),
      journal == 1,
      done' = done,
      db' = image,
      journal' = journal,
    }
  }

  // FileStep.commit: invalidate the journal once the database is new
  action commit = all {
    not(done),
    journal == 1,
    db == 2,
    done' = true,
    db' = db,
    journal' = 0,
  }

  action step = any {
    openJournal,
    writeDb,
    commit,
  }
}
