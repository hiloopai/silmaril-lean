use std::{fs, path::Path, process::Command};

use covalence_cas_memory::MemoryCas;
use covalence_cas_trait::Cas;
use covalence_git_import::Index;
use covalence_git_object::to_hex;
use wiki_cli::source::{checkout, import_commit};

fn git(dir: &Path, args: &[&str]) -> String {
    let output = Command::new("git")
        .arg("-C")
        .arg(dir)
        .args(args)
        .env("GIT_AUTHOR_NAME", "t")
        .env("GIT_AUTHOR_EMAIL", "t@invalid")
        .env("GIT_COMMITTER_NAME", "t")
        .env("GIT_COMMITTER_EMAIL", "t@invalid")
        .env("GIT_AUTHOR_DATE", "2026-11-22T00:00:00Z")
        .env("GIT_COMMITTER_DATE", "2026-11-22T00:00:00Z")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap().trim().to_owned()
}

#[test]
fn imports_one_commit_and_checks_it_out_from_the_store() {
    let tmp = tempfile::tempdir().unwrap();
    let repo = tmp.path().join("repo");
    fs::create_dir(&repo).unwrap();
    git(&repo, &["init", "-q", "-b", "main"]);
    fs::create_dir(repo.join("Wiki")).unwrap();
    fs::write(repo.join("Wiki.lean"), "import Wiki.Order\n").unwrap();
    fs::write(repo.join("Wiki/Order.lean"), "axiom α : Type\n").unwrap();
    git(&repo, &["add", "."]);
    git(&repo, &["commit", "-q", "-m", "v1"]);
    let first = git(&repo, &["rev-parse", "HEAD"]);
    fs::write(repo.join("Wiki/Order.lean"), "axiom β : Type\n").unwrap();
    git(&repo, &["commit", "-qam", "v2"]);

    let cas = MemoryCas::default().into_dyn();
    let (import, index) = import_commit(cas.clone(), &repo, &first).unwrap();
    assert_eq!(to_hex(&import.commit), first);
    assert_eq!(
        to_hex(&import.tree),
        git(&repo, &["rev-parse", &format!("{first}^{{tree}}")])
    );
    // commit + root tree + Wiki tree + two blobs: the second commit's objects are not imported.
    assert_eq!(import.objects, 5);

    // A reopened index over the same store reads the same objects by exact Git ID.
    let reopened = Index::open(cas, import.format, import.index_root);
    let out = tmp.path().join("out");
    assert_eq!(checkout(&reopened, import.tree, &out).unwrap(), 2);
    assert_eq!(
        fs::read_to_string(out.join("Wiki/Order.lean")).unwrap(),
        "axiom α : Type\n"
    );
    drop(index);
}
