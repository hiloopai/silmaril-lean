use std::{
    collections::BTreeMap,
    fs,
    io::{BufRead, BufReader, Read, Write},
    net::{TcpListener, TcpStream},
    path::{Path, PathBuf},
    process::Command,
};

fn tool(args: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_silmaril-project"))
        .arg("cas")
        .args(args)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{args:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

fn fixture() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/project/ok")
}

type Link = covalence_lib_cid::Cid<covalence_lib_cid::Bdasl>;
type Record = std::collections::BTreeMap<String, covalence_lib_dasl::Value>;

fn block_path(blocks: &Path, cid: Link) -> PathBuf {
    let digest = data_encoding::BASE32_NOPAD
        .encode(cid.digest())
        .to_ascii_lowercase();
    blocks.join("blake3").join(digest).join("bytes")
}

fn read_record(blocks: &Path, cid: Link) -> Record {
    use covalence_lib_dasl::Value;
    let Value::Map(record) = Value::decode(&fs::read(block_path(blocks, cid)).unwrap()).unwrap()
    else {
        panic!("expected record map")
    };
    record
}

fn write_record(blocks: &Path, record: Record) -> Link {
    use covalence_lib_cid::{Codec, HashFn};
    use covalence_lib_dasl::{DecodeProfile, Value};
    let bytes = Value::Map(record)
        .encode_with_profile(DecodeProfile::Bdasl)
        .unwrap();
    let cid = Link::of(Codec::Drisl, HashFn::Blake3, &bytes);
    let path = block_path(blocks, cid);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, bytes).unwrap();
    cid
}

fn link(value: &covalence_lib_dasl::Value) -> Link {
    let covalence_lib_dasl::Value::Link(cid) = value else {
        panic!("expected link")
    };
    *cid
}

/// The projection of a snapshot in a `dir:` store, and its site record.
fn site_record(blocks: &Path, snapshot: &str) -> (Record, Link, Record) {
    let projection = read_record(
        blocks,
        link(&read_record(blocks, snapshot.parse().unwrap())["projection"]),
    );
    let site = link(&projection["site"]);
    let record = read_record(blocks, site);
    (projection, site, record)
}

fn golden_vector(kind: &str) -> serde_json::Value {
    let golden: serde_json::Value = serde_json::from_str(include_str!(
        "../../../docs/schemas/silmaril-cas-golden-vectors.v1.json"
    ))
    .unwrap();
    golden["vectors"]
        .as_array()
        .unwrap()
        .iter()
        .find(|vector| vector["kind"] == kind)
        .unwrap()
        .clone()
}

struct Request {
    method: String,
    route: String,
    headers: BTreeMap<String, String>,
    body: Vec<u8>,
}

fn request(stream: &mut TcpStream) -> Request {
    let mut reader = BufReader::new(stream);
    let mut line = String::new();
    reader.read_line(&mut line).unwrap();
    let mut start = line.split_whitespace();
    let method = start.next().unwrap().to_owned();
    let route = start.next().unwrap().to_owned();
    let mut headers = BTreeMap::new();
    loop {
        line.clear();
        assert_ne!(reader.read_line(&mut line).unwrap(), 0);
        if line == "\r\n" {
            break;
        }
        let (key, value) = line.split_once(':').unwrap();
        headers.insert(key.to_ascii_lowercase(), value.trim().to_owned());
    }
    let length = headers
        .get("content-length")
        .map_or(0, |x| x.parse().unwrap());
    let mut body = vec![0; length];
    reader.read_exact(&mut body).unwrap();
    Request {
        method,
        route,
        headers,
        body,
    }
}

#[test]
fn dump_projection_car_and_materialization() {
    let fixture = fixture();
    let temp = tempfile::tempdir().unwrap();
    let store = format!("car:{}", temp.path().join("snapshot.car").display());
    let snapshot = tool(&[
        "pack",
        "--dir",
        fixture.to_str().unwrap(),
        "--no-source-tree",
        "--dump",
        "dump.json",
        "--store",
        &store,
    ]);
    let snapshot = snapshot.trim();
    let golden = golden_vector("project_ok_snapshot");
    assert_eq!(snapshot, golden["drisl_cid"]);
    assert!(tool(&["verify", snapshot, "--store", &store]).contains(" blocks "));
    let mut car = covalence_cas_car::CarV2Reader::open(
        fs::File::open(temp.path().join("snapshot.car")).unwrap(),
        &Default::default(),
    )
    .unwrap();
    use covalence_lib_dasl::Value;
    let bytes = car.get_block(&snapshot.parse().unwrap()).unwrap().unwrap();
    assert_eq!(data_encoding::HEXLOWER.encode(&bytes), golden["cbor_hex"]);
    let Value::Map(root) = Value::decode(&bytes).unwrap() else {
        panic!("expected snapshot map")
    };
    let Value::Link(projection) = root["projection"] else {
        panic!("expected projection link")
    };
    let bytes = car.get_block(&projection.into()).unwrap().unwrap();
    let golden = golden_vector("project_ok_projection");
    assert_eq!(projection.to_string(), golden["drisl_cid"]);
    assert_eq!(data_encoding::HEXLOWER.encode(&bytes), golden["cbor_hex"]);
    let inspect = tool(&["inspect", snapshot, "--store", &store]);
    assert!(inspect.contains("object_index"));
    for verified in [false, true] {
        let mut args = vec![
            "sqlite-query",
            snapshot,
            "--store",
            &store,
            "--sql",
            "SELECT count(*) FROM problems",
        ];
        if verified {
            args.push("--verified-ranges");
        }
        let count = tool(&args).trim().parse::<usize>().unwrap();
        assert!(count > 5);
    }
    let dir = format!("dir:{}", temp.path().join("blocks").display());
    tool(&["fetch", snapshot, "--store", &store, "--to", &dir]);
    assert!(tool(&["diff", snapshot, snapshot, "--store", &dir]).is_empty());
    let restored = temp.path().join("restored");
    tool(&[
        "materialize",
        snapshot,
        "--store",
        &dir,
        "--out",
        restored.to_str().unwrap(),
    ]);
    for (original, restored_path) in [
        ("silmaril.toml", "silmaril.toml"),
        ("silmaril/artifacts.toml", "silmaril/artifacts.toml"),
        ("dump.json", ".lake/silmaril/dump.json"),
        ("project.sql", ".lake/silmaril/project.sql"),
        ("dep/silmaril.toml", "dep/silmaril.toml"),
        ("dep/data/hello.json", "dep/data/hello.json"),
    ] {
        assert_eq!(
            fs::read(fixture.join(original)).unwrap(),
            fs::read(restored.join(restored_path)).unwrap()
        );
    }
}

#[test]
fn repository_source_snapshot_is_deterministic() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let temp = tempfile::tempdir().unwrap();
    let first = format!("redb:{}", temp.path().join("one.redb").display());
    let second = format!("dir:{}", temp.path().join("two").display());
    let pack = |store: &str| tool(&["pack", "--dir", root.to_str().unwrap(), "--store", store]);
    let snapshot = pack(&first);
    assert_eq!(snapshot, pack(&second));
    tool(&["verify", snapshot.trim(), "--store", &second]);
    let inspect = tool(&["inspect", snapshot.trim(), "--store", &second]);
    let registry = fs::read_to_string(root.join("silmaril/artifacts.toml")).unwrap();
    let count = registry
        .lines()
        .filter(|line| *line == "[[artifact]]")
        .count();
    assert!(count >= 39);
    let inspect: String = inspect.chars().filter(|c| !c.is_whitespace()).collect();
    assert!(inspect.contains(&format!("\"artifact_count\":Integer({count},)")));
}

#[test]
fn xorb_round_trip_omits_whole_raw_blob() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("project");
    fs::create_dir_all(root.join("silmaril")).unwrap();
    fs::write(
        root.join("silmaril.toml"),
        format!(
            "schema = 'silmaril.project.v0.1'\nsid = '{}'\nname = 'xorb-test'\n",
            "1".repeat(64)
        ),
    )
    .unwrap();
    fs::write(root.join("lakefile.toml"), "name = 'xorb-test'\n").unwrap();
    let bytes: Vec<_> = (0..=255u8).cycle().take(300_000).collect();
    fs::write(root.join("blob.bin"), &bytes).unwrap();
    fs::write(
        root.join("silmaril/artifacts.toml"),
        "schema = 'silmaril.artifacts.v0.2'\n[[artifact]]\npaths = ['blob.bin']\n",
    )
    .unwrap();
    assert!(
        Command::new(env!("CARGO_BIN_EXE_silmaril-project"))
            .args(["lock", "--dir", root.to_str().unwrap()])
            .output()
            .unwrap()
            .status
            .success()
    );
    let directory = temp.path().join("blocks");
    let store = format!("dir:{}", directory.display());
    let snapshot = tool(&[
        "pack",
        "--dir",
        root.to_str().unwrap(),
        "--store",
        &store,
        "--xorb-threshold",
        "4096",
    ]);
    let digest = data_encoding::BASE32_NOPAD
        .encode(blake3::hash(&bytes).as_bytes())
        .to_ascii_lowercase();
    assert!(!directory.join("blake3").join(digest).join("bytes").exists());
    let restored = temp.path().join("restored");
    tool(&[
        "materialize",
        snapshot.trim(),
        "--store",
        &store,
        "--out",
        restored.to_str().unwrap(),
    ]);
    assert_eq!(fs::read(restored.join("blob.bin")).unwrap(), bytes);
}

#[test]
fn hosted_blocks_refs_and_public_sqlite_ranges() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    let temp = tempfile::tempdir().unwrap();
    let store = format!("dir:{}", temp.path().join("blocks").display());
    let local = fixture();
    let site = temp.path().join("site");
    fs::create_dir(&site).unwrap();
    fs::write(site.join("index.html"), b"hosted Explorer").unwrap();
    let snapshot = tool(&[
        "pack",
        "--dir",
        local.to_str().unwrap(),
        "--dump",
        "dump.json",
        "--explorer-dir",
        site.to_str().unwrap(),
        "--store",
        &store,
    ]);
    let snapshot = snapshot.trim();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let base = format!("http://{}", listener.local_addr().unwrap());
    let ranges = std::sync::Arc::new(AtomicUsize::new(0));
    let served_ranges = ranges.clone();
    let server = std::thread::spawn(move || {
        let mut blocks = BTreeMap::<String, Vec<u8>>::new();
        let mut refs = BTreeMap::<String, (u64, Vec<u8>)>::new();
        let mut archive = Vec::new();
        let mut blobs = BTreeMap::<String, Vec<u8>>::new();
        for stream in listener.incoming() {
            let mut stream = stream.unwrap();
            let Request {
                method,
                route,
                headers,
                body: input,
            } = request(&mut stream);
            if route == "/stop" {
                return;
            }
            let mut status = "200 OK";
            let mut bytes = &[][..];
            let mut content_range = String::new();
            if let Some(name) = route.strip_prefix("/collections/demo/refs/") {
                let (revision, reference) = refs.entry(name.to_owned()).or_default();
                if method == "GET" {
                    bytes = reference;
                } else {
                    assert_eq!(method, "PUT");
                    let doc: serde_json::Value = serde_json::from_slice(&input).unwrap();
                    let cid: covalence_lib_cid::Blake3 =
                        doc["cid"].as_str().unwrap().parse().unwrap();
                    let digest = data_encoding::BASE32_NOPAD
                        .encode(cid.digest())
                        .to_ascii_lowercase();
                    let conditional = if *revision == 0 {
                        headers
                            .get("if-none-match")
                            .is_some_and(|value| value == "*")
                    } else {
                        headers.get("if-match") == Some(&format!("\"{revision}\""))
                    };
                    if !conditional {
                        status = "412 Precondition Failed";
                    } else if !blocks.contains_key(&digest) {
                        status = "409 Conflict";
                    } else {
                        *revision += 1;
                        *reference = input;
                        status = "204 No Content";
                    }
                }
            } else if route == "/xorb/blobs" {
                assert_eq!(method, "POST");
                let cas = covalence_cas_memory::MemoryCas::default();
                let (_, cid) =
                    covalence_cas_xorb::put_large_blob_bytes(&cas, &input, &Default::default())
                        .unwrap();
                blobs.insert(cid.to_string(), input);
                status = "201 Created";
            } else if let Some(manifest) = route.strip_prefix("/xorb/blobs/") {
                if let Some(block) = blobs.get(manifest) {
                    bytes = block;
                    if let Some(range) = headers.get("range") {
                        let (start, end) = range
                            .strip_prefix("bytes=")
                            .unwrap()
                            .split_once('-')
                            .unwrap();
                        let start: usize = start.parse().unwrap();
                        let end: usize = end.parse().unwrap();
                        bytes = &block[start..=end];
                        status = "206 Partial Content";
                        content_range =
                            format!("Content-Range: bytes {start}-{end}/{}\r\n", block.len());
                        served_ranges.fetch_add(1, Ordering::Relaxed);
                    }
                } else {
                    status = "404 Not Found";
                }
            } else if route == "/car" {
                assert_eq!(method, "POST");
                assert_eq!(headers["content-type"], "application/vnd.ipld.car");
                let cas = covalence_cas_memory::MemoryCas::default();
                let report =
                    covalence_cas_car::import_car(&cas, input.as_slice(), &Default::default())
                        .unwrap();
                assert_eq!(report.version, 2);
                archive = input;
                status = "204 No Content";
            } else if route.starts_with("/car/") {
                assert_eq!(method, "GET");
                bytes = &archive;
            } else {
                let cid = route
                    .strip_prefix("/namespaces/demo/")
                    .or_else(|| route.strip_prefix("/collections/demo/blocks/"));
                let digest = if let Some(cid) = cid {
                    let cid: covalence_lib_cid::Blake3 = cid.parse().unwrap();
                    data_encoding::BASE32_NOPAD
                        .encode(cid.digest())
                        .to_ascii_lowercase()
                } else {
                    route
                        .strip_prefix("/blake3/")
                        .unwrap()
                        .strip_suffix("/bytes")
                        .unwrap()
                        .to_string()
                };
                if method == "PUT" {
                    let actual = data_encoding::BASE32_NOPAD
                        .encode(blake3::hash(&input).as_bytes())
                        .to_ascii_lowercase();
                    assert_eq!(digest, actual);
                    blocks.insert(digest, input);
                    status = "204 No Content";
                } else if let Some(block) = blocks.get(&digest) {
                    bytes = block;
                    if let Some(range) = headers.get("range") {
                        let (start, end) = range
                            .strip_prefix("bytes=")
                            .unwrap()
                            .split_once('-')
                            .unwrap();
                        let start: usize = start.parse().unwrap();
                        let end: usize = end.parse().unwrap();
                        bytes = &block[start..=end];
                        status = "206 Partial Content";
                        content_range =
                            format!("Content-Range: bytes {start}-{end}/{}\r\n", block.len());
                        served_ranges.fetch_add(1, Ordering::Relaxed);
                    }
                } else {
                    status = "404 Not Found";
                }
            }
            write!(stream, "HTTP/1.1 {status}\r\nContent-Length: {}\r\n{content_range}Connection: close\r\n\r\n", bytes.len()).unwrap();
            if method != "HEAD" {
                stream.write_all(bytes).unwrap();
            }
        }
    });
    let endpoint = format!("{base}/namespaces/demo");
    let ref_url = format!("{base}/collections/demo/refs/main");
    let publish = [
        "publish",
        snapshot,
        "--store",
        &store,
        "--endpoint",
        &endpoint,
        "--ref-url",
        &ref_url,
    ];
    tool(&publish);
    let mut update = publish.to_vec();
    update.extend(["--revision", "1"]);
    tool(&update);
    let stale = Command::new(env!("CARGO_BIN_EXE_silmaril-project"))
        .arg("cas")
        .args(&update)
        .output()
        .unwrap();
    assert!(!stale.status.success());
    assert!(String::from_utf8_lossy(&stale.stderr).contains("412"));
    let missing = covalence_lib_cid::Blake3::of(b"absent ref target").to_string();
    let body = serde_json::json!({"cid": missing}).to_string();
    let status = ureq::put(&ref_url)
        .header("If-Match", "\"2\"")
        .header("Content-Type", "application/json")
        .send(body.as_bytes())
        .unwrap_err();
    assert!(matches!(status, ureq::Error::StatusCode(409)));
    // The gateway follows its own ref. It names the site record and moves
    // independently of the project head.
    let blocks = temp.path().join("blocks");
    let site_ref = format!("{base}/collections/demo/refs/site");
    let read_ref = |url: &str| {
        let body = ureq::get(url)
            .call()
            .unwrap()
            .body_mut()
            .read_to_vec()
            .unwrap();
        let doc: serde_json::Value = serde_json::from_slice(&body).unwrap();
        let cid: covalence_lib_cid::Blake3 = doc["cid"].as_str().unwrap().parse().unwrap();
        cid.digest().to_vec()
    };
    let (_, site_cid, _) = site_record(&blocks, snapshot);
    let mut both = publish.to_vec();
    both.extend(["--revision", "2", "--site-ref-url", &site_ref]);
    assert!(tool(&both).contains(&format!("site {site_cid}")));
    assert_eq!(read_ref(&site_ref), site_cid.digest());
    assert_eq!(
        read_ref(&ref_url),
        snapshot.parse::<Link>().unwrap().digest()
    );
    let no_site = tool(&["pack", "--dir", local.to_str().unwrap(), "--store", &store]);
    let mut site_only = vec!["publish", no_site.trim(), "--store", &store];
    site_only.extend(["--endpoint", &endpoint, "--site-ref-url", &site_ref]);
    cas_reject(&site_only, "snapshot has no site record");
    let archive = format!("car:{}", temp.path().join("downloaded.car").display());
    let hosted = format!("hosted:{base}");
    tool(&[
        "publish",
        snapshot,
        "--store",
        &store,
        "--endpoint",
        &base,
        "--car-transport",
    ]);
    tool(&[
        "fetch",
        "--ref-url",
        &ref_url,
        "--store",
        &hosted,
        "--to",
        &archive,
        "--car-transport",
    ]);
    tool(&["verify", snapshot, "--store", &archive]);
    let public = format!("public:{base}");
    tool(&["verify", snapshot, "--store", &public]);
    let count = tool(&[
        "sqlite-query",
        snapshot,
        "--store",
        &public,
        "--verified-ranges",
        "--sql",
        "SELECT count(*) FROM problems",
    ]);
    assert!(count.trim().parse::<usize>().unwrap() > 5);
    assert!(ranges.load(Ordering::Relaxed) > 0);
    let xorb = tool(&[
        "pack",
        "--dir",
        local.to_str().unwrap(),
        "--dump",
        "dump.json",
        "--explorer-dir",
        site.to_str().unwrap(),
        "--store",
        &store,
        "--xorb-threshold",
        "4096",
    ]);
    let xorb = xorb.trim();
    tool(&[
        "publish",
        xorb,
        "--store",
        &store,
        "--endpoint",
        &endpoint,
        "--xorb-endpoint",
        &base,
    ]);
    // Roll the site alone to another release. A stale site revision is refused.
    let (_, xorb_site, _) = site_record(&blocks, xorb);
    assert_ne!(xorb_site, site_cid);
    site_only[1] = xorb;
    cas_reject(&site_only, "412");
    site_only.extend(["--site-revision", "1"]);
    tool(&site_only);
    assert_eq!(read_ref(&site_ref), xorb_site.digest());
    assert_eq!(
        read_ref(&ref_url),
        snapshot.parse::<Link>().unwrap().digest()
    );
    let previous = ranges.load(Ordering::Relaxed);
    let count = tool(&[
        "sqlite-query",
        xorb,
        "--store",
        &public,
        "--verified-ranges",
        "--xorb-endpoint",
        &base,
        "--sql",
        "SELECT count(*) FROM problems",
    ]);
    assert!(count.trim().parse::<usize>().unwrap() > 5);
    assert!(ranges.load(Ordering::Relaxed) > previous);
    let mut stop = std::net::TcpStream::connect(base.trim_start_matches("http://")).unwrap();
    stop.write_all(b"GET /stop HTTP/1.1\r\n\r\n").unwrap();
    server.join().unwrap();
}

fn site_fixture(dir: &Path) -> Vec<u8> {
    fs::create_dir_all(dir.join("_docs")).unwrap();
    for path in ["index.html", "_docs/index.html"] {
        fs::write(dir.join(path), b"<h1>Site</h1>").unwrap();
    }
    let mut sqlite = vec![0; 4 * 1024 * 1024 + 1];
    blake3::Hasher::new().finalize_xof().fill(&mut sqlite);
    sqlite[..16].copy_from_slice(b"SQLite format 3\0");
    fs::write(dir.join("project.sqlite"), &sqlite).unwrap();
    sqlite
}

fn stored_blocks(dir: &Path) -> BTreeMap<covalence_lib_cid::Blake3, Vec<u8>> {
    use covalence_lib_cid::Blake3;

    fs::read_dir(dir.join("blake3"))
        .unwrap()
        .map(|block| {
            let bytes = fs::read(block.unwrap().path().join("bytes")).unwrap();
            (Blake3::of(&bytes), bytes)
        })
        .collect()
}

#[test]
fn standalone_site_packs_byte_trees_and_xorb_mounts() {
    use covalence_cas_fs::{LeafMode, Trees};
    use covalence_cas_memory::MemoryCas;
    use covalence_cas_trait::Put;
    use covalence_lib_cid::Blake3;
    use covalence_lib_dasl::Value;
    use std::sync::Arc;

    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path().join("site");
    let sqlite = site_fixture(&dir);
    let blocks = temp.path().join("blocks");
    let store = format!("dir:{}", blocks.display());
    let args = [
        "pack-site",
        "--dir",
        dir.to_str().unwrap(),
        "--store",
        &store,
    ];
    let source_cid = Blake3::of(b"source metadata").to_string();
    let extended = [
        &args[..],
        &[
            "--fallback",
            "/index.html",
            "--not-found",
            "/_docs/index.html",
            "--immutable",
            "/_docs/",
            "--immutable",
            "/assets/",
            "--isolation",
            "cross-origin",
            "--csp",
            "default-src 'self'",
            "--source-cid",
            &source_cid,
        ],
    ]
    .concat();
    let cid = tool(&extended);
    assert_eq!(cid, tool(&extended));
    let record = read_record(&blocks, cid.trim().parse().unwrap());
    let string = |text: &str| Value::String(text.into());
    assert_eq!(record["$type"], string("vc.hiloop.site.v1"));
    assert_eq!(record["fallback"], string("/index.html"));
    assert_eq!(record["not_found"], string("/_docs/index.html"));
    assert_eq!(
        record["immutable"],
        Value::List(vec![string("/_docs/"), string("/assets/")])
    );
    assert_eq!(record["isolation"], string("cross-origin"));
    assert_eq!(record["csp"], string("default-src 'self'"));
    assert_eq!(record["source_cid"], string(&source_cid));
    let Value::Map(blobs) = &record["blobs"] else {
        panic!("expected blobs")
    };
    assert_eq!(blobs.keys().collect::<Vec<_>>(), ["/project.sqlite"]);
    let Value::Map(blob) = &blobs["/project.sqlite"] else {
        panic!("expected StorageRef")
    };
    assert_eq!(blob["kind"], string("xorb"));
    assert_eq!(blob["raw_cid"], string(&Blake3::of(&sqlite).to_string()));
    assert_eq!(blob["size"], Value::Integer(sqlite.len() as i64));

    // A SQLite file at the threshold is a regular byte leaf, even at the root.
    let sqlite_header = b"SQLite format 3\0";
    fs::write(dir.join("project.sqlite"), sqlite_header).unwrap();
    let bare = tool(&[&args[..], &["--xorb-threshold", "16"]].concat());
    let bare = read_record(&blocks, bare.trim().parse().unwrap());
    assert_eq!(bare.keys().collect::<Vec<_>>(), ["$type", "tree"]);

    let cas = Arc::new(MemoryCas::default());
    for (_, bytes) in stored_blocks(&blocks) {
        let _: covalence_lib_cid::Cid = cas.put(bytes.into()).unwrap();
    }
    let trees = Trees::new(cas.clone());
    let root = trees.load(link(&record["tree"])).unwrap().unwrap();
    assert_eq!(root.mode(), LeafMode::Bytes);
    assert!(root.child(b"project.sqlite").is_none());
    let docs = trees
        .load(root.child(b"_docs").unwrap().cid)
        .unwrap()
        .unwrap();
    assert_eq!(docs.mode(), LeafMode::Bytes);
    assert_eq!(
        docs.child(b"index.html").unwrap().cid,
        root.child(b"index.html").unwrap().cid
    );
    let root = trees.load(link(&bare["tree"])).unwrap().unwrap();
    assert_eq!(
        root.child(b"project.sqlite").unwrap().cid.raw_blake3(),
        Some(Blake3::of(sqlite_header))
    );

    let manifest = link(&blob["manifest"]).into();
    let xorb = covalence_cas_xorb::XorbStore::open(cas.as_ref(), &manifest).unwrap();
    assert!(
        xorb.manifest()
            .slices()
            .iter()
            .map(|s| s.chunk_end - s.chunk_start)
            .sum::<u32>()
            > 1
    );
    let restored = covalence_cas_xorb::get_large_blob_bytes(cas.as_ref(), &manifest).unwrap();
    assert_eq!(restored.as_ref(), sqlite);

    cas_reject(
        &[&args[..], &["--fallback", "index.html"]].concat(),
        "must be absolute",
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let invalid = dir.join("unsafe:name");
        fs::write(&invalid, b"invalid").unwrap();
        cas_reject(&args, "unsafe Explorer filename");
        fs::remove_file(invalid).unwrap();
        symlink("index.html", dir.join("symlink.html")).unwrap();
        cas_reject(&args, "Explorer symlink");
    }
}

#[test]
fn ref_cid_is_the_raw_form_of_a_site_record_cid() {
    // The conversion workflows used to do in Python: a DRISL BLAKE3 CIDv1 (0x01 0x71 0x1e 0x20
    // + digest) becomes the raw CIDv1 (0x55) of the same digest, base32 lower-case, no padding.
    fn by_hand(cid: &str) -> String {
        let bytes = data_encoding::BASE32_NOPAD
            .decode(
                cid.strip_prefix('b')
                    .unwrap()
                    .to_ascii_uppercase()
                    .as_bytes(),
            )
            .unwrap();
        assert_eq!(bytes.len(), 36);
        assert_eq!(bytes[..4], [1, 0x71, 0x1e, 32]);
        let raw = [&[1, 0x55][..], &bytes[2..]].concat();
        format!(
            "b{}",
            data_encoding::BASE32_NOPAD
                .encode(&raw)
                .to_ascii_lowercase()
        )
    }
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path().join("site");
    site_fixture(&dir);
    let store = format!("dir:{}", temp.path().join("blocks").display());
    let site = tool(&[
        "pack-site",
        "--dir",
        dir.to_str().unwrap(),
        "--store",
        &store,
    ]);
    let site = site.trim();
    let reference = tool(&["ref-cid", site]);
    assert_eq!(reference.trim(), by_hand(site));
    assert!(reference.starts_with("bafkr4"), "{reference}");
    // a raw CID is its own ref form; anything but BLAKE3 is refused
    assert_eq!(tool(&["ref-cid", reference.trim()]), reference);
    let sha256 = "bafkreihdwdcefgh4dqkjv67uzcmw7ojee6xedzdetojuzjevtenxquvyku";
    cas_reject(&["ref-cid", sha256], "expected a raw or DRISL BLAKE3 CID");
}

#[test]
fn publish_site_verifies_namespace_blocks_before_ref_cas() {
    use covalence_lib_cid::{Blake3, Format};
    use covalence_lib_dasl::Value;
    use sha2::{Digest, Sha256};
    use std::{
        collections::BTreeSet,
        sync::{Arc, Mutex},
    };

    const NAMESPACE: &str = "/cas/namespaces/demo";
    const REF: &str = "/cas/namespaces/demo/refs/site";

    #[derive(Default)]
    struct Remote {
        blocks: BTreeMap<Blake3, Vec<u8>>,
        verified: BTreeSet<Blake3>,
        checked: BTreeSet<Blake3>,
        uploaded: BTreeSet<Blake3>,
        hidden: Option<Blake3>,
        target: Option<Blake3>,
        revision: u64,
        // The CID text of the last ref write, and whether this publication wrote it.
        written: Option<String>,
        wrote: bool,
        // Fresh reads of the ref (the read-back after a swap), and a ref that keeps naming its
        // previous target to them.
        readbacks: usize,
        stale: Option<String>,
    }

    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path().join("site");
    let blocks = temp.path().join("blocks");
    let store = format!("dir:{}", blocks.display());
    site_fixture(&dir);
    let cid = tool(&[
        "pack-site",
        "--dir",
        dir.to_str().unwrap(),
        "--store",
        &store,
    ]);
    let first: Link = cid.trim().parse().unwrap();
    let initial_blocks = stored_blocks(&blocks);

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let remote = Arc::new(Mutex::new(Remote::default()));
    let state = remote.clone();
    let server = std::thread::spawn(move || {
        let mut disconnect_head = true;
        let mut fail_put = true;
        for stream in listener.incoming() {
            let mut stream = stream.unwrap();
            let Request {
                method,
                route,
                headers,
                body,
            } = request(&mut stream);
            if route == "/stop" {
                return;
            }
            let mut remote = state.lock().unwrap();
            let mut output = Vec::new();
            let mut etag = String::new();
            let status = if route == REF {
                if method == "GET"
                    && headers
                        .get("cache-control")
                        .is_some_and(|v| v == "no-cache")
                {
                    // The read-back: what was written in this publication, else the stored form.
                    remote.readbacks += 1;
                    let cid = match (&remote.stale, remote.wrote, &remote.written, remote.target) {
                        (Some(stale), ..) => Some(stale.clone()),
                        (None, true, Some(written), _) => Some(written.clone()),
                        (None, _, _, Some(target)) if remote.revision == 1 => {
                            Some(target.to_string())
                        }
                        (None, _, _, Some(target)) => Some(
                            Link::new(Format::DRISL_BLAKE3, target.digest())
                                .unwrap()
                                .to_string(),
                        ),
                        _ => None,
                    };
                    if let Some(cid) = cid {
                        etag = format!("ETag: W/\"{}\"\r\n", remote.revision);
                        output = serde_json::to_vec(&serde_json::json!({"cid": cid})).unwrap();
                        "200 OK"
                    } else {
                        "404 Not Found"
                    }
                } else if method == "GET" {
                    remote.verified.clear();
                    remote.checked.clear();
                    remote.uploaded.clear();
                    remote.wrote = false;
                    if let Some(target) = remote.target {
                        let cid = if remote.revision == 1 {
                            target.to_string()
                        } else {
                            Link::new(Format::DRISL_BLAKE3, target.digest())
                                .unwrap()
                                .to_string()
                        };
                        etag = format!("ETag: W/\"{}\"\r\n", remote.revision);
                        output = serde_json::to_vec(&serde_json::json!({"cid": cid})).unwrap();
                        "200 OK"
                    } else {
                        "404 Not Found"
                    }
                } else {
                    assert_eq!(method, "PUT");
                    assert_eq!(headers["content-type"], "application/json");
                    let value: serde_json::Value = serde_json::from_slice(&body).unwrap();
                    let cid: covalence_lib_cid::Cid =
                        value["cid"].as_str().unwrap().parse().unwrap();
                    let cid = cid.raw_blake3().unwrap();
                    let matches = if remote.target.is_none() {
                        headers
                            .get("if-none-match")
                            .is_some_and(|value| value == "*")
                    } else {
                        headers.get("if-match") == Some(&format!("\"{}\"", remote.revision))
                    };
                    if matches {
                        assert_eq!(remote.checked, remote.verified);
                        assert!(remote.verified.contains(&cid));
                        remote.written = Some(value["cid"].as_str().unwrap().to_owned());
                        remote.wrote = true;
                        remote.target = Some(cid);
                        remote.revision += 1;
                        "204 No Content"
                    } else {
                        "412 Precondition Failed"
                    }
                }
            } else if route.starts_with("/cas/namespaces/empty/") {
                assert_eq!(method, "GET", "must not write the empty collection");
                if route.ends_with("/refs/site") {
                    remote.checked.clear();
                }
                "404 Not Found"
            } else {
                let cid: Blake3 = route
                    .strip_prefix(NAMESPACE)
                    .unwrap()
                    .strip_prefix('/')
                    .unwrap()
                    .parse()
                    .unwrap();
                match method.as_str() {
                    "HEAD" if std::mem::take(&mut disconnect_head) => continue,
                    "PUT" if std::mem::take(&mut fail_put) => "503 Service Unavailable",
                    "HEAD" => {
                        assert!(remote.checked.insert(cid));
                        if let Some(block) = remote.blocks.get(&cid) {
                            output = block.clone();
                            "200 OK"
                        } else {
                            "404 Not Found"
                        }
                    }
                    "PUT" => {
                        assert!(remote.checked.contains(&cid));
                        assert_eq!(cid, Blake3::of(&body));
                        assert!(remote.blocks.insert(cid, body).is_none());
                        remote.uploaded.insert(cid);
                        "204 No Content"
                    }
                    "GET" if remote.hidden == Some(cid) => "404 Not Found",
                    "GET" => {
                        output = remote.blocks[&cid].clone();
                        remote.verified.insert(cid);
                        "200 OK"
                    }
                    _ => panic!("unexpected request {method} {route}"),
                }
            };
            write!(
                stream,
                "HTTP/1.1 {status}\r\nContent-Length: {}\r\n{etag}Connection: close\r\n\r\n",
                output.len()
            )
            .unwrap();
            if method != "HEAD" {
                stream.write_all(&output).unwrap();
            }
        }
    });

    let endpoint = format!("http://{addr}{NAMESPACE}");
    let ref_url = format!("http://{addr}{REF}");
    let mut args = [
        "publish-site",
        cid.trim(),
        "--store",
        &store,
        "--endpoint",
        &endpoint,
        "--ref-url",
        &ref_url,
        "--cas-current",
        "--concurrency",
        "3",
    ];
    assert_eq!(tool(&args), cid);
    {
        let remote = remote.lock().unwrap();
        assert_eq!(remote.target, first.raw_blake3());
        assert_eq!(remote.revision, 1);
        assert_eq!(remote.blocks, initial_blocks);
        assert_eq!(remote.verified, initial_blocks.keys().copied().collect());
        // the ref was read back once, and named the record's raw CID as written
        assert_eq!(remote.readbacks, 1);
        assert_eq!(
            remote.written.as_deref(),
            Some(first.raw_blake3().unwrap().to_string().as_str())
        );
    }
    tool(&args);
    assert_eq!(remote.lock().unwrap().revision, 1);
    assert!(remote.lock().unwrap().uploaded.is_empty());

    // A matching host isn't enough to share a block endpoint. Every block
    // exists at the upload URL, but none can be read through this other ref.
    let empty_ref = format!("http://{addr}/cas/namespaces/empty/refs/site");
    let mut separate = args;
    separate[7] = &empty_ref;
    cas_reject(&separate, "block is not readable from the ref's collection");

    // Reuse a tree leaf as a raw blob mount, so the new record is the only new block.
    let mut record = read_record(&blocks, first);
    let Value::Map(blobs) = record.get_mut("blobs").unwrap() else {
        panic!("expected blobs")
    };
    let html = fs::read(dir.join("index.html")).unwrap();
    let blob = Value::Map(BTreeMap::from([
        ("kind".into(), Value::String("raw".into())),
        (
            "blob".into(),
            Value::Link(Blake3::of(&html).cast().unwrap()),
        ),
        ("size".into(), Value::Integer(html.len() as i64)),
        (
            "sha256".into(),
            Value::String(data_encoding::HEXLOWER.encode(&Sha256::digest(&html))),
        ),
    ]));
    blobs.insert("/raw.html".into(), blob);
    let second = write_record(&blocks, record);
    let second_cid = second.to_string();
    args[1] = &second_cid;
    remote.lock().unwrap().hidden = second.raw_blake3();
    cas_reject(&args, "block is not readable from the ref's collection");
    {
        let mut remote = remote.lock().unwrap();
        assert_eq!(remote.revision, 1);
        assert_eq!(
            remote.uploaded,
            BTreeSet::from([second.raw_blake3().unwrap()])
        );
        remote.hidden = None;
    }
    tool(&args);
    assert_eq!(remote.lock().unwrap().target, second.raw_blake3());
    tool(&args);
    {
        let remote = remote.lock().unwrap();
        assert_eq!(remote.revision, 2);
        assert!(remote.uploaded.is_empty());
        assert!(!remote.verified.contains(&first.raw_blake3().unwrap()));
        assert_eq!(remote.verified.len(), initial_blocks.len());
    }

    // `--no-verify` skips the read-back; a ref that still names the previous site after the swap
    // (a lagging or rejected write) fails the publication, naming both CIDs.
    let readbacks = remote.lock().unwrap().readbacks;
    let first_cid = cid.trim().to_owned();
    let back = [
        &["publish-site", first_cid.as_str()][..],
        &args[2..],
        &["--no-verify"],
    ]
    .concat();
    tool(&back);
    {
        let remote = remote.lock().unwrap();
        assert_eq!(remote.target, first.raw_blake3());
        assert_eq!(remote.readbacks, readbacks);
    }
    remote.lock().unwrap().stale = Some(first.raw_blake3().unwrap().to_string());
    let error = format!(
        "names {} after the swap, not the site's raw BLAKE3 CID {}",
        first.raw_blake3().unwrap(),
        second.raw_blake3().unwrap()
    );
    let output = Command::new(env!("CARGO_BIN_EXE_silmaril-project"))
        .arg("cas")
        .args(args)
        .output()
        .unwrap();
    assert!(!output.status.success());
    // the report wraps long lines: compare its words
    let words = String::from_utf8_lossy(&output.stderr)
        .split_whitespace()
        .filter(|word| *word != "│")
        .collect::<Vec<_>>()
        .join(" ");
    assert!(words.contains(&error), "{words}");
    {
        let mut remote = remote.lock().unwrap();
        assert_eq!(remote.target, second.raw_blake3());
        assert_eq!(remote.readbacks, readbacks + 5);
        remote.stale = None;
    }

    cas_reject(
        &[&args[..], &["--revision", "1"]].concat(),
        "cannot be used with",
    );
    args[10] = "0";
    cas_reject(&args, "invalid value");
    let index_path = block_path(&blocks, Blake3::of(&html).cast().unwrap());
    fs::remove_file(index_path).unwrap();
    args[10] = "3";
    cas_reject(&args, "missing block");

    let mut stop = TcpStream::connect(addr).unwrap();
    stop.write_all(b"GET /stop HTTP/1.1\r\n\r\n").unwrap();
    server.join().unwrap();
}

#[test]
fn child_keeps_numbering_and_reports_changed_problems_and_answers() {
    use covalence_cas_object_index::{DomainId, ObjectId, ObjectIndex};
    use covalence_lib_cid::O256;
    use covalence_lib_dasl::Value;
    use std::sync::Arc;

    fn object_index(path: &Path, snapshot: &str) -> ObjectIndex {
        let store = Arc::new(covalence_cas_memory::MemoryCas::default());
        covalence_cas_car::import_car(
            store.as_ref(),
            fs::File::open(path).unwrap(),
            &Default::default(),
        )
        .unwrap();
        let cid: covalence_lib_cid::Cid = snapshot.parse().unwrap();
        let value = covalence_cas_trait::GetExt::get_fact(store.as_ref(), &cid)
            .unwrap()
            .unwrap();
        let Value::Map(root) = Value::from_fact(&value).unwrap() else {
            panic!("snapshot map")
        };
        let Value::Link(cid) = root["object_index"] else {
            panic!("missing ObjectIndex")
        };
        ObjectIndex::open(store, cid).unwrap()
    }

    fn copy(source: &Path, destination: &Path) {
        fs::create_dir(destination).unwrap();
        for entry in fs::read_dir(source).unwrap() {
            let entry = entry.unwrap();
            let target = destination.join(entry.file_name());
            if entry.file_type().unwrap().is_dir() {
                copy(&entry.path(), &target);
            } else {
                fs::copy(entry.path(), target).unwrap();
            }
        }
    }

    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("project");
    copy(&fixture(), &root);
    let root = root.to_str().unwrap();
    let archive = temp.path().join("project.car");
    let store = format!("car:{}", archive.display());
    let pack = [
        "pack",
        "--dir",
        root,
        "--dump",
        "dump.json",
        "--store",
        &store,
    ];
    let parent = tool(&pack);
    let parent = parent.trim();
    let before = object_index(&archive, parent);
    let path = Path::new(root).join("dump.json");
    let mut dump: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let solutions = dump["solutions"].as_array_mut().unwrap();
    let original = solutions.len();
    solutions.retain(|row| row["problem"] != "ok.a");
    assert!(solutions.len() < original);
    fs::write(path, serde_json::to_vec(&dump).unwrap()).unwrap();
    let mut child_args = pack.to_vec();
    child_args.extend(["--parent", parent]);
    let child = tool(&child_args);
    let child = child.trim();
    let after = object_index(&archive, child);
    let diff = tool(&["diff", parent, child, "--store", &store]);
    assert!(diff.contains("problems changed ok.a verdict holds -> unknown"));
    assert!(diff.contains("answers removed "));
    let domain = DomainId(O256::from_array([0x11; 32]));
    let number = std::num::NonZeroU64::new(1).unwrap();
    let id: ObjectId = before.identify(domain, number).unwrap().unwrap();
    assert_eq!(after.slot_for(domain, id).unwrap(), Some(number));
}

#[test]
fn frozen_trust_status_and_exclusion_digest() {
    use sha2::{Digest, Sha256};
    fn hex(bytes: &[u8]) -> String {
        data_encoding::HEXLOWER.encode(&Sha256::digest(bytes))
    }
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path();
    fs::write(
        path.join("silmaril.toml"),
        format!(
            "schema = 'silmaril.project.v0.1'\nsid = '{}'\nname = 'trust-test'\n",
            "1".repeat(64)
        ),
    )
    .unwrap();
    let policy = b"standard = ['propext']\n";
    fs::write(path.join("policy.toml"), policy).unwrap();
    let export = path.join("trust.json");
    let side = path.join("trust.json.exclusions.json");
    let fixture = include_bytes!("cas-fixtures/trust-core-v1.json");
    let mut record: serde_json::Value = serde_json::from_slice(fixture).unwrap();
    fs::write(&export, fixture).unwrap();
    let store = format!("dir:{}", path.join("blocks").display());
    let args = [
        "pack",
        "--dir",
        path.to_str().unwrap(),
        "--trust",
        "trust.json",
        "--store",
        &store,
    ];
    let mut strict = args.to_vec();
    strict.push("--strict-trust");
    let read = |cid: covalence_lib_cid::Cid<covalence_lib_cid::Bdasl>| {
        let digest = data_encoding::BASE32_NOPAD
            .encode(cid.digest())
            .to_ascii_lowercase();
        fs::read(path.join("blocks/blake3").join(digest).join("bytes")).unwrap()
    };
    let counters = [
        "procedure_count",
        "set_count",
        "policy_count",
        "module_count",
        "use_count",
        "decl_count",
        "violation_count",
        "unresolved_count",
        "excluded_count",
    ];
    use covalence_lib_dasl::Value;
    let check = |args: &[&str],
                 enforcement: &str,
                 status: &str,
                 violations: i64,
                 unresolved: i64,
                 sidecar: bool| {
        let snapshot = tool(args);
        let Value::Map(snapshot) = Value::decode(&read(snapshot.trim().parse().unwrap())).unwrap()
        else {
            panic!("expected snapshot map")
        };
        let Value::Link(cid) = snapshot["trust"] else {
            panic!("expected trust link")
        };
        let bytes = read(cid);
        let Value::Map(trust) = Value::decode(&bytes).unwrap() else {
            panic!("expected trust map")
        };
        assert_eq!(
            trust["producer"],
            Value::Map(
                [
                    ("tool", "Silmaril.Prelude.Trust.Export (#trust_export)"),
                    ("profile", "default"),
                    ("ceiling", "local"),
                    ("main_module", "Demo"),
                ]
                .into_iter()
                .map(|(key, value)| (key.into(), Value::String(value.into())))
                .collect()
            )
        );
        assert_eq!(trust["enforcement"], Value::String(enforcement.into()));
        assert_eq!(trust["status"], Value::String(status.into()));
        let export: serde_json::Value =
            serde_json::from_slice(&fs::read(&export).unwrap()).unwrap();
        let decl_count = i64::try_from(export["declarations"].as_array().unwrap().len()).unwrap();
        assert_eq!(
            trust["summary"],
            Value::Map(
                counters
                    .into_iter()
                    .zip([1, 1, 1, 2, 1, decl_count, violations, unresolved, 1])
                    .map(|(key, count)| (key.into(), Value::Integer(count)))
                    .collect()
            )
        );
        assert_eq!(trust.contains_key("exclusions_blob"), sidecar);
        assert_eq!(trust.contains_key("violations_map"), status == "violations");
        let Value::Map(inputs) = &trust["inputs"] else {
            panic!("expected trust inputs")
        };
        assert_eq!(
            inputs["policy_pin"],
            Value::String("0294950de3d882b2".into())
        );
        assert_eq!(inputs["policy_toml_sha256"], Value::String(hex(policy)));
        assert_eq!(
            inputs.get("exclusions_sha256"),
            path.join("scripts/trust-profile-exclude.txt")
                .is_file()
                .then(|| Value::String(hex(b"Demo.ProfileTests\n")))
                .as_ref()
        );
        if let Some(Value::Link(map)) = trust.get("violations_map") {
            let node = Value::decode(&read(*map)).unwrap();
            let Value::Map(node) = node else {
                panic!("expected violations leaf")
            };
            assert_eq!(
                node["entries"],
                Value::List(vec![Value::List(vec![
                    Value::Bytes(b"Demo.thm".to_vec().into()),
                    Value::List(vec![
                        Value::String("axiom OutsidePolicy".into()),
                        Value::String("axiom AnotherOutsidePolicy".into())
                    ]),
                ])])
            );
        }
        (cid, bytes)
    };
    let (cid, bytes) = check(&args, "report_only", "verified", 0, 0, false);
    let golden = golden_vector("trust_core_v1");
    assert_eq!(cid.to_string(), golden["drisl_cid"]);
    assert_eq!(data_encoding::HEXLOWER.encode(&bytes), golden["cbor_hex"]);
    check(&strict, "strict", "verified", 0, 0, false);
    record["declarations"][0]["violations"] =
        serde_json::json!(["axiom OutsidePolicy", "axiom AnotherOutsidePolicy"]);
    let bytes = serde_json::to_vec(&record).unwrap();
    fs::write(&export, &bytes).unwrap();
    check(&args, "report_only", "violations", 2, 0, false);
    let run_fail = |args: &[&str], expected: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_silmaril-project"))
            .arg("cas")
            .args(args)
            .output()
            .unwrap();
        assert!(!output.status.success());
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(expected),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    };
    run_fail(&strict, "status violations");
    let mut exclusions = serde_json::json!({
        "schema": "silmaril.trust-exclusions.v0.1",
        "export_sha256": hex(&bytes),
        "exclusions": [{ "module": "Demo", "reason": "deliberate negative fixture" }]
    });
    fs::write(&side, serde_json::to_vec(&exclusions).unwrap()).unwrap();
    check(&strict, "strict", "verified", 2, 0, true);
    exclusions["export_sha256"] = serde_json::json!("bad digest");
    fs::write(&side, serde_json::to_vec(&exclusions).unwrap()).unwrap();
    run_fail(&args, "sidecar does not match export digest");
    fs::remove_file(&side).unwrap();
    record["declarations"][0]["violations"] = serde_json::json!([]);
    record["declarations"][0]["unverified_native"] =
        serde_json::json!([{"procedure": "demo.bytes", "axiom": "Demo.native"}]);
    record["unresolved"] = serde_json::json!([{"set": "default", "name": "demo.unimplemented"}]);
    fs::write(&export, serde_json::to_vec(&record).unwrap()).unwrap();
    check(&args, "report_only", "incomplete", 0, 1, false);
    run_fail(&strict, "status incomplete");
    record["declarations"][0]["unverified_native"] = serde_json::json!([]);
    record["unresolved"] = serde_json::json!([]);
    let profile_bytes = b"Demo.ProfileTests\n";
    record["inputs"]["exclusions_sha256"] = serde_json::json!(hex(profile_bytes));
    fs::write(&export, serde_json::to_vec(&record).unwrap()).unwrap();
    run_fail(&strict, "status incomplete");
    fs::create_dir(path.join("scripts")).unwrap();
    fs::write(
        path.join("scripts/trust-profile-exclude.txt"),
        profile_bytes,
    )
    .unwrap();
    check(&strict, "strict", "verified", 0, 0, false);
    // Generated Lean declaration names can repeat across modules in the frozen export.
    let mut repeated = record["declarations"][0].clone();
    repeated["module"] = serde_json::json!("Demo.Support");
    repeated["violations"] = serde_json::json!(["axiom AnotherOutsidePolicy"]);
    record["declarations"][0]["violations"] = serde_json::json!(["axiom OutsidePolicy"]);
    record["declarations"]
        .as_array_mut()
        .unwrap()
        .push(repeated);
    fs::write(&export, serde_json::to_vec(&record).unwrap()).unwrap();
    check(&args, "report_only", "violations", 2, 0, false);
    for field in ["tool", "profile", "ceiling", "main_module"] {
        let mut invalid = record.clone();
        invalid["producer"].as_object_mut().unwrap().remove(field);
        fs::write(&export, serde_json::to_vec(&invalid).unwrap()).unwrap();
        run_fail(&args, &format!("missing field `{field}`"));
    }
}

#[test]
fn verify_rejects_wrong_root_type_and_tampered_prolly_node() {
    use covalence_lib_cid::{Bdasl, Cid};
    use covalence_lib_dasl::Value;

    fn path(root: &Path, cid: Cid<Bdasl>) -> PathBuf {
        let digest = data_encoding::BASE32_NOPAD
            .encode(cid.digest())
            .to_ascii_lowercase();
        root.join("blake3").join(digest).join("bytes")
    }

    let temp = tempfile::tempdir().unwrap();
    let fixture = fixture();
    let spec = format!("dir:{}", temp.path().display());
    let cid = tool(&["pack", "--dir", fixture.to_str().unwrap(), "--store", &spec]);
    let cid = cid.trim();
    let Value::Map(value) =
        Value::decode(&fs::read(path(temp.path(), cid.parse().unwrap())).unwrap()).unwrap()
    else {
        panic!("expected snapshot map");
    };
    let Value::Map(indexes) = &value["indexes"] else {
        panic!("expected indexes map")
    };
    let Value::Link(map) = indexes["artifacts"] else {
        panic!("expected artifacts index")
    };
    let reject = |cid: &str, reason: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_silmaril-project"))
            .args(["cas", "verify", cid, "--store", &spec])
            .output()
            .unwrap();
        assert!(!output.status.success());
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(reason),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    };
    reject(
        &map.to_string(),
        "expected vc.cov.silmaril.project.snapshot.v1",
    );
    let block = path(temp.path(), map);
    let mut bytes = fs::read(&block).unwrap();
    bytes[0] ^= 1;
    fs::write(block, bytes).unwrap();
    reject(cid, "bytes do not hash to the CID");
}

fn cas_reject(args: &[&str], expected: &str) {
    let output = Command::new(env!("CARGO_BIN_EXE_silmaril-project"))
        .arg("cas")
        .args(args)
        .output()
        .unwrap();
    assert!(!output.status.success(), "{args:?}");
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(error.contains(expected), "{args:?}: {error}");
}

#[test]
fn explorer_round_trip_and_sqlite_identity() {
    use covalence_lib_dasl::Value;

    let temp = tempfile::tempdir().unwrap();
    let root = fixture();
    let site = temp.path().join("site");
    fs::create_dir_all(site.join("_docs/empty")).unwrap();
    fs::create_dir(site.join("assets")).unwrap();
    // One asset above the default 8 MiB threshold, beside a small sibling.
    let large: Vec<u8> = (0..8 * 1024 * 1024 + 1)
        .map(|i: usize| (i * 31 + i / 4096) as u8)
        .collect();
    let files: [(&str, &[u8]); 4] = [
        ("index.html", b"<h1>Explorer</h1>"),
        ("_docs/README.md", b"# Explorer"),
        ("assets/small.txt", b"small"),
        ("assets/large.bin", &large),
    ];
    for (path, bytes) in files {
        fs::write(site.join(path), bytes).unwrap();
    }
    let blocks = temp.path().join("blocks");
    let store = format!("dir:{}", blocks.display());
    let pack = [
        "pack",
        "--dir",
        root.to_str().unwrap(),
        "--dump",
        "dump.json",
        "--store",
        &store,
    ];
    let base = tool(&pack);
    let base_out = temp.path().join("base");
    tool(&[
        "materialize",
        base.trim(),
        "--store",
        &store,
        "--out",
        base_out.to_str().unwrap(),
    ]);
    let generated = base_out.join(".lake/silmaril/project.sqlite");
    let mut args = pack.to_vec();
    args.extend(["--explorer-dir", site.to_str().unwrap()]);
    let without_sqlite = tool(&args);
    let sqlite = site.join("project.sqlite");
    fs::copy(&generated, &sqlite).unwrap();
    assert_eq!(tool(&args), without_sqlite);
    let mut mismatched = fs::read(&sqlite).unwrap();
    mismatched[0] ^= 1;
    fs::write(&sqlite, mismatched).unwrap();
    cas_reject(&args, "differs from projection.sqlite");

    // Model `make pages` adding tables to the canonical database. Force Xorb at the
    // default threshold and check that only its portable blocks are stored.
    let supplied = temp.path().join("supplied.sqlite");
    fs::copy(&generated, &supplied).unwrap();
    rusqlite::Connection::open(&supplied).unwrap().execute_batch(
        "CREATE TABLE corpus_extra (data BLOB); INSERT INTO corpus_extra VALUES (zeroblob(9000000));",
    ).unwrap();
    fs::copy(&supplied, &sqlite).unwrap();
    args.extend(["--sqlite", supplied.to_str().unwrap()]);
    let snapshot = tool(&args);
    let snapshot = snapshot.trim();
    let digest = |bytes: &[u8]| {
        let digest = data_encoding::BASE32_NOPAD.encode(blake3::hash(bytes).as_bytes());
        blocks
            .join("blake3")
            .join(digest.to_ascii_lowercase())
            .join("bytes")
    };
    let sqlite_bytes = fs::read(supplied).unwrap();
    assert!(!digest(&sqlite_bytes).exists());
    assert!(!digest(&large).exists());

    // The site record is the whole gateway contract: the tree of small files
    // and one typed reference per large file, the database included.
    let (projection, site_cid, site_fields) = site_record(&blocks, snapshot);
    assert_eq!(
        site_fields.keys().collect::<Vec<_>>(),
        ["$type", "blobs", "tree"]
    );
    assert_eq!(
        site_fields["$type"],
        Value::String("vc.hiloop.site.v1".into())
    );
    assert_eq!(site_fields["tree"], projection["explorer_tree"]);
    let Value::Map(blobs) = &site_fields["blobs"] else {
        panic!("blobs map")
    };
    assert_eq!(
        blobs.keys().collect::<Vec<_>>(),
        ["/assets/large.bin", "/project.sqlite"]
    );
    assert_eq!(blobs["/project.sqlite"], projection["sqlite"]);
    for (path, bytes) in [
        ("/assets/large.bin", &large),
        ("/project.sqlite", &sqlite_bytes),
    ] {
        use sha2::{Digest, Sha256};
        let Value::Map(storage) = &blobs[path] else {
            panic!("storage reference")
        };
        assert_eq!(
            storage.keys().collect::<Vec<_>>(),
            ["kind", "manifest", "raw_cid", "sha256", "size"]
        );
        assert_eq!(storage["kind"], Value::String("xorb".into()));
        assert_eq!(storage["size"], Value::Integer(bytes.len() as i64));
        assert_eq!(
            storage["sha256"],
            Value::String(data_encoding::HEXLOWER.encode(&Sha256::digest(bytes)))
        );
        assert_eq!(
            storage["raw_cid"],
            Value::String(covalence_lib_cid::Blake3::of(bytes).to_string())
        );
    }
    let inspect = tool(&["inspect", snapshot, "--store", &store]);
    assert!(inspect.contains(&format!("site {site_cid}")));
    let tree = inspect
        .lines()
        .find_map(|line| line.strip_prefix("explorer_tree "))
        .unwrap();
    let archive = temp.path().join("site.car");
    let car_store = format!("car:{}", archive.display());
    tool(&["fetch", snapshot, "--store", &store, "--to", &car_store]);
    tool(&["verify", snapshot, "--store", &car_store]);
    let mut car =
        covalence_cas_car::CarV2Reader::open(fs::File::open(archive).unwrap(), &Default::default())
            .unwrap();
    let node = car.get_block(&tree.parse().unwrap()).unwrap().unwrap();
    let Value::List(fields) = Value::decode(&node).unwrap() else {
        panic!("directory tuple")
    };
    assert_eq!(fields[0], Value::String("covalence.fs.dir.v1".into()));
    assert_eq!(fields[1], Value::Integer(0));
    let Value::List(children) = &fields[2] else {
        panic!("children list")
    };
    let names: Vec<_> = children
        .iter()
        .map(|child| {
            let Value::List(tuple) = child else {
                panic!("child tuple")
            };
            tuple[0].clone()
        })
        .collect();
    assert_eq!(
        names,
        [
            Value::Bytes(b"_docs".to_vec().into()),
            Value::Bytes(b"assets".to_vec().into()),
            Value::Bytes(b"index.html".to_vec().into()),
        ]
    );
    // The large asset has one source. Its directory keeps only the sibling.
    let Value::List(assets) = &children[1] else {
        panic!("child tuple")
    };
    let assets_tree = link(&assets[2]);
    let Value::List(assets) =
        Value::decode(&fs::read(block_path(&blocks, assets_tree)).unwrap()).unwrap()
    else {
        panic!("directory tuple")
    };
    let Value::List(assets) = &assets[2] else {
        panic!("children list")
    };
    assert_eq!(assets.len(), 1);

    let restored = temp.path().join("restored");
    tool(&[
        "materialize",
        snapshot,
        "--store",
        &car_store,
        "--out",
        restored.to_str().unwrap(),
    ]);
    for (path, bytes) in files {
        assert_eq!(fs::read(restored.join("_site").join(path)).unwrap(), bytes);
    }
    assert!(restored.join("_site/_docs/empty").is_dir());
    for path in ["_site/project.sqlite", ".lake/silmaril/project.sqlite"] {
        assert_eq!(fs::read(restored.join(path)).unwrap(), sqlite_bytes);
    }

    let asset = digest(files[1].1);
    let original = fs::read(&asset).unwrap();
    fs::write(&asset, b"tampered").unwrap();
    let verify = ["verify", snapshot, "--store", &store];
    cas_reject(&verify, "bytes do not hash to the CID");
    fs::remove_file(&asset).unwrap();
    cas_reject(&verify, "missing block");
    fs::write(&asset, original).unwrap();
    tool(&verify);

    // Verification binds the site record to the projection it restates.
    let snapshot_cid: Link = snapshot.parse().unwrap();
    let reject_site = |edit: &dyn Fn(&mut Record, &mut Record), reason: &str| {
        let mut root = read_record(&blocks, snapshot_cid);
        let (mut projection, _, mut site) = site_record(&blocks, snapshot);
        edit(&mut projection, &mut site);
        if projection.contains_key("site") {
            projection.insert("site".into(), Value::Link(write_record(&blocks, site)));
        }
        root.insert(
            "projection".into(),
            Value::Link(write_record(&blocks, projection)),
        );
        let root = write_record(&blocks, root).to_string();
        cas_reject(&["verify", &root, "--store", &store], reason);
    };
    reject_site(
        &|projection, _| {
            projection.remove("site");
        },
        "explorer_tree and site must appear together",
    );
    reject_site(
        &|_, site| {
            site.insert("tree".into(), Value::Link(assets_tree));
        },
        "site record does not match the projection",
    );
    let blobs = blobs.clone();
    reject_site(
        &|_, site| {
            let mut blobs = blobs.clone();
            blobs.insert("/project.sqlite".into(), blobs["/assets/large.bin"].clone());
            site.insert("blobs".into(), Value::Map(blobs));
        },
        "site record does not match the projection",
    );
    reject_site(
        &|_, site| {
            let mut blobs = blobs.clone();
            let Value::Map(mut storage) = blobs["/assets/large.bin"].clone() else {
                panic!("storage reference")
            };
            storage.insert("sha256".into(), Value::String("0".repeat(64)));
            blobs.insert("/assets/large.bin".into(), Value::Map(storage));
            site.insert("blobs".into(), Value::Map(blobs));
        },
        "storage digest mismatch",
    );
    reject_site(
        &|_, site| {
            let mut blobs = blobs.clone();
            blobs.insert("/index.html".into(), blobs["/assets/large.bin"].clone());
            site.insert("blobs".into(), Value::Map(blobs));
        },
        "collides with the site tree",
    );
    reject_site(
        &|_, site| {
            site.insert("headers".into(), Value::String("x".into()));
        },
        "unsupported site field",
    );
}

#[test]
fn site_record_golden_vectors() {
    let temp = tempfile::tempdir().unwrap();
    let root = fixture();
    let site = temp.path().join("site");
    fs::create_dir_all(site.join("assets")).unwrap();
    fs::write(site.join("index.html"), b"<h1>Explorer</h1>").unwrap();
    let data: Vec<u8> = (0..=255u8).cycle().take(20_000).collect();
    fs::write(site.join("assets/data.bin"), data).unwrap();
    let blocks = temp.path().join("blocks");
    let store = format!("dir:{}", blocks.display());
    let base = [
        "pack",
        "--dir",
        root.to_str().unwrap(),
        "--no-source-tree",
        "--dump",
        "dump.json",
    ];
    // A raw database mount, then Xorb mounts of the database and an asset
    // with a policy. Other readers of the record decode these same bytes.
    let csp = [
        "--xorb-threshold",
        "4096",
        "--site-csp",
        "default-src 'self'",
    ];
    for (kind, extra) in [
        ("project_ok_site", &[][..]),
        ("project_ok_site_xorb", &csp[..]),
    ] {
        let mut args = base.to_vec();
        args.extend(["--explorer-dir", site.to_str().unwrap(), "--store", &store]);
        args.extend(extra);
        let snapshot = tool(&args);
        let (_, cid, _) = site_record(&blocks, snapshot.trim());
        let golden = golden_vector(kind);
        assert_eq!(cid.to_string(), golden["drisl_cid"], "{kind}");
        assert_eq!(
            data_encoding::HEXLOWER.encode(&fs::read(block_path(&blocks, cid)).unwrap()),
            golden["cbor_hex"],
            "{kind}"
        );
    }
}

#[test]
fn explorer_rejects_invalid_inputs() {
    let temp = tempfile::tempdir().unwrap();
    let fixture = fixture();
    let site = temp.path().join("site");
    fs::create_dir(&site).unwrap();
    let store = format!("dir:{}", temp.path().join("blocks").display());
    let mut args = vec![
        "pack",
        "--dir",
        fixture.to_str().unwrap(),
        "--store",
        &store,
        "--explorer-dir",
        site.to_str().unwrap(),
    ];
    cas_reject(&args, "--dump");
    args.extend(["--dump", "dump.json"]);
    // An asset beyond one raw block is a site blob, whatever the threshold.
    let large = site.join("large.bin");
    fs::File::create(&large)
        .unwrap()
        .set_len(32 * 1024 * 1024 + 1)
        .unwrap();
    let mut raised = args.clone();
    raised.extend(["--xorb-threshold", "1073741824"]);
    let snapshot = tool(&raised);
    let (_, _, record) = site_record(&temp.path().join("blocks"), snapshot.trim());
    let covalence_lib_dasl::Value::Map(blobs) = &record["blobs"] else {
        panic!("blobs map")
    };
    assert_eq!(
        blobs.keys().collect::<Vec<_>>(),
        ["/large.bin", "/project.sqlite"]
    );
    for block in fs::read_dir(temp.path().join("blocks/blake3")).unwrap() {
        let size = fs::metadata(block.unwrap().path().join("bytes")).unwrap();
        assert!(size.len() <= 32 * 1024 * 1024);
    }
    fs::remove_file(large).unwrap();
    cas_reject(
        &[&args[..], &["--site-csp", "a\nb"]].concat(),
        "printable ASCII",
    );
    #[cfg(unix)]
    {
        use std::os::unix::{ffi::OsStrExt, fs::symlink};
        let link = site.join("project.sqlite");
        symlink(fixture.join("dump.json"), &link).unwrap();
        cas_reject(&args, "Explorer symlink");
        fs::remove_file(link).unwrap();

        let invalid = site.join(std::ffi::OsStr::from_bytes(b"\xff"));
        fs::write(&invalid, b"invalid name").unwrap();
        cas_reject(&args, "non-UTF-8 Explorer filename");
        fs::remove_file(invalid).unwrap();

        let link = temp.path().join("site-link");
        symlink(&site, &link).unwrap();
        let trailing_slash = format!("{}/", link.display());
        args[6] = &trailing_slash;
        cas_reject(&args, "crosses a symlink");
    }
}
