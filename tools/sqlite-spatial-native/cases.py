"""SQL fixtures and independent expectations for the pinned spatial profiles."""

import json


def check(label, actual, expected):
    # JSON comparison preserves SQL integer versus real results.
    if json.dumps(actual, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise RuntimeError(f"{label}: expected {expected!r}, got {actual!r}")
    return actual


def check_error(db, sql, message, params=()):
    try:
        db.rows(sql, params)
    except RuntimeError as error:
        if str(error).endswith(f": SQLite 1: {message}"):
            return {"code": 1, "message": message}
        raise
    raise RuntimeError(f"{sql}: expected SQLite error: {message}")


RTREE_FUNCTIONS = [("rtreecheck", -1), ("rtreedepth", 1), ("rtreenode", 2)]
GEOPOLY_FUNCTIONS = [
    ("geopoly_area", 1), ("geopoly_bbox", 1), ("geopoly_blob", 1), ("geopoly_ccw", 1),
    ("geopoly_contains_point", 3), ("geopoly_debug", 1), ("geopoly_group_bbox", 1),
    ("geopoly_json", 1), ("geopoly_overlap", 2), ("geopoly_regular", 4), ("geopoly_svg", -1),
    ("geopoly_within", 2), ("geopoly_xform", 7),
]


def check_registration(db, options, rtree, geopoly):
    compile_options = [
        row[0] for row in db.rows("PRAGMA compile_options")
        if row[0] in ("ENABLE_RTREE", "ENABLE_GEOPOLY", "RTREE_INT_ONLY")
    ]
    modules = db.rows("""
        SELECT name FROM pragma_module_list
        WHERE name IN ('rtree','rtree_i32','geopoly') ORDER BY name
    """)
    functions = db.rows("""
        SELECT name, narg FROM pragma_function_list
        WHERE name GLOB 'rtree*' OR name GLOB 'geopoly_*' ORDER BY name, narg
    """)
    want_modules = []
    want_functions = []
    if rtree:
        want_modules.extend([["rtree"], ["rtree_i32"]])
        want_functions.extend(RTREE_FUNCTIONS)
    if geopoly:
        want_modules.insert(0, ["geopoly"])
        want_functions.extend(GEOPOLY_FUNCTIONS)
    result = {
        "compile_options": check("spatial compile options", sorted(compile_options), sorted(options)),
        "modules": check("spatial modules", modules, want_modules),
        "functions": check("spatial function name and arity", functions, sorted(want_functions)),
    }
    missing = {}
    if not rtree:
        for module in ("rtree", "rtree_i32"):
            missing[module] = check_error(db, f"CREATE VIRTUAL TABLE missing USING {module}(id,lo,hi)",
                                          f"no such module: {module}")
        missing["rtreecheck"] = check_error(db, "SELECT rtreecheck('missing')",
                                            "no such function: rtreecheck")
    if not geopoly:
        missing["geopoly"] = check_error(db, "CREATE VIRTUAL TABLE missing USING geopoly",
                                         "no such module: geopoly")
        missing["geopoly_area"] = check_error(db, "SELECT geopoly_area(NULL)",
                                              "no such function: geopoly_area")
    result["missing_sql"] = missing
    return result


# Each tuple is (xlo, xhi, ylo, yhi). All endpoints in this reference are exact.
BOXES = {
    1: (16777217, 16777217, 1, 1),
    2: (-16777217, -16777217, 1, 1),
    3: (-2, 2, -1, 2),
    4: (2, 2, 2, 2),
    5: (2147483647, 2147483647, 5, 5),
    6: (-2147483648, -2147483648, 5, 5),
}
# At 2**24 the adjacent enclosing floats are 2**24 and 2**24+2.
# Below 2**31 the last float is 2**31-128. -2**31 is representable.
FLOAT_BOXES = {
    1: (16777216, 16777218, 1, 1),
    2: (-16777218, -16777216, 1, 1),
    3: BOXES[3],
    4: BOXES[4],
    5: (2147483520, 2147483648, 5, 5),
    6: BOXES[6],
}
QUERIES = [
    ("overlap", "original positive point", (16777217, 16777217, 1, 1)),
    ("overlap", "widened endpoint only", (16777216, 16777216, 1, 1)),
    ("within", "original point window", (16777217, 16777217, 1, 1)),
    ("within", "window enlarged to stored endpoints", (16777216, 16777218, 1, 1)),
    ("overlap", "original negative point", (-16777217, -16777217, 1, 1)),
    ("overlap", "shared corner and degenerate box", (2, 2, 2, 2)),
    ("overlap", "x contact with a y gap", (2, 2, 3, 3)),
    ("within", "closed boundary", (-2, 2, -1, 2)),
    ("overlap", "signed i32 upper limit", BOXES[5]),
    ("overlap", "signed i32 lower limit", BOXES[6]),
    ("overlap", "binary64 real between positive binary32 endpoints", (16777217.5, 16777217.5, 1, 1)),
    ("within", "binary64 lower limit above stored minimum", (16777216.5, 16777218, 1, 1)),
]


def hits(boxes, kind, query):
    """Closed-box geometry over the supplied coordinates."""
    qx0, qx1, qy0, qy1 = query
    if kind == "overlap":
        return [[rowid] for rowid, (x0, x1, y0, y1) in sorted(boxes.items())
                if max(x0, qx0) <= min(x1, qx1) and max(y0, qy0) <= min(y1, qy1)]
    if kind == "within":
        return [[rowid] for rowid, (x0, x1, y0, y1) in sorted(boxes.items())
                if qx0 <= x0 <= x1 <= qx1 and qy0 <= y0 <= y1 <= qy1]
    raise ValueError(kind)


def check_rtrees(db, int_only):
    result = {}
    predicates = {
        "overlap": "x0 <= ?2 AND x1 >= ?1 AND y0 <= ?4 AND y1 >= ?3",
        "within": "x0 >= ?1 AND x1 <= ?2 AND y0 >= ?3 AND y1 <= ?4",
    }
    for module in ("rtree", "rtree_i32"):
        db.rows(f"CREATE VIRTUAL TABLE {module}_boxes USING {module}(id,x0,x1,y0,y1)")
        table = f"{module}_boxes"
        for rowid, endpoints in BOXES.items():
            db.rows(f"INSERT INTO {table} VALUES (?1,?2,?3,?4,?5)", (rowid, *endpoints))

        is_real = module == "rtree" and not int_only
        stored = FLOAT_BOXES if is_real else BOXES
        coord = float if is_real else int
        sql_type = "real" if is_real else "integer"
        storage = check(
            f"{module} storage",
            db.rows(f"""SELECT id,x0,x1,y0,y1,typeof(id),typeof(x0),typeof(x1),typeof(y0),typeof(y1)
                        FROM {table} ORDER BY id"""),
            [[rowid, *map(coord, box), "integer", *([sql_type] * 4)] for rowid, box in stored.items()],
        )
        query_results = {}
        for kind, name, query in QUERIES:
            exact = hits(BOXES, kind, query)
            comparison = tuple(map(int, query)) if int_only else query
            expected = hits(stored, kind, comparison)
            actual = check(f"{module} {kind} {name}",
                           db.rows(f"SELECT id FROM {table} WHERE {predicates[kind]} ORDER BY id", query),
                           expected)
            query_results[f"{kind}: {name}"] = {
                "window": query, "comparison_window": comparison,
                "exact_ids": [row[0] for row in exact], "native_ids": [row[0] for row in actual],
            }
        observed = {
            "storage": storage, "queries": query_results,
            "rtreecheck": check(f"{module} rtreecheck", db.rows("SELECT rtreecheck(?1)", (table,)), [["ok"]]),
        }
        if not is_real:
            db.rows(f"""INSERT INTO {table} VALUES
                        (7,2147483648,2147483648,5,5), (8,-2147483649,-2147483649,5,5)""")
            observed["clamped_storage"] = check(
                f"{module} clamping",
                db.rows(f"SELECT id,x0,x1 FROM {table} WHERE id >= 7 ORDER BY id"),
                [[7, 2147483647, 2147483647], [8, -2147483648, -2147483648]],
            )
            for label, x, expected in [
                ("upper endpoint", 2147483647, [[5], [7]]),
                ("lower endpoint", -2147483648, [[6], [8]]),
                ("above i32", 2147483648, []),
                ("below i32", -2147483649, []),
            ]:
                observed[f"overlap after clamping: {label}"] = check(
                    f"{module} after clamping: {label}",
                    db.rows(f"SELECT id FROM {table} WHERE {predicates['overlap']} ORDER BY id", (x, x, 5, 5)),
                    expected,
                )
        result[module] = observed
    return result


def ring(*vertices):
    return json.dumps([*vertices, vertices[0]])


def rect(x0, y0, x1, y1):
    return ring((x0, y0), (x1, y0), (x1, y1), (x0, y1))


def check_geopoly(db, int_only):
    square = rect(0, 0, 4, 4)
    inner = rect(1, 1, 3, 3)
    disjoint = rect(6, 1, 8, 2)
    edge_contact = rect(4, 1, 6, 3)
    low_triangle = ring((0, 0), (4, 0), (0, 4))
    high_triangle = ring((4, 4), (1, 4), (4, 1))
    sloped_triangle = ring((0, 0), (9, 3), (0, 6))
    subdivided = ring((0, 0), (3, 1), (9, 3), (0, 6))

    # Codes are ordered as overlap(A,B), overlap(B,A), within(A,B), within(B,A).
    # The contact expectations describe the pinned sweep's public results.
    relations = [
        ("separate boxes", square, disjoint, [0, 0, 0, 0]),
        ("disjoint polygons with overlapping boxes", low_triangle, high_triangle, [0, 0, 0, 0]),
        ("shared vertical edge", square, edge_contact, [0, 0, 0, 0]),
        ("shared sloped edge", low_triangle, ring((4, 4), (0, 4), (4, 0)), [0, 0, 0, 0]),
        ("shared vertex", square, rect(4, 4, 6, 6), [0, 0, 0, 0]),
        ("partial overlap", square, rect(3, 2, 7, 6), [1, 1, 0, 0]),
        ("equal with rotated vertex list", square, ring((4, 4), (0, 4), (0, 0), (4, 0)), [4, 4, 2, 2]),
        ("strict containment", square, inner, [3, 2, 0, 1]),
        ("containment sharing an edge", square, rect(0, 1, 3, 3), [3, 2, 0, 1]),
        # (3,1) lies on the first edge, so both rings enclose the same triangle.
        # These directional results characterize the pinned sweep arithmetic.
        ("equal region with a subdivided sloped edge", sloped_triangle, subdivided, [3, 1, 0, 0]),
    ]
    relation_sql = """SELECT geopoly_overlap(?1,?2), geopoly_overlap(?2,?1),
                             geopoly_within(?1,?2), geopoly_within(?2,?1)"""
    result = {
        "relations": {
            label: check(label, db.rows(relation_sql, (a, b)), [codes])[0]
            for label, a, b, codes in relations
        },
        "triangle_bounding_boxes_overlap": check(
            "the first bounding box contains the second",
            db.rows("SELECT geopoly_overlap(geopoly_bbox(?1),geopoly_bbox(?2))",
                    (low_triangle, high_triangle)),
            [[3]],
        ),
        "area_before_and_after_edge_subdivision": check(
            "the edge subdivision preserves signed area",
            db.rows("SELECT geopoly_area(?1),geopoly_area(?2)", (sloped_triangle, subdivided)),
            [[27.0, 27.0]],
        )[0],
    }
    point_sql = "SELECT geopoly_contains_point(?1,?2,?3)"
    result["point"] = {
        label: check(label, db.rows(point_sql, (square, x, y)), [[code]])[0][0]
        for label, x, y, code in [
            ("interior", 2, 2, 2), ("horizontal edge", 2, 0, 1), ("vertical edge", 0, 2, 1),
            ("vertex", 0, 0, 1), ("outside", 5, 2, 0),
            ("NULL x coordinate coerced to zero", None, 2, 1),
            ("text y coordinate coerced to zero", 2, "ordinary text", 1),
        ]
    }
    clockwise = ring((0, 0), (0, 4), (4, 4), (4, 0))
    result["signed_area_and_ccw"] = check(
        "signed area and orientation correction",
        db.rows("""SELECT geopoly_area(?1), geopoly_area(?2), geopoly_area(geopoly_ccw(?2)),
                          geopoly_overlap(?1,geopoly_ccw(?2))""", (square, clockwise)),
        [[16.0, -16.0, 16.0, 4]],
    )[0]
    # The left edge of the width-three input moves from 2**24+1 to 2**24.
    rounded = rect(16777217, 0, 16777220, 4)
    result["binary32_area_and_points"] = check(
        "binary32 polygon coordinates",
        db.rows("""SELECT geopoly_area(?1),geopoly_contains_point(?1,16777216,2),
                          geopoly_contains_point(?1,16777217,2)""", (rounded,)),
        [[16.0, 1, 2]],
    )[0]

    db.rows("CREATE VIRTUAL TABLE shapes USING geopoly(label)")
    invalid_sql = """SELECT geopoly_area(?1), geopoly_json(?1), geopoly_blob(?1),
                            geopoly_contains_point(?1,0,0)"""
    for label, invalid in [("NULL shape", None), ("ordinary invalid text shape", "not a polygon")]:
        result[label] = {
            "unary_and_point": check(label, db.rows(invalid_sql, (invalid,)), [[None] * 4])[0],
            "both_relation_directions": check(
                label, db.rows(relation_sql, (square, invalid)), [[None] * 4],
            )[0],
        }
    result["NULL shape"]["insert"] = check_error(
        db, "INSERT INTO shapes(_shape) VALUES (NULL)", "_shape does not contain a valid polygon",
    )
    db.rows("INSERT INTO shapes(rowid,_shape) VALUES (9,?1)", ("not a polygon",))
    result["ordinary invalid text shape"]["inserted_row"] = check(
        "ordinary invalid text is stored as text",
        db.rows("SELECT typeof(_shape),_shape,geopoly_area(_shape) FROM shapes WHERE rowid=9"),
        [["text", "not a polygon", None]],
    )[0]
    for rowid, label, polygon in [
        (1, "equal", square), (2, "separate", disjoint), (3, "inner", inner),
        (4, "contact", edge_contact), (5, "triangle", low_triangle),
    ]:
        db.rows("INSERT INTO shapes(rowid,label,_shape) VALUES (?1,?2,?3)", (rowid, label, polygon))
    result["table_overlap"] = check(
        "geopoly virtual table overlap",
        db.rows("""SELECT rowid,label,typeof(_shape),geopoly_area(_shape)
                   FROM shapes WHERE geopoly_overlap(_shape,?1) ORDER BY rowid""", (square,)),
        [[1, "equal", "blob", 16.0], [3, "inner", "blob", 4.0], [5, "triangle", "blob", 8.0]],
    )
    result["table_within"] = check(
        "geopoly virtual table within",
        db.rows("SELECT rowid FROM shapes WHERE geopoly_within(_shape,?1) ORDER BY rowid", (square,)),
        [[1], [3], [5]],
    )
    result["null_table_query"] = {
        "bare_overlap": check_error(
            db, "SELECT rowid FROM shapes WHERE geopoly_overlap(_shape,NULL)", "SQL logic error",
        ),
        "scalar_filter": check(
            "the scalar NULL result filters out every row",
            db.rows("SELECT rowid FROM shapes WHERE geopoly_overlap(_shape,NULL)<>0 ORDER BY rowid"),
            [],
        ),
    }

    # Inspect the single box through SQLite's diagnostic scalar. The polygon
    # payload stays binary32 when the mixed profile truncates its index box.
    fractional = rect(-0.75, 0.25, -0.25, 0.75)
    db.rows("CREATE VIRTUAL TABLE fractional_shapes USING geopoly")
    db.rows("INSERT INTO fractional_shapes(rowid,_shape) VALUES (7,?1)", (fractional,))
    result["fractional_index_box"] = check(
        "fractional geopoly index box",
        db.rows("SELECT rtreenode(2,data) FROM fractional_shapes_node"),
        [["{7 0 0 0 0}"]] if int_only else [["{7 -0.75 -0.25 0.25 0.75}"]],
    )
    result["fractional_table_overlap"] = check(
        "fractional geopoly payload and overlap",
        db.rows("""SELECT rowid,geopoly_area(_shape) FROM fractional_shapes
                   WHERE geopoly_overlap(_shape,?1) ORDER BY rowid""", (fractional,)),
        [[7, 0.25]],
    )
    return result
