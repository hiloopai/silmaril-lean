"""Plan the Explorer's literal SQL and the expanded queries captured by shard-latency.mjs.

python3 query-audit.py /tmp/project.sqlite /tmp/trace.jsonl > /tmp/plans.json
"""
import argparse
import collections
import json
import pathlib
import re
import sqlite3

ROOT = pathlib.Path(__file__).resolve().parents[2] / 'src/project/explore'
# The views assemble SQL from string and template literals. Record continuations too.
LITERAL = re.compile(r'''(?P<quote>["'`])(?P<body>(?:\\.|(?!(?P=quote)).)*)(?P=quote)''', re.DOTALL)
SQL = re.compile(r'^\s*(?:SELECT|WITH\s+\w+\s+AS|PRAGMA\s+\w+)', re.I)
SPACE = re.compile(r'\s+')


def normalized(sql):
    return SPACE.sub(' ', sql.strip()).lower()


def explain(db, sql, params):
    try:
        return [step[3] for step in db.execute('EXPLAIN QUERY PLAN ' + sql, params)]
    except sqlite3.Error as error:
        return {'error': str(error)}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('db', type=pathlib.Path)
    ap.add_argument('trace', type=pathlib.Path, nargs='+')
    args = ap.parse_args()
    db = sqlite3.connect(args.db.resolve().as_uri() + '?mode=ro', uri=True)
    db.execute('PRAGMA query_only=ON')
    traces = {}
    for path in args.trace:
        for line in path.read_text().splitlines():
            if not line.strip():
                continue
            item = json.loads(line)
            sql = item['sql']
            key = normalized(sql)
            route = item.get('route', item.get('view', '')).split('/')[1:2] or ['summary']
            if key not in traces:
                traces[key] = dict(sql=sql, plan=explain(db, sql, item.get('params') or []),
                                   calls=0, maxMs=0, routes=set())
            record = traces[key]
            record['calls'] += 1
            record['routes'].add(route[0])
            record['maxMs'] = max(record['maxMs'], round(item.get('ms', 0), 2))
    for record in traces.values():
        record['routes'] = sorted(record['routes'])
    inventory = collections.defaultdict(list)
    # Start a match only at a string introducer immediately before a SQL verb.
    # Scanning every JS string instead would mistake apostrophes in comments for JS.
    start = re.compile(r'''["'`]\s*(?:SELECT\s|WITH\s+\w+\s+AS|PRAGMA\s+\w+)''', re.I)
    files = sorted((ROOT / 'views').glob('*.js')) + [ROOT / n for n in (
        'core.js', 'table.js', 'data.js', 'db.js', 'router.js', 'provenance.js', 'schema.js', 'view-registry.js')]
    for path in files:
        entries = inventory[str(path.relative_to(ROOT))]
        source = path.read_text()
        for pos in start.finditer(source):
            literal = LITERAL.match(source, pos.start())
            if not literal or not SQL.match(literal['body']):
                continue
            sql = literal['body'].replace('\\"', '"').replace("\\'", "'")
            if sql == 'Select a node':  # UI label in the Wasm graph.
                continue
            cursor = literal.end()
            while continuation := re.match(r"""\s*\+\s*(?=["'`])""", source[cursor:]):
                part = LITERAL.match(source, cursor + continuation.end())
                if not part:
                    break
                sql += part['body']
                cursor = part.end()
            # Capture the stable prefix even for a template with a variable list of placeholders.
            prefix = normalized(sql.split('${')[0])
            shape = re.escape(prefix).replace(re.escape('($)'), r'\(\?(?:,\?)*\)')
            matched = [i for i, key in enumerate(traces) if re.search(shape, key)]
            item = dict(line=source.count('\n', 0, pos.start()) + 1, fragment=sql)
            if matched:
                item['executed'] = matched
            else:
                expanded = sql.replace('($)', '(?)')
                plan = explain(db, expanded, [None] * expanded.count('?'))
                if isinstance(plan, list):
                    item['literalPlan'] = plan
                else:
                    item['requiresExpansion'] = plan['error']
            entries.append(item)
    print(json.dumps(dict(executed=list(traces.values()), sources=inventory), indent=2))


if __name__ == '__main__':
    main()
