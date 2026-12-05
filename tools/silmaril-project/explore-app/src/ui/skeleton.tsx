// Placeholders with the shape of what is coming, so content replaces them without moving.

export function Line({ w = "100%", h = 12 }: { w?: string | number; h?: number }) {
  return <span class="skel" style={{ width: typeof w === "number" ? `${w}px` : w, height: `${h}px` }} aria-hidden="true" />;
}

export function SkeletonRows({ rows = 8, cols = 4 }: { rows?: number; cols?: number }) {
  return (
    <div class="card table-card" aria-hidden="true">
      <div class="skel-table">
        {Array.from({ length: rows }, (_, r) => (
          <div class="skel-row" key={r}>
            {Array.from({ length: cols }, (_, c) => <Line key={c} w={`${[22, 38, 14, 26][c % 4] + ((r * 7 + c * 3) % 9)}%`} />)}
          </div>
        ))}
      </div>
    </div>
  );
}

export function RouteSkeleton() {
  return (
    <div class="page" aria-busy="true" aria-label="Loading">
      <div class="page-head"><Line w={120} h={10} /><Line w={280} h={26} /><Line w="55%" /></div>
      <div class="kpis">{[0, 1, 2, 3].map((i) => <div class="kpi" key={i}><Line w={90} h={10} /><Line w={70} h={24} /><Line w="80%" /></div>)}</div>
      <SkeletonRows />
    </div>
  );
}
