// autoresearch's mark (hiloopai/hiloop assets/autoresearch/logo/mark-y.svg): the 11×11 pixel maze
// in the ink of the theme (#121211 light, #EAEAE6 dark: `.brand-mark`'s colour) and its orange
// corner square. explore.html draws the same mark before the app runs.
export function BrandMark() {
  return (
    <svg class="brand-mark" xmlns="http://www.w3.org/2000/svg" viewBox="0 0 11 11" width="20" height="20" shape-rendering="crispEdges" aria-hidden="true">
      <g fill="currentColor">
        <rect x="0" y="0" width="11" height="1" /><rect x="0" y="2" width="5" height="1" /><rect x="6" y="2" width="5" height="1" />
        <rect x="2" y="4" width="3" height="1" /><rect x="8" y="4" width="3" height="1" /><rect x="0" y="6" width="3" height="1" />
        <rect x="6" y="6" width="3" height="1" /><rect x="0" y="8" width="7" height="1" /><rect x="0" y="0" width="1" height="10" />
        <rect x="2" y="2" width="1" height="5" /><rect x="4" y="2" width="1" height="3" /><rect x="6" y="0" width="1" height="9" />
        <rect x="8" y="2" width="1" height="5" /><rect x="10" y="2" width="1" height="3" />
      </g>
      <rect x="0" y="10" width="1" height="1" fill="#FF6600" />
    </svg>
  );
}
