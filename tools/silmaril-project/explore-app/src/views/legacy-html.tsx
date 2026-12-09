// HTML the view runtime produced (escaped by it), shown inside a native view.
import { useEffect, useRef } from "preact/hooks";

export function LegacyHtml({ html, class: cls, init }: { html: string; class?: string; init?: (el: HTMLElement) => void }) {
  const ref = useRef<HTMLDivElement>(null);
  useEffect(() => { if (ref.current && init) init(ref.current); }, [html]);
  return <div ref={ref} class={cls} dangerouslySetInnerHTML={{ __html: html }} />;
}
