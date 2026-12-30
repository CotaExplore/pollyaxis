import type { ComponentProps, MouseEventHandler, ReactNode } from "react";

export function cn(...parts: Array<string | false | null | undefined>): string {
  return parts.filter(Boolean).join(" ");
}

export function Eyebrow({ children }: { children: ReactNode }) {
  return (
    <p className="font-mono text-xs tracking-widest text-muted uppercase">{children}</p>
  );
}

export function Cite({ section, children }: { section: string; children: ReactNode }) {
  return (
    <blockquote className="border-l-2 border-gilt pl-4">
      <p className="mb-1 font-mono text-xs tracking-widest text-gilt uppercase">{section}</p>
      <p className="font-display text-lg leading-snug text-pretty text-fg">{children}</p>
    </blockquote>
  );
}

export function Panel({
  children,
  className,
  ...props
}: ComponentProps<"section">) {
  return (
    <section {...props} className={cn("rounded-md border border-line bg-surface p-4 md:p-6", className)}>
      {children}
    </section>
  );
}

type ButtonKind = "ghost" | "gilt" | "quiet";

export function Button({
  children,
  onClick,
  pressed,
  disabled,
  className,
  kind = "ghost",
}: {
  children: ReactNode;
  onClick?: MouseEventHandler<HTMLButtonElement>;
  pressed?: boolean;
  disabled?: boolean;
  kind?: ButtonKind;
  className?: string;
}) {
  return (
    <button
      type="button"
      disabled={disabled}
      aria-pressed={pressed}
      onClick={onClick}
      className={cn(
        "inline-flex min-h-11 items-center justify-center gap-2 border px-3 text-left text-sm transition-colors",
        "focus-visible:outline focus-visible:outline-2 focus-visible:outline-offset-2 focus-visible:outline-gilt",
        "disabled:cursor-not-allowed disabled:opacity-40",
        kind === "gilt" && "border-gilt bg-gilt font-medium text-gilt-ink",
        kind === "quiet" && "border-line bg-raised text-fg hover:border-muted",
        kind === "ghost" && "border-line bg-transparent text-fg hover:border-gilt",
        pressed && kind !== "gilt" && "border-gilt text-gilt",
        className,
      )}
    >
      {children}
    </button>
  );
}

export type VerdictTone = "commit" | "reject" | "open" | "hold";

const toneClass: Record<VerdictTone, string> = {
  commit: "border-gilt bg-gilt-dim",
  reject: "border-line bg-bg",
  open: "border-dashed border-muted bg-bg",
  hold: "border-gilt bg-bg",
};

export function Verdict({
  tone,
  kicker,
  title,
  children,
}: {
  tone: VerdictTone;
  kicker: string;
  title: string;
  children: ReactNode;
}) {
  return (
    <div className={cn("min-w-0 break-words rounded-md border p-4", toneClass[tone])} role="status">
      <p className="font-mono text-xs tracking-widest text-gilt uppercase">{kicker}</p>
      <h3 className="mt-1 font-display text-2xl text-balance text-fg">{title}</h3>
      <div className="mt-2 text-sm leading-relaxed text-pretty text-muted">{children}</div>
    </div>
  );
}
