#let theorem-counter = counter("thm")
#let thm(kind) = (..args) => {
  let a = args.pos()
  let (name, body) = if a.len() == 2 { (a.at(0), a.at(1)) } else { (none, a.at(0)) }
  figure(kind: "thm", supplement: kind, numbering: "1", outlined: false,
    align(left, block(width: 100%, above: 1em, below: .6em, { strong[#kind #context counter(figure.where(kind: "thm")).display("1")#if name != none [ (#name)].]; h(.4em); emph(body) })))
}
#let theorem = thm("Theorem")
#let lemma = thm("Lemma")
#let proposition = thm("Proposition")
#let corollary = thm("Corollary")
#let definition = thm("Definition")
#let algorithm(name, body) = figure(kind: "alg", supplement: "Algorithm", numbering: "1", outlined: false,
  align(left, block(width: 100%, inset: (x: 10pt, y: 8pt), stroke: (top: .7pt, bottom: .7pt), { strong[Algorithm 1 (#name).]; h(.4em); body })))
#let proof(body) = block(width: 100%, above: .6em, below: 1em, { emph[Proof.]; h(.4em); body; h(1fr); $square.stroked$ })
#let paper(title: "", authors: "", abstract: [], doc) = {
  set document(title: title)
  set page(paper: "a4", margin: (x: 2.6cm, y: 2.5cm), numbering: "1")
  set text(font: "New Computer Modern", size: 10.3pt, lang: "en")
  set par(justify: true, leading: .58em, spacing: .85em)
  set heading(numbering: "1.1")
  show heading.where(level: 1): set text(size: 12.5pt)
  show heading.where(level: 2): set text(size: 10.8pt)
  show heading: set block(above: 1.3em, below: .7em)
  set math.equation(numbering: "(1)")
  show math.equation: it => if it.block and not it.has("label") [#counter(math.equation).update(v => v - 1)#math.equation(it.body, block: true, numbering: none)#label("-")] else { it }
  show figure.where(kind: "thm"): set block(breakable: true)
  show figure.where(kind: table): set figure.caption(position: top)
  show figure.caption: set text(size: 9.2pt)
  show table: set text(size: 8.8pt)
  align(center, { text(size: 16pt, weight: "bold", title); v(.4em); text(size: 10.5pt, authors) })
  v(.6em)
  pad(x: 1cm, { set text(size: 9.6pt); align(center, strong[Abstract]); abstract })
  v(.4em)
  doc
}
