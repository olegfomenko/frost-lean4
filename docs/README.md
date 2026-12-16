# FROST in Lean 4: documentation

Machine-checked security proofs for the FROST threshold signature scheme (Komlo–Goldberg, SAC
2020): the protocol, its security games, the hardness assumptions, the reductions, and proofs
checked by Lean's kernel. Start with the overview; each page says what the next one adds.

| Page | Read it to learn |
|---|---|
| [Overview.md](Overview.md) | What the repository contains, the results at a glance, the directory layout, where to start |
| [ReadingLean.md](ReadingLean.md) | The notation, how a game and a security theorem are written in Lean, the naming conventions |
| [Theorems.md](Theorems.md) | The exact statements of the main theorems and what every symbol in them means |
| [ProofGuide.md](ProofGuide.md) | How each main theorem is proved, step by step, with the lemma and file for each step |
| [PaperMap.md](PaperMap.md) | The paper (KG20) figure by figure and claim by claim, and where each item is in Lean |
| [KnownPitfalls.md](KnownPitfalls.md) | Known flaws in proofs of FROST and related schemes, and how each is handled here |
| [Claims.md](Claims.md) | The complete list of claims with all their restrictions, and what is not proved (the repository's README) |
| [reference/Modules.md](reference/Modules.md) | One line per module (generated from the module headers) |
| [reference/Definitions.md](reference/Definitions.md) | One line per definition, as a glossary (generated from the docstrings) |

The `PLAN*.md` files at the top level of the repository are the working notes written while each
phase was developed; they record design decisions and are not kept current.

## Keeping the documentation in step with the code

The two pages under `reference/`, `Claims.md` (a copy of the top-level README with links
adjusted) and the Lean code blocks in `Theorems.md` are produced by

```
python3 scripts/gen_docs.py
```

which copies text from the sources. Run it after changing a statement, a docstring or a module
header. `python3 scripts/gen_docs.py --check` fails if anything is out of date; CI runs it.
The prose in the other pages is written by hand and names lemmas and files, so a rename needs
a search through `docs/`.

## The documentation site

These pages are also published as a site with a sidebar and search, built with
[mdBook](https://rust-lang.github.io/mdBook/) from this folder (`book.toml` at the top level,
chapter list in `SUMMARY.md`) and deployed to GitHub Pages by `.github/workflows/docs.yml` on
every push to `master`. To enable it once: in the repository's settings, under *Pages*, set the
source to *GitHub Actions*. To preview locally:

```sh
mdbook serve --open
```

The pages stay plain Markdown, so they read the same on GitHub. A new page must be added to
`SUMMARY.md`, or the site will not include it.
