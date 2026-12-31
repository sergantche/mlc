# MLC Scripts

Utility scripts for Lean dependency-graph generation, progress reporting, and
local serving. They use the Python standard library; the map of the Progress tab
also needs `numpy` (`pip install -r scripts/requirements.txt`).

The interactive graph is one 2D figure, the proof spine (`spine_graph.py`):

```sh
make graphs
make serve
```

`export_dependencies.lean` supplies constants from elaborated types and proofs.
Generation checks reachability, acyclicity and the axiom frontier, checks that
the milestones of the spine form a consistent order in the graph, then writes
`site/` with one HTML page (an inline SVG of about 200 elements, laid out by the
generator) and the progress files. The page has hover tracing, a side panel, a
search over the declarations, zoom, category filters, the counts of theorems and
declarations by level of the spine (in Lean `lemma` and `theorem` declare the same
thing, so both count as theorems), the **Problem 4.3** and **Problem 4.4** views (see
`problems.py` below) and the **Progress** tab (the controls of the
figure disappear there).

`problems.py` and `problem_graph.py` draw the decomposition of Problems 4.3 and 4.4 into trees of
statements, down to the leaves, from `docs/problems/*.json` (five clusters, 144 nodes, written by
research agents with a breadth-first search over the literature and over other areas of
mathematics: each node has a statement, how its children combine, a status, sources marked as read
or named, analogies with a verdict, and pitfalls) and from the extensions of the decomposition
wave in `docs/problems/ext/*.json` (eleven files, 2046 more nodes, fifteen levels below Problem
4.3 and thirteen below Problem 4.4, with the cluster `FD` of the foundations of the dictionary as
context of Problem 4.3). An extension names the Lean theorems that prove a node exactly (`lean`),
that bear on it (`related`), that state it (`lean_stmt`) and that prove it from its children
(`edge`, with `partial` when the theorem proves an abstraction); the file also has the findings of
the referees (`notes`, `review`). The page shows each tree as a collapsible figure
(`#p43`, `#p44`; `#p43=G.3.1` selects a node) and as an indented outline (`View: outline`, better
for the deep levels), with the picture of the decomposition by level, a selector that opens the tree
to a level, a filter for each status, one for the areas of
the analogies, a frontier mode (only the subtrees with an open leaf), a search, a panel with the
statement, the Lean theorems (links into the sources), the sources, the pitfalls and the notes of
the referee, and below the tree the process log: the updates of the ledger that bear on the
problem, whose nodes a click rings. A node counts as proved only when a Lean theorem listed in
`problems.PROVED` or in an extension exists (`test_problems.py`); the state of a node follows three
rules: a node that Lean proves exactly while a statement below it is still to do is shown as
open (the theorems prove an abstraction and are listed as related), a provable node that an edge
theorem proves from closed children is closed, and the route to a retired lemma is moot.

`docs/problems/register.json` is the register of the open statements: the leaves of the trees that
are open, unclear or provable and not formalized, grouped into distinct statements (each leaf in one
entry; `test_problems.py` checks the coverage). `problems.py` loads it into the payload, with the
leaves that no entry covers (`register_gap`), `problem_graph.py` shows it under each tree (the groups
fold, a leaf links its entry, a button in the head jumps to it), and the appendix of the report lists
the groups and the irreducible statements.

`docs/problems/closures/*.json` are the closures of entries of the register by the library of the
foundations (`Mlc/Foundations`): `problems.py` applies them to the leaves (closed: proved;
partial: bearing on them; refuted: false), gives each entry of the register a status, lists the
headline theorems of the library in the report, and `check` rejects a closure that names an
unknown entry or node or a missing declaration. `docs/experiments/<name>/results.json` are
numerical experiments on entries (verdict `evidence for`, `evidence against` or `inconclusive`,
with the report and the figures), shown in the register.

`wave.py` names the clusters of the decomposition wave and the Lean modules of
`Mlc/Research/Wave/`, and the areas of the library of the foundations in `Mlc/Foundations/`: `spine_graph.py` draws one bud of the spine per cluster, and the generator
adds the declarations of a cluster that no other declaration of the wave uses to the roots of the
reachability check. The wave modules are generated from the files that the agents wrote; the
milestones "Wave 1 · …" of `progress_report.py` read the headline theorems.

`programme.py` is the catalogue of the programme for Problems 4.3 and 4.4: the
eight classes of boundary parameters, the fourteen statements of the programme (the
fields of `MLC.Research.ProgrammeInput` in `Mlc/ProgrammeRoot.lean`, named
"Lemma T", "Lemma G", and so on as nodes of the graph), their sources, and the
status of each: open while it is a field (a hypothesis) of a proposed reading,
literature-motivated (`kind` published) while the literature suggests it and the
development takes it as a hypothesis (the dictionary is a parameter, so it is a hypothesis about
the dictionary, and the bridge from the published theorem is not formalized), reduced when a Lean
theorem of `LevelGeometry.lean` derives it from a geometric statement about the level sets of
the dictionary (the statement is itself open, and the lemma stays a field; the generator reads
the sources without their comments and checks that the theorem has a hypothesis, that its
conclusion, the type after the colon of its signature, is the definition of the lemma at the
dictionary of a level geometry (`LG.toGeometry.Target`), and that the theorem depends on it in
the graph, so a theorem that mentions the lemma among its hypotheses only, one without a
hypothesis and one that a comment holds do not count),
and proved once its theorem exists. The generator fails if the catalogue and the Lean
structure disagree; the
graph draws the statements as nodes, and the progress report derives the classes
component of the Coverage-Uncertainty Profile and the tiles "Open programme
statements" and "Classes with a Lean certificate" from the catalogue.

`typology.py` renders the cards that follow the table of the updates on the **Progress**
tab (and `progress_types.tex` for the report): the hierarchy of the types out of which `M`
and its boundary are assembled (the interior with its hyperbolic components; the boundary as a
skeleton of dimension at most 1 and a wild part of dimension 2, and as the classes of the
programme) with the status of the statements of every class; the characteristic fragments of
`M` (valleys, rabbit, airplane, ...) as numerical thumbnails placed in the hierarchy and in the
three regimes of the survey; the objects that the formalization adds, with the classes whose
statements depend on them and a timeline of their milestones; and the dimension ladder. The
statuses are computed from the Lean sources, the dependency of a class on an object from the
dependency graph of the declarations (`object_usage`, passed in by
`generate_dependency_graph_site.py`, which warns on stderr when the certified grid enters the
cone of a statement, the case in which the grounds for keeping the depth would lapse; an object
in no cone is labelled as such; a standalone run of `progress_report.py` has no graph and
marks no class), the thumbnails by an escape-time rendering with a distance estimate (an
illustration that the Lean proof does not use), and the census of the components by the
necklace formula. `scripts/test_typology.py` checks the hierarchy, the objects, the usage
computation on a small graph, that every pointer to a Lean declaration exists under its full
name, the form of a reduction (the theorems that must not count among them), the counts of
declarations of the objects (comments and attributes), that every milestone of the ledger has an
object, the census against the roots of the Gleason polynomials and the pixels of the
thumbnails.

`gallery.py` draws a picture of every object of the table of the objects, in the card of the
object: an example of it in the parameter plane (`c`), in the dynamical plane of one polynomial
(`z`), or a diagram of its model (the Feigenbaum tower, the round nest around `Z_3`, the rings
around the Misiurewicz point `i`, the levels of the Feigenbaum polynomial, the Siegel disk of the
golden mean as the model of a collar, the pullback of a ring along `z² − 1`, the skeleton of the
boundary, the crops of the map of the certified regions, ...). The cards are grouped by the plane
in folds and say how large the object is, when it was first mastered and which classes depend on
it; the matrix of the objects and the classes and the timeline are folds of their own. The
renderings are numerical (`plane.py` holds the panels with their overlays in the coordinates of the
plane, `typology.render_fragment` and `typology.julia_rgb` the rasters), the overlays are computed
or drawn schematically as each caption says, and no Lean statement uses them. The labels inside
the pictures are typeset: `plane.note` reads `$...$` (letters in italics, `_` and `^` as smaller
shifted runs, Greek letters and symbols by name), and a label that names an unknown command fails
the build. `scripts/test_gallery.py` checks that every object has a
picture, that every Lean name that a caption cites exists, that the figures are well-formed SVG
with unique ids, that no label is left as plain text with a script in it, and the numbers behind
the pictures (the angles of the self-similar points as fixed points of
substitutions, the domains of the levels inside their ranges, the `2^p` preimages of a ring, the
tower of unbounded type, the dilatation of the chart).

`subsets.py` is the catalogue of the subsets of `M` that the formalization introduces in addition
to the characteristic fragments: `M` and its envelope, the interior and the cores of the windows,
the boundary (`Unresolved`), the grid layers, the skeleton, the roots, the wild part, the boundary
parameters with no indifferent cycle, the classes of the dictionary, the eligible set and the
residual, the little copies, the chains and their kernels, the necklace points, the Molecule and
the pieces of a nest. Every set has a parent (the hierarchy is a tree with `M` at the root), a
status (defined in Lean, a family given as an argument, assigned by the dictionary, a finite
stage), the Lean names that define it or state a property of it, and a picture in the parameter
plane. It writes the card of the page and the table `progress_subsets.tex` of the report;
`scripts/test_subsets.py` checks the tree, that every Lean name exists, and that the pictures are
well-formed and typeset.

`fold.py` makes every card of the page after the map a collapsible `<details>` with a stable id
(`sec-updates`, `sec-types`, `sec-fragments`, `sec-subsets`, `sec-objects`, `sec-ladder`,
`sec-necklace`, `sec-routes`; the groups inside them are folds too). The first part (the tiles,
the profile and the map) stays open. The state of the folds is kept in the browser
(`localStorage`), the buttons "Expand all" and "Collapse all" act on every fold, and a link
`#progress/<id>` (or `#gal-…`, `#sub-ss-…`) opens the folds that contain its target and scrolls to it.

`necklace.py` is the numerics and the text of the necklace statement (towers of the `1/q` bulbs by
Newton's method and multiplier path following, the centers and the boundaries of the hyperbolic
components by Aberth's method, the two figures, the exact statement in five parts with the proof of
each in brief and the Lean names that carry it); it writes the figures and two TeX files of
Appendix A of the report, and `scripts/test_necklace.py` checks the
numbers (the Feigenbaum constants, exact periods, the census of the components) and that every
Lean name of a claim exists.

`progress_report.py` renders the **Progress** tab and the LaTeX report from the
progress ledger (below); it reads no Git history. The tab shows the certified resolved
share `100% − μ*(R) / 4π` of the unresolved set `R` as a number, with the tiles that
measure the proof structure (open root problems, open statements of the programme,
classes with a Lean certificate), then the map of `M` with the list of the updates that
certified its regions (the map on the left, the list on the right), then the table of the
updates after the literature baseline (number, date, description, share, and what it
resolved; an update with a layer on the map also has a dot of the colour of its layer, in
the table and in the list). The share is a by-product of the kernel-checked grid: the
cells that no certificate removes form a neighbourhood of `∂M` at the resolution of the
grid, which shrinks with the depth and measures no progress on Problems 4.3 and 4.4. The
literature baseline (update 0) is the state of the literature: MLC follows from Dudko's
Problems 4.3 and 4.4, which stay open. The area `4π` only normalizes the scale of the
share, the area of the parameters that the published theorems leave open is unknown
(expected to be small, without a certificate), and the baseline row claims no unresolved
area; no reduction factor relative to the literature is shown anywhere. The map marks the
parameters certified by each update: `map_raster.py` composites the coverage masks of the
grids (2080 × 2000 pixels, from `docs/progress/layers`) into one PNG that the SVG
embeds, since the 600 000 certified rectangles of the grids as vector paths weigh 18 MB and
some browsers draw nothing for them; the axes, the disks and the numerical outline of `∂M`
stay vector. Texts with formulas are written with `$...$` TeX math and rendered as TeX for
the report and as HTML for the page. The same data feeds `docs/mlc_progress.tex` through
`progress_commits.tex`, `progress_routes.tex`, `progress_types.tex`, and `progress_map.svg`. The "Planned
residual reduction" of the routes is a relative planning prior for the set that the
published theorems leave open and has no relation to the area of the grid. The share
`100%` corresponds to `R = ∅` (MLC), but a nonempty `R` of measure zero would also give
it, so the share is read with the count of open root obligations.

**The progress ledger.** The table and the map are stored in the repository tree, so that
they survive squash merges, rebases and deleted branches, and the report needs no Git
history or tags:

```text
docs/progress/ledger.json        an array of updates, oldest first
docs/progress/layers/<id>*.png   8-bit grayscale coverage masks (2080 × 2000 pixels)
```

An entry has a stable `id`, the `timestamp` of the decision, the `subject` (the title),
an `area_note` (a sentence for the column "What it resolved"), the metrics of the tree
(`grid`, `area_exact`, `debt_percent`, `area_upper_percent`, `area_symbols`,
`open_frontier`, `open_lemmas`, `classes_share`, `milestone_weight`, `milestones`) and,
for an update that certifies grid cells, a `layer`: the colour of its dot and its masks.
The number of an update is its position (the baseline is 0), computed when the page is
rendered. The mask `<id>.png` marks the cells that the update certified inside `M`; the
latest grid update also keeps `<id>.open.png`, the cells that its grid leaves open. A
sample `v` of a mask is the coverage `v / 255` of the pixel. The three grids of the first
classifier (updates 7–9, before the Taylor models) exist only as their stored masks.
`progress_ledger.py` holds the library and the command line:

```sh
python3 scripts/progress_ledger.py add --title "Refine the grid to depth 14" --note "Depth 14 for Re c < 0."
python3 scripts/progress_ledger.py add --title "..." --staged      # metrics of the staged tree
python3 scripts/progress_ledger.py add --title "..." --date 2026-12-01   # an earlier decision date
python3 scripts/progress_ledger.py check                           # the ledger lags the tree?
python3 scripts/progress_ledger.py list
```

`add` computes the metrics of the working tree (or of the staged tree), appends an update
with the next colour of the palette when the update lowers the unresolved area of a grid,
writes the masks of that grid from the hint streams of its tiles (`Mlc/GridTiles`), and
removes the mask of the unresolved cells of the previous grid update; it needs `numpy` only
for a grid update. `check` exits with status 1 when the ledger is malformed (a missing mask,
a repeated id) or when its last update differs from the tree in the resolved share, the
milestones, the classes, the open statements or the grid; a change of `PROGRESS_MILESTONES`
or of the catalogue in `programme.py` changes the metrics of the same Lean tree and needs
an update too.

The fork allows Lean commits without any new milestone. When a tracked metric changes,
run `python3 scripts/progress_ledger.py add --staged --title "..."` with the relevant
changes staged, then stage `docs/progress`. CI runs `python3 scripts/check_progress.py --ledger`
to check consistency. To include the update in `docs/mlc_progress.pdf`, run
`make report-pdf` and stage the PDF. A squash
merge brings the entries and the masks of the branch with it. When two branches both
append updates, resolve the conflict of `ledger.json` by keeping both sides in the order
of their dates.

The map is drawn by `map_raster.py`; `make test-scripts` runs `scripts/test_map_raster.py`
(the pixel coverage against a direct computation, the PNG codec),
`scripts/test_progress_ledger.py` (recording, the lag check, a squash merge, the masks, the
numbering and the hook, on temporary repositories) and `scripts/test_typology.py`.

The upstream progress policy remains available through `make check-progress`.
This optional command compares staged Lean changes with HEAD and records an
update for qualifying changes. The fork's pre-commit hook only checks report
references. The classes
and the statements of the programme for Problems 4.3 and 4.4 are catalogued in
`scripts/programme.py`.

`grid_hints.lean` is the search program of the certified grid, compiled natively
by `lake build gridhints`. It subdivides squares that it cannot certify and
writes a stream of natural numbers, the hints: `0` marks an unresolved finest
cell, `1` a split, and a larger number a certificate (outside `M` after `n`
steps of the first-order model, or inside `M` by a moving disk of period `p`).
`refine_grid.py` reads the tiles of the current grid, runs the search on the
unresolved finest cells of the selected blocks (`--blocks first:last`) in parallel,
one level deeper, and writes the new hint streams; `--plan N` splits the work into
N ranges of blocks with about equal kernel cost. Inside certificates are limited to
`--cap` steps, because the kernel pays one step of the model for each step of a
certificate. `generate_grid_tiles.py --hints FILE` cuts the streams into tiles of
bounded kernel cost and writes independent modules `Mlc/GridTiles/G<block>_<part>.lean`
(a block is four consecutive root squares of the upper half-plane and has one depth;
each module states its own depth, so the modules of blocks that were not refined stay
byte-identical and Lake does not rebuild them; each running module needs a few GB of
memory). It also writes `Mlc/GridCertified.lean`, which sums the weighted counts of the
modules and proves the area bound. The kernel checks every certificate, so the search
needs no proof. The progress tooling reads `gridCells` and `gridDepth` from these files,
and `progress_ledger.py add` replays the hint streams of the current tiles to write the
masks of the layer of a grid update. The note of a grid update in the table is the `--note`
of the update.

## The kernel-checked grid

`Mlc/GridDefs.lean` defines fixed-point first-order models of the critical orbit: for every
parameter `c` of a square, the `n`-th iterate lies within `e` of `m + d (c - c₀)`, where `d` is
the derivative at the center `c₀`. The model follows the phases of the derivative and stays
sharp where a disk enclosure grows by large factors. A square lies outside `M` if the model
leaves the disk of radius 2 after `n` steps, and inside `M` if a moving disk centered at the
model returns into itself after `p` steps, so that every parameter of the square has a bounded
critical orbit. The kernel verifies every hint (`Sq.certify`) and counts the unresolved finest
cells (`verifyTree`); `Mlc/GridTMCertificate.lean` proves that the verified squares lie outside
`M` or inside `M`, so the unresolved cells cover `M ∖ int M` and the same count bounds the area
of every residual set (`unresolved_volume_le_grid`). The upper half-plane is covered by tiles and
the lower half follows by conjugation symmetry. The count is checked by kernel reduction
(`decide +kernel`; the library never uses `native_decide`) in the generated modules `Mlc/GridTiles/G*.lean`,
which import only `Mlc.GridDefs`.

`coarsen_grid.py` replaces the subdivision of a region by one coarser square with a long inside
certificate: near the border of a hyperbolic component a coarse square costs the kernel the same
per unit of area as a fine one. Coarsening the shells changes the modules of most blocks, so its
check is a full rebuild.

The depth-13 grid has 14,420 modules (18.5 MB of source) and about 48 CPU hours of kernel work,
about 13 seconds and 1.4–2.4 GB of memory per module; Lake runs as many modules at once as the
machine has cores, so a machine with little memory needs fewer parallel jobs. The aggregator
`Mlc/GridCertified.lean` needs a thread stack larger than the default of 8 MB (`weakLeanArgs` in
`lakefile.lean`, which stay out of the build trace). The build outputs of the modules are 8 GB
(`.olean` and `.c` files); [continuous integration](../docs/ci.md) keeps them between runs, and
`make seed` publishes the local outputs for the first run after a change of the grid.
