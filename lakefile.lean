import Lake

open Lake DSL

package fpt

require mathlib from git "https://github.com/leanprover-community/mathlib4" @
  "56a005855ea17e0b0958f73ec801ae140b0a1679"
require «weil-conjectures» from git "https://github.com/formal-arithmetic-geometry/weil-conjectures.git" @
  "2312277d9fb6bd4e1b92a15e9d9c5854e2dc8ea6"
require hilbert10 from git "https://github.com/cameronfreer/hilbert10" @
  "c979f0267fc892730f87814d87a8c851aadd72eb"
require Nyll from git "https://github.com/n-yamaguchi-0729/ClassFieldTheory.git" @
  "b9a2dddbf076eb96b768c333fd828d339ab3d9eb"
require TauCeti from git "https://github.com/TauCetiProject/TauCeti.git" @
  "1f9b4414105d86e487a4ac4c3d3397076a44d0d2"

@[default_target] lean_lib Fpt

lean_lib FptChallenge where
  roots := #[`FptComparator.Challenge]

lean_lib FptSolution where
  roots := #[`FptComparator.Solution]

/-- Apply a compatibility patch only to the dependency revision it was written for. -/
private def applyPinnedPatch (project dep : Package) (rev file : String) : IO Unit := do
  let git := fun args => IO.Process.output { cmd := "git", args, cwd := some dep.dir }
  let head ← git #["rev-parse", "HEAD"]
  unless head.exitCode == 0 && head.stdout.trimAscii == rev do
    throw <| IO.userError s!"Review patches/{file} for this {dep.prettyName} revision."
  let patch := (← IO.FS.realPath (project.dir / "patches" / file)).toString
  if (← git #["apply", "--reverse", "--check", patch]).exitCode == 0 then return
  let result ← git #["apply", patch]
  unless result.exitCode == 0 do
    throw <| IO.userError s!"Applying patches/{file} failed. {result.stderr}"

private def patchNyll (project nyll : Package) : IO Unit := do
  for file in #["nyll-weil-homology.patch", "nyll-weil-pi1.patch",
      "nyll-weil-scheme-modules.patch"] do
    applyPinnedPatch project nyll "b9a2dddbf076eb96b768c333fd828d339ab3d9eb" file

private def patchTauCeti (project tau : Package) : IO Unit := do
  for file in #["tauceti-weil-imports.patch", "tauceti-weil-algebra.patch",
      "tauceti-weil-coinduced.patch", "tauceti-projective-prime.patch",
      "tauceti-scheme-names.patch", "tauceti-line-bundle-names.patch",
      "tauceti-transcendental-powers.patch", "tauceti-project-imports.patch",
      "tauceti-relative-cartier.patch", "tauceti-nyll-sheaves.patch"] do
    applyPinnedPatch project tau "1f9b4414105d86e487a4ac4c3d3397076a44d0d2" file

post_update project do
  let some nyll ← findPackageByName? `Nyll | error "Nyll dependency is missing"
  let some tau ← findPackageByName? `TauCeti | error "TauCeti dependency is missing"
  patchNyll project nyll
  patchTauCeti project tau

/-- Apply the Nyll compatibility patches offline. -/
script «patch-nyll» do
  let project ← getRootPackage
  let some nyll ← findPackageByName? `Nyll | error "Nyll dependency is missing"
  patchNyll project nyll
  return 0

/-- Prepare both pinned dependencies when building directly from the locked manifest. -/
script «patch-deps» do
  let project ← getRootPackage
  let some nyll ← findPackageByName? `Nyll | error "Nyll dependency is missing"
  let some tau ← findPackageByName? `TauCeti | error "TauCeti dependency is missing"
  patchNyll project nyll
  patchTauCeti project tau
  return 0
