import Lake
open Lake DSL

package playlist where
  moreLinkArgs := if System.Platform.isWindows then #["-lpsapi"] else #[]

lean_lib Playlist where
  globs := #[.submodules `Playlist]

lean_exe playlist where
  root := `Playlist.Main

extern_lib «playlist_peak» pkg := do
  let src ← inputFile (pkg.dir / "c" / "peak_rss.c") false
  let oJob ← buildO (pkg.buildDir / "c" / "peak_rss.o") src
    #["-I", (← getLeanIncludeDir).toString]
  buildStaticLib (pkg.buildDir / "c" / Lake.nameToStaticLib "playlist_peak") #[oJob]
