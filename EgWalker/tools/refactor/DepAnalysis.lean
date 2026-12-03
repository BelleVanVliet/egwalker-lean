import Lean
open Lean

/-! Usage: lake env lean --run DepAnalysis.lean <mode> <outfile>
  mode = deps : for each EgWalker module, the EgWalker modules whose constants it references
  mode = ranges : source line range of every declaration
  mode = explain : which constants of each imported module are used, and by whom
  mode = fingerprint : name, kind, module, type hash, (definition value hash) of every EgWalker constant -/

def isOurs (m : Name) : Bool := (`EgWalker).isPrefixOf m

def isAuxSuffix (s : String) : Bool :=
  s.startsWith "eq_" || s == "eq_def" || s == "induct" || s == "eq_unfold" ||
  s == "fun_cases" || s == "mutual_induct" || s.startsWith "match_" ||
  s.startsWith "proof_" || s == "splitter" || s.startsWith "_"

/-- Map lazily realized auxiliary constants (equation lemmas, matchers, splitters, ...)
to their user-facing base declaration. Lean generates these in whichever module first
needs them, possibly in several modules, and a matcher of a definition gets a private
name tied to the module that realized it. So their module says nothing about real
dependencies. Genuine private declarations (no auxiliary suffix) are left alone. -/
def baseDecl (env : Environment) (n : Name) : Name := Id.run do
  let mut cur := n
  for _ in [0:6] do
    match cur with
    | .str p s =>
      if isAuxSuffix s then
        let pub := (privateToUserName? p).getD p
        if env.contains p then cur := p
        else if env.contains pub then cur := pub
        else cur := p   -- keep stripping, e.g. `f.loop.match_3.splitter`
      else break
    | _ => break
  return if env.contains cur then cur else n

def modOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

def kindOf : ConstantInfo → String
  | .thmInfo _ => "thm" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec" | .quotInfo _ => "quot"

/-- Normalize private names so that a module move does not change them. -/
def normName (n : Name) : String :=
  let s := n.toString
  if s.startsWith "_private." then
    -- _private.<Module>.0.<decl>
    match s.splitOn ".0." with
    | _ :: rest => "_private." ++ ".0.".intercalate rest
    | _ => s
  else s

/-- Replace private constant names inside an expression by their user-facing names.
Private names embed the defining module, so without this a module move would change
the hash of every statement that mentions a private definition. -/
def normExpr (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => if isPrivateName n then some (.const ((privateToUserName? n).getD n) ls) else none
    | _ => none

/-- Is `n` a compiler-generated `match` auxiliary (`….match_<k>`)? -/
def isMatcherName (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "match_"
  | _ => false

/-- Like `normExpr`, but every reference to a `match` auxiliary is replaced by a
marker carrying the hash of the matcher's own (normalized) definition. Lean
shares a structurally equal matcher between definitions *of the same module*,
so moving one of two definitions with the same `match` to another module
changes the matcher it refers to by name, not by content. With this
normalization the fingerprint depends only on the content. -/
partial def normExprM (env : Environment) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls =>
      if isMatcherName n then
        match env.find? n with
        | some ci =>
          let v := match ci.value? (allowOpaque := true) with
            | some v => (normExprM env v).hash
            | none => 0
          some (.const (Name.mkSimple s!"matcher#{(normExprM env ci.type).hash}#{v}") ls)
        | none => none
      else if isPrivateName n then some (.const ((privateToUserName? n).getD n) ls) else none
    | _ => none

def main (args : List String) : IO Unit := do
  let mode := args[0]!
  let out := args[1]!
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `EgWalker }] {} (trustLevel := 1024)
  let h ← IO.FS.Handle.mk out .write
  if mode == "deps" then
    let mut deps : Std.HashMap Name (Std.HashSet Name) := {}
    for (n, ci) in env.constants.map₁.toList do
      let some m := modOf env n | continue
      unless isOurs m do continue
      let mut refs : NameSet := ci.type.getUsedConstantsAsSet
      if let some v := ci.value? (allowOpaque := true) then
        refs := refs.append v.getUsedConstantsAsSet
      -- structure/inductive: constructors' and parents' types are separate constants
      let mut s := deps.getD m {}
      for r in refs do
        let r' := baseDecl env r
        if let some m' := modOf env r' then
          if isOurs m' && m' != m then s := s.insert m'
      deps := deps.insert m s
    for m in env.header.moduleNames do
      if isOurs m then
        let s := (deps.getD m {}).toList.map toString |>.toArray.qsort (· < ·)
        h.putStrLn s!"{m} : {" ".intercalate s.toList}"
  else if mode == "ranges" then
    -- lines: <decl> <module> <first line> <last line>  (range includes doc comment)
    for (n, _) in env.constants.map₁.toList do
      let some m := modOf env n | continue
      unless isOurs m do continue
      if let some r := declRangeExt.find? (level := .server) env n then
        h.putStrLn s!"{n} {m} {r.range.pos.line} {r.range.endPos.line}"
  else if mode == "explain" then
    -- lines: <module> <- <imported module> : <constant used> (by <user decl>)
    for (n, ci) in env.constants.map₁.toList do
      let some m := modOf env n | continue
      unless isOurs m do continue
      let mut refs : NameSet := ci.type.getUsedConstantsAsSet
      if let some v := ci.value? (allowOpaque := true) then
        refs := refs.append v.getUsedConstantsAsSet
      for r in refs do
        let r' := baseDecl env r
        if let some m' := modOf env r' then
          if isOurs m' && m' != m then
            h.putStrLn s!"{m} <- {m'} : {r'} (by {n})"
          else if m' == m && r' != baseDecl env n then
            h.putStrLn s!"{m} == {m'} : {r'} (by {n})"
  else
    for (n, ci) in env.constants.map₁.toList do
      let some m := modOf env n | continue
      unless isOurs m do continue
      if n.isInternalDetail && !(n.toString.startsWith "_private") then continue
      let valH : String := match ci with
        | .defnInfo d => toString (normExprM env d.value).hash
        | .opaqueInfo d => toString (normExprM env d.value).hash
        | _ => "-"
      h.putStrLn s!"{normName n}\t{kindOf ci}\t{m}\t{(normExprM env ci.type).hash}\t{valH}"
