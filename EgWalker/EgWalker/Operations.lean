namespace EgWalker

/-- An editing operation on a plain-text document. -/
inductive EditOp where
  | insert (index : Nat) (value : Char)
  | delete (index : Nat)
  deriving Repr, DecidableEq

/-- A document is represented as a list of characters. -/
abbrev Document := List Char

/--
Apply one editing operation to a document.

Returns `none` if the operation refers to an invalid index.
-/
def applyOp (doc : Document) (op : EditOp) : Option Document :=
  match op with
  | .insert index value =>
      if index <= doc.length then
        some (doc.insertIdx index value)
      else
        none
  | .delete index =>
      if index < doc.length then
        some (doc.eraseIdx index)
      else
        none

-- Inserting a character into "cat" produces "cats".
#eval applyOp ['c', 'a', 't'] (.insert 3 's')

-- Deleting the first character of "cat" produces "at".
#eval applyOp ['c', 'a', 't'] (.delete 0)

-- Invalid deletion returns none.
#eval applyOp ['c', 'a', 't'] (.delete 10)

end EgWalker
