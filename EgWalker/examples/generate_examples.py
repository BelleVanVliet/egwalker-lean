#!/usr/bin/env python3
"""Regenerate the example event graphs in this directory: python3 examples/generate_examples.py examples"""
import json, sys, os, random
out = sys.argv[1]
def ev(r, s, parents, typ, pos, val=None):
    e = {"id": {"replica": r, "seq": s}, "parents": [{"replica": a, "seq": b} for a, b in parents],
         "type": typ, "position": pos}
    if val is not None: e["value"] = val
    return e
def write(name, events, note):
    with open(os.path.join(out, name), "w") as f:
        json.dump({"format": "egwalker-lean-v1", "description": note, "events": events}, f, indent=2)
        f.write("\n")
# 1 sequential
write("01_sequential.json", [
    ev(1,0,[],"insert",0,"c"), ev(1,1,[(1,0)],"insert",1,"a"),
    ev(1,2,[(1,1)],"insert",2,"t"), ev(1,3,[(1,2)],"delete",1)],
  "One author types 'cat' and deletes the 'a'.")
# 2 concurrent insertions at the same position
write("02_concurrent_insertions.json", [
    ev(1,0,[],"insert",0,"A"), ev(2,0,[],"insert",0,"B")],
  "Two replicas concurrently insert at index 0 of an empty document.")
# 3 concurrent insert and delete
write("03_concurrent_insert_delete.json", [
    ev(1,0,[],"insert",0,"A"), ev(2,0,[(1,0)],"insert",0,"X"), ev(1,1,[(1,0)],"delete",0)],
  "Replica 2 inserts 'X' before 'A' while replica 1 concurrently deletes 'A' (index 0 in its own version).")
# 4 concurrent deletion of the same character
write("04_concurrent_deletions.json", [
    ev(1,0,[],"insert",0,"A"), ev(1,1,[(1,0)],"delete",0), ev(2,0,[(1,0)],"delete",0)],
  "Two replicas concurrently delete the same character.")
# 5 divergent histories and a merge event
evs = []; prev = []
for i, c in enumerate("hello"):
    evs.append(ev(1,i,prev,"insert",i,c)); prev = [(1,i)]
base = prev
# alice (replica 1) types " world" at the end
prev = base
for j, c in enumerate(" world"):
    s = 5 + j; evs.append(ev(1,s,prev,"insert",5+j,c)); prev = [(1,s)]
alice_head = prev[0]
# bob (replica 2) concurrently replaces 'h' by 'H'
evs.append(ev(2,0,base,"delete",0)); evs.append(ev(2,1,[(2,0)],"insert",0,"H"))
# alice merges bob's edits and appends '!'
evs.append(ev(1,11,[alice_head,(2,1)],"insert",11,"!"))
write("05_divergent_merge.json", evs,
  "Shared 'hello'; replica 1 types ' world' while replica 2 concurrently replaces 'h' with 'H'; replica 1 then merges and types '!'.")
# 6 same graph, events in a shuffled (non-topological) order
sh = list(evs); random.Random(5535).shuffle(sh)
write("06_divergent_merge_permuted.json", sh,
  "The events of 05_divergent_merge.json in a shuffled, non-topological input order.")
# invalid inputs
write("07_invalid_missing_parent.json", [ev(1,1,[(1,0)],"insert",0,"Z")],
  "Invalid: the parent event (1,0) is missing.")
write("08_invalid_index.json", [ev(1,0,[],"insert",3,"Z")],
  "Invalid: insertion at index 3 of an empty document.")
write("09_invalid_cycle.json", [ev(1,0,[(2,0)],"insert",0,"A"), ev(2,0,[(1,0)],"insert",0,"B")],
  "Invalid: two events that are each other's parent (causal cycle).")
write("10_invalid_duplicate_id.json", [ev(1,0,[],"insert",0,"A"), ev(1,0,[],"insert",0,"B")],
  "Invalid: two different events share the ID (1,0).")
