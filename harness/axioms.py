"""Prints the names of the axioms in an export of `leanexport`, given as the argument."""
import json
import sys

names = {0: ""}
for line in open(sys.argv[1]):
    if '"axiom"' not in line[:12] and '"in"' not in line[:8] and '"str"' not in line[:8] and '"num"' not in line[:8]:
        continue
    row = json.loads(line)
    if "axiom" in row:
        print(" ", names[row["axiom"]["name"]])
    elif "in" in row:
        part = row.get("str") or row.get("num")
        prefix = names[part["pre"]]
        names[row["in"]] = (prefix + "." if prefix else "") + str(part.get("str", part.get("i")))
