"""Writes Agree/DecodeStrings00.lean ..: every different instruction of the binary, checked by the kernel,
and Agree/DecodeTable.lean, the table of them. Untrusted: a wrong line makes a proof fail."""
import sys
D='Agree/'
key=lambda b:int.from_bytes(b,'little')+(len(b)<<120)
S=sorted({key(bytes.fromhex(l.split('\t')[1])) for l in open('.lake/instructions.tsv')})
K,P=50,1000
def tree(xs):
    """The one (least key, tree text, proof text) that a list of them makes."""
    if len(xs)==1: return xs[0]
    m=len(xs)//2; a=tree(xs[:m]); b=tree(xs[m:])
    return a[0], f"(.node {b[0]:#x}\n {a[1]} {b[1]})", f"⟨{a[2]}, {b[2]}⟩"
tops=[]
for p in range(0,len(S),P):
    q=p//P; name=f"DecodeStrings{q:02d}"; xs=[]; out=[]
    for i in range(p,min(p+P,len(S)),K):
        j=(i-p)//K; g=S[i:min(i+K,p+P)]
        out.append(f"def keys{j} : List Nat := [\n  "+",\n  ".join(hex(x) for x in g)+"]\n"
          f"theorem agree{j} : ∀ k ∈ keys{j}, Agrees (unkey k) :=\n  Each.of fun _ _ => ⟨by kernel_each, by kernel_each⟩\n")
        xs.append((g[0],f"(.leaf keys{j})",f"agree{j}"))
    t=tree(xs)
    open(D+name+".lean","w").write(f"""module

public import Agree.DecodeSweep

/-!
Instructions of `checker/bin/doppio`, part {q}: {min(P,len(S)-p)} of the {len(S)} different strings of bytes. Lean's kernel
checks by evaluation that Rattle's decoder reads from each what Doppio's decoder reads.
Written by `harness/gen_parts.py`.
-/

@[expose] public section
namespace Agree.Decode.Strings{q:02d}

"""+"\n".join(out)+f"""
def tree : Tree := {t[1]}

theorem agree : tree.All fun k => Agrees (unkey k) :=
  {t[2]}

end Agree.Decode.Strings{q:02d}
""")
    tops.append((S[p],f"Strings{q:02d}.tree",f"Strings{q:02d}.agree"))
t=tree(tops)
open(D+"DecodeTable.lean","w").write("module\n\n"+"".join(f"public import Agree.DecodeStrings{q:02d}\n" for q in range(len(tops)))+f"""
/-!
All {len(S)} different instructions of `checker/bin/doppio`. Written by `harness/gen_parts.py`.
-/

@[expose] public section
namespace Agree.Decode

def table : Tree := {t[1]}

theorem table_agree : table.All fun k => Agrees (unkey k) :=
  {t[2]}

end Agree.Decode
""")
print(len(tops),"parts")
