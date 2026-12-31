-- The lemmas under "From Doppio" follow proofs of Doppio (Doppio/Headline/Proof.lean and Doppio/Safe/Layer.lean),
-- Apache License 2.0, changed: they are about any layout, not only about that of the bytes.
module

public import Agree.Along.Runs
public import Doppio.Headline.Parts
public import Doppio.Headline.Safety
public import Doppio.Safe.Whole
import all Doppio.Start.Text

/-!
# Doppio's theorem in any layout that has the tables at their place

Doppio proves of its start code and its checker, for every layout, that each run ends safely
(`ConLecheX86.Start.Safe.start_safe`), and uses it at the layout of the bytes. `Home` says what a layout needs for
this: the two tables lie where the file has them, and the checker's code lies inside the file's bytes. `Home.live` is
the theorem there.
-/

public section
namespace Agree.Along
open Kraken (Labels label! WellFormedLayout Layout)
open Kraken.X64
open Doppio Doppio.Bytes Doppio.Machine
open ConLecheX86.Check ConLecheX86.Text ConLecheX86.Start
open ConLecheX86.Start.Safe (Sets ReadingA ArgsA start_safe blockIn_of_lt)
open X86WP.Heap

variable {f : File} {code ro : Program}

/-- **What a layout of the start code and a rest needs.** -/
structure Home (Λ : Layer f code ro) (rest : Program) [W : WellFormedLayout (Start.code ++ rest)] : Prop where
  shape : Shape (host rest)
  startRo : ∃ K, PartAt Λ.labels (Start.code ++ rest) W.toLayout Λ.pStartRo K
  textRo : ∃ K, PartAt Λ.labels (Start.code ++ rest) W.toLayout Λ.pTextRo K
  text : ∃ K, code.IsInfixAt (Start.code ++ rest) K ∧ ∀ x, @V2.CodeSet (host rest) code K x → f.image x

/-! ## From Doppio -/

/-- A part with no instruction ends as many bytes after its beginning as its directives take. -/
theorem walk_data {L : Labels} {s : Section} : ∀ {ds : Program} {o o' : Nat},
    (∀ d ∈ ds, isInstrDir d = false) → @walk L s o ds = some o' → o' = o + (ds.map minSize).sum
  | [], o, o', _, h => by simpa using (Option.some.inj h).symm
  | d :: ds, o, o', hd, h => by
    obtain ⟨o1, h1, h2⟩ := Option.bind_eq_some_iff.mp (show (@Bytes.step L s o d).bind _ = some o' from h)
    have ih := walk_data (fun d' hd' => hd d' (List.mem_cons_of_mem _ hd')) h2
    rw [List.map_cons, List.sum_cons]
    cases d with
    | label l => obtain ⟨rfl, -⟩ := @step_label L s _ _ _ h1; rw [ih]; show _ = _ + (0 + _); omega
    | byteArray arr => obtain ⟨rfl, -⟩ := @step_byteArray L s _ _ _ h1; rw [ih]; show _ = _ + (arr.size + _); omega
    | word n e => obtain ⟨rfl, -⟩ := @step_word L s _ _ _ _ h1; rw [ih]; show _ = _ + (n + _); omega
    | instr i => exact nomatch hd _ List.mem_cons_self
    | align _ _ => exact nomatch h1
    | nop _ => exact nomatch h1
    | nops _ => exact nomatch h1

/-- The bytes of the image of a placed part's data directives are bytes of the part. -/
theorem imageAt_part {L LL : Labels} {prog : Program} [W : WellFormedLayout prog] {p : Part} {K : Nat}
    (hK : PartAt L prog W.toLayout p K) (hfit : p.s.addr + p.o' < 2 ^ 64) {x : Nat}
    (h : @V2.ImageAt LL (fun i => prog.toExecutable.addrOf (K + i)) p.ds x) :
    p.s.addr + p.o ≤ x ∧ x < p.s.addr + p.o' := by
  obtain ⟨i, d, hd, hx⟩ := h
  have hlt : i < p.ds.length := (List.getElem?_eq_some_iff.mp hd).1
  obtain ⟨oi, oi', h1, h2, h3⟩ := @walk_at L p.s _ _ _ hK.seg.holds _ _ hd
  have haddr : prog.toExecutable.addrOf (K + i) = p.s.at oi := hK.seg.addr hK.addr (Nat.le_of_lt hlt) h1
  have hlo : p.o ≤ oi := @walk_le L p.s _ _ _ h1
  have hhi : oi' ≤ p.o' := by
    obtain ⟨o₂, h4, h5⟩ := @walk_take L p.s _ _ _ hK.seg.holds (i + 1)
    obtain rfl : o₂ = oi' := Option.some.inj (h4.symm.trans h3)
    exact @walk_le L p.s _ _ _ h5
  have hstep := @step_le L p.s _ _ _ h2
  have hx' : V2.InBlock (p.s.at oi).toBitVec (@dirImage LL d (p.s.at oi)).length x := by
    have hx0 : V2.InBlock (prog.toExecutable.addrOf (K + i)).toBitVec
        (@dirImage LL d (prog.toExecutable.addrOf (K + i))).length x := hx
    rw [haddr] at hx0
    exact hx0
  have hlen : (@dirImage LL d (p.s.at oi)).length ≤ oi' - oi := by
    cases d with
    | label l => exact Nat.zero_le _
    | instr i => exact Nat.zero_le _
    | byteArray arr =>
      obtain ⟨rfl, -⟩ := @step_byteArray L p.s _ _ _ h2
      show (arr.data.toList.map (·.toBitVec)).length ≤ _
      rw [List.length_map, Array.length_toList]
      show arr.size ≤ _
      omega
    | word n e =>
      obtain ⟨rfl, -⟩ := @step_word L p.s _ _ _ _ h2
      show ((Int.toBytes n _).map (·.toBitVec)).length ≤ _
      rw [List.length_map, Int.toBytes_length]
      omega
    | align _ _ => exact nomatch h2
    | nop _ => exact nomatch h2
    | nops _ => exact nomatch h2
  obtain ⟨j, hj, rfl⟩ := hx'
  have e : (p.s.at oi).toBitVec.toNat = p.s.addr + oi := at_toNat (by omega)
  rw [e, Nat.mod_eq_of_lt (by omega)]
  omega

theorem emp_sepConj (P : SepProp) : (emp ∗ P : SepProp) = P := by
  apply SepProp.ext
  funext h
  apply propext
  constructor
  · rintro ⟨h₁, h₂, -, rfl, e1, e2⟩
    have e1' : h₁ = Heap.empty := e1
    subst e1'
    exact e2
  · intro e
    exact ⟨Heap.empty, h, ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩, rfl, rfl, e⟩

/-- A loaded segment's bytes are bytes of the image. -/
theorem image_of (Λ : Layer f code ro) {g : Segment} (hg : g ∈ [Λ.start, Λ.startRo, Λ.text, Λ.textRo]) {x : Nat}
    (h1 : g.addr ≤ x) (h2 : x < g.addr + g.filesz) : f.image x :=
  ⟨g, by rw [Λ.loaded_eq]; exact hg, h1, by rw [Λ.memsz_eq g hg]; exact h2⟩

theorem textRo_fits (Λ : Layer f code ro) : (Λ.textRo.section f).addr + (Λ.textRo.section f).size < 2 ^ 64 := by
  have h := Λ.order.2.2.2
  show Λ.textRo.addr + Λ.textRo.filesz < 2 ^ 64
  omega

/-- At the entry the 8 bytes below the stack pointer may be written, and the command line's bytes are `ArgByte`. -/
theorem readingA_entry (args : List (List UInt8)) (p0 : Proc) :
    ReadingA (ArgByte args p0) (Writable p0) p0.m.data.dmem args p0.m.data.regs.rsp.toBitVec p0.m.data.dmem where
  slot := blockIn_of_lt (by omega) fun x hx => Or.inr (by
    show (BitVec.ofNat 64 x.toNat - (p0.m.data.regs.rsp.toBitVec - 8#64)).toNat < 8
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hx)
  mono := fun _ h => h
  args :=
    { cells := fun x hx => Or.inl (by
        show (BitVec.ofNat 64 x.toNat - p0.m.data.regs.rsp.toBitVec).toNat < 8 * (args.length + 1)
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact hx)
      bytes := fun j hj p hpa x hx => Or.inr ⟨j, hj, p, hpa, by
        show (BitVec.ofNat 64 x.toNat - p).toNat ≤ args[j].length
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact hx⟩ }

namespace Home
variable {Λ : Layer f code ro} {rest : Program} [W : WellFormedLayout (Start.code ++ rest)] (H : Home Λ rest)
include H

/-- A label of the start code's tables, with `n` bytes of data from it on, is the address of a block of the file's
image. -/
theorem text_block {i n : Nat} {lbl : Kraken.Label} (hd : Start.rodata[i]? = some (.label lbl))
    (hn : ((Start.rodata.take i).map minSize).sum + n ≤ (Start.rodata.map minSize).sum) :
    BlockIn f.image (@label! (@Host.exe (host rest)).labels lbl).toBitVec n := by
  obtain ⟨K, hK⟩ := H.startRo
  have hi : i < Start.rodata.length := (List.getElem?_eq_some_iff.mp hd).1
  have data : ∀ d ∈ Start.rodata, isInstrDir d = false := no_instr start_ro_data
  have e : @label! (@Host.exe (host rest)).labels lbl = (Start.code ++ rest).toExecutable.addrOf (K + i) :=
    label_at! ((hK.seg.sits i hi).trans hd)
  rw [e]
  obtain ⟨oi, h1, -⟩ := @walk_take Λ.labels (Λ.startRo.section f) _ _ _ hK.seg.holds i
  have haddr : (Start.code ++ rest).toExecutable.addrOf (K + i) = (Λ.startRo.section f).at oi :=
    hK.seg.addr hK.addr (Nat.le_of_lt hi) h1
  rw [haddr]
  have hoi : oi = 0 + ((Start.rodata.take i).map minSize).sum :=
    walk_data (L := Λ.labels) (fun d hd => data d (List.mem_of_mem_take hd)) h1
  have htot : Λ.startRo.filesz = 0 + (Start.rodata.map minSize).sum :=
    walk_data (L := Λ.labels) data hK.seg.holds
  have ho := Λ.order
  have hmem : Λ.startRo ∈ [Λ.start, Λ.startRo, Λ.text, Λ.textRo] := by simp
  have ea : ((Λ.startRo.section f).at oi).toBitVec.toNat = Λ.startRo.addr + oi :=
    at_toNat (s := Λ.startRo.section f) (by show Λ.startRo.addr + oi < _; omega)
  intro j hj
  rw [BitVec.toNat_add, ea, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
  exact image_of Λ hmem (by omega) (by omega)

/-- The image of the checker's text is a part of the file's image. -/
theorem imageSet {Kc Kr : Nat} (hKr : PartAt Λ.labels (Start.code ++ rest) W.toLayout Λ.pTextRo Kr) {x : Nat}
    (h : @V2.ImageSet (host rest) code ro Kc Kr x) : f.image x := by
  have ho := Λ.order
  rcases h with ⟨i, d, hd, j, hj, -⟩ | h
  · have c := List.all_eq_true.mp Λ.code_dirs d (List.mem_of_getElem? hd)
    cases d <;> first | exact absurd hj (Nat.not_lt_zero _) | exact nomatch c
  · have hb := imageAt_part (LL := @instLabelsOfHost (host rest)) hKr
      (by show Λ.textRo.addr + Λ.textRo.filesz < _; omega) h
    exact image_of Λ (g := Λ.textRo) (by simp) hb.1 hb.2

set_option maxRecDepth 100000 in
/-- The sets of the statement are related as the proofs of the start code ask. -/
theorem sets (args : List (List UInt8)) (p0 : Proc) :
    Sets (host rest) f.image (Own p0) (ArgByte args p0) (Readable f args p0) (Writable p0) p0.m.data.dmem where
  ow_wr := fun _ h => Or.inl h
  wr_rd := fun _ h => Or.inl h
  im_rd := fun _ h => Or.inr (Or.inl h)
  ar_rd := fun _ h => Or.inr (Or.inr h)
  fresh := fun x hx => by
    show BitVec.ofNat 64 x.toNat ∉ p0.m.data.dmem
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hx
  doppio := H.text_block (i := 0) rfl (by decide +kernel)
  no_map := H.text_block (i := 9) rfl (by decide +kernel)
  bad_number := H.text_block (i := 68) rfl (by decide +kernel)
  unknown := H.text_block (i := 113) rfl (by decide +kernel)
  no_file := H.text_block (i := 130) rfl (by decide +kernel)
  no_open := H.text_block (i := 144) rfl (by decide +kernel)
  no_read := H.text_block (i := 171) rfl (by decide +kernel)
  too_large := H.text_block (i := 198) rfl (by decide +kernel)
  parse_accept := H.text_block (i := 257) rfl (by decide +kernel)
  no_give_back := H.text_block (i := 313) rfl (by decide +kernel)
  bad_code := H.text_block (i := 348) rfl (by decide +kernel)
  usage := H.text_block (i := 409) rfl (by decide +kernel)
  verdict := H.text_block (i := 445) rfl (by decide +kernel)

/-- **The state in which Doppio's proof begins**, with the first instruction where this layout has it. -/
theorem begins {args : List (List UInt8)} {p : Proc} (hp : Entry f args p) : ∃ Kc Kr himg,
    @Code (host rest) code Kc ∧ @Code (host rest) ro Kr ∧
    (∀ x : Nat, @V2.CodeSet (host rest) code Kc x → f.image x) ∧
    (∀ x : Nat, @V2.ImageSet (host rest) code ro Kc Kr x → f.image x) ∧
    (@textImage (host rest) code ro Kc Kr).holds himg ∧
    StartState rest f.image himg args ⟨⟨p.m.data, (Start.code ++ rest).toExecutable.addrOf 0⟩, p.input⟩ := by
  obtain ⟨Kc, inside, codeSet⟩ := H.text
  obtain ⟨Kr, hKr⟩ := H.textRo
  have hmem : Λ.textRo ∈ [Λ.start, Λ.startRo, Λ.text, Λ.textRo] := by simp
  have image : @textImage (host rest) code ro Kc Kr = Loaded (Λ.textRo.section f) := by
    letI : Host := host rest
    unfold textImage
    rw [@image_none (@instLabelsOfHost (host rest)) _ code 0 (List.all_eq_true.mp Λ.code_dirs), emp_sepConj]
    exact hKr.seg.image hKr.addr (textRo_fits Λ) (List.all_eq_true.mp Λ.ro_dirs) (@instLabelsOfHost (host rest))
  refine ⟨Kc, Kr, sectionHeap (Λ.textRo.section f), inside, hKr.isInfix, codeSet, fun x hx => H.imageSet hKr hx,
    by rw [image]; exact sectionHeap_holds _ (textRo_fits Λ), rfl, hp.df, hp.aligned, fun x hx => (hp.stack x hx).1,
    fun x hx => (hp.stack x hx).2, ?_, fun x hx => sectionHeap_none _ (textRo_fits Λ) fun h =>
      (hp.stack x hx).2 (image_of Λ hmem h.1 h.2), hp.args, hp.input⟩
  refine sectionHeap_matches _ fun i hi => ?_
  have hi' : i < Λ.textRo.filesz := hi
  have h := hp.loaded Λ.textRo (by rw [Λ.loaded_eq]; exact hmem) i (by rw [Λ.memsz_eq _ hmem]; exact hi')
  rw [ite_eq_left hi'] at h
  exact h

/-- **From the entry every run in this layout ends safely**, with the first instruction where this layout has it. -/
theorem live {good : ByteArray → Prop} (h64 : System.Platform.numBits = 64)
    (h : Strong.TwoStepG (fun a c => c = ACCEPT → good a.b) code ro) {args : List (List UInt8)} {p : Proc}
    (hp : Entry f args p) :
    @Live (host rest) f.image (Own p) (ArgByte args p) (Readable f args p) (Writable p)
      ⟨fun name => fileArg (args.drop 1) = some name, good⟩
      ⟨⟨p.m.data, (Start.code ++ rest).toExecutable.addrOf 0⟩, p.input⟩ := by
  obtain ⟨Kc, Kr, himg, inside, insideRo, codeSet, imageSet, holds, start⟩ := H.begins hp
  exact @start_safe rest W f.image (Own p) (ArgByte args p) (Readable f args p) (Writable p)
    p.m.data.dmem good (H.sets args p) H.shape.osEntries code ro Kc Kr inside insideRo codeSet imageSet h h64 himg
    holds _ args start (readingA_entry args p)

end Home
end Agree.Along
