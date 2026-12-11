import Block443SourceSumPilot
import RowBatchBinding

/-! Design-only actual 187-row, 24-batch composition. Uses slices of the frozen
original entries, not copied row payload. Local provider soundness and successful
geometry/numeric checks are explicit inputs; no final F031 acceptance. -/
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactOriginalCertificateAcceptance
open P4AOriginalCompactIntegerPartition P4AOriginalCompactConcretePartition
open Certificates.P2HistoricQ80DefectLookup
open F031V31
namespace F031V31Block443Batched

def entries00 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 0).take 8
def rows00 : List Row := boundRows toRect entries00
def source00 : List Bounds := (rows_443.drop 0).take 8
theorem sourceCheck00 : sourceCheck entries00 source00=true := by decide +kernel
theorem sourceBound00 : rows00.map Row.rect=source00.map toRect :=
  sourceCheck_sound toRect entries00 source00 sourceCheck00
theorem sumCheck00 : (rows00.map Row.upper).sum=(7909466364062776473 : ℤ) := by decide +kernel

def entries01 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 8).take 8
def rows01 : List Row := boundRows toRect entries01
def source01 : List Bounds := (rows_443.drop 8).take 8
theorem sourceCheck01 : sourceCheck entries01 source01=true := by decide +kernel
theorem sourceBound01 : rows01.map Row.rect=source01.map toRect :=
  sourceCheck_sound toRect entries01 source01 sourceCheck01
theorem sumCheck01 : (rows01.map Row.upper).sum=(10710142692001225409 : ℤ) := by decide +kernel

def entries02 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 16).take 8
def rows02 : List Row := boundRows toRect entries02
def source02 : List Bounds := (rows_443.drop 16).take 8
theorem sourceCheck02 : sourceCheck entries02 source02=true := by decide +kernel
theorem sourceBound02 : rows02.map Row.rect=source02.map toRect :=
  sourceCheck_sound toRect entries02 source02 sourceCheck02
theorem sumCheck02 : (rows02.map Row.upper).sum=(18147310997855380179 : ℤ) := by decide +kernel

def entries03 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 24).take 8
def rows03 : List Row := boundRows toRect entries03
def source03 : List Bounds := (rows_443.drop 24).take 8
theorem sourceCheck03 : sourceCheck entries03 source03=true := by decide +kernel
theorem sourceBound03 : rows03.map Row.rect=source03.map toRect :=
  sourceCheck_sound toRect entries03 source03 sourceCheck03
theorem sumCheck03 : (rows03.map Row.upper).sum=(17099501583744203736 : ℤ) := by decide +kernel

def entries04 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 32).take 8
def rows04 : List Row := boundRows toRect entries04
def source04 : List Bounds := (rows_443.drop 32).take 8
theorem sourceCheck04 : sourceCheck entries04 source04=true := by decide +kernel
theorem sourceBound04 : rows04.map Row.rect=source04.map toRect :=
  sourceCheck_sound toRect entries04 source04 sourceCheck04
theorem sumCheck04 : (rows04.map Row.upper).sum=(13686608248142573519 : ℤ) := by decide +kernel

def entries05 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 40).take 8
def rows05 : List Row := boundRows toRect entries05
def source05 : List Bounds := (rows_443.drop 40).take 8
theorem sourceCheck05 : sourceCheck entries05 source05=true := by decide +kernel
theorem sourceBound05 : rows05.map Row.rect=source05.map toRect :=
  sourceCheck_sound toRect entries05 source05 sourceCheck05
theorem sumCheck05 : (rows05.map Row.upper).sum=(14458298096353979579 : ℤ) := by decide +kernel

def entries06 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 48).take 8
def rows06 : List Row := boundRows toRect entries06
def source06 : List Bounds := (rows_443.drop 48).take 8
theorem sourceCheck06 : sourceCheck entries06 source06=true := by decide +kernel
theorem sourceBound06 : rows06.map Row.rect=source06.map toRect :=
  sourceCheck_sound toRect entries06 source06 sourceCheck06
theorem sumCheck06 : (rows06.map Row.upper).sum=(8525656716345617192 : ℤ) := by decide +kernel

def entries07 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 56).take 8
def rows07 : List Row := boundRows toRect entries07
def source07 : List Bounds := (rows_443.drop 56).take 8
theorem sourceCheck07 : sourceCheck entries07 source07=true := by decide +kernel
theorem sourceBound07 : rows07.map Row.rect=source07.map toRect :=
  sourceCheck_sound toRect entries07 source07 sourceCheck07
theorem sumCheck07 : (rows07.map Row.upper).sum=(13178774687065173312 : ℤ) := by decide +kernel

def entries08 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 64).take 8
def rows08 : List Row := boundRows toRect entries08
def source08 : List Bounds := (rows_443.drop 64).take 8
theorem sourceCheck08 : sourceCheck entries08 source08=true := by decide +kernel
theorem sourceBound08 : rows08.map Row.rect=source08.map toRect :=
  sourceCheck_sound toRect entries08 source08 sourceCheck08
theorem sumCheck08 : (rows08.map Row.upper).sum=(19111254556582700202 : ℤ) := by decide +kernel

def entries09 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 72).take 8
def rows09 : List Row := boundRows toRect entries09
def source09 : List Bounds := (rows_443.drop 72).take 8
theorem sourceCheck09 : sourceCheck entries09 source09=true := by decide +kernel
theorem sourceBound09 : rows09.map Row.rect=source09.map toRect :=
  sourceCheck_sound toRect entries09 source09 sourceCheck09
theorem sumCheck09 : (rows09.map Row.upper).sum=(18398334608013121666 : ℤ) := by decide +kernel

def entries10 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 80).take 8
def rows10 : List Row := boundRows toRect entries10
def source10 : List Bounds := (rows_443.drop 80).take 8
theorem sourceCheck10 : sourceCheck entries10 source10=true := by decide +kernel
theorem sourceBound10 : rows10.map Row.rect=source10.map toRect :=
  sourceCheck_sound toRect entries10 source10 sourceCheck10
theorem sumCheck10 : (rows10.map Row.upper).sum=(28678985619183073812 : ℤ) := by decide +kernel

def entries11 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 88).take 8
def rows11 : List Row := boundRows toRect entries11
def source11 : List Bounds := (rows_443.drop 88).take 8
theorem sourceCheck11 : sourceCheck entries11 source11=true := by decide +kernel
theorem sourceBound11 : rows11.map Row.rect=source11.map toRect :=
  sourceCheck_sound toRect entries11 source11 sourceCheck11
theorem sumCheck11 : (rows11.map Row.upper).sum=(31310013106808932256 : ℤ) := by decide +kernel

def entries12 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 96).take 8
def rows12 : List Row := boundRows toRect entries12
def source12 : List Bounds := (rows_443.drop 96).take 8
theorem sourceCheck12 : sourceCheck entries12 source12=true := by decide +kernel
theorem sourceBound12 : rows12.map Row.rect=source12.map toRect :=
  sourceCheck_sound toRect entries12 source12 sourceCheck12
theorem sumCheck12 : (rows12.map Row.upper).sum=(41042060272439171845 : ℤ) := by decide +kernel

def entries13 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 104).take 8
def rows13 : List Row := boundRows toRect entries13
def source13 : List Bounds := (rows_443.drop 104).take 8
theorem sourceCheck13 : sourceCheck entries13 source13=true := by decide +kernel
theorem sourceBound13 : rows13.map Row.rect=source13.map toRect :=
  sourceCheck_sound toRect entries13 source13 sourceCheck13
theorem sumCheck13 : (rows13.map Row.upper).sum=(35172670238931560145 : ℤ) := by decide +kernel

def entries14 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 112).take 8
def rows14 : List Row := boundRows toRect entries14
def source14 : List Bounds := (rows_443.drop 112).take 8
theorem sourceCheck14 : sourceCheck entries14 source14=true := by decide +kernel
theorem sourceBound14 : rows14.map Row.rect=source14.map toRect :=
  sourceCheck_sound toRect entries14 source14 sourceCheck14
theorem sumCheck14 : (rows14.map Row.upper).sum=(34906356357170493279 : ℤ) := by decide +kernel

def entries15 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 120).take 8
def rows15 : List Row := boundRows toRect entries15
def source15 : List Bounds := (rows_443.drop 120).take 8
theorem sourceCheck15 : sourceCheck entries15 source15=true := by decide +kernel
theorem sourceBound15 : rows15.map Row.rect=source15.map toRect :=
  sourceCheck_sound toRect entries15 source15 sourceCheck15
theorem sumCheck15 : (rows15.map Row.upper).sum=(33014395075869483209 : ℤ) := by decide +kernel

def entries16 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 128).take 8
def rows16 : List Row := boundRows toRect entries16
def source16 : List Bounds := (rows_443.drop 128).take 8
theorem sourceCheck16 : sourceCheck entries16 source16=true := by decide +kernel
theorem sourceBound16 : rows16.map Row.rect=source16.map toRect :=
  sourceCheck_sound toRect entries16 source16 sourceCheck16
theorem sumCheck16 : (rows16.map Row.upper).sum=(44455278694625456497 : ℤ) := by decide +kernel

def entries17 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 136).take 8
def rows17 : List Row := boundRows toRect entries17
def source17 : List Bounds := (rows_443.drop 136).take 8
theorem sourceCheck17 : sourceCheck entries17 source17=true := by decide +kernel
theorem sourceBound17 : rows17.map Row.rect=source17.map toRect :=
  sourceCheck_sound toRect entries17 source17 sourceCheck17
theorem sumCheck17 : (rows17.map Row.upper).sum=(40842881920639565837 : ℤ) := by decide +kernel

def entries18 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 144).take 8
def rows18 : List Row := boundRows toRect entries18
def source18 : List Bounds := (rows_443.drop 144).take 8
theorem sourceCheck18 : sourceCheck entries18 source18=true := by decide +kernel
theorem sourceBound18 : rows18.map Row.rect=source18.map toRect :=
  sourceCheck_sound toRect entries18 source18 sourceCheck18
theorem sumCheck18 : (rows18.map Row.upper).sum=(33757857774220518726 : ℤ) := by decide +kernel

def entries19 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 152).take 8
def rows19 : List Row := boundRows toRect entries19
def source19 : List Bounds := (rows_443.drop 152).take 8
theorem sourceCheck19 : sourceCheck entries19 source19=true := by decide +kernel
theorem sourceBound19 : rows19.map Row.rect=source19.map toRect :=
  sourceCheck_sound toRect entries19 source19 sourceCheck19
theorem sumCheck19 : (rows19.map Row.upper).sum=(37027032048787868619 : ℤ) := by decide +kernel

def entries20 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 160).take 8
def rows20 : List Row := boundRows toRect entries20
def source20 : List Bounds := (rows_443.drop 160).take 8
theorem sourceCheck20 : sourceCheck entries20 source20=true := by decide +kernel
theorem sourceBound20 : rows20.map Row.rect=source20.map toRect :=
  sourceCheck_sound toRect entries20 source20 sourceCheck20
theorem sumCheck20 : (rows20.map Row.upper).sum=(31202165043578285734 : ℤ) := by decide +kernel

def entries21 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 168).take 8
def rows21 : List Row := boundRows toRect entries21
def source21 : List Bounds := (rows_443.drop 168).take 8
theorem sourceCheck21 : sourceCheck entries21 source21=true := by decide +kernel
theorem sourceBound21 : rows21.map Row.rect=source21.map toRect :=
  sourceCheck_sound toRect entries21 source21 sourceCheck21
theorem sumCheck21 : (rows21.map Row.upper).sum=(38010376953092570544 : ℤ) := by decide +kernel

def entries22 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 176).take 8
def rows22 : List Row := boundRows toRect entries22
def source22 : List Bounds := (rows_443.drop 176).take 8
theorem sourceCheck22 : sourceCheck entries22 source22=true := by decide +kernel
theorem sourceBound22 : rows22.map Row.rect=source22.map toRect :=
  sourceCheck_sound toRect entries22 source22 sourceCheck22
theorem sumCheck22 : (rows22.map Row.upper).sum=(43816175623556440304 : ℤ) := by decide +kernel

def entries23 : List (Bounds × RowPayload) := (F031V31Block443Pilot.entries.drop 184).take 3
def rows23 : List Row := boundRows toRect entries23
def source23 : List Bounds := (rows_443.drop 184).take 3
theorem sourceCheck23 : sourceCheck entries23 source23=true := by decide +kernel
theorem sourceBound23 : rows23.map Row.rect=source23.map toRect :=
  sourceCheck_sound toRect entries23 source23 sourceCheck23
theorem sumCheck23 : (rows23.map Row.upper).sum=(18552409340899091320 : ℤ) := by decide +kernel

structure BatchInputs where
  t : TableProvider
  a : PrefixProvider
  l : LogProvider
  ht : TableSound t
  ha : PrefixSound a
  hl : LogSound l

structure Checks where
  input00 : BatchInputs
  geometry00 : rows00.all (geometryCheck input00.l)=true
  numeric00 : rows00.all (numericCheck (directIntegral input00.t input00.a) input00.l)=true
  input01 : BatchInputs
  geometry01 : rows01.all (geometryCheck input01.l)=true
  numeric01 : rows01.all (numericCheck (directIntegral input01.t input01.a) input01.l)=true
  input02 : BatchInputs
  geometry02 : rows02.all (geometryCheck input02.l)=true
  numeric02 : rows02.all (numericCheck (directIntegral input02.t input02.a) input02.l)=true
  input03 : BatchInputs
  geometry03 : rows03.all (geometryCheck input03.l)=true
  numeric03 : rows03.all (numericCheck (directIntegral input03.t input03.a) input03.l)=true
  input04 : BatchInputs
  geometry04 : rows04.all (geometryCheck input04.l)=true
  numeric04 : rows04.all (numericCheck (directIntegral input04.t input04.a) input04.l)=true
  input05 : BatchInputs
  geometry05 : rows05.all (geometryCheck input05.l)=true
  numeric05 : rows05.all (numericCheck (directIntegral input05.t input05.a) input05.l)=true
  input06 : BatchInputs
  geometry06 : rows06.all (geometryCheck input06.l)=true
  numeric06 : rows06.all (numericCheck (directIntegral input06.t input06.a) input06.l)=true
  input07 : BatchInputs
  geometry07 : rows07.all (geometryCheck input07.l)=true
  numeric07 : rows07.all (numericCheck (directIntegral input07.t input07.a) input07.l)=true
  input08 : BatchInputs
  geometry08 : rows08.all (geometryCheck input08.l)=true
  numeric08 : rows08.all (numericCheck (directIntegral input08.t input08.a) input08.l)=true
  input09 : BatchInputs
  geometry09 : rows09.all (geometryCheck input09.l)=true
  numeric09 : rows09.all (numericCheck (directIntegral input09.t input09.a) input09.l)=true
  input10 : BatchInputs
  geometry10 : rows10.all (geometryCheck input10.l)=true
  numeric10 : rows10.all (numericCheck (directIntegral input10.t input10.a) input10.l)=true
  input11 : BatchInputs
  geometry11 : rows11.all (geometryCheck input11.l)=true
  numeric11 : rows11.all (numericCheck (directIntegral input11.t input11.a) input11.l)=true
  input12 : BatchInputs
  geometry12 : rows12.all (geometryCheck input12.l)=true
  numeric12 : rows12.all (numericCheck (directIntegral input12.t input12.a) input12.l)=true
  input13 : BatchInputs
  geometry13 : rows13.all (geometryCheck input13.l)=true
  numeric13 : rows13.all (numericCheck (directIntegral input13.t input13.a) input13.l)=true
  input14 : BatchInputs
  geometry14 : rows14.all (geometryCheck input14.l)=true
  numeric14 : rows14.all (numericCheck (directIntegral input14.t input14.a) input14.l)=true
  input15 : BatchInputs
  geometry15 : rows15.all (geometryCheck input15.l)=true
  numeric15 : rows15.all (numericCheck (directIntegral input15.t input15.a) input15.l)=true
  input16 : BatchInputs
  geometry16 : rows16.all (geometryCheck input16.l)=true
  numeric16 : rows16.all (numericCheck (directIntegral input16.t input16.a) input16.l)=true
  input17 : BatchInputs
  geometry17 : rows17.all (geometryCheck input17.l)=true
  numeric17 : rows17.all (numericCheck (directIntegral input17.t input17.a) input17.l)=true
  input18 : BatchInputs
  geometry18 : rows18.all (geometryCheck input18.l)=true
  numeric18 : rows18.all (numericCheck (directIntegral input18.t input18.a) input18.l)=true
  input19 : BatchInputs
  geometry19 : rows19.all (geometryCheck input19.l)=true
  numeric19 : rows19.all (numericCheck (directIntegral input19.t input19.a) input19.l)=true
  input20 : BatchInputs
  geometry20 : rows20.all (geometryCheck input20.l)=true
  numeric20 : rows20.all (numericCheck (directIntegral input20.t input20.a) input20.l)=true
  input21 : BatchInputs
  geometry21 : rows21.all (geometryCheck input21.l)=true
  numeric21 : rows21.all (numericCheck (directIntegral input21.t input21.a) input21.l)=true
  input22 : BatchInputs
  geometry22 : rows22.all (geometryCheck input22.l)=true
  numeric22 : rows22.all (numericCheck (directIntegral input22.t input22.a) input22.l)=true
  input23 : BatchInputs
  geometry23 : rows23.all (geometryCheck input23.l)=true
  numeric23 : rows23.all (numericCheck (directIntegral input23.t input23.a) input23.l)=true

theorem facts00 (h : Checks) : GroupFacts rows00 (source00.map toRect) (7909466364062776473 : ℤ) :=
  groupFromProviders (directIntegral h.input00.t h.input00.a)
    (directIntegral_sound h.input00.t h.input00.ht h.input00.a h.input00.ha)
    h.input00.l h.input00.hl rows00 _ _ sourceBound00 h.geometry00 h.numeric00 sumCheck00

theorem facts01 (h : Checks) : GroupFacts rows01 (source01.map toRect) (10710142692001225409 : ℤ) :=
  groupFromProviders (directIntegral h.input01.t h.input01.a)
    (directIntegral_sound h.input01.t h.input01.ht h.input01.a h.input01.ha)
    h.input01.l h.input01.hl rows01 _ _ sourceBound01 h.geometry01 h.numeric01 sumCheck01

theorem facts02 (h : Checks) : GroupFacts rows02 (source02.map toRect) (18147310997855380179 : ℤ) :=
  groupFromProviders (directIntegral h.input02.t h.input02.a)
    (directIntegral_sound h.input02.t h.input02.ht h.input02.a h.input02.ha)
    h.input02.l h.input02.hl rows02 _ _ sourceBound02 h.geometry02 h.numeric02 sumCheck02

theorem facts03 (h : Checks) : GroupFacts rows03 (source03.map toRect) (17099501583744203736 : ℤ) :=
  groupFromProviders (directIntegral h.input03.t h.input03.a)
    (directIntegral_sound h.input03.t h.input03.ht h.input03.a h.input03.ha)
    h.input03.l h.input03.hl rows03 _ _ sourceBound03 h.geometry03 h.numeric03 sumCheck03

theorem facts04 (h : Checks) : GroupFacts rows04 (source04.map toRect) (13686608248142573519 : ℤ) :=
  groupFromProviders (directIntegral h.input04.t h.input04.a)
    (directIntegral_sound h.input04.t h.input04.ht h.input04.a h.input04.ha)
    h.input04.l h.input04.hl rows04 _ _ sourceBound04 h.geometry04 h.numeric04 sumCheck04

theorem facts05 (h : Checks) : GroupFacts rows05 (source05.map toRect) (14458298096353979579 : ℤ) :=
  groupFromProviders (directIntegral h.input05.t h.input05.a)
    (directIntegral_sound h.input05.t h.input05.ht h.input05.a h.input05.ha)
    h.input05.l h.input05.hl rows05 _ _ sourceBound05 h.geometry05 h.numeric05 sumCheck05

theorem facts06 (h : Checks) : GroupFacts rows06 (source06.map toRect) (8525656716345617192 : ℤ) :=
  groupFromProviders (directIntegral h.input06.t h.input06.a)
    (directIntegral_sound h.input06.t h.input06.ht h.input06.a h.input06.ha)
    h.input06.l h.input06.hl rows06 _ _ sourceBound06 h.geometry06 h.numeric06 sumCheck06

theorem facts07 (h : Checks) : GroupFacts rows07 (source07.map toRect) (13178774687065173312 : ℤ) :=
  groupFromProviders (directIntegral h.input07.t h.input07.a)
    (directIntegral_sound h.input07.t h.input07.ht h.input07.a h.input07.ha)
    h.input07.l h.input07.hl rows07 _ _ sourceBound07 h.geometry07 h.numeric07 sumCheck07

theorem facts08 (h : Checks) : GroupFacts rows08 (source08.map toRect) (19111254556582700202 : ℤ) :=
  groupFromProviders (directIntegral h.input08.t h.input08.a)
    (directIntegral_sound h.input08.t h.input08.ht h.input08.a h.input08.ha)
    h.input08.l h.input08.hl rows08 _ _ sourceBound08 h.geometry08 h.numeric08 sumCheck08

theorem facts09 (h : Checks) : GroupFacts rows09 (source09.map toRect) (18398334608013121666 : ℤ) :=
  groupFromProviders (directIntegral h.input09.t h.input09.a)
    (directIntegral_sound h.input09.t h.input09.ht h.input09.a h.input09.ha)
    h.input09.l h.input09.hl rows09 _ _ sourceBound09 h.geometry09 h.numeric09 sumCheck09

theorem facts10 (h : Checks) : GroupFacts rows10 (source10.map toRect) (28678985619183073812 : ℤ) :=
  groupFromProviders (directIntegral h.input10.t h.input10.a)
    (directIntegral_sound h.input10.t h.input10.ht h.input10.a h.input10.ha)
    h.input10.l h.input10.hl rows10 _ _ sourceBound10 h.geometry10 h.numeric10 sumCheck10

theorem facts11 (h : Checks) : GroupFacts rows11 (source11.map toRect) (31310013106808932256 : ℤ) :=
  groupFromProviders (directIntegral h.input11.t h.input11.a)
    (directIntegral_sound h.input11.t h.input11.ht h.input11.a h.input11.ha)
    h.input11.l h.input11.hl rows11 _ _ sourceBound11 h.geometry11 h.numeric11 sumCheck11

theorem facts12 (h : Checks) : GroupFacts rows12 (source12.map toRect) (41042060272439171845 : ℤ) :=
  groupFromProviders (directIntegral h.input12.t h.input12.a)
    (directIntegral_sound h.input12.t h.input12.ht h.input12.a h.input12.ha)
    h.input12.l h.input12.hl rows12 _ _ sourceBound12 h.geometry12 h.numeric12 sumCheck12

theorem facts13 (h : Checks) : GroupFacts rows13 (source13.map toRect) (35172670238931560145 : ℤ) :=
  groupFromProviders (directIntegral h.input13.t h.input13.a)
    (directIntegral_sound h.input13.t h.input13.ht h.input13.a h.input13.ha)
    h.input13.l h.input13.hl rows13 _ _ sourceBound13 h.geometry13 h.numeric13 sumCheck13

theorem facts14 (h : Checks) : GroupFacts rows14 (source14.map toRect) (34906356357170493279 : ℤ) :=
  groupFromProviders (directIntegral h.input14.t h.input14.a)
    (directIntegral_sound h.input14.t h.input14.ht h.input14.a h.input14.ha)
    h.input14.l h.input14.hl rows14 _ _ sourceBound14 h.geometry14 h.numeric14 sumCheck14

theorem facts15 (h : Checks) : GroupFacts rows15 (source15.map toRect) (33014395075869483209 : ℤ) :=
  groupFromProviders (directIntegral h.input15.t h.input15.a)
    (directIntegral_sound h.input15.t h.input15.ht h.input15.a h.input15.ha)
    h.input15.l h.input15.hl rows15 _ _ sourceBound15 h.geometry15 h.numeric15 sumCheck15

theorem facts16 (h : Checks) : GroupFacts rows16 (source16.map toRect) (44455278694625456497 : ℤ) :=
  groupFromProviders (directIntegral h.input16.t h.input16.a)
    (directIntegral_sound h.input16.t h.input16.ht h.input16.a h.input16.ha)
    h.input16.l h.input16.hl rows16 _ _ sourceBound16 h.geometry16 h.numeric16 sumCheck16

theorem facts17 (h : Checks) : GroupFacts rows17 (source17.map toRect) (40842881920639565837 : ℤ) :=
  groupFromProviders (directIntegral h.input17.t h.input17.a)
    (directIntegral_sound h.input17.t h.input17.ht h.input17.a h.input17.ha)
    h.input17.l h.input17.hl rows17 _ _ sourceBound17 h.geometry17 h.numeric17 sumCheck17

theorem facts18 (h : Checks) : GroupFacts rows18 (source18.map toRect) (33757857774220518726 : ℤ) :=
  groupFromProviders (directIntegral h.input18.t h.input18.a)
    (directIntegral_sound h.input18.t h.input18.ht h.input18.a h.input18.ha)
    h.input18.l h.input18.hl rows18 _ _ sourceBound18 h.geometry18 h.numeric18 sumCheck18

theorem facts19 (h : Checks) : GroupFacts rows19 (source19.map toRect) (37027032048787868619 : ℤ) :=
  groupFromProviders (directIntegral h.input19.t h.input19.a)
    (directIntegral_sound h.input19.t h.input19.ht h.input19.a h.input19.ha)
    h.input19.l h.input19.hl rows19 _ _ sourceBound19 h.geometry19 h.numeric19 sumCheck19

theorem facts20 (h : Checks) : GroupFacts rows20 (source20.map toRect) (31202165043578285734 : ℤ) :=
  groupFromProviders (directIntegral h.input20.t h.input20.a)
    (directIntegral_sound h.input20.t h.input20.ht h.input20.a h.input20.ha)
    h.input20.l h.input20.hl rows20 _ _ sourceBound20 h.geometry20 h.numeric20 sumCheck20

theorem facts21 (h : Checks) : GroupFacts rows21 (source21.map toRect) (38010376953092570544 : ℤ) :=
  groupFromProviders (directIntegral h.input21.t h.input21.a)
    (directIntegral_sound h.input21.t h.input21.ht h.input21.a h.input21.ha)
    h.input21.l h.input21.hl rows21 _ _ sourceBound21 h.geometry21 h.numeric21 sumCheck21

theorem facts22 (h : Checks) : GroupFacts rows22 (source22.map toRect) (43816175623556440304 : ℤ) :=
  groupFromProviders (directIntegral h.input22.t h.input22.a)
    (directIntegral_sound h.input22.t h.input22.ht h.input22.a h.input22.ha)
    h.input22.l h.input22.hl rows22 _ _ sourceBound22 h.geometry22 h.numeric22 sumCheck22

theorem facts23 (h : Checks) : GroupFacts rows23 (source23.map toRect) (18552409340899091320 : ℤ) :=
  groupFromProviders (directIntegral h.input23.t h.input23.a)
    (directIntegral_sound h.input23.t h.input23.ht h.input23.a h.input23.ha)
    h.input23.l h.input23.hl rows23 _ _ sourceBound23 h.geometry23 h.numeric23 sumCheck23

def rowsJoin01 : List Row := rows01 ++ rows02
def rectsJoin01 : List Rect := (source01.map toRect) ++ (source02.map toRect)
theorem factsJoin01 (h : Checks) : GroupFacts rowsJoin01 rectsJoin01 (28857453689856605588 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rows01 rows02 _ _ (10710142692001225409 : ℤ) (18147310997855380179 : ℤ) (facts01 h) (facts02 h))
    rfl (by decide +kernel)

def rowsJoin02 : List Row := rows00 ++ rowsJoin01
def rectsJoin02 : List Rect := (source00.map toRect) ++ rectsJoin01
theorem factsJoin02 (h : Checks) : GroupFacts rowsJoin02 rectsJoin02 (36766920053919382061 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rows00 rowsJoin01 _ _ (7909466364062776473 : ℤ) (28857453689856605588 : ℤ) (facts00 h) (factsJoin01 h))
    rfl (by decide +kernel)

def rowsJoin03 : List Row := rows04 ++ rows05
def rectsJoin03 : List Rect := (source04.map toRect) ++ (source05.map toRect)
theorem factsJoin03 (h : Checks) : GroupFacts rowsJoin03 rectsJoin03 (28144906344496553098 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rows04 rows05 _ _ (13686608248142573519 : ℤ) (14458298096353979579 : ℤ) (facts04 h) (facts05 h))
    rfl (by decide +kernel)

def rowsJoin04 : List Row := rows03 ++ rowsJoin03
def rectsJoin04 : List Rect := (source03.map toRect) ++ rectsJoin03
theorem factsJoin04 (h : Checks) : GroupFacts rowsJoin04 rectsJoin04 (45244407928240756834 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rows03 rowsJoin03 _ _ (17099501583744203736 : ℤ) (28144906344496553098 : ℤ) (facts03 h) (factsJoin03 h))
    rfl (by decide +kernel)

def rowsJoin05 : List Row := rowsJoin02 ++ rowsJoin04
def rectsJoin05 : List Rect := rectsJoin02 ++ rectsJoin04
theorem factsJoin05 (h : Checks) : GroupFacts rowsJoin05 rectsJoin05 (82011327982160138895 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rowsJoin02 rowsJoin04 _ _ (36766920053919382061 : ℤ) (45244407928240756834 : ℤ) (factsJoin02 h) (factsJoin04 h))
    rfl (by decide +kernel)

def rowsJoin06 : List Row := rows07 ++ rows08
def rectsJoin06 : List Rect := (source07.map toRect) ++ (source08.map toRect)
theorem factsJoin06 (h : Checks) : GroupFacts rowsJoin06 rectsJoin06 (32290029243647873514 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rows07 rows08 _ _ (13178774687065173312 : ℤ) (19111254556582700202 : ℤ) (facts07 h) (facts08 h))
    rfl (by decide +kernel)

def rowsJoin07 : List Row := rows06 ++ rowsJoin06
def rectsJoin07 : List Rect := (source06.map toRect) ++ rectsJoin06
theorem factsJoin07 (h : Checks) : GroupFacts rowsJoin07 rectsJoin07 (40815685959993490706 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rows06 rowsJoin06 _ _ (8525656716345617192 : ℤ) (32290029243647873514 : ℤ) (facts06 h) (factsJoin06 h))
    rfl (by decide +kernel)

def rowsJoin08 : List Row := rows10 ++ rows11
def rectsJoin08 : List Rect := (source10.map toRect) ++ (source11.map toRect)
theorem factsJoin08 (h : Checks) : GroupFacts rowsJoin08 rectsJoin08 (59988998725992006068 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rows10 rows11 _ _ (28678985619183073812 : ℤ) (31310013106808932256 : ℤ) (facts10 h) (facts11 h))
    rfl (by decide +kernel)

def rowsJoin09 : List Row := rows09 ++ rowsJoin08
def rectsJoin09 : List Rect := (source09.map toRect) ++ rectsJoin08
theorem factsJoin09 (h : Checks) : GroupFacts rowsJoin09 rectsJoin09 (78387333334005127734 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rows09 rowsJoin08 _ _ (18398334608013121666 : ℤ) (59988998725992006068 : ℤ) (facts09 h) (factsJoin08 h))
    rfl (by decide +kernel)

def rowsJoin10 : List Row := rowsJoin07 ++ rowsJoin09
def rectsJoin10 : List Rect := rectsJoin07 ++ rectsJoin09
theorem factsJoin10 (h : Checks) : GroupFacts rowsJoin10 rectsJoin10 (119203019293998618440 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rowsJoin07 rowsJoin09 _ _ (40815685959993490706 : ℤ) (78387333334005127734 : ℤ) (factsJoin07 h) (factsJoin09 h))
    rfl (by decide +kernel)

def rowsJoin11 : List Row := rowsJoin05 ++ rowsJoin10
def rectsJoin11 : List Rect := rectsJoin05 ++ rectsJoin10
theorem factsJoin11 (h : Checks) : GroupFacts rowsJoin11 rectsJoin11 (201214347276158757335 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rowsJoin05 rowsJoin10 _ _ (82011327982160138895 : ℤ) (119203019293998618440 : ℤ) (factsJoin05 h) (factsJoin10 h))
    rfl (by decide +kernel)

def rowsJoin12 : List Row := rows13 ++ rows14
def rectsJoin12 : List Rect := (source13.map toRect) ++ (source14.map toRect)
theorem factsJoin12 (h : Checks) : GroupFacts rowsJoin12 rectsJoin12 (70079026596102053424 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rows13 rows14 _ _ (35172670238931560145 : ℤ) (34906356357170493279 : ℤ) (facts13 h) (facts14 h))
    rfl (by decide +kernel)

def rowsJoin13 : List Row := rows12 ++ rowsJoin12
def rectsJoin13 : List Rect := (source12.map toRect) ++ rectsJoin12
theorem factsJoin13 (h : Checks) : GroupFacts rowsJoin13 rectsJoin13 (111121086868541225269 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rows12 rowsJoin12 _ _ (41042060272439171845 : ℤ) (70079026596102053424 : ℤ) (facts12 h) (factsJoin12 h))
    rfl (by decide +kernel)

def rowsJoin14 : List Row := rows16 ++ rows17
def rectsJoin14 : List Rect := (source16.map toRect) ++ (source17.map toRect)
theorem factsJoin14 (h : Checks) : GroupFacts rowsJoin14 rectsJoin14 (85298160615265022334 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rows16 rows17 _ _ (44455278694625456497 : ℤ) (40842881920639565837 : ℤ) (facts16 h) (facts17 h))
    rfl (by decide +kernel)

def rowsJoin15 : List Row := rows15 ++ rowsJoin14
def rectsJoin15 : List Rect := (source15.map toRect) ++ rectsJoin14
theorem factsJoin15 (h : Checks) : GroupFacts rowsJoin15 rectsJoin15 (118312555691134505543 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rows15 rowsJoin14 _ _ (33014395075869483209 : ℤ) (85298160615265022334 : ℤ) (facts15 h) (factsJoin14 h))
    rfl (by decide +kernel)

def rowsJoin16 : List Row := rowsJoin13 ++ rowsJoin15
def rectsJoin16 : List Rect := rectsJoin13 ++ rectsJoin15
theorem factsJoin16 (h : Checks) : GroupFacts rowsJoin16 rectsJoin16 (229433642559675730812 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rowsJoin13 rowsJoin15 _ _ (111121086868541225269 : ℤ) (118312555691134505543 : ℤ) (factsJoin13 h) (factsJoin15 h))
    rfl (by decide +kernel)

def rowsJoin17 : List Row := rows19 ++ rows20
def rectsJoin17 : List Rect := (source19.map toRect) ++ (source20.map toRect)
theorem factsJoin17 (h : Checks) : GroupFacts rowsJoin17 rectsJoin17 (68229197092366154353 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rows19 rows20 _ _ (37027032048787868619 : ℤ) (31202165043578285734 : ℤ) (facts19 h) (facts20 h))
    rfl (by decide +kernel)

def rowsJoin18 : List Row := rows18 ++ rowsJoin17
def rectsJoin18 : List Rect := (source18.map toRect) ++ rectsJoin17
theorem factsJoin18 (h : Checks) : GroupFacts rowsJoin18 rectsJoin18 (101987054866586673079 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rows18 rowsJoin17 _ _ (33757857774220518726 : ℤ) (68229197092366154353 : ℤ) (facts18 h) (factsJoin17 h))
    rfl (by decide +kernel)

def rowsJoin19 : List Row := rows22 ++ rows23
def rectsJoin19 : List Rect := (source22.map toRect) ++ (source23.map toRect)
theorem factsJoin19 (h : Checks) : GroupFacts rowsJoin19 rectsJoin19 (62368584964455531624 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rows22 rows23 _ _ (43816175623556440304 : ℤ) (18552409340899091320 : ℤ) (facts22 h) (facts23 h))
    rfl (by decide +kernel)

def rowsJoin20 : List Row := rows21 ++ rowsJoin19
def rectsJoin20 : List Rect := (source21.map toRect) ++ rectsJoin19
theorem factsJoin20 (h : Checks) : GroupFacts rowsJoin20 rectsJoin20 (100378961917548102168 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rows21 rowsJoin19 _ _ (38010376953092570544 : ℤ) (62368584964455531624 : ℤ) (facts21 h) (factsJoin19 h))
    rfl (by decide +kernel)

def rowsJoin21 : List Row := rowsJoin18 ++ rowsJoin20
def rectsJoin21 : List Rect := rectsJoin18 ++ rectsJoin20
theorem factsJoin21 (h : Checks) : GroupFacts rowsJoin21 rectsJoin21 (202366016784134775247 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rowsJoin18 rowsJoin20 _ _ (101987054866586673079 : ℤ) (100378961917548102168 : ℤ) (factsJoin18 h) (factsJoin20 h))
    rfl (by decide +kernel)

def rowsJoin22 : List Row := rowsJoin16 ++ rowsJoin21
def rectsJoin22 : List Rect := rectsJoin16 ++ rectsJoin21
theorem factsJoin22 (h : Checks) : GroupFacts rowsJoin22 rectsJoin22 (431799659343810506059 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rowsJoin16 rowsJoin21 _ _ (229433642559675730812 : ℤ) (202366016784134775247 : ℤ) (factsJoin16 h) (factsJoin21 h))
    rfl (by decide +kernel)

def rowsJoin23 : List Row := rowsJoin11 ++ rowsJoin22
def rectsJoin23 : List Rect := rectsJoin11 ++ rectsJoin22
theorem factsJoin23 (h : Checks) : GroupFacts rowsJoin23 rectsJoin23 (633014006619969263394 : ℤ) := by
  exact groupTransport _ _ _ _ _
    (groupAppend rowsJoin11 rowsJoin22 _ _ (201214347276158757335 : ℤ) (431799659343810506059 : ℤ) (factsJoin11 h) (factsJoin22 h))
    rfl (by decide +kernel)

theorem sourceJoinIdentity : rectsJoin23 = rows_443.map toRect := by decide +kernel
theorem rowsJoinIdentity : rowsJoin23 = F031V31Block443Pilot.rows := by rfl
theorem block443OfBatches (h : Checks) :
    GroupFacts F031V31Block443Pilot.rows (rows_443.map toRect) (633014006619969263394 : ℤ) := by
  rw [← rowsJoinIdentity]
  exact groupTransport _ _ _ _ _ (factsJoin23 h) sourceJoinIdentity rfl

end F031V31Block443Batched
#print axioms F031V31Block443Batched.sourceCheck00
#print axioms F031V31Block443Batched.sumCheck00
#print axioms F031V31Block443Batched.sourceCheck01
#print axioms F031V31Block443Batched.sumCheck01
#print axioms F031V31Block443Batched.sourceCheck02
#print axioms F031V31Block443Batched.sumCheck02
#print axioms F031V31Block443Batched.sourceCheck03
#print axioms F031V31Block443Batched.sumCheck03
#print axioms F031V31Block443Batched.sourceCheck04
#print axioms F031V31Block443Batched.sumCheck04
#print axioms F031V31Block443Batched.sourceCheck05
#print axioms F031V31Block443Batched.sumCheck05
#print axioms F031V31Block443Batched.sourceCheck06
#print axioms F031V31Block443Batched.sumCheck06
#print axioms F031V31Block443Batched.sourceCheck07
#print axioms F031V31Block443Batched.sumCheck07
#print axioms F031V31Block443Batched.sourceCheck08
#print axioms F031V31Block443Batched.sumCheck08
#print axioms F031V31Block443Batched.sourceCheck09
#print axioms F031V31Block443Batched.sumCheck09
#print axioms F031V31Block443Batched.sourceCheck10
#print axioms F031V31Block443Batched.sumCheck10
#print axioms F031V31Block443Batched.sourceCheck11
#print axioms F031V31Block443Batched.sumCheck11
#print axioms F031V31Block443Batched.sourceCheck12
#print axioms F031V31Block443Batched.sumCheck12
#print axioms F031V31Block443Batched.sourceCheck13
#print axioms F031V31Block443Batched.sumCheck13
#print axioms F031V31Block443Batched.sourceCheck14
#print axioms F031V31Block443Batched.sumCheck14
#print axioms F031V31Block443Batched.sourceCheck15
#print axioms F031V31Block443Batched.sumCheck15
#print axioms F031V31Block443Batched.sourceCheck16
#print axioms F031V31Block443Batched.sumCheck16
#print axioms F031V31Block443Batched.sourceCheck17
#print axioms F031V31Block443Batched.sumCheck17
#print axioms F031V31Block443Batched.sourceCheck18
#print axioms F031V31Block443Batched.sumCheck18
#print axioms F031V31Block443Batched.sourceCheck19
#print axioms F031V31Block443Batched.sumCheck19
#print axioms F031V31Block443Batched.sourceCheck20
#print axioms F031V31Block443Batched.sumCheck20
#print axioms F031V31Block443Batched.sourceCheck21
#print axioms F031V31Block443Batched.sumCheck21
#print axioms F031V31Block443Batched.sourceCheck22
#print axioms F031V31Block443Batched.sumCheck22
#print axioms F031V31Block443Batched.sourceCheck23
#print axioms F031V31Block443Batched.sumCheck23
#print axioms F031V31Block443Batched.sourceJoinIdentity
#print axioms F031V31Block443Batched.rowsJoinIdentity
#print axioms F031V31Block443Batched.block443OfBatches
