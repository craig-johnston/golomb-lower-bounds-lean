import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221682 : CertTree := (.conflictDup 0 3 6 10)
theorem t221682_ok : checkTreeNode 11 72 15 [1,12,10,8,11,6,14,2,3,4] [] [] t221682 = true := by
  decide +kernel
def t221681 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t221681_ok : checkTreeNode 11 72 15 [1,12,10,8,11,6,0,2,3,4] [14] [] t221681 = true := by
  decide +kernel
def t221680 : CertTree := (.conflictDup 2 4 6 9)
theorem t221680_ok : checkTreeNode 11 72 15 [1,12,8,11,6,10,14,2,3,4] [] [] t221680 = true := by
  decide +kernel
def t221679 : CertTree := (.dual 1 [] [])
theorem t221679_ok : checkTreeNode 11 72 15 [1,12,8,11,6,10,0,2,3,4] [14] [] t221679 = true := by
  decide +kernel
def t221678 : CertTree := (.conflictDup 3 5 6 8)
theorem t221678_ok : checkTreeNode 11 72 15 [1,12,8,10,6,11,14,2,3,4] [] [] t221678 = true := by
  decide +kernel
def t221677 : CertTree := (.dual 1 [] [])
theorem t221677_ok : checkTreeNode 11 72 15 [1,12,8,10,6,11,0,2,3,4] [14] [] t221677 = true := by
  decide +kernel
def t221676 : CertTree := (.conflictDup 0 3 6 10)
theorem t221676_ok : checkTreeNode 11 72 15 [1,12,10,6,11,8,14,2,3,4] [] [] t221676 = true := by
  decide +kernel
def t221675 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t221675_ok : checkTreeNode 11 72 15 [1,12,10,6,11,8,0,2,3,4] [14] [] t221675 = true := by
  decide +kernel
def t210688 : CertTree := (.branch false t221681 [(6,t221682)])
theorem t210688_ok : checkTreeNode 11 72 14 [1,12,10,8,11,6,0,2,3,4] [] [] t210688 = true := by
  dsimp only [t210688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221681_ok,t221682_ok]
  decide +kernel
def t210687 : CertTree := (.branch false t221679 [(6,t221680)])
theorem t210687_ok : checkTreeNode 11 72 14 [1,12,8,11,6,10,0,2,3,4] [] [] t210687 = true := by
  dsimp only [t210687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221679_ok,t221680_ok]
  decide +kernel
def t210686 : CertTree := (.branch false t221677 [(6,t221678)])
theorem t210686_ok : checkTreeNode 11 72 14 [1,12,8,10,6,11,0,2,3,4] [] [] t210686 = true := by
  dsimp only [t210686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221677_ok,t221678_ok]
  decide +kernel
def t210685 : CertTree := (.branch false t221675 [(6,t221676)])
theorem t210685_ok : checkTreeNode 11 72 14 [1,12,10,6,11,8,0,2,3,4] [] [] t210685 = true := by
  dsimp only [t210685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221675_ok,t221676_ok]
  decide +kernel
def t210684 : CertTree := (.conflictDup 0 2 6 8)
theorem t210684_ok : checkTreeNode 11 72 14 [1,13,6,10,8,11,12,2,3,4] [] [] t210684 = true := by
  decide +kernel
def t210683 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t210683_ok : checkTreeNode 11 72 14 [1,0,6,10,8,11,12,2,3,4] [13] [] t210683 = true := by
  decide +kernel
def t189378 : CertTree := (.conflictDup 3 5 5 7)
theorem t189378_ok : checkTreeNode 11 72 13 [1,0,11,8,10,6,12,2,3,4] [] [] t189378 = true := by
  decide +kernel
def t189377 : CertTree := (.conflictDup 0 3 3 6)
theorem t189377_ok : checkTreeNode 11 72 13 [1,12,11,8,10,6,0,2,3,4] [] [] t189377 = true := by
  decide +kernel
def t189376 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t189376_ok : checkTreeNode 11 72 13 [1,0,11,8,10,6,0,2,3,4] [12] [] t189376 = true := by
  decide +kernel
def t189375 : CertTree := (.conflictDup 4 6 6 9)
theorem t189375_ok : checkTreeNode 11 72 13 [1,0,10,8,11,6,12,2,3,4] [] [] t189375 = true := by
  decide +kernel
def t189374 : CertTree := (.advance 0 2 t210688)
theorem t189374_ok : checkTreeNode 11 72 13 [1,12,10,8,11,6,0,2,3,4] [] [] t189374 = true := by
  dsimp only [t189374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210688_ok]
  decide +kernel
def t189373 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t189373_ok : checkTreeNode 11 72 13 [1,0,10,8,11,6,0,2,3,4] [12] [] t189373 = true := by
  decide +kernel
def t189372 : CertTree := (.conflictDup 3 5 6 10)
theorem t189372_ok : checkTreeNode 11 72 13 [1,0,8,11,10,6,12,2,3,4] [] [] t189372 = true := by
  decide +kernel
def t189371 : CertTree := (.conflictDup 0 3 3 5)
theorem t189371_ok : checkTreeNode 11 72 13 [1,12,8,11,10,6,0,2,3,4] [] [] t189371 = true := by
  decide +kernel
def t189370 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t189370_ok : checkTreeNode 11 72 13 [1,0,8,11,10,6,0,2,3,4] [12] [] t189370 = true := by
  decide +kernel
def t189369 : CertTree := (.conflictDup 3 5 6 10)
theorem t189369_ok : checkTreeNode 11 72 13 [1,0,8,10,11,6,12,2,3,4] [] [] t189369 = true := by
  decide +kernel
def t189368 : CertTree := (.conflictDup 0 3 3 5)
theorem t189368_ok : checkTreeNode 11 72 13 [1,12,8,10,11,6,0,2,3,4] [] [] t189368 = true := by
  decide +kernel
def t189367 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t189367_ok : checkTreeNode 11 72 13 [1,0,8,10,11,6,0,2,3,4] [12] [] t189367 = true := by
  decide +kernel
def t189366 : CertTree := (.conflictDup 3 5 6 9)
theorem t189366_ok : checkTreeNode 11 72 13 [1,0,8,11,6,10,12,2,3,4] [] [] t189366 = true := by
  decide +kernel
def t189365 : CertTree := (.advance 0 2 t210687)
theorem t189365_ok : checkTreeNode 11 72 13 [1,12,8,11,6,10,0,2,3,4] [] [] t189365 = true := by
  dsimp only [t189365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210687_ok]
  decide +kernel
def t189364 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t189364_ok : checkTreeNode 11 72 13 [1,0,8,11,6,10,0,2,3,4] [12] [] t189364 = true := by
  decide +kernel
def t189363 : CertTree := (.conflictDup 4 6 6 9)
theorem t189363_ok : checkTreeNode 11 72 13 [1,0,8,10,6,11,12,2,3,4] [] [] t189363 = true := by
  decide +kernel
def t189362 : CertTree := (.advance 0 2 t210686)
theorem t189362_ok : checkTreeNode 11 72 13 [1,12,8,10,6,11,0,2,3,4] [] [] t189362 = true := by
  dsimp only [t189362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210686_ok]
  decide +kernel
def t189361 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t189361_ok : checkTreeNode 11 72 13 [1,0,8,10,6,11,0,2,3,4] [12] [] t189361 = true := by
  decide +kernel
def t189360 : CertTree := (.conflictDup 2 4 6 9)
theorem t189360_ok : checkTreeNode 11 72 13 [1,0,11,6,10,8,12,2,3,4] [] [] t189360 = true := by
  decide +kernel
def t189359 : CertTree := (.conflictDup 0 3 3 6)
theorem t189359_ok : checkTreeNode 11 72 13 [1,12,11,6,10,8,0,2,3,4] [] [] t189359 = true := by
  decide +kernel
def t189358 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t189358_ok : checkTreeNode 11 72 13 [1,0,11,6,10,8,0,2,3,4] [12] [] t189358 = true := by
  decide +kernel
def t189357 : CertTree := (.conflictDup 3 5 6 9)
theorem t189357_ok : checkTreeNode 11 72 13 [1,0,10,6,11,8,12,2,3,4] [] [] t189357 = true := by
  decide +kernel
def t189356 : CertTree := (.advance 0 2 t210685)
theorem t189356_ok : checkTreeNode 11 72 13 [1,12,10,6,11,8,0,2,3,4] [] [] t189356 = true := by
  dsimp only [t189356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210685_ok]
  decide +kernel
def t189355 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t189355_ok : checkTreeNode 11 72 13 [1,0,10,6,11,8,0,2,3,4] [12] [] t189355 = true := by
  decide +kernel
def t189354 : CertTree := (.conflictDup 3 5 6 10)
theorem t189354_ok : checkTreeNode 11 72 13 [1,0,6,11,10,8,12,2,3,4] [] [] t189354 = true := by
  decide +kernel
def t189353 : CertTree := (.conflictDup 1 3 4 6)
theorem t189353_ok : checkTreeNode 11 72 13 [1,12,6,11,10,8,0,2,3,4] [] [] t189353 = true := by
  decide +kernel
def t189352 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189352_ok : checkTreeNode 11 72 13 [1,0,6,11,10,8,0,2,3,4] [12] [] t189352 = true := by
  decide +kernel
def t189351 : CertTree := (.conflictDup 3 5 6 10)
theorem t189351_ok : checkTreeNode 11 72 13 [1,0,6,10,11,8,12,2,3,4] [] [] t189351 = true := by
  decide +kernel
def t189350 : CertTree := (.conflictDup 0 3 4 6)
theorem t189350_ok : checkTreeNode 11 72 13 [1,12,6,10,11,8,0,2,3,4] [] [] t189350 = true := by
  decide +kernel
def t189349 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189349_ok : checkTreeNode 11 72 13 [1,0,6,10,11,8,0,2,3,4] [12] [] t189349 = true := by
  decide +kernel
def t189348 : CertTree := (.conflictDup 2 4 6 9)
theorem t189348_ok : checkTreeNode 11 72 13 [1,0,6,11,8,10,12,2,3,4] [] [] t189348 = true := by
  decide +kernel
def t189347 : CertTree := (.conflictDup 1 3 4 6)
theorem t189347_ok : checkTreeNode 11 72 13 [1,12,6,11,8,10,0,2,3,4] [] [] t189347 = true := by
  decide +kernel
def t189346 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189346_ok : checkTreeNode 11 72 13 [1,0,6,11,8,10,0,2,3,4] [12] [] t189346 = true := by
  decide +kernel
def t189345 : CertTree := (.branch false t210683 [(1,t210684)])
theorem t189345_ok : checkTreeNode 11 72 13 [1,0,6,10,8,11,12,2,3,4] [] [] t189345 = true := by
  dsimp only [t189345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210683_ok,t210684_ok]
  decide +kernel
def t189344 : CertTree := (.conflictDup 0 3 4 6)
theorem t189344_ok : checkTreeNode 11 72 13 [1,12,6,10,8,11,0,2,3,4] [] [] t189344 = true := by
  decide +kernel
def t189343 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189343_ok : checkTreeNode 11 72 13 [1,0,6,10,8,11,0,2,3,4] [12] [] t189343 = true := by
  decide +kernel
def t159201 : CertTree := (.conflictDup 4 6 6 9)
theorem t159201_ok : checkTreeNode 11 72 12 [1,0,0,8,10,6,11,2,3,4] [] [] t159201 = true := by
  decide +kernel
def t159200 : CertTree := (.branch false t189376 [(1,t189377),(6,t189378)])
theorem t159200_ok : checkTreeNode 11 72 12 [1,0,11,8,10,6,0,2,3,4] [] [] t159200 = true := by
  dsimp only [t159200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189376_ok,t189377_ok,t189378_ok]
  decide +kernel
def t159199 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t159199_ok : checkTreeNode 11 72 12 [1,11,0,8,10,6,0,2,3,4] [] [] t159199 = true := by
  decide +kernel
def t159198 : CertTree := (.dual 20 [(1,p 0x1528e61472883906962882),(6,p 0x739c38a1082)] [])
theorem t159198_ok : checkTreeNode 11 72 12 [1,0,0,8,10,6,0,2,3,4] [11] [] t159198 = true := by
  decide +kernel
def t159197 : CertTree := (.dual 10002 [(417,p 0x1a314818a3122082),(1458,p 0x1a294814a30e1882),(417,p 0x18a50e1882),(833,p 0x294a)] [])
theorem t159197_ok : checkTreeNode 11 72 12 [1,0,10,8,0,6,11,2,3,4] [] [] t159197 = true := by
  decide +kernel
def t159196 : CertTree := (.branch false t189373 [(1,t189374),(6,t189375)])
theorem t159196_ok : checkTreeNode 11 72 12 [1,0,10,8,11,6,0,2,3,4] [] [] t159196 = true := by
  dsimp only [t159196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189373_ok,t189374_ok,t189375_ok]
  decide +kernel
def t159195 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t159195_ok : checkTreeNode 11 72 12 [1,11,10,8,0,6,0,2,3,4] [] [] t159195 = true := by
  decide +kernel
def t159194 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t159194_ok : checkTreeNode 11 72 12 [1,0,10,8,0,6,0,2,3,4] [11] [] t159194 = true := by
  decide +kernel
def t159193 : CertTree := (.conflictDup 4 6 6 9)
theorem t159193_ok : checkTreeNode 11 72 12 [1,0,8,0,10,6,11,2,3,4] [] [] t159193 = true := by
  decide +kernel
def t159192 : CertTree := (.branch false t189370 [(1,t189371),(6,t189372)])
theorem t159192_ok : checkTreeNode 11 72 12 [1,0,8,11,10,6,0,2,3,4] [] [] t159192 = true := by
  dsimp only [t159192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189370_ok,t189371_ok,t189372_ok]
  decide +kernel
def t159191 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t159191_ok : checkTreeNode 11 72 12 [1,11,8,0,10,6,0,2,3,4] [] [] t159191 = true := by
  decide +kernel
def t159190 : CertTree := (.dual 10002 [(417,p 0xa92730d1883122082),(625,p 0xa90730b14830e1882),(833,p 0x12738b14830e1882),(417,p 0x10738910830e1882)] [])
theorem t159190_ok : checkTreeNode 11 72 12 [1,0,8,0,10,6,0,2,3,4] [11] [] t159190 = true := by
  decide +kernel
def t159189 : CertTree := (.dual 10002 [(417,p 0x1a314818a3122082),(1458,p 0x1a294814a30e1882),(417,p 0x18a50e1882),(833,p 0x294a)] [])
theorem t159189_ok : checkTreeNode 11 72 12 [1,0,8,10,0,6,11,2,3,4] [] [] t159189 = true := by
  decide +kernel
def t159188 : CertTree := (.branch false t189367 [(1,t189368),(6,t189369)])
theorem t159188_ok : checkTreeNode 11 72 12 [1,0,8,10,11,6,0,2,3,4] [] [] t159188 = true := by
  dsimp only [t159188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189367_ok,t189368_ok,t189369_ok]
  decide +kernel
def t159187 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t159187_ok : checkTreeNode 11 72 12 [1,11,8,10,0,6,0,2,3,4] [] [] t159187 = true := by
  decide +kernel
def t159186 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t159186_ok : checkTreeNode 11 72 12 [1,0,8,10,0,6,0,2,3,4] [11] [] t159186 = true := by
  decide +kernel
def t159185 : CertTree := (.conflictDup 4 6 6 9)
theorem t159185_ok : checkTreeNode 11 72 12 [1,0,8,0,6,10,11,2,3,4] [] [] t159185 = true := by
  decide +kernel
def t159184 : CertTree := (.branch false t189364 [(1,t189365),(6,t189366)])
theorem t159184_ok : checkTreeNode 11 72 12 [1,0,8,11,6,10,0,2,3,4] [] [] t159184 = true := by
  dsimp only [t159184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189364_ok,t189365_ok,t189366_ok]
  decide +kernel
def t159183 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t159183_ok : checkTreeNode 11 72 12 [1,11,8,0,6,10,0,2,3,4] [] [] t159183 = true := by
  decide +kernel
def t159182 : CertTree := (.dual 16 [(1,p 0x1524e612728d1883162882),(2,p 0x49ce14840e1082),(1,p 0x14840a1082)] [])
theorem t159182_ok : checkTreeNode 11 72 12 [1,0,8,0,6,10,0,2,3,4] [11] [] t159182 = true := by
  decide +kernel
def t159181 : CertTree := (.conflictDup 3 5 6 9)
theorem t159181_ok : checkTreeNode 11 72 12 [1,0,8,10,6,0,11,2,3,4] [] [] t159181 = true := by
  decide +kernel
def t159180 : CertTree := (.branch false t189361 [(1,t189362),(6,t189363)])
theorem t159180_ok : checkTreeNode 11 72 12 [1,0,8,10,6,11,0,2,3,4] [] [] t159180 = true := by
  dsimp only [t159180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189361_ok,t189362_ok,t189363_ok]
  decide +kernel
def t159179 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t159179_ok : checkTreeNode 11 72 12 [1,11,8,10,6,0,0,2,3,4] [] [] t159179 = true := by
  decide +kernel
def t159178 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t159178_ok : checkTreeNode 11 72 12 [1,0,8,10,6,0,0,2,3,4] [11] [] t159178 = true := by
  decide +kernel
def t159177 : CertTree := (.conflictDup 3 5 6 9)
theorem t159177_ok : checkTreeNode 11 72 12 [1,0,0,6,10,8,11,2,3,4] [] [] t159177 = true := by
  decide +kernel
def t159176 : CertTree := (.branch false t189358 [(1,t189359),(6,t189360)])
theorem t159176_ok : checkTreeNode 11 72 12 [1,0,11,6,10,8,0,2,3,4] [] [] t159176 = true := by
  dsimp only [t159176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189358_ok,t189359_ok,t189360_ok]
  decide +kernel
def t159175 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t159175_ok : checkTreeNode 11 72 12 [1,11,0,6,10,8,0,2,3,4] [] [] t159175 = true := by
  decide +kernel
def t159174 : CertTree := (.dual 20 [(1,p 0x1528e61472883906962882),(6,p 0x739c38a1082)] [])
theorem t159174_ok : checkTreeNode 11 72 12 [1,0,0,6,10,8,0,2,3,4] [11] [] t159174 = true := by
  decide +kernel
def t159173 : CertTree := (.conflictDup 2 4 6 9)
theorem t159173_ok : checkTreeNode 11 72 12 [1,0,10,6,0,8,11,2,3,4] [] [] t159173 = true := by
  decide +kernel
def t159172 : CertTree := (.branch false t189355 [(1,t189356),(6,t189357)])
theorem t159172_ok : checkTreeNode 11 72 12 [1,0,10,6,11,8,0,2,3,4] [] [] t159172 = true := by
  dsimp only [t159172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189355_ok,t189356_ok,t189357_ok]
  decide +kernel
def t159171 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t159171_ok : checkTreeNode 11 72 12 [1,11,10,6,0,8,0,2,3,4] [] [] t159171 = true := by
  decide +kernel
def t159170 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t159170_ok : checkTreeNode 11 72 12 [1,0,10,6,0,8,0,2,3,4] [11] [] t159170 = true := by
  decide +kernel
def t159169 : CertTree := (.dual 4 [(1,p 0xb10830e1882)] [])
theorem t159169_ok : checkTreeNode 11 72 12 [1,0,6,0,10,8,11,2,3,4] [] [] t159169 = true := by
  decide +kernel
def t159168 : CertTree := (.branch false t189352 [(1,t189353),(6,t189354)])
theorem t159168_ok : checkTreeNode 11 72 12 [1,0,6,11,10,8,0,2,3,4] [] [] t159168 = true := by
  dsimp only [t159168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189352_ok,t189353_ok,t189354_ok]
  decide +kernel
def t159167 : CertTree := (.conflictDup 0 3 4 6)
theorem t159167_ok : checkTreeNode 11 72 12 [1,11,6,0,10,8,0,2,3,4] [] [] t159167 = true := by
  decide +kernel
def t159166 : CertTree := (.dual 10002 [(417,p 0xa92730d1883122082),(625,p 0xa90730b14830e1882),(833,p 0x12738b14830e1882),(417,p 0x10738910830e1882)] [])
theorem t159166_ok : checkTreeNode 11 72 12 [1,0,6,0,10,8,0,2,3,4] [11] [] t159166 = true := by
  decide +kernel
def t159165 : CertTree := (.conflictDup 2 4 6 9)
theorem t159165_ok : checkTreeNode 11 72 12 [1,0,6,10,0,8,11,2,3,4] [] [] t159165 = true := by
  decide +kernel
def t159164 : CertTree := (.branch false t189349 [(1,t189350),(6,t189351)])
theorem t159164_ok : checkTreeNode 11 72 12 [1,0,6,10,11,8,0,2,3,4] [] [] t159164 = true := by
  dsimp only [t159164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189349_ok,t189350_ok,t189351_ok]
  decide +kernel
def t159163 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t159163_ok : checkTreeNode 11 72 12 [1,11,6,10,0,8,0,2,3,4] [] [] t159163 = true := by
  decide +kernel
def t159162 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t159162_ok : checkTreeNode 11 72 12 [1,0,6,10,0,8,0,2,3,4] [11] [] t159162 = true := by
  decide +kernel
def t159161 : CertTree := (.dual 4 [(1,p 0xb10830e1882)] [])
theorem t159161_ok : checkTreeNode 11 72 12 [1,0,6,0,8,10,11,2,3,4] [] [] t159161 = true := by
  decide +kernel
def t159160 : CertTree := (.branch false t189346 [(1,t189347),(6,t189348)])
theorem t159160_ok : checkTreeNode 11 72 12 [1,0,6,11,8,10,0,2,3,4] [] [] t159160 = true := by
  dsimp only [t159160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189346_ok,t189347_ok,t189348_ok]
  decide +kernel
def t159159 : CertTree := (.conflictDup 0 3 4 6)
theorem t159159_ok : checkTreeNode 11 72 12 [1,11,6,0,8,10,0,2,3,4] [] [] t159159 = true := by
  decide +kernel
def t159158 : CertTree := (.dual 16 [(1,p 0x1524e612728d1883162882),(2,p 0x49ce14840e1082),(1,p 0x14840a1082)] [])
theorem t159158_ok : checkTreeNode 11 72 12 [1,0,6,0,8,10,0,2,3,4] [11] [] t159158 = true := by
  decide +kernel
def t159157 : CertTree := (.conflictDup 2 4 6 9)
theorem t159157_ok : checkTreeNode 11 72 12 [1,0,6,10,8,0,11,2,3,4] [] [] t159157 = true := by
  decide +kernel
def t159156 : CertTree := (.branch false t189343 [(1,t189344),(6,t189345)])
theorem t159156_ok : checkTreeNode 11 72 12 [1,0,6,10,8,11,0,2,3,4] [] [] t159156 = true := by
  dsimp only [t159156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189343_ok,t189344_ok,t189345_ok]
  decide +kernel
def t159155 : CertTree := (.conflictDup 0 3 3 5)
theorem t159155_ok : checkTreeNode 11 72 12 [1,11,6,10,8,0,0,2,3,4] [] [] t159155 = true := by
  decide +kernel
def t159154 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t159154_ok : checkTreeNode 11 72 12 [1,0,6,10,8,0,0,2,3,4] [11] [] t159154 = true := by
  decide +kernel
def t122747 : CertTree := (.dual 4 [(1,p 0x34529048a1082),(1,p 0x529438a1082)] [])
theorem t122747_ok : checkTreeNode 11 72 11 [1,0,0,8,0,6,10,2,3,4] [] [] t122747 = true := by
  decide +kernel
def t122746 : CertTree := (.branch false t159198 [(1,t159199),(2,t159200),(6,t159201)])
theorem t122746_ok : checkTreeNode 11 72 11 [1,0,0,8,10,6,0,2,3,4] [] [] t122746 = true := by
  dsimp only [t122746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159198_ok,t159199_ok,t159200_ok,t159201_ok]
  decide +kernel
def t122745 : CertTree := (.branch false t159194 [(1,t159195),(4,t159196),(6,t159197)])
theorem t122745_ok : checkTreeNode 11 72 11 [1,0,10,8,0,6,0,2,3,4] [] [] t122745 = true := by
  dsimp only [t122745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159194_ok,t159195_ok,t159196_ok,t159197_ok]
  decide +kernel
def t122744 : CertTree := (.dual 2 [(1,p 0x10738529418c6),(1,p 0x529418c6)] [])
theorem t122744_ok : checkTreeNode 11 72 11 [1,10,0,8,0,6,0,2,3,4] [] [] t122744 = true := by
  decide +kernel
def t122743 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t122743_ok : checkTreeNode 11 72 11 [1,0,0,8,0,6,0,2,3,4] [10] [] t122743 = true := by
  decide +kernel
def t122742 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t122742_ok : checkTreeNode 11 72 11 [1,0,8,0,0,6,10,2,3,4] [] [] t122742 = true := by
  decide +kernel
def t122741 : CertTree := (.branch false t159190 [(1,t159191),(3,t159192),(6,t159193)])
theorem t122741_ok : checkTreeNode 11 72 11 [1,0,8,0,10,6,0,2,3,4] [] [] t122741 = true := by
  dsimp only [t122741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159190_ok,t159191_ok,t159192_ok,t159193_ok]
  decide +kernel
def t122740 : CertTree := (.branch false t159186 [(1,t159187),(4,t159188),(6,t159189)])
theorem t122740_ok : checkTreeNode 11 72 11 [1,0,8,10,0,6,0,2,3,4] [] [] t122740 = true := by
  dsimp only [t122740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159186_ok,t159187_ok,t159188_ok,t159189_ok]
  decide +kernel
def t122739 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t122739_ok : checkTreeNode 11 72 11 [1,10,8,0,0,6,0,2,3,4] [] [] t122739 = true := by
  decide +kernel
def t122738 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t122738_ok : checkTreeNode 11 72 11 [1,0,8,0,0,6,0,2,3,4] [10] [] t122738 = true := by
  decide +kernel
def t122737 : CertTree := (.dual 2 [(1,p 0x318c10840a1082)] [])
theorem t122737_ok : checkTreeNode 11 72 11 [1,0,8,0,6,0,10,2,3,4] [] [] t122737 = true := by
  decide +kernel
def t122736 : CertTree := (.branch false t159182 [(1,t159183),(3,t159184),(6,t159185)])
theorem t122736_ok : checkTreeNode 11 72 11 [1,0,8,0,6,10,0,2,3,4] [] [] t122736 = true := by
  dsimp only [t122736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159182_ok,t159183_ok,t159184_ok,t159185_ok]
  decide +kernel
def t122735 : CertTree := (.branch false t159178 [(1,t159179),(5,t159180),(6,t159181)])
theorem t122735_ok : checkTreeNode 11 72 11 [1,0,8,10,6,0,0,2,3,4] [] [] t122735 = true := by
  dsimp only [t122735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159178_ok,t159179_ok,t159180_ok,t159181_ok]
  decide +kernel
def t122734 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t122734_ok : checkTreeNode 11 72 11 [1,10,8,0,6,0,0,2,3,4] [] [] t122734 = true := by
  decide +kernel
def t122733 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t122733_ok : checkTreeNode 11 72 11 [1,0,8,0,6,0,0,2,3,4] [10] [] t122733 = true := by
  decide +kernel
def t122732 : CertTree := (.dual 4 [(1,p 0x34529048a1082),(1,p 0x529438a1082)] [])
theorem t122732_ok : checkTreeNode 11 72 11 [1,0,0,6,0,8,10,2,3,4] [] [] t122732 = true := by
  decide +kernel
def t122731 : CertTree := (.branch false t159174 [(1,t159175),(2,t159176),(6,t159177)])
theorem t122731_ok : checkTreeNode 11 72 11 [1,0,0,6,10,8,0,2,3,4] [] [] t122731 = true := by
  dsimp only [t122731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159174_ok,t159175_ok,t159176_ok,t159177_ok]
  decide +kernel
def t122730 : CertTree := (.branch false t159170 [(1,t159171),(4,t159172),(6,t159173)])
theorem t122730_ok : checkTreeNode 11 72 11 [1,0,10,6,0,8,0,2,3,4] [] [] t122730 = true := by
  dsimp only [t122730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159170_ok,t159171_ok,t159172_ok,t159173_ok]
  decide +kernel
def t122729 : CertTree := (.dual 2 [(1,p 0x10738529418c6),(1,p 0x529418c6)] [])
theorem t122729_ok : checkTreeNode 11 72 11 [1,10,0,6,0,8,0,2,3,4] [] [] t122729 = true := by
  decide +kernel
def t122728 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t122728_ok : checkTreeNode 11 72 11 [1,0,0,6,0,8,0,2,3,4] [10] [] t122728 = true := by
  decide +kernel
def t122727 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t122727_ok : checkTreeNode 11 72 11 [1,0,6,0,0,8,10,2,3,4] [] [] t122727 = true := by
  decide +kernel
def t122726 : CertTree := (.branch false t159166 [(1,t159167),(3,t159168),(6,t159169)])
theorem t122726_ok : checkTreeNode 11 72 11 [1,0,6,0,10,8,0,2,3,4] [] [] t122726 = true := by
  dsimp only [t122726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159166_ok,t159167_ok,t159168_ok,t159169_ok]
  decide +kernel
def t122725 : CertTree := (.branch false t159162 [(1,t159163),(4,t159164),(6,t159165)])
theorem t122725_ok : checkTreeNode 11 72 11 [1,0,6,10,0,8,0,2,3,4] [] [] t122725 = true := by
  dsimp only [t122725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159162_ok,t159163_ok,t159164_ok,t159165_ok]
  decide +kernel
def t122724 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t122724_ok : checkTreeNode 11 72 11 [1,10,6,0,0,8,0,2,3,4] [] [] t122724 = true := by
  decide +kernel
def t122723 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t122723_ok : checkTreeNode 11 72 11 [1,0,6,0,0,8,0,2,3,4] [10] [] t122723 = true := by
  decide +kernel
def t122722 : CertTree := (.dual 2 [(1,p 0x318c10840a1082)] [])
theorem t122722_ok : checkTreeNode 11 72 11 [1,0,6,0,8,0,10,2,3,4] [] [] t122722 = true := by
  decide +kernel
def t122721 : CertTree := (.branch false t159158 [(1,t159159),(3,t159160),(6,t159161)])
theorem t122721_ok : checkTreeNode 11 72 11 [1,0,6,0,8,10,0,2,3,4] [] [] t122721 = true := by
  dsimp only [t122721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159158_ok,t159159_ok,t159160_ok,t159161_ok]
  decide +kernel
def t122720 : CertTree := (.branch false t159154 [(1,t159155),(5,t159156),(6,t159157)])
theorem t122720_ok : checkTreeNode 11 72 11 [1,0,6,10,8,0,0,2,3,4] [] [] t122720 = true := by
  dsimp only [t122720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159154_ok,t159155_ok,t159156_ok,t159157_ok]
  decide +kernel
def t122719 : CertTree := (.dual 2 [(1,p 0x1118c6122106)] [])
theorem t122719_ok : checkTreeNode 11 72 11 [1,10,6,0,8,0,0,2,3,4] [] [] t122719 = true := by
  decide +kernel
def t122718 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t122718_ok : checkTreeNode 11 72 11 [1,0,6,0,8,0,0,2,3,4] [10] [] t122718 = true := by
  decide +kernel
def t84045 : CertTree := (.branch false t122743 [(1,t122744),(2,t122745),(4,t122746),(6,t122747)])
theorem t84045_ok : checkTreeNode 11 72 10 [1,0,0,8,0,6,0,2,3,4] [] [] t84045 = true := by
  dsimp only [t84045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122743_ok,t122744_ok,t122745_ok,t122746_ok,t122747_ok]
  decide +kernel
def t84044 : CertTree := (.branch false t122738 [(1,t122739),(3,t122740),(4,t122741),(6,t122742)])
theorem t84044_ok : checkTreeNode 11 72 10 [1,0,8,0,0,6,0,2,3,4] [] [] t84044 = true := by
  dsimp only [t84044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122738_ok,t122739_ok,t122740_ok,t122741_ok,t122742_ok]
  decide +kernel
def t84043 : CertTree := (.branch false t122733 [(1,t122734),(3,t122735),(5,t122736),(6,t122737)])
theorem t84043_ok : checkTreeNode 11 72 10 [1,0,8,0,6,0,0,2,3,4] [] [] t84043 = true := by
  dsimp only [t84043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122733_ok,t122734_ok,t122735_ok,t122736_ok,t122737_ok]
  decide +kernel
def t84042 : CertTree := (.branch false t122728 [(1,t122729),(2,t122730),(4,t122731),(6,t122732)])
theorem t84042_ok : checkTreeNode 11 72 10 [1,0,0,6,0,8,0,2,3,4] [] [] t84042 = true := by
  dsimp only [t84042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122728_ok,t122729_ok,t122730_ok,t122731_ok,t122732_ok]
  decide +kernel
def t84041 : CertTree := (.branch false t122723 [(1,t122724),(3,t122725),(4,t122726),(6,t122727)])
theorem t84041_ok : checkTreeNode 11 72 10 [1,0,6,0,0,8,0,2,3,4] [] [] t84041 = true := by
  dsimp only [t84041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122723_ok,t122724_ok,t122725_ok,t122726_ok,t122727_ok]
  decide +kernel
def t84040 : CertTree := (.branch false t122718 [(1,t122719),(3,t122720),(5,t122721),(6,t122722)])
theorem t84040_ok : checkTreeNode 11 72 10 [1,0,6,0,8,0,0,2,3,4] [] [] t84040 = true := by
  dsimp only [t84040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122718_ok,t122719_ok,t122720_ok,t122721_ok,t122722_ok]
  decide +kernel
def t50031 : CertTree := (.dual 30 [(1,p 0x89e6962882),(2,p 0x79a5922082),(2,p 0x69638e1882),(1,p 0xb10840a1082)] [])
theorem t50031_ok : checkTreeNode 11 72 9 [1,0,0,0,0,6,8,2,3,4] [] [] t50031 = true := by
  decide +kernel
def t50030 : CertTree := (.dual 2 [(1,p 0x20e71238a1082),(1,p 0x1218c6)] [])
theorem t50030_ok : checkTreeNode 11 72 9 [1,0,0,0,8,6,0,2,3,4] [] [] t50030 = true := by
  decide +kernel
def t50029 : CertTree := (.advance 7 10 t84045)
theorem t50029_ok : checkTreeNode 11 72 9 [1,0,0,8,0,6,0,2,3,4] [] [] t50029 = true := by
  dsimp only [t50029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84045_ok]
  decide +kernel
def t50028 : CertTree := (.advance 7 10 t84044)
theorem t50028_ok : checkTreeNode 11 72 9 [1,0,8,0,0,6,0,2,3,4] [] [] t50028 = true := by
  dsimp only [t50028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84044_ok]
  decide +kernel
def t50027 : CertTree := (.conflictDup 0 2 7 10)
theorem t50027_ok : checkTreeNode 11 72 9 [1,8,0,0,0,6,0,2,3,4] [] [] t50027 = true := by
  decide +kernel
def t50026 : CertTree := (.dual 30 [(1,p 0x54a39889e6962882),(2,p 0x54839879a5922082),(2,p 0x3c739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t50026_ok : checkTreeNode 11 72 9 [1,0,0,0,0,6,0,2,3,4] [8] [] t50026 = true := by
  decide +kernel
def t50025 : CertTree := (.dual 2 [(1,p 0x18c61238a1082),(1,p 0x63182108)] [])
theorem t50025_ok : checkTreeNode 11 72 9 [1,0,0,0,6,0,8,2,3,4] [] [] t50025 = true := by
  decide +kernel
def t50024 : CertTree := (.dual 2 [(1,p 0x20e71638a1082),(1,p 0x18c6)] [])
theorem t50024_ok : checkTreeNode 11 72 9 [1,0,0,0,6,8,0,2,3,4] [] [] t50024 = true := by
  decide +kernel
def t50023 : CertTree := (.dual 2 [(1,p 0x1134631448a1082)] [])
theorem t50023_ok : checkTreeNode 11 72 9 [1,0,0,8,6,0,0,2,3,4] [] [] t50023 = true := by
  decide +kernel
def t50022 : CertTree := (.advance 7 10 t84043)
theorem t50022_ok : checkTreeNode 11 72 9 [1,0,8,0,6,0,0,2,3,4] [] [] t50022 = true := by
  dsimp only [t50022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84043_ok]
  decide +kernel
def t50021 : CertTree := (.conflictDup 0 2 7 10)
theorem t50021_ok : checkTreeNode 11 72 9 [1,8,0,0,6,0,0,2,3,4] [] [] t50021 = true := by
  decide +kernel
def t50020 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t50020_ok : checkTreeNode 11 72 9 [1,0,0,0,6,0,0,2,3,4] [8] [] t50020 = true := by
  decide +kernel
def t50019 : CertTree := (.dual 2 [(1,p 0x34529438a1082),(1,p 0x1a294a)] [])
theorem t50019_ok : checkTreeNode 11 72 9 [1,0,0,6,0,0,8,2,3,4] [] [] t50019 = true := by
  decide +kernel
def t50018 : CertTree := (.advance 7 10 t84042)
theorem t50018_ok : checkTreeNode 11 72 9 [1,0,0,6,0,8,0,2,3,4] [] [] t50018 = true := by
  dsimp only [t50018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84042_ok]
  decide +kernel
def t50017 : CertTree := (.dual 2 [(1,p 0x1134631448a1082)] [])
theorem t50017_ok : checkTreeNode 11 72 9 [1,0,0,6,8,0,0,2,3,4] [] [] t50017 = true := by
  decide +kernel
def t50016 : CertTree := (.dual 2 [(1,p 0x44d14a50a1082),(1,p 0x1a294a)] [])
theorem t50016_ok : checkTreeNode 11 72 9 [1,0,8,6,0,0,0,2,3,4] [] [] t50016 = true := by
  decide +kernel
def t50015 : CertTree := (.conflictDup 0 2 7 10)
theorem t50015_ok : checkTreeNode 11 72 9 [1,8,0,6,0,0,0,2,3,4] [] [] t50015 = true := by
  decide +kernel
def t50014 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t50014_ok : checkTreeNode 11 72 9 [1,0,0,6,0,0,0,2,3,4] [8] [] t50014 = true := by
  decide +kernel
def t50013 : CertTree := (.dual 10002 [(417,p 0x1334d1883122082),(625,p 0x1134b14830e1882),(833,p 0xd34b14830e1882),(417,p 0xd34910830e1882),(833,p 0x1a294a),(1250,p 0x318c)] [])
theorem t50013_ok : checkTreeNode 11 72 9 [1,0,6,0,0,0,8,2,3,4] [] [] t50013 = true := by
  decide +kernel
def t50012 : CertTree := (.advance 7 10 t84041)
theorem t50012_ok : checkTreeNode 11 72 9 [1,0,6,0,0,8,0,2,3,4] [] [] t50012 = true := by
  dsimp only [t50012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84041_ok]
  decide +kernel
def t50011 : CertTree := (.advance 7 10 t84040)
theorem t50011_ok : checkTreeNode 11 72 9 [1,0,6,0,8,0,0,2,3,4] [] [] t50011 = true := by
  dsimp only [t50011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84040_ok]
  decide +kernel
def t50010 : CertTree := (.dual 2 [(1,p 0x44d14a50a1082),(1,p 0x1a294a)] [])
theorem t50010_ok : checkTreeNode 11 72 9 [1,0,6,8,0,0,0,2,3,4] [] [] t50010 = true := by
  decide +kernel
def t50009 : CertTree := (.conflictDup 0 2 7 10)
theorem t50009_ok : checkTreeNode 11 72 9 [1,8,6,0,0,0,0,2,3,4] [] [] t50009 = true := by
  decide +kernel
def t50008 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t50008_ok : checkTreeNode 11 72 9 [1,0,6,0,0,0,0,2,3,4] [8] [] t50008 = true := by
  decide +kernel
def t25574 : CertTree := (.branch false t50026 [(1,t50027),(2,t50028),(3,t50029),(4,t50030),(6,t50031)])
theorem t25574_ok : checkTreeNode 11 72 8 [1,0,0,0,0,6,0,2,3,4] [] [] t25574 = true := by
  dsimp only [t25574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50026_ok,t50027_ok,t50028_ok,t50029_ok,t50030_ok,t50031_ok]
  decide +kernel
def t25573 : CertTree := (.branch false t50020 [(1,t50021),(2,t50022),(3,t50023),(5,t50024),(6,t50025)])
theorem t25573_ok : checkTreeNode 11 72 8 [1,0,0,0,6,0,0,2,3,4] [] [] t25573 = true := by
  dsimp only [t25573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50020_ok,t50021_ok,t50022_ok,t50023_ok,t50024_ok,t50025_ok]
  decide +kernel
def t25572 : CertTree := (.branch false t50014 [(1,t50015),(2,t50016),(4,t50017),(5,t50018),(6,t50019)])
theorem t25572_ok : checkTreeNode 11 72 8 [1,0,0,6,0,0,0,2,3,4] [] [] t25572 = true := by
  dsimp only [t25572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50014_ok,t50015_ok,t50016_ok,t50017_ok,t50018_ok,t50019_ok]
  decide +kernel
def t25571 : CertTree := (.branch false t50008 [(1,t50009),(3,t50010),(4,t50011),(5,t50012),(6,t50013)])
theorem t25571_ok : checkTreeNode 11 72 8 [1,0,6,0,0,0,0,2,3,4] [] [] t25571 = true := by
  dsimp only [t25571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50008_ok,t50009_ok,t50010_ok,t50011_ok,t50012_ok,t50013_ok]
  decide +kernel
def t10372 : CertTree := (.dual 10000 [(833,p 0x2279658e1882),(834,p 0x1e69648e1882),(833,p 0x1e59648a1082),(833,p 0x1e59638a1082)] [])
theorem t10372_ok : checkTreeNode 11 72 7 [1,0,0,0,0,0,6,2,3,4] [] [] t10372 = true := by
  decide +kernel
def t10371 : CertTree := (.advance 8 10 t25574)
theorem t10371_ok : checkTreeNode 11 72 7 [1,0,0,0,0,6,0,2,3,4] [] [] t10371 = true := by
  dsimp only [t10371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25574_ok]
  decide +kernel
def t10370 : CertTree := (.advance 8 10 t25573)
theorem t10370_ok : checkTreeNode 11 72 7 [1,0,0,0,6,0,0,2,3,4] [] [] t10370 = true := by
  dsimp only [t10370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25573_ok]
  decide +kernel
def t10369 : CertTree := (.advance 8 10 t25572)
theorem t10369_ok : checkTreeNode 11 72 7 [1,0,0,6,0,0,0,2,3,4] [] [] t10369 = true := by
  dsimp only [t10369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25572_ok]
  decide +kernel
def t10368 : CertTree := (.advance 8 10 t25571)
theorem t10368_ok : checkTreeNode 11 72 7 [1,0,6,0,0,0,0,2,3,4] [] [] t10368 = true := by
  dsimp only [t10368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25571_ok]
  decide +kernel
def t10367 : CertTree := (.conflictDup 0 2 8 10)
theorem t10367_ok : checkTreeNode 11 72 7 [1,6,0,0,0,0,0,2,3,4] [] [] t10367 = true := by
  decide +kernel
def t10366 : CertTree := (.dual 30 [(1,p 0xaaa89e6962882),(2,p 0xaa279a5922082),(2,p 0x79e69638e1882),(1,p 0xf34b10840a1082)] [])
theorem t10366_ok : checkTreeNode 11 72 7 [1,0,0,0,0,0,0,2,3,4] [6] [] t10366 = true := by
  decide +kernel
def t3260 : CertTree := (.branch false t10366 [(1,t10367),(2,t10368),(3,t10369),(4,t10370),(5,t10371),(6,t10372)])
theorem t3260_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,0,2,3,4] [] [] t3260 = true := by
  dsimp only [t3260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10366_ok,t10367_ok,t10368_ok,t10369_ok,t10370_ok,t10371_ok,t10372_ok]
  decide +kernel
def t725 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa89e6962882),(2,p 0x54a4a0aa279a5922082),(2,p 0x54a4a079e69638e1882),(1,p 0x14948f34b10840a1082)] [])
theorem t725_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,0,2,0,3] [4] [] t725 = true := by
  decide +kernel
def t724 : CertTree := (.advance 7 9 t3260)
theorem t724_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,0,2,3,4] [] [] t724 = true := by
  dsimp only [t724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3260_ok]
  decide +kernel
end Pure11L72
