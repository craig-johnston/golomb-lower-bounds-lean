import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221648 : CertTree := (.conflictDup 0 3 6 9)
theorem t221648_ok : checkTreeNode 11 72 15 [1,9,12,0,3,4,14,2,6,5] [] [] t221648 = true := by
  decide +kernel
def t221647 : CertTree := (.conflictDup 1 3 3 6)
theorem t221647_ok : checkTreeNode 11 72 15 [1,9,12,14,3,4,0,2,6,5] [] [] t221647 = true := by
  decide +kernel
def t221646 : CertTree := (.dual 7 [(1,p 0x2641cc20e51a2906)] [])
theorem t221646_ok : checkTreeNode 11 72 15 [1,9,12,0,3,4,0,2,6,5] [14] [] t221646 = true := by
  decide +kernel
def t210615 : CertTree := (.branch false t221646 [(3,t221647),(6,t221648)])
theorem t210615_ok : checkTreeNode 11 72 14 [1,9,12,0,3,4,0,2,6,5] [] [] t210615 = true := by
  dsimp only [t210615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221646_ok,t221647_ok,t221648_ok]
  decide +kernel
def t189221 : CertTree := (.conflictDup 5 7 7 10)
theorem t189221_ok : checkTreeNode 11 72 13 [1,7,0,10,3,12,4,2,9,5] [] [] t189221 = true := by
  decide +kernel
def t189220 : CertTree := (.conflictDup 0 3 6 10)
theorem t189220_ok : checkTreeNode 11 72 13 [1,7,12,10,3,0,4,2,9,5] [] [] t189220 = true := by
  decide +kernel
def t189219 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189219_ok : checkTreeNode 11 72 13 [1,7,0,10,3,0,4,2,9,5] [12] [] t189219 = true := by
  decide +kernel
def t189218 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t189218_ok : checkTreeNode 11 72 13 [1,9,0,0,3,4,12,2,6,5] [] [] t189218 = true := by
  decide +kernel
def t189217 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t189217_ok : checkTreeNode 11 72 13 [1,9,0,12,3,4,0,2,6,5] [] [] t189217 = true := by
  decide +kernel
def t189216 : CertTree := (.advance 7 10 t210615)
theorem t189216_ok : checkTreeNode 11 72 13 [1,9,12,0,3,4,0,2,6,5] [] [] t189216 = true := by
  dsimp only [t189216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210615_ok]
  decide +kernel
def t189215 : CertTree := (.dual 16 [(1,p 0x1524e612728d34518828c2),(2,p 0x939c58e18c4),(1,p 0x1618c6),(1,p 0x18c6)] [])
theorem t189215_ok : checkTreeNode 11 72 13 [1,9,0,0,3,4,0,2,6,5] [12] [] t189215 = true := by
  decide +kernel
def t159020 : CertTree := (.branch false t189219 [(2,t189220),(5,t189221)])
theorem t159020_ok : checkTreeNode 11 72 12 [1,7,0,10,3,0,4,2,9,5] [] [] t159020 = true := by
  dsimp only [t159020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189219_ok,t189220_ok,t189221_ok]
  decide +kernel
def t159019 : CertTree := (.branch false t189215 [(2,t189216),(3,t189217),(6,t189218)])
theorem t159019_ok : checkTreeNode 11 72 12 [1,9,0,0,3,4,0,2,6,5] [] [] t159019 = true := by
  dsimp only [t159019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189215_ok,t189216_ok,t189217_ok,t189218_ok]
  decide +kernel
def t159018 : CertTree := (.conflictDup 4 7 7 10)
theorem t159018_ok : checkTreeNode 11 72 12 [1,8,5,0,3,4,11,2,10,6] [] [] t159018 = true := by
  decide +kernel
def t159017 : CertTree := (.conflictDup 2 4 8 10)
theorem t159017_ok : checkTreeNode 11 72 12 [1,8,5,11,3,4,0,2,10,6] [] [] t159017 = true := by
  decide +kernel
def t159016 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t159016_ok : checkTreeNode 11 72 12 [1,8,5,0,3,4,0,2,10,6] [11] [] t159016 = true := by
  decide +kernel
def t122377 : CertTree := (.conflictDup 5 7 8 10)
theorem t122377_ok : checkTreeNode 11 72 11 [1,7,0,0,3,10,4,2,9,5] [] [] t122377 = true := by
  decide +kernel
def t122376 : CertTree := (.advance 7 9 t159020)
theorem t122376_ok : checkTreeNode 11 72 11 [1,7,0,10,3,0,4,2,9,5] [] [] t122376 = true := by
  dsimp only [t122376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159020_ok]
  decide +kernel
def t122375 : CertTree := (.dual 5 [(1,p 0x111cc5162906),(1,p 0x2108)] [])
theorem t122375_ok : checkTreeNode 11 72 11 [1,7,10,0,3,0,4,2,9,5] [] [] t122375 = true := by
  decide +kernel
def t122374 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t122374_ok : checkTreeNode 11 72 11 [1,7,0,0,3,0,4,2,9,5] [10] [] t122374 = true := by
  decide +kernel
def t122373 : CertTree := (.conflictDup 3 5 7 9)
theorem t122373_ok : checkTreeNode 11 72 11 [1,7,0,9,3,0,4,2,10,5] [] [] t122373 = true := by
  decide +kernel
def t122372 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t122372_ok : checkTreeNode 11 72 11 [1,7,0,9,3,10,4,2,0,5] [] [] t122372 = true := by
  decide +kernel
def t122371 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t122371_ok : checkTreeNode 11 72 11 [1,7,10,9,3,0,4,2,0,5] [] [] t122371 = true := by
  decide +kernel
def t122370 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122370_ok : checkTreeNode 11 72 11 [1,7,0,9,3,0,4,2,0,5] [10] [] t122370 = true := by
  decide +kernel
def t122369 : CertTree := (.conflictDup 0 3 7 10)
theorem t122369_ok : checkTreeNode 11 72 11 [1,7,9,0,3,0,4,2,10,5] [] [] t122369 = true := by
  decide +kernel
def t122368 : CertTree := (.conflictDup 1 3 5 8)
theorem t122368_ok : checkTreeNode 11 72 11 [1,7,9,0,3,10,4,2,0,5] [] [] t122368 = true := by
  decide +kernel
def t122367 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e4483143188),(834,p 0x2a5250292722398a)] [])
theorem t122367_ok : checkTreeNode 11 72 11 [1,7,9,10,3,0,4,2,0,5] [] [] t122367 = true := by
  decide +kernel
def t122366 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t122366_ok : checkTreeNode 11 72 11 [1,7,9,0,3,0,4,2,0,5] [10] [] t122366 = true := by
  decide +kernel
def t122365 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t122365_ok : checkTreeNode 11 72 11 [1,0,9,0,3,4,10,2,6,5] [] [] t122365 = true := by
  decide +kernel
def t122364 : CertTree := (.conflictDup 3 5 7 10)
theorem t122364_ok : checkTreeNode 11 72 11 [1,0,9,10,3,4,0,2,6,5] [] [] t122364 = true := by
  decide +kernel
def t122363 : CertTree := (.conflictDup 0 2 8 10)
theorem t122363_ok : checkTreeNode 11 72 11 [1,10,9,0,3,4,0,2,6,5] [] [] t122363 = true := by
  decide +kernel
def t122362 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122362_ok : checkTreeNode 11 72 11 [1,0,9,0,3,4,0,2,6,5] [10] [] t122362 = true := by
  decide +kernel
def t122361 : CertTree := (.advance 8 10 t159019)
theorem t122361_ok : checkTreeNode 11 72 11 [1,9,0,0,3,4,0,2,6,5] [] [] t122361 = true := by
  dsimp only [t122361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159019_ok]
  decide +kernel
def t122360 : CertTree := (.conflictDup 0 3 8 10)
theorem t122360_ok : checkTreeNode 11 72 11 [1,8,6,0,3,4,0,2,10,5] [] [] t122360 = true := by
  decide +kernel
def t122359 : CertTree := (.conflictDup 1 3 5 7)
theorem t122359_ok : checkTreeNode 11 72 11 [1,8,6,0,3,4,10,2,0,5] [] [] t122359 = true := by
  decide +kernel
def t122358 : CertTree := (.dual 8 [(1,p 0x2a525044839839ca),(1,p 0x1529282239cc)] [])
theorem t122358_ok : checkTreeNode 11 72 11 [1,8,6,10,3,4,0,2,0,5] [] [] t122358 = true := by
  decide +kernel
def t122357 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t122357_ok : checkTreeNode 11 72 11 [1,8,6,0,3,4,0,2,0,5] [10] [] t122357 = true := by
  decide +kernel
def t122356 : CertTree := (.branch false t159016 [(3,t159017),(6,t159018)])
theorem t122356_ok : checkTreeNode 11 72 11 [1,8,5,0,3,4,0,2,10,6] [] [] t122356 = true := by
  dsimp only [t122356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159016_ok,t159017_ok,t159018_ok]
  decide +kernel
def t122355 : CertTree := (.conflictDup 0 3 5 7)
theorem t122355_ok : checkTreeNode 11 72 11 [1,8,5,0,3,4,10,2,0,6] [] [] t122355 = true := by
  decide +kernel
def t122354 : CertTree := (.conflictDup 1 3 3 5)
theorem t122354_ok : checkTreeNode 11 72 11 [1,8,5,10,3,4,0,2,0,6] [] [] t122354 = true := by
  decide +kernel
def t122353 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t122353_ok : checkTreeNode 11 72 11 [1,8,5,0,3,4,0,2,0,6] [10] [] t122353 = true := by
  decide +kernel
def t122352 : CertTree := (.conflictDup 0 3 7 9)
theorem t122352_ok : checkTreeNode 11 72 11 [1,7,4,0,3,6,0,2,10,5] [] [] t122352 = true := by
  decide +kernel
def t122351 : CertTree := (.conflictDup 0 3 6 8)
theorem t122351_ok : checkTreeNode 11 72 11 [1,7,4,0,3,6,10,2,0,5] [] [] t122351 = true := by
  decide +kernel
def t122350 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t122350_ok : checkTreeNode 11 72 11 [1,7,4,10,3,6,0,2,0,5] [] [] t122350 = true := by
  decide +kernel
def t122349 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t122349_ok : checkTreeNode 11 72 11 [1,7,4,0,3,6,0,2,0,5] [10] [] t122349 = true := by
  decide +kernel
def t122348 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t122348_ok : checkTreeNode 11 72 11 [1,0,4,0,3,6,10,2,5,8] [] [] t122348 = true := by
  decide +kernel
def t122347 : CertTree := (.conflictDup 3 5 8 10)
theorem t122347_ok : checkTreeNode 11 72 11 [1,0,4,10,3,6,0,2,5,8] [] [] t122347 = true := by
  decide +kernel
def t122346 : CertTree := (.conflictDup 0 3 7 10)
theorem t122346_ok : checkTreeNode 11 72 11 [1,10,4,0,3,6,0,2,5,8] [] [] t122346 = true := by
  decide +kernel
def t122345 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122345_ok : checkTreeNode 11 72 11 [1,0,4,0,3,6,0,2,5,8] [10] [] t122345 = true := by
  decide +kernel
def t122344 : CertTree := (.conflictDup 5 7 7 10)
theorem t122344_ok : checkTreeNode 11 72 11 [1,0,4,0,3,5,10,2,7,6] [] [] t122344 = true := by
  decide +kernel
def t122343 : CertTree := (.conflictDup 3 5 8 10)
theorem t122343_ok : checkTreeNode 11 72 11 [1,0,4,10,3,5,0,2,7,6] [] [] t122343 = true := by
  decide +kernel
def t122342 : CertTree := (.conflictDup 0 3 7 10)
theorem t122342_ok : checkTreeNode 11 72 11 [1,10,4,0,3,5,0,2,7,6] [] [] t122342 = true := by
  decide +kernel
def t122341 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122341_ok : checkTreeNode 11 72 11 [1,0,4,0,3,5,0,2,7,6] [10] [] t122341 = true := by
  decide +kernel
def t83695 : CertTree := (.branch false t122374 [(2,t122375),(3,t122376),(5,t122377)])
theorem t83695_ok : checkTreeNode 11 72 10 [1,7,0,0,3,0,4,2,9,5] [] [] t83695 = true := by
  dsimp only [t83695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122374_ok,t122375_ok,t122376_ok,t122377_ok]
  decide +kernel
def t83694 : CertTree := (.dual 7 [(1,p 0x2a5250292712930d2c418820c2)] [])
theorem t83694_ok : checkTreeNode 11 72 10 [1,7,0,0,3,9,4,2,0,5] [] [] t83694 = true := by
  decide +kernel
def t83693 : CertTree := (.branch false t122370 [(2,t122371),(5,t122372),(8,t122373)])
theorem t83693_ok : checkTreeNode 11 72 10 [1,7,0,9,3,0,4,2,0,5] [] [] t83693 = true := by
  dsimp only [t83693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122370_ok,t122371_ok,t122372_ok,t122373_ok]
  decide +kernel
def t83692 : CertTree := (.branch false t122366 [(3,t122367),(5,t122368),(8,t122369)])
theorem t83692_ok : checkTreeNode 11 72 10 [1,7,9,0,3,0,4,2,0,5] [] [] t83692 = true := by
  dsimp only [t83692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122366_ok,t122367_ok,t122368_ok,t122369_ok]
  decide +kernel
def t83691 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t83691_ok : checkTreeNode 11 72 10 [1,7,0,0,3,0,4,2,0,5] [9] [] t83691 = true := by
  decide +kernel
def t83690 : CertTree := (.conflictDup 6 8 8 10)
theorem t83690_ok : checkTreeNode 11 72 10 [1,0,0,0,3,4,9,2,6,5] [] [] t83690 = true := by
  decide +kernel
def t83689 : CertTree := (.dual 9998 [(714,p 0x1528e614728839069a3082),(1429,p 0x38a1082)] [])
theorem t83689_ok : checkTreeNode 11 72 10 [1,0,0,9,3,4,0,2,6,5] [] [] t83689 = true := by
  decide +kernel
def t83688 : CertTree := (.branch false t122362 [(1,t122363),(3,t122364),(6,t122365)])
theorem t83688_ok : checkTreeNode 11 72 10 [1,0,9,0,3,4,0,2,6,5] [] [] t83688 = true := by
  dsimp only [t83688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122362_ok,t122363_ok,t122364_ok,t122365_ok]
  decide +kernel
def t83687 : CertTree := (.advance 0 2 t122361)
theorem t83687_ok : checkTreeNode 11 72 10 [1,9,0,0,3,4,0,2,6,5] [] [] t83687 = true := by
  dsimp only [t83687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122361_ok]
  decide +kernel
def t83686 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t83686_ok : checkTreeNode 11 72 10 [1,0,0,0,3,4,0,2,6,5] [9] [] t83686 = true := by
  decide +kernel
def t83685 : CertTree := (.conflictDup 5 7 8 10)
theorem t83685_ok : checkTreeNode 11 72 10 [1,0,6,0,3,4,9,2,8,5] [] [] t83685 = true := by
  decide +kernel
def t83684 : CertTree := (.conflictDup 2 4 7 10)
theorem t83684_ok : checkTreeNode 11 72 10 [1,0,6,9,3,4,0,2,8,5] [] [] t83684 = true := by
  decide +kernel
def t83683 : CertTree := (.conflictDup 1 3 7 10)
theorem t83683_ok : checkTreeNode 11 72 10 [1,9,6,0,3,4,0,2,8,5] [] [] t83683 = true := by
  decide +kernel
def t83682 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t83682_ok : checkTreeNode 11 72 10 [1,0,6,0,3,4,0,2,8,5] [9] [] t83682 = true := by
  decide +kernel
def t83681 : CertTree := (.branch false t122357 [(3,t122358),(6,t122359),(8,t122360)])
theorem t83681_ok : checkTreeNode 11 72 10 [1,8,6,0,3,4,0,2,0,5] [] [] t83681 = true := by
  dsimp only [t83681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122357_ok,t122358_ok,t122359_ok,t122360_ok]
  decide +kernel
def t83680 : CertTree := (.conflictDup 4 7 7 10)
theorem t83680_ok : checkTreeNode 11 72 10 [1,0,5,0,3,4,9,2,8,6] [] [] t83680 = true := by
  decide +kernel
def t83679 : CertTree := (.conflictDup 2 4 8 10)
theorem t83679_ok : checkTreeNode 11 72 10 [1,0,5,9,3,4,0,2,8,6] [] [] t83679 = true := by
  decide +kernel
def t83678 : CertTree := (.conflictDup 1 3 8 10)
theorem t83678_ok : checkTreeNode 11 72 10 [1,9,5,0,3,4,0,2,8,6] [] [] t83678 = true := by
  decide +kernel
def t83677 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t83677_ok : checkTreeNode 11 72 10 [1,0,5,0,3,4,0,2,8,6] [9] [] t83677 = true := by
  decide +kernel
def t83676 : CertTree := (.branch false t122353 [(3,t122354),(6,t122355),(8,t122356)])
theorem t83676_ok : checkTreeNode 11 72 10 [1,8,5,0,3,4,0,2,0,6] [] [] t83676 = true := by
  dsimp only [t83676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122353_ok,t122354_ok,t122355_ok,t122356_ok]
  decide +kernel
def t83675 : CertTree := (.conflictDup 6 8 8 10)
theorem t83675_ok : checkTreeNode 11 72 10 [1,0,4,0,3,7,9,2,6,5] [] [] t83675 = true := by
  decide +kernel
def t83674 : CertTree := (.conflictDup 2 4 7 10)
theorem t83674_ok : checkTreeNode 11 72 10 [1,0,4,9,3,7,0,2,6,5] [] [] t83674 = true := by
  decide +kernel
def t83673 : CertTree := (.conflictDup 1 3 7 10)
theorem t83673_ok : checkTreeNode 11 72 10 [1,9,4,0,3,7,0,2,6,5] [] [] t83673 = true := by
  decide +kernel
def t83672 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t83672_ok : checkTreeNode 11 72 10 [1,0,4,0,3,7,0,2,6,5] [9] [] t83672 = true := by
  decide +kernel
def t83671 : CertTree := (.branch false t122349 [(3,t122350),(6,t122351),(8,t122352)])
theorem t83671_ok : checkTreeNode 11 72 10 [1,7,4,0,3,6,0,2,0,5] [] [] t83671 = true := by
  dsimp only [t83671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122349_ok,t122350_ok,t122351_ok,t122352_ok]
  decide +kernel
def t83670 : CertTree := (.branch false t122345 [(1,t122346),(3,t122347),(6,t122348)])
theorem t83670_ok : checkTreeNode 11 72 10 [1,0,4,0,3,6,0,2,5,8] [] [] t83670 = true := by
  dsimp only [t83670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122345_ok,t122346_ok,t122347_ok,t122348_ok]
  decide +kernel
def t83669 : CertTree := (.branch false t122341 [(1,t122342),(3,t122343),(6,t122344)])
theorem t83669_ok : checkTreeNode 11 72 10 [1,0,4,0,3,5,0,2,7,6] [] [] t83669 = true := by
  dsimp only [t83669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122341_ok,t122342_ok,t122343_ok,t122344_ok]
  decide +kernel
def t49624 : CertTree := (.conflictDup 3 5 7 9)
theorem t49624_ok : checkTreeNode 11 72 9 [1,0,0,7,3,0,4,2,8,5] [] [] t49624 = true := by
  decide +kernel
def t49623 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t49623_ok : checkTreeNode 11 72 9 [1,0,0,7,3,8,4,2,0,5] [] [] t49623 = true := by
  decide +kernel
def t49622 : CertTree := (.dual 10002 [(833,p 0x2a5250292722418a18c4122082),(834,p 0x1529281493911cc5122082)] [])
theorem t49622_ok : checkTreeNode 11 72 9 [1,0,8,7,3,0,4,2,0,5] [] [] t49622 = true := by
  decide +kernel
def t49621 : CertTree := (.dual 10000 [(556,p 0x54a4a0524e4c831441882c518828c2),(555,p 0x54a4a0524e44831439882c518828c2),(2778,p 0x4a52)] [])
theorem t49621_ok : checkTreeNode 11 72 9 [1,8,0,7,3,0,4,2,0,5] [] [] t49621 = true := by
  decide +kernel
def t49620 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t49620_ok : checkTreeNode 11 72 9 [1,0,0,7,3,0,4,2,0,5] [8] [] t49620 = true := by
  decide +kernel
def t49619 : CertTree := (.branch false t83691 [(2,t83692),(3,t83693),(5,t83694),(8,t83695)])
theorem t49619_ok : checkTreeNode 11 72 9 [1,7,0,0,3,0,4,2,0,5] [] [] t49619 = true := by
  dsimp only [t49619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83691_ok,t83692_ok,t83693_ok,t83694_ok,t83695_ok]
  decide +kernel
def t49618 : CertTree := (.branch false t83686 [(1,t83687),(2,t83688),(3,t83689),(6,t83690)])
theorem t49618_ok : checkTreeNode 11 72 9 [1,0,0,0,3,4,0,2,6,5] [] [] t49618 = true := by
  dsimp only [t49618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83686_ok,t83687_ok,t83688_ok,t83689_ok,t83690_ok]
  decide +kernel
def t49617 : CertTree := (.branch false t83682 [(1,t83683),(3,t83684),(6,t83685)])
theorem t49617_ok : checkTreeNode 11 72 9 [1,0,6,0,3,4,0,2,8,5] [] [] t49617 = true := by
  dsimp only [t49617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83682_ok,t83683_ok,t83684_ok,t83685_ok]
  decide +kernel
def t49616 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t49616_ok : checkTreeNode 11 72 9 [1,0,6,0,3,4,8,2,0,5] [] [] t49616 = true := by
  decide +kernel
def t49615 : CertTree := (.dual 16 [(1,p 0x1529282241cc20e5122082),(2,p 0x1529282241cc1ce50e1882),(1,p 0x1529280a1082)] [])
theorem t49615_ok : checkTreeNode 11 72 9 [1,0,6,8,3,4,0,2,0,5] [] [] t49615 = true := by
  decide +kernel
def t49614 : CertTree := (.advance 0 2 t83681)
theorem t49614_ok : checkTreeNode 11 72 9 [1,8,6,0,3,4,0,2,0,5] [] [] t49614 = true := by
  dsimp only [t49614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83681_ok]
  decide +kernel
def t49613 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t49613_ok : checkTreeNode 11 72 9 [1,0,6,0,3,4,0,2,0,5] [8] [] t49613 = true := by
  decide +kernel
def t49612 : CertTree := (.branch false t83677 [(1,t83678),(3,t83679),(6,t83680)])
theorem t49612_ok : checkTreeNode 11 72 9 [1,0,5,0,3,4,0,2,8,6] [] [] t49612 = true := by
  dsimp only [t49612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83677_ok,t83678_ok,t83679_ok,t83680_ok]
  decide +kernel
def t49611 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t49611_ok : checkTreeNode 11 72 9 [1,0,5,0,3,4,8,2,0,6] [] [] t49611 = true := by
  decide +kernel
def t49610 : CertTree := (.dual 16 [(1,p 0x1529282241cc20e5122082),(2,p 0x1529282241cc1ce50e1882),(1,p 0x1529280a1082)] [])
theorem t49610_ok : checkTreeNode 11 72 9 [1,0,5,8,3,4,0,2,0,6] [] [] t49610 = true := by
  decide +kernel
def t49609 : CertTree := (.advance 0 2 t83676)
theorem t49609_ok : checkTreeNode 11 72 9 [1,8,5,0,3,4,0,2,0,6] [] [] t49609 = true := by
  dsimp only [t49609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83676_ok]
  decide +kernel
def t49608 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t49608_ok : checkTreeNode 11 72 9 [1,0,5,0,3,4,0,2,0,6] [8] [] t49608 = true := by
  decide +kernel
def t49607 : CertTree := (.branch false t83672 [(1,t83673),(3,t83674),(6,t83675)])
theorem t49607_ok : checkTreeNode 11 72 9 [1,0,4,0,3,7,0,2,6,5] [] [] t49607 = true := by
  dsimp only [t49607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83672_ok,t83673_ok,t83674_ok,t83675_ok]
  decide +kernel
def t49606 : CertTree := (.advance 4 6 t83671)
theorem t49606_ok : checkTreeNode 11 72 9 [1,7,4,0,3,6,0,2,0,5] [] [] t49606 = true := by
  dsimp only [t49606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83671_ok]
  decide +kernel
def t49605 : CertTree := (.conflictDup 1 3 7 9)
theorem t49605_ok : checkTreeNode 11 72 9 [1,6,4,0,3,0,0,2,8,5] [] [] t49605 = true := by
  decide +kernel
def t49604 : CertTree := (.conflictDup 1 3 6 8)
theorem t49604_ok : checkTreeNode 11 72 9 [1,6,4,0,3,0,8,2,0,5] [] [] t49604 = true := by
  decide +kernel
def t49603 : CertTree := (.conflictDup 0 3 4 6)
theorem t49603_ok : checkTreeNode 11 72 9 [1,6,4,0,3,8,0,2,0,5] [] [] t49603 = true := by
  decide +kernel
def t49602 : CertTree := (.conflictDup 0 3 3 5)
theorem t49602_ok : checkTreeNode 11 72 9 [1,6,4,8,3,0,0,2,0,5] [] [] t49602 = true := by
  decide +kernel
def t49601 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t49601_ok : checkTreeNode 11 72 9 [1,6,4,0,3,0,0,2,0,5] [8] [] t49601 = true := by
  decide +kernel
def t49600 : CertTree := (.dual 10000 [(714,p 0x88e628d1483122082),(715,p 0x78e628b14830e1882),(714,p 0x78e628b10830e1882)] [])
theorem t49600_ok : checkTreeNode 11 72 9 [1,0,4,0,3,0,8,2,5,6] [] [] t49600 = true := by
  decide +kernel
def t49599 : CertTree := (.conflictDup 4 6 8 10)
theorem t49599_ok : checkTreeNode 11 72 9 [1,0,4,0,3,8,0,2,5,6] [] [] t49599 = true := by
  decide +kernel
def t49598 : CertTree := (.conflictDup 3 5 8 10)
theorem t49598_ok : checkTreeNode 11 72 9 [1,0,4,8,3,0,0,2,5,6] [] [] t49598 = true := by
  decide +kernel
def t49597 : CertTree := (.conflictDup 0 3 7 10)
theorem t49597_ok : checkTreeNode 11 72 9 [1,8,4,0,3,0,0,2,5,6] [] [] t49597 = true := by
  decide +kernel
def t49596 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t49596_ok : checkTreeNode 11 72 9 [1,0,4,0,3,0,0,2,5,6] [8] [] t49596 = true := by
  decide +kernel
def t49595 : CertTree := (.advance 4 6 t83670)
theorem t49595_ok : checkTreeNode 11 72 9 [1,0,4,0,3,6,0,2,5,8] [] [] t49595 = true := by
  dsimp only [t49595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83670_ok]
  decide +kernel
def t49594 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t49594_ok : checkTreeNode 11 72 9 [1,0,4,0,3,6,8,2,5,0] [] [] t49594 = true := by
  decide +kernel
def t49593 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t49593_ok : checkTreeNode 11 72 9 [1,0,4,8,3,6,0,2,5,0] [] [] t49593 = true := by
  decide +kernel
def t49592 : CertTree := (.conflictDup 0 2 4 6)
theorem t49592_ok : checkTreeNode 11 72 9 [1,8,4,0,3,6,0,2,5,0] [] [] t49592 = true := by
  decide +kernel
def t49591 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t49591_ok : checkTreeNode 11 72 9 [1,0,4,0,3,6,0,2,5,0] [8] [] t49591 = true := by
  decide +kernel
def t49590 : CertTree := (.advance 7 9 t83669)
theorem t49590_ok : checkTreeNode 11 72 9 [1,0,4,0,3,5,0,2,7,6] [] [] t49590 = true := by
  dsimp only [t49590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83669_ok]
  decide +kernel
def t49589 : CertTree := (.conflictDup 0 3 7 9)
theorem t49589_ok : checkTreeNode 11 72 9 [1,5,4,0,3,0,0,2,8,7] [] [] t49589 = true := by
  decide +kernel
def t49588 : CertTree := (.conflictDup 0 3 6 8)
theorem t49588_ok : checkTreeNode 11 72 9 [1,5,4,0,3,0,8,2,0,7] [] [] t49588 = true := by
  decide +kernel
def t49587 : CertTree := (.dual 20 [(2,p 0x54a4a0990730839468c41852082902),(3,p 0x4c94a041ce),(4,p 0x4a52)] [])
theorem t49587_ok : checkTreeNode 11 72 9 [1,5,4,0,3,8,0,2,0,7] [] [] t49587 = true := by
  decide +kernel
def t49586 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t49586_ok : checkTreeNode 11 72 9 [1,5,4,8,3,0,0,2,0,7] [] [] t49586 = true := by
  decide +kernel
def t49585 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t49585_ok : checkTreeNode 11 72 9 [1,5,4,0,3,0,0,2,0,7] [8] [] t49585 = true := by
  decide +kernel
def t25265 : CertTree := (.dual 10001 [(1667,p 0x111cc51658e1882),(555,p 0xf18c51638a1082),(1111,p 0x1638a1082)] [])
theorem t25265_ok : checkTreeNode 11 72 8 [1,0,0,0,3,0,4,2,7,5] [] [] t25265 = true := by
  decide +kernel
def t25264 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t25264_ok : checkTreeNode 11 72 8 [1,0,0,0,3,7,4,2,0,5] [] [] t25264 = true := by
  decide +kernel
def t25263 : CertTree := (.branch false t49620 [(1,t49621),(2,t49622),(5,t49623),(8,t49624)])
theorem t25263_ok : checkTreeNode 11 72 8 [1,0,0,7,3,0,4,2,0,5] [] [] t25263 = true := by
  dsimp only [t25263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49620_ok,t49621_ok,t49622_ok,t49623_ok,t49624_ok]
  decide +kernel
def t25262 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483122082)] [])
theorem t25262_ok : checkTreeNode 11 72 8 [1,0,7,0,3,0,4,2,0,5] [] [] t25262 = true := by
  decide +kernel
def t25261 : CertTree := (.advance 0 2 t49619)
theorem t25261_ok : checkTreeNode 11 72 8 [1,7,0,0,3,0,4,2,0,5] [] [] t25261 = true := by
  dsimp only [t25261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49619_ok]
  decide +kernel
def t25260 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t25260_ok : checkTreeNode 11 72 8 [1,0,0,0,3,0,4,2,0,5] [7] [] t25260 = true := by
  decide +kernel
def t25259 : CertTree := (.advance 7 9 t49618)
theorem t25259_ok : checkTreeNode 11 72 8 [1,0,0,0,3,4,0,2,6,5] [] [] t25259 = true := by
  dsimp only [t25259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49618_ok]
  decide +kernel
def t25258 : CertTree := (.branch false t49613 [(1,t49614),(3,t49615),(6,t49616),(8,t49617)])
theorem t25258_ok : checkTreeNode 11 72 8 [1,0,6,0,3,4,0,2,0,5] [] [] t25258 = true := by
  dsimp only [t25258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49613_ok,t49614_ok,t49615_ok,t49616_ok,t49617_ok]
  decide +kernel
def t25257 : CertTree := (.branch false t49608 [(1,t49609),(3,t49610),(6,t49611),(8,t49612)])
theorem t25257_ok : checkTreeNode 11 72 8 [1,0,5,0,3,4,0,2,0,6] [] [] t25257 = true := by
  dsimp only [t25257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49608_ok,t49609_ok,t49610_ok,t49611_ok,t49612_ok]
  decide +kernel
def t25256 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t25256_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,7,2,6,5] [] [] t25256 = true := by
  decide +kernel
def t25255 : CertTree := (.advance 7 9 t49607)
theorem t25255_ok : checkTreeNode 11 72 8 [1,0,4,0,3,7,0,2,6,5] [] [] t25255 = true := by
  dsimp only [t25255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49607_ok]
  decide +kernel
def t25254 : CertTree := (.conflictDup 2 4 8 10)
theorem t25254_ok : checkTreeNode 11 72 8 [1,0,4,7,3,0,0,2,6,5] [] [] t25254 = true := by
  decide +kernel
def t25253 : CertTree := (.conflictDup 1 3 8 10)
theorem t25253_ok : checkTreeNode 11 72 8 [1,7,4,0,3,0,0,2,6,5] [] [] t25253 = true := by
  decide +kernel
def t25252 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t25252_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,0,2,6,5] [7] [] t25252 = true := by
  decide +kernel
def t25251 : CertTree := (.conflictDup 4 6 7 9)
theorem t25251_ok : checkTreeNode 11 72 8 [1,0,4,0,3,6,0,2,7,5] [] [] t25251 = true := by
  decide +kernel
def t25250 : CertTree := (.conflictDup 4 6 6 8)
theorem t25250_ok : checkTreeNode 11 72 8 [1,0,4,0,3,6,7,2,0,5] [] [] t25250 = true := by
  decide +kernel
def t25249 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t25249_ok : checkTreeNode 11 72 8 [1,0,4,7,3,6,0,2,0,5] [] [] t25249 = true := by
  decide +kernel
def t25248 : CertTree := (.advance 0 2 t49606)
theorem t25248_ok : checkTreeNode 11 72 8 [1,7,4,0,3,6,0,2,0,5] [] [] t25248 = true := by
  dsimp only [t25248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49606_ok]
  decide +kernel
def t25247 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t25247_ok : checkTreeNode 11 72 8 [1,0,4,0,3,6,0,2,0,5] [7] [] t25247 = true := by
  decide +kernel
def t25246 : CertTree := (.branch false t49601 [(3,t49602),(5,t49603),(6,t49604),(8,t49605)])
theorem t25246_ok : checkTreeNode 11 72 8 [1,6,4,0,3,0,0,2,0,5] [] [] t25246 = true := by
  dsimp only [t25246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49601_ok,t49602_ok,t49603_ok,t49604_ok,t49605_ok]
  decide +kernel
def t25245 : CertTree := (.branch false t49596 [(1,t49597),(3,t49598),(5,t49599),(6,t49600)])
theorem t25245_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,0,2,5,6] [] [] t25245 = true := by
  dsimp only [t25245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49596_ok,t49597_ok,t49598_ok,t49599_ok,t49600_ok]
  decide +kernel
def t25244 : CertTree := (.branch false t49591 [(1,t49592),(3,t49593),(6,t49594),(9,t49595)])
theorem t25244_ok : checkTreeNode 11 72 8 [1,0,4,0,3,6,0,2,5,0] [] [] t25244 = true := by
  dsimp only [t25244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49591_ok,t49592_ok,t49593_ok,t49594_ok,t49595_ok]
  decide +kernel
def t25243 : CertTree := (.advance 4 6 t49590)
theorem t25243_ok : checkTreeNode 11 72 8 [1,0,4,0,3,5,0,2,7,6] [] [] t25243 = true := by
  dsimp only [t25243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49590_ok]
  decide +kernel
def t25242 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t25242_ok : checkTreeNode 11 72 8 [1,0,4,0,3,5,7,2,0,6] [] [] t25242 = true := by
  decide +kernel
def t25241 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t25241_ok : checkTreeNode 11 72 8 [1,0,4,7,3,5,0,2,0,6] [] [] t25241 = true := by
  decide +kernel
def t25240 : CertTree := (.conflictDup 0 2 4 6)
theorem t25240_ok : checkTreeNode 11 72 8 [1,7,4,0,3,5,0,2,0,6] [] [] t25240 = true := by
  decide +kernel
def t25239 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t25239_ok : checkTreeNode 11 72 8 [1,0,4,0,3,5,0,2,0,6] [7] [] t25239 = true := by
  decide +kernel
def t25238 : CertTree := (.branch false t49585 [(3,t49586),(5,t49587),(6,t49588),(8,t49589)])
theorem t25238_ok : checkTreeNode 11 72 8 [1,5,4,0,3,0,0,2,0,7] [] [] t25238 = true := by
  dsimp only [t25238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49585_ok,t49586_ok,t49587_ok,t49588_ok,t49589_ok]
  decide +kernel
def t25237 : CertTree := (.conflictDup 1 3 7 9)
theorem t25237_ok : checkTreeNode 11 72 8 [1,5,4,0,3,0,0,2,7,0] [] [] t25237 = true := by
  decide +kernel
def t25236 : CertTree := (.conflictDup 1 3 6 8)
theorem t25236_ok : checkTreeNode 11 72 8 [1,5,4,0,3,0,7,2,0,0] [] [] t25236 = true := by
  decide +kernel
def t25235 : CertTree := (.conflictDup 0 3 4 6)
theorem t25235_ok : checkTreeNode 11 72 8 [1,5,4,0,3,7,0,2,0,0] [] [] t25235 = true := by
  decide +kernel
def t25234 : CertTree := (.conflictDup 0 3 3 5)
theorem t25234_ok : checkTreeNode 11 72 8 [1,5,4,7,3,0,0,2,0,0] [] [] t25234 = true := by
  decide +kernel
def t25233 : CertTree := (.dual 30 [(1,p 0x2aa94941554831478c41852082902),(2,p 0x2aa94941544731468a41842082102),(2,p 0x2aa94940f3c63142908),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t25233_ok : checkTreeNode 11 72 8 [1,5,4,0,3,0,0,2,0,0] [7] [] t25233 = true := by
  decide +kernel
def t10216 : CertTree := (.branch false t25260 [(1,t25261),(2,t25262),(3,t25263),(5,t25264),(8,t25265)])
theorem t10216_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,4,2,0,5] [] [] t10216 = true := by
  dsimp only [t10216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25260_ok,t25261_ok,t25262_ok,t25263_ok,t25264_ok,t25265_ok]
  decide +kernel
def t10215 : CertTree := (.advance 4 6 t25259)
theorem t10215_ok : checkTreeNode 11 72 7 [1,0,0,0,3,4,0,2,6,5] [] [] t10215 = true := by
  dsimp only [t10215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25259_ok]
  decide +kernel
def t10214 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t10214_ok : checkTreeNode 11 72 7 [1,0,0,0,3,4,6,2,0,5] [] [] t10214 = true := by
  decide +kernel
def t10213 : CertTree := (.dual 9999 [(769,p 0xa94941528e612728839069a3082),(769,p 0x5494a038a1082),(193,p 0x1525280a1082),(192,p 0x25290a1082)] [])
theorem t10213_ok : checkTreeNode 11 72 7 [1,0,0,6,3,4,0,2,0,5] [] [] t10213 = true := by
  decide +kernel
def t10212 : CertTree := (.advance 4 6 t25258)
theorem t10212_ok : checkTreeNode 11 72 7 [1,0,6,0,3,4,0,2,0,5] [] [] t10212 = true := by
  dsimp only [t10212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25258_ok]
  decide +kernel
def t10211 : CertTree := (.conflictDup 0 2 4 6)
theorem t10211_ok : checkTreeNode 11 72 7 [1,6,0,0,3,4,0,2,0,5] [] [] t10211 = true := by
  decide +kernel
def t10210 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t10210_ok : checkTreeNode 11 72 7 [1,0,0,0,3,4,0,2,0,5] [6] [] t10210 = true := by
  decide +kernel
def t10209 : CertTree := (.advance 4 6 t25257)
theorem t10209_ok : checkTreeNode 11 72 7 [1,0,5,0,3,4,0,2,0,6] [] [] t10209 = true := by
  dsimp only [t10209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25257_ok]
  decide +kernel
def t10208 : CertTree := (.dual 8 [(1,p 0x15294914a41324e610728d1883122082),(1,p 0x294a0a1082),(4,p 0x5294)] [])
theorem t10208_ok : checkTreeNode 11 72 7 [1,0,5,0,3,4,0,2,6,0] [] [] t10208 = true := by
  decide +kernel
def t10207 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t10207_ok : checkTreeNode 11 72 7 [1,0,5,0,3,4,6,2,0,0] [] [] t10207 = true := by
  decide +kernel
def t10206 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t10206_ok : checkTreeNode 11 72 7 [1,0,5,6,3,4,0,2,0,0] [] [] t10206 = true := by
  decide +kernel
def t10205 : CertTree := (.conflictDup 0 2 4 6)
theorem t10205_ok : checkTreeNode 11 72 7 [1,6,5,0,3,4,0,2,0,0] [] [] t10205 = true := by
  decide +kernel
def t10204 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t10204_ok : checkTreeNode 11 72 7 [1,0,5,0,3,4,0,2,0,0] [6] [] t10204 = true := by
  decide +kernel
def t10203 : CertTree := (.dual 2 [(1,p 0x1134631448a1082)] [])
theorem t10203_ok : checkTreeNode 11 72 7 [1,0,0,4,3,0,0,2,6,5] [] [] t10203 = true := by
  decide +kernel
def t10202 : CertTree := (.dual 10003 [(1042,p 0xa94940a49c89062883105962882),(625,p 0x15292812938631838a1082),(208,p 0x1525280a1082)] [])
theorem t10202_ok : checkTreeNode 11 72 7 [1,0,0,4,3,0,6,2,0,5] [] [] t10202 = true := by
  decide +kernel
def t10201 : CertTree := (.dual 9999 [(769,p 0xa94941528e612728839069a3082),(769,p 0x5494a038a1082),(193,p 0x1525280a1082),(192,p 0x25290a1082)] [])
theorem t10201_ok : checkTreeNode 11 72 7 [1,0,0,4,3,6,0,2,0,5] [] [] t10201 = true := by
  decide +kernel
def t10200 : CertTree := (.dual 20 [(1,p 0xa949415448314398818c3162882),(1,p 0xa949415447314318818c3162882),(2,p 0x2a525044d18c50a1082)] [])
theorem t10200_ok : checkTreeNode 11 72 7 [1,0,6,4,3,0,0,2,0,5] [] [] t10200 = true := by
  decide +kernel
def t10199 : CertTree := (.conflictDup 0 2 3 5)
theorem t10199_ok : checkTreeNode 11 72 7 [1,6,0,4,3,0,0,2,0,5] [] [] t10199 = true := by
  decide +kernel
def t10198 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t10198_ok : checkTreeNode 11 72 7 [1,0,0,4,3,0,0,2,0,5] [6] [] t10198 = true := by
  decide +kernel
def t10197 : CertTree := (.branch false t25252 [(1,t25253),(3,t25254),(5,t25255),(6,t25256)])
theorem t10197_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,0,2,6,5] [] [] t10197 = true := by
  dsimp only [t10197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25252_ok,t25253_ok,t25254_ok,t25255_ok,t25256_ok]
  decide +kernel
def t10196 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483122082)] [])
theorem t10196_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,6,2,0,5] [] [] t10196 = true := by
  decide +kernel
def t10195 : CertTree := (.branch false t25247 [(1,t25248),(3,t25249),(6,t25250),(8,t25251)])
theorem t10195_ok : checkTreeNode 11 72 7 [1,0,4,0,3,6,0,2,0,5] [] [] t10195 = true := by
  dsimp only [t10195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25247_ok,t25248_ok,t25249_ok,t25250_ok,t25251_ok]
  decide +kernel
def t10194 : CertTree := (.dual 20 [(1,p 0xa949415448314398818c3162882),(1,p 0xa949415447314318818c3162882),(2,p 0x2a525044d18c50a1082)] [])
theorem t10194_ok : checkTreeNode 11 72 7 [1,0,4,6,3,0,0,2,0,5] [] [] t10194 = true := by
  decide +kernel
def t10193 : CertTree := (.advance 0 2 t25246)
theorem t10193_ok : checkTreeNode 11 72 7 [1,6,4,0,3,0,0,2,0,5] [] [] t10193 = true := by
  dsimp only [t10193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25246_ok]
  decide +kernel
def t10192 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t10192_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,0,2,0,5] [6] [] t10192 = true := by
  decide +kernel
def t10191 : CertTree := (.advance 7 9 t25245)
theorem t10191_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,0,2,5,6] [] [] t10191 = true := by
  dsimp only [t10191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25245_ok]
  decide +kernel
def t10190 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f1883162882),(2,p 0x15294914a40a51c88e628d1483122082),(2,p 0x2a529229481e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t10190_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,6,2,5,0] [] [] t10190 = true := by
  decide +kernel
def t10189 : CertTree := (.advance 7 9 t25244)
theorem t10189_ok : checkTreeNode 11 72 7 [1,0,4,0,3,6,0,2,5,0] [] [] t10189 = true := by
  dsimp only [t10189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25244_ok]
  decide +kernel
def t10188 : CertTree := (.dual 10000 [(385,p 0x15294914a4154c731439881cc3162882),(1153,p 0xa94a48a5209a2318a18c4122082),(385,p 0x294a1e318c),(4615,p 0x5294)] [])
theorem t10188_ok : checkTreeNode 11 72 7 [1,0,4,6,3,0,0,2,5,0] [] [] t10188 = true := by
  decide +kernel
def t10187 : CertTree := (.conflictDup 0 2 7 9)
theorem t10187_ok : checkTreeNode 11 72 7 [1,6,4,0,3,0,0,2,5,0] [] [] t10187 = true := by
  decide +kernel
def t10186 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t10186_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,0,2,5,0] [6] [] t10186 = true := by
  decide +kernel
def t10185 : CertTree := (.branch false t25239 [(1,t25240),(3,t25241),(6,t25242),(8,t25243)])
theorem t10185_ok : checkTreeNode 11 72 7 [1,0,4,0,3,5,0,2,0,6] [] [] t10185 = true := by
  dsimp only [t10185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25239_ok,t25240_ok,t25241_ok,t25242_ok,t25243_ok]
  decide +kernel
def t10184 : CertTree := (.conflictDup 4 6 7 9)
theorem t10184_ok : checkTreeNode 11 72 7 [1,0,4,0,3,5,0,2,6,0] [] [] t10184 = true := by
  decide +kernel
def t10183 : CertTree := (.conflictDup 4 6 6 8)
theorem t10183_ok : checkTreeNode 11 72 7 [1,0,4,0,3,5,6,2,0,0] [] [] t10183 = true := by
  decide +kernel
def t10182 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t10182_ok : checkTreeNode 11 72 7 [1,0,4,6,3,5,0,2,0,0] [] [] t10182 = true := by
  decide +kernel
def t10181 : CertTree := (.dual 9999 [(714,p 0x1554a4a0a94730a39488c41862083102),(2857,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t10181_ok : checkTreeNode 11 72 7 [1,6,4,0,3,5,0,2,0,0] [] [] t10181 = true := by
  decide +kernel
def t10180 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t10180_ok : checkTreeNode 11 72 7 [1,0,4,0,3,5,0,2,0,0] [6] [] t10180 = true := by
  decide +kernel
def t10179 : CertTree := (.branch false t25233 [(3,t25234),(5,t25235),(6,t25236),(8,t25237),(9,t25238)])
theorem t10179_ok : checkTreeNode 11 72 7 [1,5,4,0,3,0,0,2,0,0] [] [] t10179 = true := by
  dsimp only [t10179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25233_ok,t25234_ok,t25235_ok,t25236_ok,t25237_ok,t25238_ok]
  decide +kernel
def t3204 : CertTree := (.advance 6 8 t10216)
theorem t3204_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,4,2,0,5] [] [] t3204 = true := by
  dsimp only [t3204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10216_ok]
  decide +kernel
def t3203 : CertTree := (.dual 10002 [(153,p 0x2a5292294814a39528c5225962882),(229,p 0x2a5292294814a39320c51a58e1882),(1297,p 0x2a5292294814a38f1cc51658e1882),(993,p 0x54a524529018c61638a1082)] [])
theorem t3203_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,4,2,5,0] [] [] t3203 = true := by
  decide +kernel
def t3202 : CertTree := (.dual 30 [(1,p 0x1554a4a0524e29261e6962882),(2,p 0xaaa525029271a5922082),(2,p 0x55529281638e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t3202_ok : checkTreeNode 11 72 6 [1,0,0,0,3,5,4,2,0,0] [] [] t3202 = true := by
  decide +kernel
def t3201 : CertTree := (.dual 10002 [(870,p 0x2aa94940a49c99062883106962882),(144,p 0x2aa94940949c68c62863105962882),(943,p 0x55325280a1082),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t3201_ok : checkTreeNode 11 72 6 [1,0,0,5,3,0,4,2,0,0] [] [] t3201 = true := by
  decide +kernel
def t3200 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t3200_ok : checkTreeNode 11 72 6 [1,0,5,0,3,0,4,2,0,0] [] [] t3200 = true := by
  decide +kernel
def t3199 : CertTree := (.conflictDup 0 2 6 8)
theorem t3199_ok : checkTreeNode 11 72 6 [1,5,0,0,3,0,4,2,0,0] [] [] t3199 = true := by
  decide +kernel
def t3198 : CertTree := (.dual 30 [(1,p 0x555292814939520c51e6962882),(2,p 0x55529281493911cc51a5922082),(2,p 0x2aa94940f18c51638e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t3198_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,4,2,0,0] [5] [] t3198 = true := by
  decide +kernel
def t3197 : CertTree := (.branch false t10210 [(1,t10211),(2,t10212),(3,t10213),(6,t10214),(8,t10215)])
theorem t3197_ok : checkTreeNode 11 72 6 [1,0,0,0,3,4,0,2,0,5] [] [] t3197 = true := by
  dsimp only [t3197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10210_ok,t10211_ok,t10212_ok,t10213_ok,t10214_ok,t10215_ok]
  decide +kernel
def t3196 : CertTree := (.conflictDup 4 6 7 9)
theorem t3196_ok : checkTreeNode 11 72 6 [1,0,0,0,3,4,0,2,5,0] [] [] t3196 = true := by
  decide +kernel
def t3195 : CertTree := (.conflictDup 4 6 6 8)
theorem t3195_ok : checkTreeNode 11 72 6 [1,0,0,0,3,4,5,2,0,0] [] [] t3195 = true := by
  decide +kernel
def t3194 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614728839069a3082),(1429,p 0x154c94a038a1082),(4286,p 0x5294)] [])
theorem t3194_ok : checkTreeNode 11 72 6 [1,0,0,5,3,4,0,2,0,0] [] [] t3194 = true := by
  decide +kernel
def t3193 : CertTree := (.branch false t10204 [(1,t10205),(3,t10206),(6,t10207),(8,t10208),(9,t10209)])
theorem t3193_ok : checkTreeNode 11 72 6 [1,0,5,0,3,4,0,2,0,0] [] [] t3193 = true := by
  dsimp only [t3193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10204_ok,t10205_ok,t10206_ok,t10207_ok,t10208_ok,t10209_ok]
  decide +kernel
def t3192 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614729134618830c2),(1429,p 0x154c94a018c6),(4286,p 0x5294)] [])
theorem t3192_ok : checkTreeNode 11 72 6 [1,5,0,0,3,4,0,2,0,0] [] [] t3192 = true := by
  decide +kernel
def t3191 : CertTree := (.dual 30 [(1,p 0x55529282a51cc20e51e6962882),(2,p 0x55529282a41cc1ce51a5922082),(2,p 0x2aa94940f1ce61638e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t3191_ok : checkTreeNode 11 72 6 [1,0,0,0,3,4,0,2,0,0] [5] [] t3191 = true := by
  decide +kernel
def t3190 : CertTree := (.branch false t10198 [(1,t10199),(2,t10200),(5,t10201),(6,t10202),(8,t10203)])
theorem t3190_ok : checkTreeNode 11 72 6 [1,0,0,4,3,0,0,2,0,5] [] [] t3190 = true := by
  dsimp only [t3190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10198_ok,t10199_ok,t10200_ok,t10201_ok,t10202_ok,t10203_ok]
  decide +kernel
def t3189 : CertTree := (.conflictDup 3 5 7 9)
theorem t3189_ok : checkTreeNode 11 72 6 [1,0,0,4,3,0,0,2,5,0] [] [] t3189 = true := by
  decide +kernel
def t3188 : CertTree := (.conflictDup 3 5 6 8)
theorem t3188_ok : checkTreeNode 11 72 6 [1,0,0,4,3,0,5,2,0,0] [] [] t3188 = true := by
  decide +kernel
def t3187 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614728839069a3082),(1429,p 0x154c94a038a1082),(4286,p 0x5294)] [])
theorem t3187_ok : checkTreeNode 11 72 6 [1,0,0,4,3,5,0,2,0,0] [] [] t3187 = true := by
  decide +kernel
def t3186 : CertTree := (.dual 10002 [(870,p 0x2aa9494154c8314418818c3162882),(144,p 0x1554a4a099a318a18c4162882),(943,p 0x55325280a1082),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t3186_ok : checkTreeNode 11 72 6 [1,0,5,4,3,0,0,2,0,0] [] [] t3186 = true := by
  decide +kernel
def t3185 : CertTree := (.dual 10002 [(870,p 0x2aa9494154c8314418834518828c2),(144,p 0x2aa94941334631431882c518828c2),(943,p 0xaa64a50),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t3185_ok : checkTreeNode 11 72 6 [1,5,0,4,3,0,0,2,0,0] [] [] t3185 = true := by
  decide +kernel
def t3184 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873106962882),(2,p 0x55529282a88e62863105922082),(2,p 0x2aa94940f3c631438e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t3184_ok : checkTreeNode 11 72 6 [1,0,0,4,3,0,0,2,0,0] [5] [] t3184 = true := by
  decide +kernel
def t3183 : CertTree := (.branch false t10192 [(1,t10193),(3,t10194),(5,t10195),(6,t10196),(8,t10197)])
theorem t3183_ok : checkTreeNode 11 72 6 [1,0,4,0,3,0,0,2,0,5] [] [] t3183 = true := by
  dsimp only [t3183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10192_ok,t10193_ok,t10194_ok,t10195_ok,t10196_ok,t10197_ok]
  decide +kernel
def t3182 : CertTree := (.branch false t10186 [(1,t10187),(3,t10188),(5,t10189),(6,t10190),(9,t10191)])
theorem t3182_ok : checkTreeNode 11 72 6 [1,0,4,0,3,0,0,2,5,0] [] [] t3182 = true := by
  dsimp only [t3182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10186_ok,t10187_ok,t10188_ok,t10189_ok,t10190_ok,t10191_ok]
  decide +kernel
def t3181 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t3181_ok : checkTreeNode 11 72 6 [1,0,4,0,3,0,5,2,0,0] [] [] t3181 = true := by
  decide +kernel
def t3180 : CertTree := (.branch false t10180 [(1,t10181),(3,t10182),(6,t10183),(8,t10184),(9,t10185)])
theorem t3180_ok : checkTreeNode 11 72 6 [1,0,4,0,3,5,0,2,0,0] [] [] t3180 = true := by
  dsimp only [t3180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10180_ok,t10181_ok,t10182_ok,t10183_ok,t10184_ok,t10185_ok]
  decide +kernel
def t3179 : CertTree := (.dual 10002 [(833,p 0x2aa949415447314318818c3122082),(834,p 0x1554a4a09a2318a18c4122082),(416,p 0xaa64a50)] [])
theorem t3179_ok : checkTreeNode 11 72 6 [1,0,4,5,3,0,0,2,0,0] [] [] t3179 = true := by
  decide +kernel
def t3178 : CertTree := (.advance 0 2 t10179)
theorem t3178_ok : checkTreeNode 11 72 6 [1,5,4,0,3,0,0,2,0,0] [] [] t3178 = true := by
  dsimp only [t3178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10179_ok]
  decide +kernel
def t3177 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f1883162882),(2,p 0x55529282a88e628d1483122082),(2,p 0x1554a4a079e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t3177_ok : checkTreeNode 11 72 6 [1,0,4,0,3,0,0,2,0,0] [5] [] t3177 = true := by
  decide +kernel
def t698 : CertTree := (.branch false t3198 [(1,t3199),(2,t3200),(3,t3201),(5,t3202),(8,t3203),(9,t3204)])
theorem t698_ok : checkTreeNode 11 72 5 [1,0,0,0,3,0,4,2,0,0] [] [] t698 = true := by
  dsimp only [t698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3198_ok,t3199_ok,t3200_ok,t3201_ok,t3202_ok,t3203_ok,t3204_ok]
  decide +kernel
def t697 : CertTree := (.branch false t3191 [(1,t3192),(2,t3193),(3,t3194),(6,t3195),(8,t3196),(9,t3197)])
theorem t697_ok : checkTreeNode 11 72 5 [1,0,0,0,3,4,0,2,0,0] [] [] t697 = true := by
  dsimp only [t697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3191_ok,t3192_ok,t3193_ok,t3194_ok,t3195_ok,t3196_ok,t3197_ok]
  decide +kernel
def t696 : CertTree := (.branch false t3184 [(1,t3185),(2,t3186),(5,t3187),(6,t3188),(8,t3189),(9,t3190)])
theorem t696_ok : checkTreeNode 11 72 5 [1,0,0,4,3,0,0,2,0,0] [] [] t696 = true := by
  dsimp only [t696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3184_ok,t3185_ok,t3186_ok,t3187_ok,t3188_ok,t3189_ok,t3190_ok]
  decide +kernel
def t695 : CertTree := (.branch false t3177 [(1,t3178),(3,t3179),(5,t3180),(6,t3181),(8,t3182),(9,t3183)])
theorem t695_ok : checkTreeNode 11 72 5 [1,0,4,0,3,0,0,2,0,0] [] [] t695 = true := by
  dsimp only [t695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3177_ok,t3178_ok,t3179_ok,t3180_ok,t3181_ok,t3182_ok,t3183_ok]
  decide +kernel
end Pure11L72
