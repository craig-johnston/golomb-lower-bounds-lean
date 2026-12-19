import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225389 : CertTree := (.conflictDup 4 6 7 10)
theorem t225389_ok : checkTreeNode 11 72 15 [2,7,0,5,1,14,10,3,8,4] [] [] t225389 = true := by
  decide +kernel
def t225388 : CertTree := (.conflictDup 1 3 6 9)
theorem t225388_ok : checkTreeNode 11 72 15 [2,7,14,5,1,0,10,3,8,4] [] [] t225388 = true := by
  decide +kernel
def t225387 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t225387_ok : checkTreeNode 11 72 15 [2,7,0,5,1,0,10,3,8,4] [14] [] t225387 = true := by
  decide +kernel
def t225386 : CertTree := (.conflictDup 2 5 6 8)
theorem t225386_ok : checkTreeNode 11 72 15 [2,0,5,11,1,7,14,3,6,4] [] [] t225386 = true := by
  decide +kernel
def t225385 : CertTree := (.conflictDup 1 3 3 6)
theorem t225385_ok : checkTreeNode 11 72 15 [2,14,5,11,1,7,0,3,6,4] [] [] t225385 = true := by
  decide +kernel
def t225384 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t225384_ok : checkTreeNode 11 72 15 [2,0,5,11,1,7,0,3,6,4] [14] [] t225384 = true := by
  decide +kernel
def t219351 : CertTree := (.conflictDup 0 3 4 7)
theorem t219351_ok : checkTreeNode 11 72 14 [2,7,10,0,1,5,13,3,8,4] [] [] t219351 = true := by
  decide +kernel
def t219350 : CertTree := (.conflictDup 0 3 3 6)
theorem t219350_ok : checkTreeNode 11 72 14 [2,7,10,13,1,5,0,3,8,4] [] [] t219350 = true := by
  decide +kernel
def t219349 : CertTree := (.dual 11 [(1,p 0xa94730839478c41852082902)] [])
theorem t219349_ok : checkTreeNode 11 72 14 [2,7,10,0,1,5,0,3,8,4] [13] [] t219349 = true := by
  decide +kernel
def t219348 : CertTree := (.branch false t225387 [(2,t225388),(5,t225389)])
theorem t219348_ok : checkTreeNode 11 72 14 [2,7,0,5,1,0,10,3,8,4] [] [] t219348 = true := by
  dsimp only [t219348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225387_ok,t225388_ok,t225389_ok]
  decide +kernel
def t219347 : CertTree := (.branch false t225384 [(1,t225385),(6,t225386)])
theorem t219347_ok : checkTreeNode 11 72 14 [2,0,5,11,1,7,0,3,6,4] [] [] t219347 = true := by
  dsimp only [t219347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225384_ok,t225385_ok,t225386_ok]
  decide +kernel
def t206001 : CertTree := (.branch false t219349 [(3,t219350),(6,t219351)])
theorem t206001_ok : checkTreeNode 11 72 13 [2,7,10,0,1,5,0,3,8,4] [] [] t206001 = true := by
  dsimp only [t206001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219349_ok,t219350_ok,t219351_ok]
  decide +kernel
def t206000 : CertTree := (.advance 6 8 t219348)
theorem t206000_ok : checkTreeNode 11 72 13 [2,7,0,5,1,0,10,3,8,4] [] [] t206000 = true := by
  dsimp only [t206000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219348_ok]
  decide +kernel
def t205999 : CertTree := (.advance 7 10 t219347)
theorem t205999_ok : checkTreeNode 11 72 13 [2,0,5,11,1,7,0,3,6,4] [] [] t205999 = true := by
  dsimp only [t205999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219347_ok]
  decide +kernel
def t205998 : CertTree := (.conflictDup 5 7 8 10)
theorem t205998_ok : checkTreeNode 11 72 13 [2,5,8,0,1,10,6,3,12,4] [] [] t205998 = true := by
  decide +kernel
def t205997 : CertTree := (.conflictDup 2 4 4 8)
theorem t205997_ok : checkTreeNode 11 72 13 [2,5,8,12,1,10,6,3,0,4] [] [] t205997 = true := by
  decide +kernel
def t205996 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t205996_ok : checkTreeNode 11 72 13 [2,5,8,0,1,10,6,3,0,4] [12] [] t205996 = true := by
  decide +kernel
def t181206 : CertTree := (.conflictDup 5 7 7 10)
theorem t181206_ok : checkTreeNode 11 72 12 [2,8,7,0,1,5,11,3,9,4] [] [] t181206 = true := by
  decide +kernel
def t181205 : CertTree := (.conflictDup 3 5 7 9)
theorem t181205_ok : checkTreeNode 11 72 12 [2,8,7,11,1,5,0,3,9,4] [] [] t181205 = true := by
  decide +kernel
def t181204 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t181204_ok : checkTreeNode 11 72 12 [2,8,7,0,1,5,0,3,9,4] [11] [] t181204 = true := by
  decide +kernel
def t181203 : CertTree := (.advance 8 10 t206001)
theorem t181203_ok : checkTreeNode 11 72 12 [2,7,10,0,1,5,0,3,8,4] [] [] t181203 = true := by
  dsimp only [t181203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206001_ok]
  decide +kernel
def t181202 : CertTree := (.advance 8 10 t206000)
theorem t181202_ok : checkTreeNode 11 72 12 [2,7,0,5,1,0,10,3,8,4] [] [] t181202 = true := by
  dsimp only [t181202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206000_ok]
  decide +kernel
def t181201 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t181201_ok : checkTreeNode 11 72 12 [2,0,5,0,1,7,11,3,6,4] [] [] t181201 = true := by
  decide +kernel
def t181200 : CertTree := (.advance 3 5 t205999)
theorem t181200_ok : checkTreeNode 11 72 12 [2,0,5,11,1,7,0,3,6,4] [] [] t181200 = true := by
  dsimp only [t181200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205999_ok]
  decide +kernel
def t181199 : CertTree := (.conflictDup 0 2 7 10)
theorem t181199_ok : checkTreeNode 11 72 12 [2,11,5,0,1,7,0,3,6,4] [] [] t181199 = true := by
  decide +kernel
def t181198 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t181198_ok : checkTreeNode 11 72 12 [2,0,5,0,1,7,0,3,6,4] [11] [] t181198 = true := by
  decide +kernel
def t181197 : CertTree := (.branch false t205996 [(3,t205997),(8,t205998)])
theorem t181197_ok : checkTreeNode 11 72 12 [2,5,8,0,1,10,6,3,0,4] [] [] t181197 = true := by
  dsimp only [t181197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205996_ok,t205997_ok,t205998_ok]
  decide +kernel
def t181196 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t181196_ok : checkTreeNode 11 72 12 [2,0,5,0,1,8,11,3,4,6] [] [] t181196 = true := by
  decide +kernel
def t181195 : CertTree := (.dual 10000 [(833,p 0x2a49cc24e5162882),(834,p 0x20e70e1882)] [])
theorem t181195_ok : checkTreeNode 11 72 12 [2,0,5,11,1,8,0,3,4,6] [] [] t181195 = true := by
  decide +kernel
def t181194 : CertTree := (.conflictDup 0 2 7 10)
theorem t181194_ok : checkTreeNode 11 72 12 [2,11,5,0,1,8,0,3,4,6] [] [] t181194 = true := by
  decide +kernel
def t181193 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t181193_ok : checkTreeNode 11 72 12 [2,0,5,0,1,8,0,3,4,6] [11] [] t181193 = true := by
  decide +kernel
def t147660 : CertTree := (.conflictDup 1 3 7 9)
theorem t147660_ok : checkTreeNode 11 72 11 [2,7,6,0,1,0,5,3,10,4] [] [] t147660 = true := by
  decide +kernel
def t147659 : CertTree := (.conflictDup 0 3 5 7)
theorem t147659_ok : checkTreeNode 11 72 11 [2,7,6,0,1,10,5,3,0,4] [] [] t147659 = true := by
  decide +kernel
def t147658 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t147658_ok : checkTreeNode 11 72 11 [2,7,6,10,1,0,5,3,0,4] [] [] t147658 = true := by
  decide +kernel
def t147657 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t147657_ok : checkTreeNode 11 72 11 [2,7,6,0,1,0,5,3,0,4] [10] [] t147657 = true := by
  decide +kernel
def t147656 : CertTree := (.branch false t181204 [(3,t181205),(6,t181206)])
theorem t147656_ok : checkTreeNode 11 72 11 [2,8,7,0,1,5,0,3,9,4] [] [] t147656 = true := by
  dsimp only [t147656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181204_ok,t181205_ok,t181206_ok]
  decide +kernel
def t147655 : CertTree := (.conflictDup 5 7 7 10)
theorem t147655_ok : checkTreeNode 11 72 11 [2,7,0,0,1,5,10,3,8,4] [] [] t147655 = true := by
  decide +kernel
def t147654 : CertTree := (.conflictDup 3 5 7 9)
theorem t147654_ok : checkTreeNode 11 72 11 [2,7,0,10,1,5,0,3,8,4] [] [] t147654 = true := by
  decide +kernel
def t147653 : CertTree := (.advance 7 9 t181203)
theorem t147653_ok : checkTreeNode 11 72 11 [2,7,10,0,1,5,0,3,8,4] [] [] t147653 = true := by
  dsimp only [t147653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181203_ok]
  decide +kernel
def t147652 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t147652_ok : checkTreeNode 11 72 11 [2,7,0,0,1,5,0,3,8,4] [10] [] t147652 = true := by
  decide +kernel
def t147651 : CertTree := (.conflictDup 0 3 7 10)
theorem t147651_ok : checkTreeNode 11 72 11 [2,7,8,0,1,5,0,3,10,4] [] [] t147651 = true := by
  decide +kernel
def t147650 : CertTree := (.conflictDup 1 3 5 7)
theorem t147650_ok : checkTreeNode 11 72 11 [2,7,8,0,1,5,10,3,0,4] [] [] t147650 = true := by
  decide +kernel
def t147649 : CertTree := (.dual 10000 [(769,p 0x2a525044839839ca),(1346,p 0x1529282241cc),(385,p 0x1529281e39cc)] [])
theorem t147649_ok : checkTreeNode 11 72 11 [2,7,8,10,1,5,0,3,0,4] [] [] t147649 = true := by
  decide +kernel
def t147648 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t147648_ok : checkTreeNode 11 72 11 [2,7,8,0,1,5,0,3,0,4] [10] [] t147648 = true := by
  decide +kernel
def t147647 : CertTree := (.advance 7 9 t181202)
theorem t147647_ok : checkTreeNode 11 72 11 [2,7,0,5,1,0,10,3,8,4] [] [] t147647 = true := by
  dsimp only [t147647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181202_ok]
  decide +kernel
def t147646 : CertTree := (.conflictDup 4 6 7 9)
theorem t147646_ok : checkTreeNode 11 72 11 [2,7,0,5,1,10,0,3,8,4] [] [] t147646 = true := by
  decide +kernel
def t147645 : CertTree := (.conflictDup 2 4 7 10)
theorem t147645_ok : checkTreeNode 11 72 11 [2,7,10,5,1,0,0,3,8,4] [] [] t147645 = true := by
  decide +kernel
def t147644 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t147644_ok : checkTreeNode 11 72 11 [2,7,0,5,1,0,0,3,8,4] [10] [] t147644 = true := by
  decide +kernel
def t147643 : CertTree := (.branch false t181198 [(1,t181199),(3,t181200),(6,t181201)])
theorem t147643_ok : checkTreeNode 11 72 11 [2,0,5,0,1,7,0,3,6,4] [] [] t147643 = true := by
  dsimp only [t147643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181198_ok,t181199_ok,t181200_ok,t181201_ok]
  decide +kernel
def t147642 : CertTree := (.conflictDup 4 6 7 9)
theorem t147642_ok : checkTreeNode 11 72 11 [2,5,0,0,1,10,6,3,8,4] [] [] t147642 = true := by
  decide +kernel
def t147641 : CertTree := (.conflictDup 3 5 7 9)
theorem t147641_ok : checkTreeNode 11 72 11 [2,5,0,10,1,0,6,3,8,4] [] [] t147641 = true := by
  decide +kernel
def t147640 : CertTree := (.conflictDup 1 3 7 10)
theorem t147640_ok : checkTreeNode 11 72 11 [2,5,10,0,1,0,6,3,8,4] [] [] t147640 = true := by
  decide +kernel
def t147639 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t147639_ok : checkTreeNode 11 72 11 [2,5,0,0,1,0,6,3,8,4] [10] [] t147639 = true := by
  decide +kernel
def t147638 : CertTree := (.conflictDup 1 3 7 9)
theorem t147638_ok : checkTreeNode 11 72 11 [2,5,8,0,1,0,6,3,10,4] [] [] t147638 = true := by
  decide +kernel
def t147637 : CertTree := (.advance 4 6 t181197)
theorem t147637_ok : checkTreeNode 11 72 11 [2,5,8,0,1,10,6,3,0,4] [] [] t147637 = true := by
  dsimp only [t147637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181197_ok]
  decide +kernel
def t147636 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t147636_ok : checkTreeNode 11 72 11 [2,5,8,10,1,0,6,3,0,4] [] [] t147636 = true := by
  decide +kernel
def t147635 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t147635_ok : checkTreeNode 11 72 11 [2,5,8,0,1,0,6,3,0,4] [10] [] t147635 = true := by
  decide +kernel
def t147634 : CertTree := (.conflictDup 0 3 7 9)
theorem t147634_ok : checkTreeNode 11 72 11 [2,5,6,0,1,8,0,3,10,4] [] [] t147634 = true := by
  decide +kernel
def t147633 : CertTree := (.conflictDup 0 3 6 8)
theorem t147633_ok : checkTreeNode 11 72 11 [2,5,6,0,1,8,10,3,0,4] [] [] t147633 = true := by
  decide +kernel
def t147632 : CertTree := (.conflictDup 1 3 3 5)
theorem t147632_ok : checkTreeNode 11 72 11 [2,5,6,10,1,8,0,3,0,4] [] [] t147632 = true := by
  decide +kernel
def t147631 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t147631_ok : checkTreeNode 11 72 11 [2,5,6,0,1,8,0,3,0,4] [10] [] t147631 = true := by
  decide +kernel
def t147630 : CertTree := (.branch false t181193 [(1,t181194),(3,t181195),(6,t181196)])
theorem t147630_ok : checkTreeNode 11 72 11 [2,0,5,0,1,8,0,3,4,6] [] [] t147630 = true := by
  dsimp only [t147630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181193_ok,t181194_ok,t181195_ok,t181196_ok]
  decide +kernel
def t108415 : CertTree := (.branch false t147657 [(3,t147658),(5,t147659),(8,t147660)])
theorem t108415_ok : checkTreeNode 11 72 10 [2,7,6,0,1,0,5,3,0,4] [] [] t108415 = true := by
  dsimp only [t108415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147657_ok,t147658_ok,t147659_ok,t147660_ok]
  decide +kernel
def t108414 : CertTree := (.conflictDup 5 7 7 10)
theorem t108414_ok : checkTreeNode 11 72 10 [2,0,8,0,1,5,9,3,7,4] [] [] t108414 = true := by
  decide +kernel
def t108413 : CertTree := (.conflictDup 3 5 7 9)
theorem t108413_ok : checkTreeNode 11 72 10 [2,0,8,9,1,5,0,3,7,4] [] [] t108413 = true := by
  decide +kernel
def t108412 : CertTree := (.conflictDup 0 2 8 10)
theorem t108412_ok : checkTreeNode 11 72 10 [2,9,8,0,1,5,0,3,7,4] [] [] t108412 = true := by
  decide +kernel
def t108411 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108411_ok : checkTreeNode 11 72 10 [2,0,8,0,1,5,0,3,7,4] [9] [] t108411 = true := by
  decide +kernel
def t108410 : CertTree := (.conflictDup 6 8 8 10)
theorem t108410_ok : checkTreeNode 11 72 10 [2,0,7,0,1,5,9,3,8,4] [] [] t108410 = true := by
  decide +kernel
def t108409 : CertTree := (.conflictDup 3 6 7 10)
theorem t108409_ok : checkTreeNode 11 72 10 [2,0,7,9,1,5,0,3,8,4] [] [] t108409 = true := by
  decide +kernel
def t108408 : CertTree := (.conflictDup 0 2 7 9)
theorem t108408_ok : checkTreeNode 11 72 10 [2,9,7,0,1,5,0,3,8,4] [] [] t108408 = true := by
  decide +kernel
def t108407 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108407_ok : checkTreeNode 11 72 10 [2,0,7,0,1,5,0,3,8,4] [9] [] t108407 = true := by
  decide +kernel
def t108406 : CertTree := (.advance 0 2 t147656)
theorem t108406_ok : checkTreeNode 11 72 10 [2,8,7,0,1,5,0,3,9,4] [] [] t108406 = true := by
  dsimp only [t108406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147656_ok]
  decide +kernel
def t108405 : CertTree := (.conflictDup 0 3 5 8)
theorem t108405_ok : checkTreeNode 11 72 10 [2,8,7,0,1,5,9,3,0,4] [] [] t108405 = true := by
  decide +kernel
def t108404 : CertTree := (.conflictDup 1 3 3 6)
theorem t108404_ok : checkTreeNode 11 72 10 [2,8,7,9,1,5,0,3,0,4] [] [] t108404 = true := by
  decide +kernel
def t108403 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t108403_ok : checkTreeNode 11 72 10 [2,8,7,0,1,5,0,3,0,4] [9] [] t108403 = true := by
  decide +kernel
def t108402 : CertTree := (.branch false t147652 [(2,t147653),(3,t147654),(6,t147655)])
theorem t108402_ok : checkTreeNode 11 72 10 [2,7,0,0,1,5,0,3,8,4] [] [] t108402 = true := by
  dsimp only [t108402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147652_ok,t147653_ok,t147654_ok,t147655_ok]
  decide +kernel
def t108401 : CertTree := (.branch false t147648 [(3,t147649),(6,t147650),(8,t147651)])
theorem t108401_ok : checkTreeNode 11 72 10 [2,7,8,0,1,5,0,3,0,4] [] [] t108401 = true := by
  dsimp only [t108401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147648_ok,t147649_ok,t147650_ok,t147651_ok]
  decide +kernel
def t108400 : CertTree := (.conflictDup 3 6 7 10)
theorem t108400_ok : checkTreeNode 11 72 10 [2,0,0,5,1,9,7,3,8,4] [] [] t108400 = true := by
  decide +kernel
def t108399 : CertTree := (.conflictDup 2 5 7 10)
theorem t108399_ok : checkTreeNode 11 72 10 [2,0,9,5,1,0,7,3,8,4] [] [] t108399 = true := by
  decide +kernel
def t108398 : CertTree := (.conflictDup 0 2 7 9)
theorem t108398_ok : checkTreeNode 11 72 10 [2,9,0,5,1,0,7,3,8,4] [] [] t108398 = true := by
  decide +kernel
def t108397 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t108397_ok : checkTreeNode 11 72 10 [2,0,0,5,1,0,7,3,8,4] [9] [] t108397 = true := by
  decide +kernel
def t108396 : CertTree := (.branch false t147644 [(2,t147645),(5,t147646),(6,t147647)])
theorem t108396_ok : checkTreeNode 11 72 10 [2,7,0,5,1,0,0,3,8,4] [] [] t108396 = true := by
  dsimp only [t108396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147644_ok,t147645_ok,t147646_ok,t147647_ok]
  decide +kernel
def t108395 : CertTree := (.advance 8 10 t147643)
theorem t108395_ok : checkTreeNode 11 72 10 [2,0,5,0,1,7,0,3,6,4] [] [] t108395 = true := by
  dsimp only [t108395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147643_ok]
  decide +kernel
def t108394 : CertTree := (.conflictDup 6 8 8 10)
theorem t108394_ok : checkTreeNode 11 72 10 [2,0,5,0,1,6,9,3,8,4] [] [] t108394 = true := by
  decide +kernel
def t108393 : CertTree := (.conflictDup 2 5 7 10)
theorem t108393_ok : checkTreeNode 11 72 10 [2,0,5,9,1,6,0,3,8,4] [] [] t108393 = true := by
  decide +kernel
def t108392 : CertTree := (.conflictDup 0 2 7 9)
theorem t108392_ok : checkTreeNode 11 72 10 [2,9,5,0,1,6,0,3,8,4] [] [] t108392 = true := by
  decide +kernel
def t108391 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108391_ok : checkTreeNode 11 72 10 [2,0,5,0,1,6,0,3,8,4] [9] [] t108391 = true := by
  decide +kernel
def t108390 : CertTree := (.conflictDup 1 3 8 10)
theorem t108390_ok : checkTreeNode 11 72 10 [2,8,5,0,1,6,0,3,9,4] [] [] t108390 = true := by
  decide +kernel
def t108389 : CertTree := (.conflictDup 0 3 5 7)
theorem t108389_ok : checkTreeNode 11 72 10 [2,8,5,0,1,6,9,3,0,4] [] [] t108389 = true := by
  decide +kernel
def t108388 : CertTree := (.conflictDup 0 2 3 5)
theorem t108388_ok : checkTreeNode 11 72 10 [2,8,5,9,1,6,0,3,0,4] [] [] t108388 = true := by
  decide +kernel
def t108387 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t108387_ok : checkTreeNode 11 72 10 [2,8,5,0,1,6,0,3,0,4] [9] [] t108387 = true := by
  decide +kernel
def t108386 : CertTree := (.conflictDup 0 3 8 10)
theorem t108386_ok : checkTreeNode 11 72 10 [2,6,5,0,1,0,7,3,9,4] [] [] t108386 = true := by
  decide +kernel
def t108385 : CertTree := (.conflictDup 4 6 6 8)
theorem t108385_ok : checkTreeNode 11 72 10 [2,6,5,0,1,9,7,3,0,4] [] [] t108385 = true := by
  decide +kernel
def t108384 : CertTree := (.conflictDup 3 5 6 8)
theorem t108384_ok : checkTreeNode 11 72 10 [2,6,5,9,1,0,7,3,0,4] [] [] t108384 = true := by
  decide +kernel
def t108383 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t108383_ok : checkTreeNode 11 72 10 [2,6,5,0,1,0,7,3,0,4] [9] [] t108383 = true := by
  decide +kernel
def t108382 : CertTree := (.branch false t147639 [(2,t147640),(3,t147641),(5,t147642)])
theorem t108382_ok : checkTreeNode 11 72 10 [2,5,0,0,1,0,6,3,8,4] [] [] t108382 = true := by
  dsimp only [t108382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147639_ok,t147640_ok,t147641_ok,t147642_ok]
  decide +kernel
def t108381 : CertTree := (.branch false t147635 [(3,t147636),(5,t147637),(8,t147638)])
theorem t108381_ok : checkTreeNode 11 72 10 [2,5,8,0,1,0,6,3,0,4] [] [] t108381 = true := by
  dsimp only [t108381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147635_ok,t147636_ok,t147637_ok,t147638_ok]
  decide +kernel
def t108380 : CertTree := (.branch false t147631 [(3,t147632),(6,t147633),(8,t147634)])
theorem t108380_ok : checkTreeNode 11 72 10 [2,5,6,0,1,8,0,3,0,4] [] [] t108380 = true := by
  dsimp only [t108380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147631_ok,t147632_ok,t147633_ok,t147634_ok]
  decide +kernel
def t108379 : CertTree := (.advance 8 10 t147630)
theorem t108379_ok : checkTreeNode 11 72 10 [2,0,5,0,1,8,0,3,4,6] [] [] t108379 = true := by
  dsimp only [t108379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147630_ok]
  decide +kernel
def t68946 : CertTree := (.advance 0 2 t108415)
theorem t68946_ok : checkTreeNode 11 72 9 [2,7,6,0,1,0,5,3,0,4] [] [] t68946 = true := by
  dsimp only [t68946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108415_ok]
  decide +kernel
def t68945 : CertTree := (.conflictDup 6 8 8 10)
theorem t68945_ok : checkTreeNode 11 72 9 [2,0,0,0,1,5,8,3,7,4] [] [] t68945 = true := by
  decide +kernel
def t68944 : CertTree := (.conflictDup 3 6 7 10)
theorem t68944_ok : checkTreeNode 11 72 9 [2,0,0,8,1,5,0,3,7,4] [] [] t68944 = true := by
  decide +kernel
def t68943 : CertTree := (.branch false t108411 [(1,t108412),(3,t108413),(6,t108414)])
theorem t68943_ok : checkTreeNode 11 72 9 [2,0,8,0,1,5,0,3,7,4] [] [] t68943 = true := by
  dsimp only [t68943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108411_ok,t108412_ok,t108413_ok,t108414_ok]
  decide +kernel
def t68942 : CertTree := (.conflictDup 0 2 7 9)
theorem t68942_ok : checkTreeNode 11 72 9 [2,8,0,0,1,5,0,3,7,4] [] [] t68942 = true := by
  decide +kernel
def t68941 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t68941_ok : checkTreeNode 11 72 9 [2,0,0,0,1,5,0,3,7,4] [8] [] t68941 = true := by
  decide +kernel
def t68940 : CertTree := (.branch false t108407 [(1,t108408),(3,t108409),(6,t108410)])
theorem t68940_ok : checkTreeNode 11 72 9 [2,0,7,0,1,5,0,3,8,4] [] [] t68940 = true := by
  dsimp only [t68940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108407_ok,t108408_ok,t108409_ok,t108410_ok]
  decide +kernel
def t68939 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t68939_ok : checkTreeNode 11 72 9 [2,0,7,0,1,5,8,3,0,4] [] [] t68939 = true := by
  decide +kernel
def t68938 : CertTree := (.dual 9998 [(833,p 0x2a525054839841ca20e4162882),(417,p 0xa94940f1ce60e1882),(833,p 0x2a52501ce70a1082)] [])
theorem t68938_ok : checkTreeNode 11 72 9 [2,0,7,8,1,5,0,3,0,4] [] [] t68938 = true := by
  decide +kernel
def t68937 : CertTree := (.branch false t108403 [(3,t108404),(6,t108405),(8,t108406)])
theorem t68937_ok : checkTreeNode 11 72 9 [2,8,7,0,1,5,0,3,0,4] [] [] t68937 = true := by
  dsimp only [t68937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108403_ok,t108404_ok,t108405_ok,t108406_ok]
  decide +kernel
def t68936 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t68936_ok : checkTreeNode 11 72 9 [2,0,7,0,1,5,0,3,0,4] [8] [] t68936 = true := by
  decide +kernel
def t68935 : CertTree := (.advance 0 2 t108402)
theorem t68935_ok : checkTreeNode 11 72 9 [2,7,0,0,1,5,0,3,8,4] [] [] t68935 = true := by
  dsimp only [t68935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108402_ok]
  decide +kernel
def t68934 : CertTree := (.dual 9998 [(571,p 0x54a4a0524e292614928f34618830c2),(858,p 0xa94940d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t68934_ok : checkTreeNode 11 72 9 [2,7,0,0,1,5,8,3,0,4] [] [] t68934 = true := by
  decide +kernel
def t68933 : CertTree := (.conflictDup 0 2 3 5)
theorem t68933_ok : checkTreeNode 11 72 9 [2,7,0,8,1,5,0,3,0,4] [] [] t68933 = true := by
  decide +kernel
def t68932 : CertTree := (.advance 0 2 t108401)
theorem t68932_ok : checkTreeNode 11 72 9 [2,7,8,0,1,5,0,3,0,4] [] [] t68932 = true := by
  dsimp only [t68932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108401_ok]
  decide +kernel
def t68931 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t68931_ok : checkTreeNode 11 72 9 [2,7,0,0,1,5,0,3,0,4] [8] [] t68931 = true := by
  decide +kernel
def t68930 : CertTree := (.conflictDup 6 8 8 10)
theorem t68930_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,8,3,7,4] [] [] t68930 = true := by
  decide +kernel
def t68929 : CertTree := (.conflictDup 3 6 7 10)
theorem t68929_ok : checkTreeNode 11 72 9 [2,0,0,5,1,8,0,3,7,4] [] [] t68929 = true := by
  decide +kernel
def t68928 : CertTree := (.conflictDup 2 5 7 10)
theorem t68928_ok : checkTreeNode 11 72 9 [2,0,8,5,1,0,0,3,7,4] [] [] t68928 = true := by
  decide +kernel
def t68927 : CertTree := (.conflictDup 0 2 7 9)
theorem t68927_ok : checkTreeNode 11 72 9 [2,8,0,5,1,0,0,3,7,4] [] [] t68927 = true := by
  decide +kernel
def t68926 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t68926_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,0,3,7,4] [8] [] t68926 = true := by
  decide +kernel
def t68925 : CertTree := (.branch false t108397 [(1,t108398),(2,t108399),(5,t108400)])
theorem t68925_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,7,3,8,4] [] [] t68925 = true := by
  dsimp only [t68925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108397_ok,t108398_ok,t108399_ok,t108400_ok]
  decide +kernel
def t68924 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t68924_ok : checkTreeNode 11 72 9 [2,0,0,5,1,8,7,3,0,4] [] [] t68924 = true := by
  decide +kernel
def t68923 : CertTree := (.dual 10000 [(769,p 0x54a4a0524e448314418818c3162882),(385,p 0x2a525029271e318a18c4122082),(769,p 0x2a525018c60a1082)] [])
theorem t68923_ok : checkTreeNode 11 72 9 [2,0,8,5,1,0,7,3,0,4] [] [] t68923 = true := by
  decide +kernel
def t68922 : CertTree := (.conflictDup 0 2 6 8)
theorem t68922_ok : checkTreeNode 11 72 9 [2,8,0,5,1,0,7,3,0,4] [] [] t68922 = true := by
  decide +kernel
def t68921 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t68921_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,7,3,0,4] [8] [] t68921 = true := by
  decide +kernel
def t68920 : CertTree := (.advance 0 2 t108396)
theorem t68920_ok : checkTreeNode 11 72 9 [2,7,0,5,1,0,0,3,8,4] [] [] t68920 = true := by
  dsimp only [t68920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108396_ok]
  decide +kernel
def t68919 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t68919_ok : checkTreeNode 11 72 9 [2,7,0,5,1,0,8,3,0,4] [] [] t68919 = true := by
  decide +kernel
def t68918 : CertTree := (.conflictDup 0 2 4 6)
theorem t68918_ok : checkTreeNode 11 72 9 [2,7,0,5,1,8,0,3,0,4] [] [] t68918 = true := by
  decide +kernel
def t68917 : CertTree := (.dual 10001 [(833,p 0x1529282a98c62863103186),(834,p 0xa9494134463143188)] [])
theorem t68917_ok : checkTreeNode 11 72 9 [2,7,8,5,1,0,0,3,0,4] [] [] t68917 = true := by
  decide +kernel
def t68916 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t68916_ok : checkTreeNode 11 72 9 [2,7,0,5,1,0,0,3,0,4] [8] [] t68916 = true := by
  decide +kernel
def t68915 : CertTree := (.advance 7 9 t108395)
theorem t68915_ok : checkTreeNode 11 72 9 [2,0,5,0,1,7,0,3,6,4] [] [] t68915 = true := by
  dsimp only [t68915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108395_ok]
  decide +kernel
def t68914 : CertTree := (.branch false t108391 [(1,t108392),(3,t108393),(6,t108394)])
theorem t68914_ok : checkTreeNode 11 72 9 [2,0,5,0,1,6,0,3,8,4] [] [] t68914 = true := by
  dsimp only [t68914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108391_ok,t108392_ok,t108393_ok,t108394_ok]
  decide +kernel
def t68913 : CertTree := (.dual 10002 [(625,p 0x54a4a0524e29261492911c83162882),(938,p 0x2a525014840e1882)] [])
theorem t68913_ok : checkTreeNode 11 72 9 [2,0,5,0,1,6,8,3,0,4] [] [] t68913 = true := by
  decide +kernel
def t68912 : CertTree := (.dual 9998 [(833,p 0x2a525054839841ca20e4162882),(417,p 0xa94940f1ce60e1882),(833,p 0x2a52501ce70a1082)] [])
theorem t68912_ok : checkTreeNode 11 72 9 [2,0,5,8,1,6,0,3,0,4] [] [] t68912 = true := by
  decide +kernel
def t68911 : CertTree := (.branch false t108387 [(3,t108388),(6,t108389),(8,t108390)])
theorem t68911_ok : checkTreeNode 11 72 9 [2,8,5,0,1,6,0,3,0,4] [] [] t68911 = true := by
  dsimp only [t68911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108387_ok,t108388_ok,t108389_ok,t108390_ok]
  decide +kernel
def t68910 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t68910_ok : checkTreeNode 11 72 9 [2,0,5,0,1,6,0,3,0,4] [8] [] t68910 = true := by
  decide +kernel
def t68909 : CertTree := (.branch false t108383 [(3,t108384),(5,t108385),(8,t108386)])
theorem t68909_ok : checkTreeNode 11 72 9 [2,6,5,0,1,0,7,3,0,4] [] [] t68909 = true := by
  dsimp only [t68909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108383_ok,t108384_ok,t108385_ok,t108386_ok]
  decide +kernel
def t68908 : CertTree := (.advance 6 8 t108382)
theorem t68908_ok : checkTreeNode 11 72 9 [2,5,0,0,1,0,6,3,8,4] [] [] t68908 = true := by
  dsimp only [t68908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108382_ok]
  decide +kernel
def t68907 : CertTree := (.conflictDup 4 6 6 8)
theorem t68907_ok : checkTreeNode 11 72 9 [2,5,0,0,1,8,6,3,0,4] [] [] t68907 = true := by
  decide +kernel
def t68906 : CertTree := (.conflictDup 3 5 6 8)
theorem t68906_ok : checkTreeNode 11 72 9 [2,5,0,8,1,0,6,3,0,4] [] [] t68906 = true := by
  decide +kernel
def t68905 : CertTree := (.advance 6 8 t108381)
theorem t68905_ok : checkTreeNode 11 72 9 [2,5,8,0,1,0,6,3,0,4] [] [] t68905 = true := by
  dsimp only [t68905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108381_ok]
  decide +kernel
def t68904 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t68904_ok : checkTreeNode 11 72 9 [2,5,0,0,1,0,6,3,0,4] [8] [] t68904 = true := by
  decide +kernel
def t68903 : CertTree := (.conflictDup 1 3 7 9)
theorem t68903_ok : checkTreeNode 11 72 9 [2,5,6,0,1,0,0,3,8,4] [] [] t68903 = true := by
  decide +kernel
def t68902 : CertTree := (.conflictDup 1 3 6 8)
theorem t68902_ok : checkTreeNode 11 72 9 [2,5,6,0,1,0,8,3,0,4] [] [] t68902 = true := by
  decide +kernel
def t68901 : CertTree := (.advance 4 6 t108380)
theorem t68901_ok : checkTreeNode 11 72 9 [2,5,6,0,1,8,0,3,0,4] [] [] t68901 = true := by
  dsimp only [t68901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108380_ok]
  decide +kernel
def t68900 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t68900_ok : checkTreeNode 11 72 9 [2,5,6,8,1,0,0,3,0,4] [] [] t68900 = true := by
  decide +kernel
def t68899 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t68899_ok : checkTreeNode 11 72 9 [2,5,6,0,1,0,0,3,0,4] [8] [] t68899 = true := by
  decide +kernel
def t68898 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t68898_ok : checkTreeNode 11 72 9 [2,0,6,0,1,0,8,3,4,5] [] [] t68898 = true := by
  decide +kernel
def t68897 : CertTree := (.conflictDup 4 6 8 10)
theorem t68897_ok : checkTreeNode 11 72 9 [2,0,6,0,1,8,0,3,4,5] [] [] t68897 = true := by
  decide +kernel
def t68896 : CertTree := (.conflictDup 3 5 8 10)
theorem t68896_ok : checkTreeNode 11 72 9 [2,0,6,8,1,0,0,3,4,5] [] [] t68896 = true := by
  decide +kernel
def t68895 : CertTree := (.dual 4 [(1,p 0x133463142908),(1,p 0xf3463142908)] [])
theorem t68895_ok : checkTreeNode 11 72 9 [2,8,6,0,1,0,0,3,4,5] [] [] t68895 = true := by
  decide +kernel
def t68894 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t68894_ok : checkTreeNode 11 72 9 [2,0,6,0,1,0,0,3,4,5] [8] [] t68894 = true := by
  decide +kernel
def t68893 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t68893_ok : checkTreeNode 11 72 9 [2,0,5,0,1,0,8,3,4,6] [] [] t68893 = true := by
  decide +kernel
def t68892 : CertTree := (.advance 4 6 t108379)
theorem t68892_ok : checkTreeNode 11 72 9 [2,0,5,0,1,8,0,3,4,6] [] [] t68892 = true := by
  dsimp only [t68892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108379_ok]
  decide +kernel
def t68891 : CertTree := (.conflictDup 2 4 7 10)
theorem t68891_ok : checkTreeNode 11 72 9 [2,0,5,8,1,0,0,3,4,6] [] [] t68891 = true := by
  decide +kernel
def t68890 : CertTree := (.conflictDup 0 2 8 10)
theorem t68890_ok : checkTreeNode 11 72 9 [2,8,5,0,1,0,0,3,4,6] [] [] t68890 = true := by
  decide +kernel
def t68889 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t68889_ok : checkTreeNode 11 72 9 [2,0,5,0,1,0,0,3,4,6] [8] [] t68889 = true := by
  decide +kernel
def t37260 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37260_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,7,3,5,4] [] [] t37260 = true := by
  decide +kernel
def t37259 : CertTree := (.conflictDup 4 6 7 9)
theorem t37259_ok : checkTreeNode 11 72 8 [2,0,6,0,1,7,0,3,5,4] [] [] t37259 = true := by
  decide +kernel
def t37258 : CertTree := (.conflictDup 3 5 7 9)
theorem t37258_ok : checkTreeNode 11 72 8 [2,0,6,7,1,0,0,3,5,4] [] [] t37258 = true := by
  decide +kernel
def t37257 : CertTree := (.conflictDup 0 2 8 10)
theorem t37257_ok : checkTreeNode 11 72 8 [2,7,6,0,1,0,0,3,5,4] [] [] t37257 = true := by
  decide +kernel
def t37256 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37256_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,0,3,5,4] [7] [] t37256 = true := by
  decide +kernel
def t37255 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37255_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,5,3,7,4] [] [] t37255 = true := by
  decide +kernel
def t37254 : CertTree := (.conflictDup 4 6 6 8)
theorem t37254_ok : checkTreeNode 11 72 8 [2,0,6,0,1,7,5,3,0,4] [] [] t37254 = true := by
  decide +kernel
def t37253 : CertTree := (.conflictDup 3 5 6 8)
theorem t37253_ok : checkTreeNode 11 72 8 [2,0,6,7,1,0,5,3,0,4] [] [] t37253 = true := by
  decide +kernel
def t37252 : CertTree := (.advance 6 8 t68946)
theorem t37252_ok : checkTreeNode 11 72 8 [2,7,6,0,1,0,5,3,0,4] [] [] t37252 = true := by
  dsimp only [t37252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68946_ok]
  decide +kernel
def t37251 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t37251_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,5,3,0,4] [7] [] t37251 = true := by
  decide +kernel
def t37250 : CertTree := (.branch false t68941 [(1,t68942),(2,t68943),(3,t68944),(6,t68945)])
theorem t37250_ok : checkTreeNode 11 72 8 [2,0,0,0,1,5,0,3,7,4] [] [] t37250 = true := by
  dsimp only [t37250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68941_ok,t68942_ok,t68943_ok,t68944_ok,t68945_ok]
  decide +kernel
def t37249 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t37249_ok : checkTreeNode 11 72 8 [2,0,0,0,1,5,7,3,0,4] [] [] t37249 = true := by
  decide +kernel
def t37248 : CertTree := (.dual 5002 [(272,p 0xa94941528e614728939069a3082),(115,p 0xa94941320e610728739069a3082),(358,p 0x54a4a038a1082)] [])
theorem t37248_ok : checkTreeNode 11 72 8 [2,0,0,7,1,5,0,3,0,4] [] [] t37248 = true := by
  decide +kernel
def t37247 : CertTree := (.branch false t68936 [(1,t68937),(3,t68938),(6,t68939),(8,t68940)])
theorem t37247_ok : checkTreeNode 11 72 8 [2,0,7,0,1,5,0,3,0,4] [] [] t37247 = true := by
  dsimp only [t37247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68936_ok,t68937_ok,t68938_ok,t68939_ok,t68940_ok]
  decide +kernel
def t37246 : CertTree := (.branch false t68931 [(2,t68932),(3,t68933),(6,t68934),(8,t68935)])
theorem t37246_ok : checkTreeNode 11 72 8 [2,7,0,0,1,5,0,3,0,4] [] [] t37246 = true := by
  dsimp only [t37246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68931_ok,t68932_ok,t68933_ok,t68934_ok,t68935_ok]
  decide +kernel
def t37245 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t37245_ok : checkTreeNode 11 72 8 [2,0,0,0,1,5,0,3,0,4] [7] [] t37245 = true := by
  decide +kernel
def t37244 : CertTree := (.branch false t68926 [(1,t68927),(2,t68928),(5,t68929),(6,t68930)])
theorem t37244_ok : checkTreeNode 11 72 8 [2,0,0,5,1,0,0,3,7,4] [] [] t37244 = true := by
  dsimp only [t37244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68926_ok,t68927_ok,t68928_ok,t68929_ok,t68930_ok]
  decide +kernel
def t37243 : CertTree := (.branch false t68921 [(1,t68922),(2,t68923),(5,t68924),(8,t68925)])
theorem t37243_ok : checkTreeNode 11 72 8 [2,0,0,5,1,0,7,3,0,4] [] [] t37243 = true := by
  dsimp only [t37243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68921_ok,t68922_ok,t68923_ok,t68924_ok,t68925_ok]
  decide +kernel
def t37242 : CertTree := (.dual 5002 [(272,p 0xa94941528e614728939069a3082),(115,p 0xa94941320e610728739069a3082),(358,p 0x54a4a038a1082)] [])
theorem t37242_ok : checkTreeNode 11 72 8 [2,0,0,5,1,7,0,3,0,4] [] [] t37242 = true := by
  decide +kernel
def t37241 : CertTree := (.dual 10000 [(833,p 0xa949415448314398818c3162882),(417,p 0xa9494153c7314318818c3162882)] [])
theorem t37241_ok : checkTreeNode 11 72 8 [2,0,7,5,1,0,0,3,0,4] [] [] t37241 = true := by
  decide +kernel
def t37240 : CertTree := (.branch false t68916 [(2,t68917),(5,t68918),(6,t68919),(8,t68920)])
theorem t37240_ok : checkTreeNode 11 72 8 [2,7,0,5,1,0,0,3,0,4] [] [] t37240 = true := by
  dsimp only [t37240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68916_ok,t68917_ok,t68918_ok,t68919_ok,t68920_ok]
  decide +kernel
def t37239 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t37239_ok : checkTreeNode 11 72 8 [2,0,0,5,1,0,0,3,0,4] [7] [] t37239 = true := by
  decide +kernel
def t37238 : CertTree := (.conflictDup 6 8 8 10)
theorem t37238_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,7,3,6,4] [] [] t37238 = true := by
  decide +kernel
def t37237 : CertTree := (.advance 4 6 t68915)
theorem t37237_ok : checkTreeNode 11 72 8 [2,0,5,0,1,7,0,3,6,4] [] [] t37237 = true := by
  dsimp only [t37237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68915_ok]
  decide +kernel
def t37236 : CertTree := (.conflictDup 2 5 7 10)
theorem t37236_ok : checkTreeNode 11 72 8 [2,0,5,7,1,0,0,3,6,4] [] [] t37236 = true := by
  decide +kernel
def t37235 : CertTree := (.conflictDup 0 2 7 9)
theorem t37235_ok : checkTreeNode 11 72 8 [2,7,5,0,1,0,0,3,6,4] [] [] t37235 = true := by
  decide +kernel
def t37234 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37234_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,0,3,6,4] [7] [] t37234 = true := by
  decide +kernel
def t37233 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37233_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,6,3,7,4] [] [] t37233 = true := by
  decide +kernel
def t37232 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t37232_ok : checkTreeNode 11 72 8 [2,0,5,0,1,7,6,3,0,4] [] [] t37232 = true := by
  decide +kernel
def t37231 : CertTree := (.dual 9 [(1,p 0x2a5250292722418a20c4162882),(1,p 0xa4a41084)] [])
theorem t37231_ok : checkTreeNode 11 72 8 [2,0,5,7,1,0,6,3,0,4] [] [] t37231 = true := by
  decide +kernel
def t37230 : CertTree := (.conflictDup 0 2 6 8)
theorem t37230_ok : checkTreeNode 11 72 8 [2,7,5,0,1,0,6,3,0,4] [] [] t37230 = true := by
  decide +kernel
def t37229 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t37229_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,6,3,0,4] [7] [] t37229 = true := by
  decide +kernel
def t37228 : CertTree := (.branch false t68910 [(1,t68911),(3,t68912),(6,t68913),(8,t68914)])
theorem t37228_ok : checkTreeNode 11 72 8 [2,0,5,0,1,6,0,3,0,4] [] [] t37228 = true := by
  dsimp only [t37228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68910_ok,t68911_ok,t68912_ok,t68913_ok,t68914_ok]
  decide +kernel
def t37227 : CertTree := (.conflictDup 1 3 8 10)
theorem t37227_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,0,3,7,4] [] [] t37227 = true := by
  decide +kernel
def t37226 : CertTree := (.advance 0 2 t68909)
theorem t37226_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,7,3,0,4] [] [] t37226 = true := by
  dsimp only [t37226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68909_ok]
  decide +kernel
def t37225 : CertTree := (.conflictDup 0 2 4 6)
theorem t37225_ok : checkTreeNode 11 72 8 [2,6,5,0,1,7,0,3,0,4] [] [] t37225 = true := by
  decide +kernel
def t37224 : CertTree := (.conflictDup 0 2 3 5)
theorem t37224_ok : checkTreeNode 11 72 8 [2,6,5,7,1,0,0,3,0,4] [] [] t37224 = true := by
  decide +kernel
def t37223 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t37223_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,0,3,0,4] [7] [] t37223 = true := by
  decide +kernel
def t37222 : CertTree := (.branch false t68904 [(2,t68905),(3,t68906),(5,t68907),(8,t68908)])
theorem t37222_ok : checkTreeNode 11 72 8 [2,5,0,0,1,0,6,3,0,4] [] [] t37222 = true := by
  dsimp only [t37222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68904_ok,t68905_ok,t68906_ok,t68907_ok,t68908_ok]
  decide +kernel
def t37221 : CertTree := (.branch false t68899 [(3,t68900),(5,t68901),(6,t68902),(8,t68903)])
theorem t37221_ok : checkTreeNode 11 72 8 [2,5,6,0,1,0,0,3,0,4] [] [] t37221 = true := by
  dsimp only [t37221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68899_ok,t68900_ok,t68901_ok,t68902_ok,t68903_ok]
  decide +kernel
def t37220 : CertTree := (.branch false t68894 [(1,t68895),(3,t68896),(5,t68897),(6,t68898)])
theorem t37220_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,0,3,4,5] [] [] t37220 = true := by
  dsimp only [t37220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68894_ok,t68895_ok,t68896_ok,t68897_ok,t68898_ok]
  decide +kernel
def t37219 : CertTree := (.branch false t68889 [(1,t68890),(3,t68891),(5,t68892),(6,t68893)])
theorem t37219_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,0,3,4,6] [] [] t37219 = true := by
  dsimp only [t37219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68889_ok,t68890_ok,t68891_ok,t68892_ok,t68893_ok]
  decide +kernel
def t17433 : CertTree := (.conflictDup 6 8 8 10)
theorem t17433_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,6,3,5,4] [] [] t17433 = true := by
  decide +kernel
def t17432 : CertTree := (.dual 10000 [(714,p 0x2a49cc24e51a68e1882),(2857,p 0x1ce71638a1082),(715,p 0x38a1082),(2143,p 0x18c6)] [])
theorem t17432_ok : checkTreeNode 11 72 7 [2,0,0,0,1,6,0,3,5,4] [] [] t17432 = true := by
  decide +kernel
def t17431 : CertTree := (.dual 10000 [(556,p 0x2668c628631058e1882),(555,p 0x2668c628631058a1082),(1111,p 0x1134631458a1082),(2222,p 0x1134631438a1082)] [])
theorem t17431_ok : checkTreeNode 11 72 7 [2,0,0,6,1,0,0,3,5,4] [] [] t17431 = true := by
  decide +kernel
def t17430 : CertTree := (.branch false t37256 [(1,t37257),(3,t37258),(5,t37259),(6,t37260)])
theorem t17430_ok : checkTreeNode 11 72 7 [2,0,6,0,1,0,0,3,5,4] [] [] t17430 = true := by
  dsimp only [t17430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37256_ok,t37257_ok,t37258_ok,t37259_ok,t37260_ok]
  decide +kernel
def t17429 : CertTree := (.conflictDup 0 2 7 9)
theorem t17429_ok : checkTreeNode 11 72 7 [2,6,0,0,1,0,0,3,5,4] [] [] t17429 = true := by
  decide +kernel
def t17428 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17428_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,0,3,5,4] [6] [] t17428 = true := by
  decide +kernel
def t17427 : CertTree := (.dual 25 [(1,p 0x1120c51a58e1882),(2,p 0xf1cc51658e1882),(1,p 0xf1cc51658e1082),(2,p 0xf18c51638e1082),(2,p 0x1638a1082)] [])
theorem t17427_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,5,3,6,4] [] [] t17427 = true := by
  decide +kernel
def t17426 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t17426_ok : checkTreeNode 11 72 7 [2,0,0,0,1,6,5,3,0,4] [] [] t17426 = true := by
  decide +kernel
def t17425 : CertTree := (.dual 9999 [(612,p 0xa94940a49c99262883105962882),(408,p 0xa94940a49c89062873105962882),(817,p 0x5494a038a1082),(204,p 0x94a41084)] [])
theorem t17425_ok : checkTreeNode 11 72 7 [2,0,0,6,1,0,5,3,0,4] [] [] t17425 = true := by
  decide +kernel
def t17424 : CertTree := (.branch false t37251 [(1,t37252),(3,t37253),(5,t37254),(8,t37255)])
theorem t17424_ok : checkTreeNode 11 72 7 [2,0,6,0,1,0,5,3,0,4] [] [] t17424 = true := by
  dsimp only [t17424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37251_ok,t37252_ok,t37253_ok,t37254_ok,t37255_ok]
  decide +kernel
def t17423 : CertTree := (.conflictDup 0 2 6 8)
theorem t17423_ok : checkTreeNode 11 72 7 [2,6,0,0,1,0,5,3,0,4] [] [] t17423 = true := by
  decide +kernel
def t17422 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t17422_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,5,3,0,4] [6] [] t17422 = true := by
  decide +kernel
def t17421 : CertTree := (.branch false t37245 [(1,t37246),(2,t37247),(3,t37248),(6,t37249),(8,t37250)])
theorem t17421_ok : checkTreeNode 11 72 7 [2,0,0,0,1,5,0,3,0,4] [] [] t17421 = true := by
  dsimp only [t17421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37245_ok,t37246_ok,t37247_ok,t37248_ok,t37249_ok,t37250_ok]
  decide +kernel
def t17420 : CertTree := (.branch false t37239 [(1,t37240),(2,t37241),(5,t37242),(6,t37243),(8,t37244)])
theorem t17420_ok : checkTreeNode 11 72 7 [2,0,0,5,1,0,0,3,0,4] [] [] t17420 = true := by
  dsimp only [t17420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37239_ok,t37240_ok,t37241_ok,t37242_ok,t37243_ok,t37244_ok]
  decide +kernel
def t17419 : CertTree := (.branch false t37234 [(1,t37235),(3,t37236),(5,t37237),(6,t37238)])
theorem t17419_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,0,3,6,4] [] [] t17419 = true := by
  dsimp only [t17419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37234_ok,t37235_ok,t37236_ok,t37237_ok,t37238_ok]
  decide +kernel
def t17418 : CertTree := (.branch false t37229 [(1,t37230),(3,t37231),(5,t37232),(8,t37233)])
theorem t17418_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,6,3,0,4] [] [] t17418 = true := by
  dsimp only [t17418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37229_ok,t37230_ok,t37231_ok,t37232_ok,t37233_ok]
  decide +kernel
def t17417 : CertTree := (.advance 4 6 t37228)
theorem t17417_ok : checkTreeNode 11 72 7 [2,0,5,0,1,6,0,3,0,4] [] [] t17417 = true := by
  dsimp only [t17417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37228_ok]
  decide +kernel
def t17416 : CertTree := (.dual 10002 [(313,p 0xa949415548314398818c3162882),(937,p 0xa949415447314318818c3162882),(1875,p 0x4a52)] [])
theorem t17416_ok : checkTreeNode 11 72 7 [2,0,5,6,1,0,0,3,0,4] [] [] t17416 = true := by
  decide +kernel
def t17415 : CertTree := (.branch false t37223 [(3,t37224),(5,t37225),(6,t37226),(8,t37227)])
theorem t17415_ok : checkTreeNode 11 72 7 [2,6,5,0,1,0,0,3,0,4] [] [] t17415 = true := by
  dsimp only [t17415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37223_ok,t37224_ok,t37225_ok,t37226_ok,t37227_ok]
  decide +kernel
def t17414 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t17414_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,0,3,0,4] [6] [] t17414 = true := by
  decide +kernel
def t17413 : CertTree := (.dual 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6)] [])
theorem t17413_ok : checkTreeNode 11 72 7 [2,5,0,0,1,0,0,3,6,4] [] [] t17413 = true := by
  decide +kernel
def t17412 : CertTree := (.advance 0 2 t37222)
theorem t17412_ok : checkTreeNode 11 72 7 [2,5,0,0,1,0,6,3,0,4] [] [] t17412 = true := by
  dsimp only [t17412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37222_ok]
  decide +kernel
def t17411 : CertTree := (.conflictDup 0 2 4 6)
theorem t17411_ok : checkTreeNode 11 72 7 [2,5,0,0,1,6,0,3,0,4] [] [] t17411 = true := by
  decide +kernel
def t17410 : CertTree := (.conflictDup 0 2 3 5)
theorem t17410_ok : checkTreeNode 11 72 7 [2,5,0,6,1,0,0,3,0,4] [] [] t17410 = true := by
  decide +kernel
def t17409 : CertTree := (.advance 0 2 t37221)
theorem t17409_ok : checkTreeNode 11 72 7 [2,5,6,0,1,0,0,3,0,4] [] [] t17409 = true := by
  dsimp only [t17409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37221_ok]
  decide +kernel
def t17408 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t17408_ok : checkTreeNode 11 72 7 [2,5,0,0,1,0,0,3,0,4] [6] [] t17408 = true := by
  decide +kernel
def t17407 : CertTree := (.conflictDup 6 8 8 10)
theorem t17407_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,6,3,4,5] [] [] t17407 = true := by
  decide +kernel
def t17406 : CertTree := (.conflictDup 4 6 7 9)
theorem t17406_ok : checkTreeNode 11 72 7 [2,0,0,0,1,6,0,3,4,5] [] [] t17406 = true := by
  decide +kernel
def t17405 : CertTree := (.conflictDup 3 5 7 9)
theorem t17405_ok : checkTreeNode 11 72 7 [2,0,0,6,1,0,0,3,4,5] [] [] t17405 = true := by
  decide +kernel
def t17404 : CertTree := (.advance 7 9 t37220)
theorem t17404_ok : checkTreeNode 11 72 7 [2,0,6,0,1,0,0,3,4,5] [] [] t17404 = true := by
  dsimp only [t17404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37220_ok]
  decide +kernel
def t17403 : CertTree := (.dual 8 [(2,p 0x2668c628b1c318818c2),(1,p 0x44d18c51618c6),(1,p 0xd18c51618c6)] [])
theorem t17403_ok : checkTreeNode 11 72 7 [2,6,0,0,1,0,0,3,4,5] [] [] t17403 = true := by
  decide +kernel
def t17402 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17402_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,0,3,4,5] [6] [] t17402 = true := by
  decide +kernel
def t17401 : CertTree := (.advance 7 9 t37219)
theorem t17401_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,0,3,4,6] [] [] t17401 = true := by
  dsimp only [t17401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37219_ok]
  decide +kernel
def t17400 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t17400_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,6,3,4,0] [] [] t17400 = true := by
  decide +kernel
def t17399 : CertTree := (.conflictDup 4 6 7 9)
theorem t17399_ok : checkTreeNode 11 72 7 [2,0,5,0,1,6,0,3,4,0] [] [] t17399 = true := by
  decide +kernel
def t17398 : CertTree := (.conflictDup 3 5 7 9)
theorem t17398_ok : checkTreeNode 11 72 7 [2,0,5,6,1,0,0,3,4,0] [] [] t17398 = true := by
  decide +kernel
def t17397 : CertTree := (.dual 16 [(1,p 0x15294914a4154c931468c41852082902),(2,p 0x15294914a4133463142908),(1,p 0x54a52452903463142908),(3,p 0x5294)] [])
theorem t17397_ok : checkTreeNode 11 72 7 [2,6,5,0,1,0,0,3,4,0] [] [] t17397 = true := by
  decide +kernel
def t17396 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t17396_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,0,3,4,0] [6] [] t17396 = true := by
  decide +kernel
def t6179 : CertTree := (.branch false t17428 [(1,t17429),(2,t17430),(3,t17431),(5,t17432),(6,t17433)])
theorem t6179_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,0,3,5,4] [] [] t6179 = true := by
  dsimp only [t6179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17428_ok,t17429_ok,t17430_ok,t17431_ok,t17432_ok,t17433_ok]
  decide +kernel
def t6178 : CertTree := (.branch false t17422 [(1,t17423),(2,t17424),(3,t17425),(5,t17426),(8,t17427)])
theorem t6178_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,5,3,0,4] [] [] t6178 = true := by
  dsimp only [t6178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17422_ok,t17423_ok,t17424_ok,t17425_ok,t17426_ok,t17427_ok]
  decide +kernel
def t6177 : CertTree := (.advance 4 6 t17421)
theorem t6177_ok : checkTreeNode 11 72 6 [2,0,0,0,1,5,0,3,0,4] [] [] t6177 = true := by
  dsimp only [t6177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17421_ok]
  decide +kernel
def t6176 : CertTree := (.advance 3 5 t17420)
theorem t6176_ok : checkTreeNode 11 72 6 [2,0,0,5,1,0,0,3,0,4] [] [] t6176 = true := by
  dsimp only [t6176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17420_ok]
  decide +kernel
def t6175 : CertTree := (.branch false t17414 [(1,t17415),(3,t17416),(5,t17417),(6,t17418),(8,t17419)])
theorem t6175_ok : checkTreeNode 11 72 6 [2,0,5,0,1,0,0,3,0,4] [] [] t6175 = true := by
  dsimp only [t6175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17414_ok,t17415_ok,t17416_ok,t17417_ok,t17418_ok,t17419_ok]
  decide +kernel
def t6174 : CertTree := (.branch false t17408 [(2,t17409),(3,t17410),(5,t17411),(6,t17412),(8,t17413)])
theorem t6174_ok : checkTreeNode 11 72 6 [2,5,0,0,1,0,0,3,0,4] [] [] t6174 = true := by
  dsimp only [t6174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17408_ok,t17409_ok,t17410_ok,t17411_ok,t17412_ok,t17413_ok]
  decide +kernel
def t6173 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e6962882),(2,p 0x2a52505511cc51a5922082),(2,p 0x2a52503cf18c51638e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t6173_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,0,3,0,4] [5] [] t6173 = true := by
  decide +kernel
def t6172 : CertTree := (.branch false t17402 [(1,t17403),(2,t17404),(3,t17405),(5,t17406),(6,t17407)])
theorem t6172_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,0,3,4,5] [] [] t6172 = true := by
  dsimp only [t6172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17402_ok,t17403_ok,t17404_ok,t17405_ok,t17406_ok,t17407_ok]
  decide +kernel
def t6171 : CertTree := (.dual 10001 [(259,p 0x2a5292294814a39120c51a5922082),(689,p 0x2a5292294814a39120c51a58e1882),(259,p 0x2a5292294814a3911cc51a58e1882),(603,p 0x15294914a40f18c51638e1882),(1121,p 0x2a529229481638a1082)] [])
theorem t6171_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,5,3,4,0] [] [] t6171 = true := by
  decide +kernel
def t6170 : CertTree := (.dual 40 [(1,p 0x2a529229482a51cc28e52269a3082),(1,p 0x2a529229482a51cc28e52269a2882),(1,p 0x2a529229482a49cc24e52269a2882),(6,p 0x54a52438a1082),(12,p 0x5294)] [])
theorem t6170_ok : checkTreeNode 11 72 6 [2,0,0,0,1,5,0,3,4,0] [] [] t6170 = true := by
  decide +kernel
def t6169 : CertTree := (.dual 10005 [(556,p 0x2a529229482a99262883106962882),(1111,p 0x2a529229482668c628631058e1082),(2222,p 0xa5281084),(2222,p 0x5294)] [])
theorem t6169_ok : checkTreeNode 11 72 6 [2,0,0,5,1,0,0,3,4,0] [] [] t6169 = true := by
  decide +kernel
def t6168 : CertTree := (.branch false t17396 [(1,t17397),(3,t17398),(5,t17399),(6,t17400),(9,t17401)])
theorem t6168_ok : checkTreeNode 11 72 6 [2,0,5,0,1,0,0,3,4,0] [] [] t6168 = true := by
  dsimp only [t6168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17396_ok,t17397_ok,t17398_ok,t17399_ok,t17400_ok,t17401_ok]
  decide +kernel
def t6167 : CertTree := (.conflictDup 0 2 7 9)
theorem t6167_ok : checkTreeNode 11 72 6 [2,5,0,0,1,0,0,3,4,0] [] [] t6167 = true := by
  decide +kernel
def t6166 : CertTree := (.dual 30 [(1,p 0x54a524529055520c51e6962882),(2,p 0x54a52452905511cc51a5922082),(2,p 0x54a52452903cf18c51638e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t6166_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,0,3,4,0] [5] [] t6166 = true := by
  decide +kernel
def t1717 : CertTree := (.dual 30 [(1,p 0xa94a49555520c51e6962882),(2,p 0xa94a4955511cc51a5922082),(2,p 0xa94a4953cf18c51638e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t1717_ok : checkTreeNode 11 72 5 [2,0,0,0,1,0,0,0,3,0] [4] [] t1717 = true := by
  decide +kernel
def t1716 : CertTree := (.branch false t6173 [(1,t6174),(2,t6175),(3,t6176),(5,t6177),(6,t6178),(8,t6179)])
theorem t1716_ok : checkTreeNode 11 72 5 [2,0,0,0,1,0,0,3,0,4] [] [] t1716 = true := by
  dsimp only [t1716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6173_ok,t6174_ok,t6175_ok,t6176_ok,t6177_ok,t6178_ok,t6179_ok]
  decide +kernel
def t1715 : CertTree := (.branch false t6166 [(1,t6167),(2,t6168),(3,t6169),(5,t6170),(6,t6171),(9,t6172)])
theorem t1715_ok : checkTreeNode 11 72 5 [2,0,0,0,1,0,0,3,4,0] [] [] t1715 = true := by
  dsimp only [t1715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6166_ok,t6167_ok,t6168_ok,t6169_ok,t6170_ok,t6171_ok,t6172_ok]
  decide +kernel
end Pure11L72
