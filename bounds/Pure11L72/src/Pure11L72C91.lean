import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228624 : CertTree := (.conflictDup 2 6 6 10)
theorem t228624_ok : checkTreeNode 11 72 17 [1,8,14,11,2,4,16,3,7,5] [] [] t228624 = true := by
  decide +kernel
def t228623 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t228623_ok : checkTreeNode 11 72 17 [1,8,14,11,2,4,0,3,7,5] [16] [] t228623 = true := by
  decide +kernel
def t226107 : CertTree := (.branch false t228623 [(6,t228624)])
theorem t226107_ok : checkTreeNode 11 72 16 [1,8,14,11,2,4,0,3,7,5] [] [] t226107 = true := by
  dsimp only [t226107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228623_ok,t228624_ok]
  decide +kernel
def t220927 : CertTree := (.conflictDup 3 6 6 9)
theorem t220927_ok : checkTreeNode 11 72 15 [1,0,6,11,2,8,14,3,4,5] [] [] t220927 = true := by
  decide +kernel
def t220926 : CertTree := (.conflictDup 0 3 3 6)
theorem t220926_ok : checkTreeNode 11 72 15 [1,14,6,11,2,8,0,3,4,5] [] [] t220926 = true := by
  decide +kernel
def t220925 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t220925_ok : checkTreeNode 11 72 15 [1,0,6,11,2,8,0,3,4,5] [14] [] t220925 = true := by
  decide +kernel
def t220924 : CertTree := (.conflictDup 3 6 6 8)
theorem t220924_ok : checkTreeNode 11 72 15 [1,8,0,11,2,4,14,3,7,5] [] [] t220924 = true := by
  decide +kernel
def t220923 : CertTree := (.advance 7 10 t226107)
theorem t220923_ok : checkTreeNode 11 72 15 [1,8,14,11,2,4,0,3,7,5] [] [] t220923 = true := by
  dsimp only [t220923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226107_ok]
  decide +kernel
def t220922 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t220922_ok : checkTreeNode 11 72 15 [1,8,0,11,2,4,0,3,7,5] [14] [] t220922 = true := by
  decide +kernel
def t209038 : CertTree := (.branch false t220925 [(1,t220926),(6,t220927)])
theorem t209038_ok : checkTreeNode 11 72 14 [1,0,6,11,2,8,0,3,4,5] [] [] t209038 = true := by
  dsimp only [t209038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220925_ok,t220926_ok,t220927_ok]
  decide +kernel
def t209037 : CertTree := (.branch false t220922 [(2,t220923),(6,t220924)])
theorem t209037_ok : checkTreeNode 11 72 14 [1,8,0,11,2,4,0,3,7,5] [] [] t209037 = true := by
  dsimp only [t209037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220922_ok,t220923_ok,t220924_ok]
  decide +kernel
def t209036 : CertTree := (.conflictDup 0 3 5 8)
theorem t209036_ok : checkTreeNode 11 72 14 [1,8,11,0,2,4,13,3,7,5] [] [] t209036 = true := by
  decide +kernel
def t209035 : CertTree := (.conflictDup 3 5 7 10)
theorem t209035_ok : checkTreeNode 11 72 14 [1,8,11,13,2,4,0,3,7,5] [] [] t209035 = true := by
  decide +kernel
def t209034 : CertTree := (.dual 10 [(1,p 0x2a51cc20e51a2906),(5,p 0x2108)] [])
theorem t209034_ok : checkTreeNode 11 72 14 [1,8,11,0,2,4,0,3,7,5] [13] [] t209034 = true := by
  decide +kernel
def t209033 : CertTree := (.conflictDup 0 3 5 8)
theorem t209033_ok : checkTreeNode 11 72 14 [1,10,9,0,2,4,13,3,5,7] [] [] t209033 = true := by
  decide +kernel
def t209032 : CertTree := (.conflictDup 3 5 7 10)
theorem t209032_ok : checkTreeNode 11 72 14 [1,10,9,13,2,4,0,3,5,7] [] [] t209032 = true := by
  decide +kernel
def t209031 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t209031_ok : checkTreeNode 11 72 14 [1,10,9,0,2,4,0,3,5,7] [13] [] t209031 = true := by
  decide +kernel
def t209030 : CertTree := (.conflictDup 0 3 6 9)
theorem t209030_ok : checkTreeNode 11 72 14 [1,9,11,0,2,4,13,3,5,7] [] [] t209030 = true := by
  decide +kernel
def t209029 : CertTree := (.conflictDup 3 5 7 10)
theorem t209029_ok : checkTreeNode 11 72 14 [1,9,11,13,2,4,0,3,5,7] [] [] t209029 = true := by
  decide +kernel
def t209028 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t209028_ok : checkTreeNode 11 72 14 [1,9,11,0,2,4,0,3,5,7] [13] [] t209028 = true := by
  decide +kernel
def t186371 : CertTree := (.advance 3 5 t209038)
theorem t186371_ok : checkTreeNode 11 72 13 [1,0,6,11,2,8,0,3,4,5] [] [] t186371 = true := by
  dsimp only [t186371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209038_ok]
  decide +kernel
def t186370 : CertTree := (.conflictDup 4 6 6 8)
theorem t186370_ok : checkTreeNode 11 72 13 [1,5,0,8,2,12,11,3,4,9] [] [] t186370 = true := by
  decide +kernel
def t186369 : CertTree := (.conflictDup 1 5 6 10)
theorem t186369_ok : checkTreeNode 11 72 13 [1,5,12,8,2,0,11,3,4,9] [] [] t186369 = true := by
  decide +kernel
def t186368 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186368_ok : checkTreeNode 11 72 13 [1,5,0,8,2,0,11,3,4,9] [12] [] t186368 = true := by
  decide +kernel
def t186367 : CertTree := (.advance 3 5 t209037)
theorem t186367_ok : checkTreeNode 11 72 13 [1,8,0,11,2,4,0,3,7,5] [] [] t186367 = true := by
  dsimp only [t186367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209037_ok]
  decide +kernel
def t186366 : CertTree := (.branch false t209034 [(3,t209035),(6,t209036)])
theorem t186366_ok : checkTreeNode 11 72 13 [1,8,11,0,2,4,0,3,7,5] [] [] t186366 = true := by
  dsimp only [t186366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209034_ok,t209035_ok,t209036_ok]
  decide +kernel
def t186365 : CertTree := (.branch false t209031 [(3,t209032),(6,t209033)])
theorem t186365_ok : checkTreeNode 11 72 13 [1,10,9,0,2,4,0,3,5,7] [] [] t186365 = true := by
  dsimp only [t186365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209031_ok,t209032_ok,t209033_ok]
  decide +kernel
def t186364 : CertTree := (.branch false t209028 [(3,t209029),(6,t209030)])
theorem t186364_ok : checkTreeNode 11 72 13 [1,9,11,0,2,4,0,3,5,7] [] [] t186364 = true := by
  dsimp only [t186364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209028_ok,t209029_ok,t209030_ok]
  decide +kernel
def t155100 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t155100_ok : checkTreeNode 11 72 12 [1,0,6,0,2,8,11,3,4,5] [] [] t155100 = true := by
  decide +kernel
def t155099 : CertTree := (.advance 7 10 t186371)
theorem t155099_ok : checkTreeNode 11 72 12 [1,0,6,11,2,8,0,3,4,5] [] [] t155099 = true := by
  dsimp only [t155099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186371_ok]
  decide +kernel
def t155098 : CertTree := (.conflictDup 0 2 7 10)
theorem t155098_ok : checkTreeNode 11 72 12 [1,11,6,0,2,8,0,3,4,5] [] [] t155098 = true := by
  decide +kernel
def t155097 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t155097_ok : checkTreeNode 11 72 12 [1,0,6,0,2,8,0,3,4,5] [11] [] t155097 = true := by
  decide +kernel
def t155096 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t155096_ok : checkTreeNode 11 72 12 [1,5,0,0,2,8,11,3,4,9] [] [] t155096 = true := by
  decide +kernel
def t155095 : CertTree := (.conflictDup 3 5 8 10)
theorem t155095_ok : checkTreeNode 11 72 12 [1,5,0,11,2,8,0,3,4,9] [] [] t155095 = true := by
  decide +kernel
def t155094 : CertTree := (.conflictDup 1 3 7 10)
theorem t155094_ok : checkTreeNode 11 72 12 [1,5,11,0,2,8,0,3,4,9] [] [] t155094 = true := by
  decide +kernel
def t155093 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t155093_ok : checkTreeNode 11 72 12 [1,5,0,0,2,8,0,3,4,9] [11] [] t155093 = true := by
  decide +kernel
def t155092 : CertTree := (.branch false t186368 [(2,t186369),(5,t186370)])
theorem t155092_ok : checkTreeNode 11 72 12 [1,5,0,8,2,0,11,3,4,9] [] [] t155092 = true := by
  dsimp only [t155092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186368_ok,t186369_ok,t186370_ok]
  decide +kernel
def t155091 : CertTree := (.conflictDup 4 6 8 10)
theorem t155091_ok : checkTreeNode 11 72 12 [1,5,0,8,2,11,0,3,4,9] [] [] t155091 = true := by
  decide +kernel
def t155090 : CertTree := (.conflictDup 1 3 7 10)
theorem t155090_ok : checkTreeNode 11 72 12 [1,5,11,8,2,0,0,3,4,9] [] [] t155090 = true := by
  decide +kernel
def t155089 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t155089_ok : checkTreeNode 11 72 12 [1,5,0,8,2,0,0,3,4,9] [11] [] t155089 = true := by
  decide +kernel
def t155088 : CertTree := (.conflictDup 5 7 7 10)
theorem t155088_ok : checkTreeNode 11 72 12 [1,8,0,0,2,4,11,3,7,5] [] [] t155088 = true := by
  decide +kernel
def t155087 : CertTree := (.advance 8 10 t186367)
theorem t155087_ok : checkTreeNode 11 72 12 [1,8,0,11,2,4,0,3,7,5] [] [] t155087 = true := by
  dsimp only [t155087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186367_ok]
  decide +kernel
def t155086 : CertTree := (.advance 8 10 t186366)
theorem t155086_ok : checkTreeNode 11 72 12 [1,8,11,0,2,4,0,3,7,5] [] [] t155086 = true := by
  dsimp only [t155086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186366_ok]
  decide +kernel
def t155085 : CertTree := (.dual 16 [(1,p 0x1524e612728d34518828c2),(2,p 0x939c58e18c4),(1,p 0x1618c6),(1,p 0x18c6)] [])
theorem t155085_ok : checkTreeNode 11 72 12 [1,8,0,0,2,4,0,3,7,5] [11] [] t155085 = true := by
  decide +kernel
def t155084 : CertTree := (.conflictDup 5 7 8 10)
theorem t155084_ok : checkTreeNode 11 72 12 [1,7,9,0,2,4,11,3,10,5] [] [] t155084 = true := by
  decide +kernel
def t155083 : CertTree := (.conflictDup 3 5 7 9)
theorem t155083_ok : checkTreeNode 11 72 12 [1,7,9,11,2,4,0,3,10,5] [] [] t155083 = true := by
  decide +kernel
def t155082 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t155082_ok : checkTreeNode 11 72 12 [1,7,9,0,2,4,0,3,10,5] [11] [] t155082 = true := by
  decide +kernel
def t155081 : CertTree := (.advance 8 10 t186365)
theorem t155081_ok : checkTreeNode 11 72 12 [1,10,9,0,2,4,0,3,5,7] [] [] t155081 = true := by
  dsimp only [t155081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186365_ok]
  decide +kernel
def t155080 : CertTree := (.conflictDup 5 7 7 10)
theorem t155080_ok : checkTreeNode 11 72 12 [1,9,0,0,2,4,11,3,5,7] [] [] t155080 = true := by
  decide +kernel
def t155079 : CertTree := (.dual 20 [(1,p 0xa94730a39441c834518828c2),(6,p 0x739c18c6)] [])
theorem t155079_ok : checkTreeNode 11 72 12 [1,9,0,11,2,4,0,3,5,7] [] [] t155079 = true := by
  decide +kernel
def t155078 : CertTree := (.advance 8 10 t186364)
theorem t155078_ok : checkTreeNode 11 72 12 [1,9,11,0,2,4,0,3,5,7] [] [] t155078 = true := by
  dsimp only [t155078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186364_ok]
  decide +kernel
def t155077 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t155077_ok : checkTreeNode 11 72 12 [1,9,0,0,2,4,0,3,5,7] [11] [] t155077 = true := by
  decide +kernel
def t117547 : CertTree := (.branch false t155097 [(1,t155098),(3,t155099),(6,t155100)])
theorem t117547_ok : checkTreeNode 11 72 11 [1,0,6,0,2,8,0,3,4,5] [] [] t117547 = true := by
  dsimp only [t117547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155097_ok,t155098_ok,t155099_ok,t155100_ok]
  decide +kernel
def t117546 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t117546_ok : checkTreeNode 11 72 11 [1,5,0,0,2,9,10,3,4,8] [] [] t117546 = true := by
  decide +kernel
def t117545 : CertTree := (.conflictDup 3 5 8 10)
theorem t117545_ok : checkTreeNode 11 72 11 [1,5,0,10,2,9,0,3,4,8] [] [] t117545 = true := by
  decide +kernel
def t117544 : CertTree := (.conflictDup 1 3 7 10)
theorem t117544_ok : checkTreeNode 11 72 11 [1,5,10,0,2,9,0,3,4,8] [] [] t117544 = true := by
  decide +kernel
def t117543 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117543_ok : checkTreeNode 11 72 11 [1,5,0,0,2,9,0,3,4,8] [10] [] t117543 = true := by
  decide +kernel
def t117542 : CertTree := (.dual 2 [(1,p 0x34631418c6),(1,p 0x18c6)] [])
theorem t117542_ok : checkTreeNode 11 72 11 [1,5,0,9,2,0,10,3,4,8] [] [] t117542 = true := by
  decide +kernel
def t117541 : CertTree := (.conflictDup 4 6 8 10)
theorem t117541_ok : checkTreeNode 11 72 11 [1,5,0,9,2,10,0,3,4,8] [] [] t117541 = true := by
  decide +kernel
def t117540 : CertTree := (.conflictDup 1 3 7 10)
theorem t117540_ok : checkTreeNode 11 72 11 [1,5,10,9,2,0,0,3,4,8] [] [] t117540 = true := by
  decide +kernel
def t117539 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t117539_ok : checkTreeNode 11 72 11 [1,5,0,9,2,0,0,3,4,8] [10] [] t117539 = true := by
  decide +kernel
def t117538 : CertTree := (.branch false t155093 [(2,t155094),(3,t155095),(6,t155096)])
theorem t117538_ok : checkTreeNode 11 72 11 [1,5,0,0,2,8,0,3,4,9] [] [] t117538 = true := by
  dsimp only [t117538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155093_ok,t155094_ok,t155095_ok,t155096_ok]
  decide +kernel
def t117537 : CertTree := (.branch false t155089 [(2,t155090),(5,t155091),(6,t155092)])
theorem t117537_ok : checkTreeNode 11 72 11 [1,5,0,8,2,0,0,3,4,9] [] [] t117537 = true := by
  dsimp only [t117537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155089_ok,t155090_ok,t155091_ok,t155092_ok]
  decide +kernel
def t117536 : CertTree := (.branch false t155085 [(2,t155086),(3,t155087),(6,t155088)])
theorem t117536_ok : checkTreeNode 11 72 11 [1,8,0,0,2,4,0,3,7,5] [] [] t117536 = true := by
  dsimp only [t117536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155085_ok,t155086_ok,t155087_ok,t155088_ok]
  decide +kernel
def t117535 : CertTree := (.conflictDup 1 3 8 10)
theorem t117535_ok : checkTreeNode 11 72 11 [1,8,7,0,2,4,0,3,10,5] [] [] t117535 = true := by
  decide +kernel
def t117534 : CertTree := (.conflictDup 0 3 4 7)
theorem t117534_ok : checkTreeNode 11 72 11 [1,8,7,0,2,4,10,3,0,5] [] [] t117534 = true := by
  decide +kernel
def t117533 : CertTree := (.conflictDup 0 3 3 6)
theorem t117533_ok : checkTreeNode 11 72 11 [1,8,7,10,2,4,0,3,0,5] [] [] t117533 = true := by
  decide +kernel
def t117532 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t117532_ok : checkTreeNode 11 72 11 [1,8,7,0,2,4,0,3,0,5] [10] [] t117532 = true := by
  decide +kernel
def t117531 : CertTree := (.conflictDup 5 7 8 10)
theorem t117531_ok : checkTreeNode 11 72 11 [1,7,0,0,2,4,10,3,9,5] [] [] t117531 = true := by
  decide +kernel
def t117530 : CertTree := (.conflictDup 3 5 7 9)
theorem t117530_ok : checkTreeNode 11 72 11 [1,7,0,10,2,4,0,3,9,5] [] [] t117530 = true := by
  decide +kernel
def t117529 : CertTree := (.conflictDup 1 3 7 10)
theorem t117529_ok : checkTreeNode 11 72 11 [1,7,10,0,2,4,0,3,9,5] [] [] t117529 = true := by
  decide +kernel
def t117528 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117528_ok : checkTreeNode 11 72 11 [1,7,0,0,2,4,0,3,9,5] [10] [] t117528 = true := by
  decide +kernel
def t117527 : CertTree := (.conflictDup 3 6 8 10)
theorem t117527_ok : checkTreeNode 11 72 11 [1,7,0,9,2,4,0,3,10,5] [] [] t117527 = true := by
  decide +kernel
def t117526 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t117526_ok : checkTreeNode 11 72 11 [1,7,0,9,2,4,10,3,0,5] [] [] t117526 = true := by
  decide +kernel
def t117525 : CertTree := (.dual 8 [(1,p 0x54a4a0990730839439c8)] [])
theorem t117525_ok : checkTreeNode 11 72 11 [1,7,10,9,2,4,0,3,0,5] [] [] t117525 = true := by
  decide +kernel
def t117524 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t117524_ok : checkTreeNode 11 72 11 [1,7,0,9,2,4,0,3,0,5] [10] [] t117524 = true := by
  decide +kernel
def t117523 : CertTree := (.branch false t155082 [(3,t155083),(6,t155084)])
theorem t117523_ok : checkTreeNode 11 72 11 [1,7,9,0,2,4,0,3,10,5] [] [] t117523 = true := by
  dsimp only [t117523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155082_ok,t155083_ok,t155084_ok]
  decide +kernel
def t117522 : CertTree := (.conflictDup 0 3 5 8)
theorem t117522_ok : checkTreeNode 11 72 11 [1,7,9,0,2,4,10,3,0,5] [] [] t117522 = true := by
  decide +kernel
def t117521 : CertTree := (.conflictDup 1 3 3 6)
theorem t117521_ok : checkTreeNode 11 72 11 [1,7,9,10,2,4,0,3,0,5] [] [] t117521 = true := by
  decide +kernel
def t117520 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t117520_ok : checkTreeNode 11 72 11 [1,7,9,0,2,4,0,3,0,5] [10] [] t117520 = true := by
  decide +kernel
def t117519 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t117519_ok : checkTreeNode 11 72 11 [1,0,9,0,2,4,10,3,5,7] [] [] t117519 = true := by
  decide +kernel
def t117518 : CertTree := (.conflictDup 3 5 8 10)
theorem t117518_ok : checkTreeNode 11 72 11 [1,0,9,10,2,4,0,3,5,7] [] [] t117518 = true := by
  decide +kernel
def t117517 : CertTree := (.advance 0 2 t155081)
theorem t117517_ok : checkTreeNode 11 72 11 [1,10,9,0,2,4,0,3,5,7] [] [] t117517 = true := by
  dsimp only [t117517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155081_ok]
  decide +kernel
def t117516 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t117516_ok : checkTreeNode 11 72 11 [1,0,9,0,2,4,0,3,5,7] [10] [] t117516 = true := by
  decide +kernel
def t117515 : CertTree := (.branch false t155077 [(2,t155078),(3,t155079),(6,t155080)])
theorem t117515_ok : checkTreeNode 11 72 11 [1,9,0,0,2,4,0,3,5,7] [] [] t117515 = true := by
  dsimp only [t117515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155077_ok,t155078_ok,t155079_ok,t155080_ok]
  decide +kernel
def t79093 : CertTree := (.advance 4 6 t117547)
theorem t79093_ok : checkTreeNode 11 72 10 [1,0,6,0,2,8,0,3,4,5] [] [] t79093 = true := by
  dsimp only [t79093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117547_ok]
  decide +kernel
def t79092 : CertTree := (.conflictDup 6 8 8 10)
theorem t79092_ok : checkTreeNode 11 72 10 [1,5,0,0,2,0,9,3,4,8] [] [] t79092 = true := by
  decide +kernel
def t79091 : CertTree := (.branch false t117543 [(2,t117544),(3,t117545),(6,t117546)])
theorem t79091_ok : checkTreeNode 11 72 10 [1,5,0,0,2,9,0,3,4,8] [] [] t79091 = true := by
  dsimp only [t79091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117543_ok,t117544_ok,t117545_ok,t117546_ok]
  decide +kernel
def t79090 : CertTree := (.branch false t117539 [(2,t117540),(5,t117541),(6,t117542)])
theorem t79090_ok : checkTreeNode 11 72 10 [1,5,0,9,2,0,0,3,4,8] [] [] t79090 = true := by
  dsimp only [t79090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117539_ok,t117540_ok,t117541_ok,t117542_ok]
  decide +kernel
def t79089 : CertTree := (.conflictDup 0 3 7 10)
theorem t79089_ok : checkTreeNode 11 72 10 [1,5,9,0,2,0,0,3,4,8] [] [] t79089 = true := by
  decide +kernel
def t79088 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t79088_ok : checkTreeNode 11 72 10 [1,5,0,0,2,0,0,3,4,8] [9] [] t79088 = true := by
  decide +kernel
def t79087 : CertTree := (.advance 4 6 t117538)
theorem t79087_ok : checkTreeNode 11 72 10 [1,5,0,0,2,8,0,3,4,9] [] [] t79087 = true := by
  dsimp only [t79087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117538_ok]
  decide +kernel
def t79086 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t79086_ok : checkTreeNode 11 72 10 [1,5,0,0,2,8,9,3,4,0] [] [] t79086 = true := by
  decide +kernel
def t79085 : CertTree := (.dual 10 [(1,p 0xa94a48a520a92730839439c834518828c2),(6,p 0x5294)] [])
theorem t79085_ok : checkTreeNode 11 72 10 [1,5,0,9,2,8,0,3,4,0] [] [] t79085 = true := by
  decide +kernel
def t79084 : CertTree := (.dual 16 [(1,p 0xa94a48a520a92730939468c41852082902),(2,p 0x15294914a40939c2908),(1,p 0xa94a48a5202908),(3,p 0x5294)] [])
theorem t79084_ok : checkTreeNode 11 72 10 [1,5,9,0,2,8,0,3,4,0] [] [] t79084 = true := by
  decide +kernel
def t79083 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t79083_ok : checkTreeNode 11 72 10 [1,5,0,0,2,8,0,3,4,0] [9] [] t79083 = true := by
  decide +kernel
def t79082 : CertTree := (.advance 3 5 t117537)
theorem t79082_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,0,3,4,9] [] [] t79082 = true := by
  dsimp only [t79082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117537_ok]
  decide +kernel
def t79081 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c9314318834518828c2),(2,p 0x15294914a40d18c50e18c4),(1,p 0x54a524529034631418c6),(1,p 0xa52818c6),(2,p 0x5294)] [])
theorem t79081_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,9,3,4,0] [] [] t79081 = true := by
  decide +kernel
def t79080 : CertTree := (.dual 10 [(1,p 0xa94a48a520a92730839439c834518828c2),(6,p 0x5294)] [])
theorem t79080_ok : checkTreeNode 11 72 10 [1,5,0,8,2,9,0,3,4,0] [] [] t79080 = true := by
  decide +kernel
def t79079 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t79079_ok : checkTreeNode 11 72 10 [1,5,9,8,2,0,0,3,4,0] [] [] t79079 = true := by
  decide +kernel
def t79078 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t79078_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,0,3,4,0] [9] [] t79078 = true := by
  decide +kernel
def t79077 : CertTree := (.conflictDup 6 8 8 10)
theorem t79077_ok : checkTreeNode 11 72 10 [1,0,8,0,2,4,9,3,7,5] [] [] t79077 = true := by
  decide +kernel
def t79076 : CertTree := (.conflictDup 3 6 7 10)
theorem t79076_ok : checkTreeNode 11 72 10 [1,0,8,9,2,4,0,3,7,5] [] [] t79076 = true := by
  decide +kernel
def t79075 : CertTree := (.conflictDup 0 2 7 9)
theorem t79075_ok : checkTreeNode 11 72 10 [1,9,8,0,2,4,0,3,7,5] [] [] t79075 = true := by
  decide +kernel
def t79074 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t79074_ok : checkTreeNode 11 72 10 [1,0,8,0,2,4,0,3,7,5] [9] [] t79074 = true := by
  decide +kernel
def t79073 : CertTree := (.advance 7 9 t117536)
theorem t79073_ok : checkTreeNode 11 72 10 [1,8,0,0,2,4,0,3,7,5] [] [] t79073 = true := by
  dsimp only [t79073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117536_ok]
  decide +kernel
def t79072 : CertTree := (.conflictDup 5 7 8 10)
theorem t79072_ok : checkTreeNode 11 72 10 [1,0,7,0,2,4,9,3,8,5] [] [] t79072 = true := by
  decide +kernel
def t79071 : CertTree := (.conflictDup 2 4 7 10)
theorem t79071_ok : checkTreeNode 11 72 10 [1,0,7,9,2,4,0,3,8,5] [] [] t79071 = true := by
  decide +kernel
def t79070 : CertTree := (.conflictDup 1 3 7 10)
theorem t79070_ok : checkTreeNode 11 72 10 [1,9,7,0,2,4,0,3,8,5] [] [] t79070 = true := by
  decide +kernel
def t79069 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t79069_ok : checkTreeNode 11 72 10 [1,0,7,0,2,4,0,3,8,5] [9] [] t79069 = true := by
  decide +kernel
def t79068 : CertTree := (.branch false t117532 [(3,t117533),(6,t117534),(8,t117535)])
theorem t79068_ok : checkTreeNode 11 72 10 [1,8,7,0,2,4,0,3,0,5] [] [] t79068 = true := by
  dsimp only [t79068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117532_ok,t117533_ok,t117534_ok,t117535_ok]
  decide +kernel
def t79067 : CertTree := (.branch false t117528 [(2,t117529),(3,t117530),(6,t117531)])
theorem t79067_ok : checkTreeNode 11 72 10 [1,7,0,0,2,4,0,3,9,5] [] [] t79067 = true := by
  dsimp only [t79067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117528_ok,t117529_ok,t117530_ok,t117531_ok]
  decide +kernel
def t79066 : CertTree := (.dual 9998 [(333,p 0x54a4a0524e29261492913c618830c2),(1667,p 0xa94940d1c318818c2)] [])
theorem t79066_ok : checkTreeNode 11 72 10 [1,7,0,0,2,4,9,3,0,5] [] [] t79066 = true := by
  decide +kernel
def t79065 : CertTree := (.branch false t117524 [(2,t117525),(6,t117526),(8,t117527)])
theorem t79065_ok : checkTreeNode 11 72 10 [1,7,0,9,2,4,0,3,0,5] [] [] t79065 = true := by
  dsimp only [t79065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117524_ok,t117525_ok,t117526_ok,t117527_ok]
  decide +kernel
def t79064 : CertTree := (.branch false t117520 [(3,t117521),(6,t117522),(8,t117523)])
theorem t79064_ok : checkTreeNode 11 72 10 [1,7,9,0,2,4,0,3,0,5] [] [] t79064 = true := by
  dsimp only [t79064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117520_ok,t117521_ok,t117522_ok,t117523_ok]
  decide +kernel
def t79063 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t79063_ok : checkTreeNode 11 72 10 [1,7,0,0,2,4,0,3,0,5] [9] [] t79063 = true := by
  decide +kernel
def t79062 : CertTree := (.conflictDup 6 8 8 10)
theorem t79062_ok : checkTreeNode 11 72 10 [1,0,0,0,2,4,9,3,5,7] [] [] t79062 = true := by
  decide +kernel
def t79061 : CertTree := (.conflictDup 3 6 7 10)
theorem t79061_ok : checkTreeNode 11 72 10 [1,0,0,9,2,4,0,3,5,7] [] [] t79061 = true := by
  decide +kernel
def t79060 : CertTree := (.branch false t117516 [(1,t117517),(3,t117518),(6,t117519)])
theorem t79060_ok : checkTreeNode 11 72 10 [1,0,9,0,2,4,0,3,5,7] [] [] t79060 = true := by
  dsimp only [t79060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117516_ok,t117517_ok,t117518_ok,t117519_ok]
  decide +kernel
def t79059 : CertTree := (.advance 0 2 t117515)
theorem t79059_ok : checkTreeNode 11 72 10 [1,9,0,0,2,4,0,3,5,7] [] [] t79059 = true := by
  dsimp only [t79059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117515_ok]
  decide +kernel
def t79058 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t79058_ok : checkTreeNode 11 72 10 [1,0,0,0,2,4,0,3,5,7] [9] [] t79058 = true := by
  decide +kernel
def t79057 : CertTree := (.conflictDup 4 7 8 10)
theorem t79057_ok : checkTreeNode 11 72 10 [1,0,5,0,2,4,9,3,8,7] [] [] t79057 = true := by
  decide +kernel
def t79056 : CertTree := (.conflictDup 3 6 8 10)
theorem t79056_ok : checkTreeNode 11 72 10 [1,0,5,9,2,4,0,3,8,7] [] [] t79056 = true := by
  decide +kernel
def t79055 : CertTree := (.conflictDup 0 3 8 10)
theorem t79055_ok : checkTreeNode 11 72 10 [1,9,5,0,2,4,0,3,8,7] [] [] t79055 = true := by
  decide +kernel
def t79054 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t79054_ok : checkTreeNode 11 72 10 [1,0,5,0,2,4,0,3,8,7] [9] [] t79054 = true := by
  decide +kernel
def t45673 : CertTree := (.dual 10000 [(833,p 0x98e628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t45673_ok : checkTreeNode 11 72 9 [1,0,6,0,2,0,8,3,4,5] [] [] t45673 = true := by
  decide +kernel
def t45672 : CertTree := (.advance 8 10 t79093)
theorem t45672_ok : checkTreeNode 11 72 9 [1,0,6,0,2,8,0,3,4,5] [] [] t45672 = true := by
  dsimp only [t45672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79093_ok]
  decide +kernel
def t45671 : CertTree := (.dual 4 [(1,p 0x4cd18c50a1082),(1,p 0x3cd18c50a1082)] [])
theorem t45671_ok : checkTreeNode 11 72 9 [1,0,6,8,2,0,0,3,4,5] [] [] t45671 = true := by
  decide +kernel
def t45670 : CertTree := (.conflictDup 0 2 8 10)
theorem t45670_ok : checkTreeNode 11 72 9 [1,8,6,0,2,0,0,3,4,5] [] [] t45670 = true := by
  decide +kernel
def t45669 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t45669_ok : checkTreeNode 11 72 9 [1,0,6,0,2,0,0,3,4,5] [8] [] t45669 = true := by
  decide +kernel
def t45668 : CertTree := (.dual 10000 [(833,p 0x98e628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t45668_ok : checkTreeNode 11 72 9 [1,0,5,0,2,0,8,3,4,6] [] [] t45668 = true := by
  decide +kernel
def t45667 : CertTree := (.conflictDup 4 6 8 10)
theorem t45667_ok : checkTreeNode 11 72 9 [1,0,5,0,2,8,0,3,4,6] [] [] t45667 = true := by
  decide +kernel
def t45666 : CertTree := (.conflictDup 3 5 8 10)
theorem t45666_ok : checkTreeNode 11 72 9 [1,0,5,8,2,0,0,3,4,6] [] [] t45666 = true := by
  decide +kernel
def t45665 : CertTree := (.conflictDup 1 3 7 10)
theorem t45665_ok : checkTreeNode 11 72 9 [1,8,5,0,2,0,0,3,4,6] [] [] t45665 = true := by
  decide +kernel
def t45664 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t45664_ok : checkTreeNode 11 72 9 [1,0,5,0,2,0,0,3,4,6] [8] [] t45664 = true := by
  decide +kernel
def t45663 : CertTree := (.branch false t79088 [(2,t79089),(3,t79090),(5,t79091),(6,t79092)])
theorem t45663_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,0,3,4,8] [] [] t45663 = true := by
  dsimp only [t45663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79088_ok,t79089_ok,t79090_ok,t79091_ok,t79092_ok]
  decide +kernel
def t45662 : CertTree := (.dual 10002 [(149,p 0x15294914a40a51c992628f2c518828c2),(150,p 0x15294914a40a51c88e628d2c418820c2),(2537,p 0xa94a48a52078c628b1c318818c2),(1194,p 0xa5282908)] [])
theorem t45662_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,8,3,4,0] [] [] t45662 = true := by
  decide +kernel
def t45661 : CertTree := (.branch false t79083 [(2,t79084),(3,t79085),(6,t79086),(9,t79087)])
theorem t45661_ok : checkTreeNode 11 72 9 [1,5,0,0,2,8,0,3,4,0] [] [] t45661 = true := by
  dsimp only [t45661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79083_ok,t79084_ok,t79085_ok,t79086_ok,t79087_ok]
  decide +kernel
def t45660 : CertTree := (.branch false t79078 [(2,t79079),(5,t79080),(6,t79081),(9,t79082)])
theorem t45660_ok : checkTreeNode 11 72 9 [1,5,0,8,2,0,0,3,4,0] [] [] t45660 = true := by
  dsimp only [t45660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79078_ok,t79079_ok,t79080_ok,t79081_ok,t79082_ok]
  decide +kernel
def t45659 : CertTree := (.dual 10004 [(455,p 0x15294914a4154c931468c41852082902),(2727,p 0x15294914a4113463142908)] [])
theorem t45659_ok : checkTreeNode 11 72 9 [1,5,8,0,2,0,0,3,4,0] [] [] t45659 = true := by
  decide +kernel
def t45658 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t45658_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,0,3,4,0] [8] [] t45658 = true := by
  decide +kernel
def t45657 : CertTree := (.conflictDup 5 7 8 10)
theorem t45657_ok : checkTreeNode 11 72 9 [1,0,0,0,2,4,8,3,7,5] [] [] t45657 = true := by
  decide +kernel
def t45656 : CertTree := (.conflictDup 3 5 7 9)
theorem t45656_ok : checkTreeNode 11 72 9 [1,0,0,8,2,4,0,3,7,5] [] [] t45656 = true := by
  decide +kernel
def t45655 : CertTree := (.branch false t79074 [(1,t79075),(3,t79076),(6,t79077)])
theorem t45655_ok : checkTreeNode 11 72 9 [1,0,8,0,2,4,0,3,7,5] [] [] t45655 = true := by
  dsimp only [t45655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79074_ok,t79075_ok,t79076_ok,t79077_ok]
  decide +kernel
def t45654 : CertTree := (.advance 0 2 t79073)
theorem t45654_ok : checkTreeNode 11 72 9 [1,8,0,0,2,4,0,3,7,5] [] [] t45654 = true := by
  dsimp only [t45654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79073_ok]
  decide +kernel
def t45653 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t45653_ok : checkTreeNode 11 72 9 [1,0,0,0,2,4,0,3,7,5] [8] [] t45653 = true := by
  decide +kernel
def t45652 : CertTree := (.branch false t79069 [(1,t79070),(3,t79071),(6,t79072)])
theorem t45652_ok : checkTreeNode 11 72 9 [1,0,7,0,2,4,0,3,8,5] [] [] t45652 = true := by
  dsimp only [t45652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79069_ok,t79070_ok,t79071_ok,t79072_ok]
  decide +kernel
def t45651 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t45651_ok : checkTreeNode 11 72 9 [1,0,7,0,2,4,8,3,0,5] [] [] t45651 = true := by
  decide +kernel
def t45650 : CertTree := (.dual 10000 [(714,p 0x54a4a0a92730839441c81ce31a3082),(1072,p 0x2a52501ce70a1082),(357,p 0x52521ce70a1082)] [])
theorem t45650_ok : checkTreeNode 11 72 9 [1,0,7,8,2,4,0,3,0,5] [] [] t45650 = true := by
  decide +kernel
def t45649 : CertTree := (.advance 0 2 t79068)
theorem t45649_ok : checkTreeNode 11 72 9 [1,8,7,0,2,4,0,3,0,5] [] [] t45649 = true := by
  dsimp only [t45649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79068_ok]
  decide +kernel
def t45648 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t45648_ok : checkTreeNode 11 72 9 [1,0,7,0,2,4,0,3,0,5] [8] [] t45648 = true := by
  decide +kernel
def t45647 : CertTree := (.branch false t79063 [(2,t79064),(3,t79065),(6,t79066),(8,t79067)])
theorem t45647_ok : checkTreeNode 11 72 9 [1,7,0,0,2,4,0,3,0,5] [] [] t45647 = true := by
  dsimp only [t45647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79063_ok,t79064_ok,t79065_ok,t79066_ok,t79067_ok]
  decide +kernel
def t45646 : CertTree := (.branch false t79058 [(1,t79059),(2,t79060),(3,t79061),(6,t79062)])
theorem t45646_ok : checkTreeNode 11 72 9 [1,0,0,0,2,4,0,3,5,7] [] [] t45646 = true := by
  dsimp only [t45646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79058_ok,t79059_ok,t79060_ok,t79061_ok,t79062_ok]
  decide +kernel
def t45645 : CertTree := (.branch false t79054 [(1,t79055),(3,t79056),(6,t79057)])
theorem t45645_ok : checkTreeNode 11 72 9 [1,0,5,0,2,4,0,3,8,7] [] [] t45645 = true := by
  dsimp only [t45645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79054_ok,t79055_ok,t79056_ok,t79057_ok]
  decide +kernel
def t45644 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t45644_ok : checkTreeNode 11 72 9 [1,0,5,0,2,4,8,3,0,7] [] [] t45644 = true := by
  decide +kernel
def t45643 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t45643_ok : checkTreeNode 11 72 9 [1,0,5,8,2,4,0,3,0,7] [] [] t45643 = true := by
  decide +kernel
def t45642 : CertTree := (.dual 10005 [(667,p 0x54a4a0a94730a39488e41862083102),(3333,p 0x4a52)] [])
theorem t45642_ok : checkTreeNode 11 72 9 [1,8,5,0,2,4,0,3,0,7] [] [] t45642 = true := by
  decide +kernel
def t45641 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t45641_ok : checkTreeNode 11 72 9 [1,0,5,0,2,4,0,3,0,7] [8] [] t45641 = true := by
  decide +kernel
def t22590 : CertTree := (.branch false t45669 [(1,t45670),(3,t45671),(5,t45672),(6,t45673)])
theorem t22590_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,0,3,4,5] [] [] t22590 = true := by
  dsimp only [t22590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45669_ok,t45670_ok,t45671_ok,t45672_ok,t45673_ok]
  decide +kernel
def t22589 : CertTree := (.branch false t45664 [(1,t45665),(3,t45666),(5,t45667),(6,t45668)])
theorem t22589_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,0,3,4,6] [] [] t22589 = true := by
  dsimp only [t22589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45664_ok,t45665_ok,t45666_ok,t45667_ok,t45668_ok]
  decide +kernel
def t22588 : CertTree := (.branch false t45658 [(2,t45659),(3,t45660),(5,t45661),(6,t45662),(9,t45663)])
theorem t22588_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,0,3,4,0] [] [] t22588 = true := by
  dsimp only [t22588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45658_ok,t45659_ok,t45660_ok,t45661_ok,t45662_ok,t45663_ok]
  decide +kernel
def t22587 : CertTree := (.branch false t45653 [(1,t45654),(2,t45655),(3,t45656),(6,t45657)])
theorem t22587_ok : checkTreeNode 11 72 8 [1,0,0,0,2,4,0,3,7,5] [] [] t22587 = true := by
  dsimp only [t22587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45653_ok,t45654_ok,t45655_ok,t45656_ok,t45657_ok]
  decide +kernel
def t22586 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t22586_ok : checkTreeNode 11 72 8 [1,0,0,0,2,4,7,3,0,5] [] [] t22586 = true := by
  decide +kernel
def t22585 : CertTree := (.dual 10003 [(755,p 0xa94941528e612728839069a3082),(188,p 0xa92940739c38a1082),(755,p 0x5494a038a1082),(189,p 0x29290a1082)] [])
theorem t22585_ok : checkTreeNode 11 72 8 [1,0,0,7,2,4,0,3,0,5] [] [] t22585 = true := by
  decide +kernel
def t22584 : CertTree := (.branch false t45648 [(1,t45649),(3,t45650),(6,t45651),(8,t45652)])
theorem t22584_ok : checkTreeNode 11 72 8 [1,0,7,0,2,4,0,3,0,5] [] [] t22584 = true := by
  dsimp only [t22584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45648_ok,t45649_ok,t45650_ok,t45651_ok,t45652_ok]
  decide +kernel
def t22583 : CertTree := (.advance 0 2 t45647)
theorem t22583_ok : checkTreeNode 11 72 8 [1,7,0,0,2,4,0,3,0,5] [] [] t22583 = true := by
  dsimp only [t22583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45647_ok]
  decide +kernel
def t22582 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t22582_ok : checkTreeNode 11 72 8 [1,0,0,0,2,4,0,3,0,5] [7] [] t22582 = true := by
  decide +kernel
def t22581 : CertTree := (.advance 7 9 t45646)
theorem t22581_ok : checkTreeNode 11 72 8 [1,0,0,0,2,4,0,3,5,7] [] [] t22581 = true := by
  dsimp only [t22581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45646_ok]
  decide +kernel
def t22580 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e29461e6962882),(2,p 0x54a524529029471a5922082),(2,p 0x2a529229481638e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t22580_ok : checkTreeNode 11 72 8 [1,0,0,0,2,4,7,3,5,0] [] [] t22580 = true := by
  decide +kernel
def t22579 : CertTree := (.dual 10005 [(556,p 0x15294914a41528e614728739069a3082),(555,p 0xa94a48a52078e730739438e1882),(556,p 0x54a52452903c739838e1882),(3333,p 0x5294)] [])
theorem t22579_ok : checkTreeNode 11 72 8 [1,0,0,7,2,4,0,3,5,0] [] [] t22579 = true := by
  decide +kernel
def t22578 : CertTree := (.dual 9998 [(769,p 0x15294914a41528e614728f18831a3082),(1154,p 0x294a0a1082)] [])
theorem t22578_ok : checkTreeNode 11 72 8 [1,0,7,0,2,4,0,3,5,0] [] [] t22578 = true := by
  decide +kernel
def t22577 : CertTree := (.conflictDup 0 2 7 9)
theorem t22577_ok : checkTreeNode 11 72 8 [1,7,0,0,2,4,0,3,5,0] [] [] t22577 = true := by
  decide +kernel
def t22576 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc20e51e6962882),(2,p 0x2a529229482a41cc1ce51a5922082),(2,p 0x15294914a40f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t22576_ok : checkTreeNode 11 72 8 [1,0,0,0,2,4,0,3,5,0] [7] [] t22576 = true := by
  decide +kernel
def t22575 : CertTree := (.branch false t45641 [(1,t45642),(3,t45643),(6,t45644),(8,t45645)])
theorem t22575_ok : checkTreeNode 11 72 8 [1,0,5,0,2,4,0,3,0,7] [] [] t22575 = true := by
  dsimp only [t22575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45641_ok,t45642_ok,t45643_ok,t45644_ok,t45645_ok]
  decide +kernel
def t22574 : CertTree := (.dual 9998 [(769,p 0x15294914a41528e614728f18831a3082),(1154,p 0x294a0a1082)] [])
theorem t22574_ok : checkTreeNode 11 72 8 [1,0,5,0,2,4,0,3,7,0] [] [] t22574 = true := by
  decide +kernel
def t22573 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t22573_ok : checkTreeNode 11 72 8 [1,0,5,0,2,4,7,3,0,0] [] [] t22573 = true := by
  decide +kernel
def t22572 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t22572_ok : checkTreeNode 11 72 8 [1,0,5,7,2,4,0,3,0,0] [] [] t22572 = true := by
  decide +kernel
def t22571 : CertTree := (.dual 9996 [(714,p 0x1554a4a0a94730a39478e41862083102),(715,p 0xaaa4a50),(3571,p 0x5294)] [])
theorem t22571_ok : checkTreeNode 11 72 8 [1,7,5,0,2,4,0,3,0,0] [] [] t22571 = true := by
  decide +kernel
def t22570 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t22570_ok : checkTreeNode 11 72 8 [1,0,5,0,2,4,0,3,0,0] [7] [] t22570 = true := by
  decide +kernel
def t8651 : CertTree := (.conflictDup 6 8 8 10)
theorem t8651_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,6,3,4,5] [] [] t8651 = true := by
  decide +kernel
def t8650 : CertTree := (.dual 10001 [(625,p 0x2a49cc24e51a58e1882),(3438,p 0x1ce71638a1082),(312,p 0x739c38a1082),(3125,p 0x18c6)] [])
theorem t8650_ok : checkTreeNode 11 72 7 [1,0,0,0,2,6,0,3,4,5] [] [] t8650 = true := by
  decide +kernel
def t8649 : CertTree := (.dual 2 [(1,p 0x1134631448a1082)] [])
theorem t8649_ok : checkTreeNode 11 72 7 [1,0,0,6,2,0,0,3,4,5] [] [] t8649 = true := by
  decide +kernel
def t8648 : CertTree := (.advance 7 9 t22590)
theorem t8648_ok : checkTreeNode 11 72 7 [1,0,6,0,2,0,0,3,4,5] [] [] t8648 = true := by
  dsimp only [t8648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22590_ok]
  decide +kernel
def t8647 : CertTree := (.conflictDup 0 2 7 9)
theorem t8647_ok : checkTreeNode 11 72 7 [1,6,0,0,2,0,0,3,4,5] [] [] t8647 = true := by
  decide +kernel
def t8646 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t8646_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,0,3,4,5] [6] [] t8646 = true := by
  decide +kernel
def t8645 : CertTree := (.advance 7 9 t22589)
theorem t8645_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,0,3,4,6] [] [] t8645 = true := by
  dsimp only [t8645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22589_ok]
  decide +kernel
def t8644 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t8644_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,6,3,4,0] [] [] t8644 = true := by
  decide +kernel
def t8643 : CertTree := (.dual 20 [(2,p 0x15294914a41524e612728d1883162882),(1,p 0x1529490e1882),(10,p 0x5294)] [])
theorem t8643_ok : checkTreeNode 11 72 7 [1,0,5,0,2,6,0,3,4,0] [] [] t8643 = true := by
  decide +kernel
def t8642 : CertTree := (.dual 10000 [(833,p 0x15294914a4154c9314318818c3162882),(417,p 0x54a52452904cd18c50e1882),(417,p 0x54a52452903cd18c50e1882),(4166,p 0x5294)] [])
theorem t8642_ok : checkTreeNode 11 72 7 [1,0,5,6,2,0,0,3,4,0] [] [] t8642 = true := by
  decide +kernel
def t8641 : CertTree := (.conflictDup 0 2 7 9)
theorem t8641_ok : checkTreeNode 11 72 7 [1,6,5,0,2,0,0,3,4,0] [] [] t8641 = true := by
  decide +kernel
def t8640 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t8640_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,0,3,4,0] [6] [] t8640 = true := by
  decide +kernel
def t8639 : CertTree := (.advance 7 9 t22588)
theorem t8639_ok : checkTreeNode 11 72 7 [1,5,0,0,2,0,0,3,4,0] [] [] t8639 = true := by
  dsimp only [t8639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22588_ok]
  decide +kernel
def t8638 : CertTree := (.dual 10002 [(1667,p 0x1120c51658e1882),(1666,p 0x1638a1082)] [])
theorem t8638_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,4,3,6,5] [] [] t8638 = true := by
  decide +kernel
def t8637 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t8637_ok : checkTreeNode 11 72 7 [1,0,0,0,2,6,4,3,0,5] [] [] t8637 = true := by
  decide +kernel
def t8636 : CertTree := (.dual 10005 [(455,p 0xa94940a49c99262883105962882),(625,p 0xa94940a49c89062873105962882),(284,p 0xa94940949c38a1082),(397,p 0x1525280a1082)] [])
theorem t8636_ok : checkTreeNode 11 72 7 [1,0,0,6,2,0,4,3,0,5] [] [] t8636 = true := by
  decide +kernel
def t8635 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483122082)] [])
theorem t8635_ok : checkTreeNode 11 72 7 [1,0,6,0,2,0,4,3,0,5] [] [] t8635 = true := by
  decide +kernel
def t8634 : CertTree := (.conflictDup 0 2 6 8)
theorem t8634_ok : checkTreeNode 11 72 7 [1,6,0,0,2,0,4,3,0,5] [] [] t8634 = true := by
  decide +kernel
def t8633 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t8633_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,4,3,0,5] [6] [] t8633 = true := by
  decide +kernel
def t8632 : CertTree := (.branch false t22582 [(1,t22583),(2,t22584),(3,t22585),(6,t22586),(8,t22587)])
theorem t8632_ok : checkTreeNode 11 72 7 [1,0,0,0,2,4,0,3,0,5] [] [] t8632 = true := by
  dsimp only [t8632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22582_ok,t22583_ok,t22584_ok,t22585_ok,t22586_ok,t22587_ok]
  decide +kernel
def t8631 : CertTree := (.branch false t22576 [(1,t22577),(2,t22578),(3,t22579),(6,t22580),(9,t22581)])
theorem t8631_ok : checkTreeNode 11 72 7 [1,0,0,0,2,4,0,3,5,0] [] [] t8631 = true := by
  dsimp only [t8631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22576_ok,t22577_ok,t22578_ok,t22579_ok,t22580_ok,t22581_ok]
  decide +kernel
def t8630 : CertTree := (.branch false t22570 [(1,t22571),(3,t22572),(6,t22573),(8,t22574),(9,t22575)])
theorem t8630_ok : checkTreeNode 11 72 7 [1,0,5,0,2,4,0,3,0,0] [] [] t8630 = true := by
  dsimp only [t8630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22570_ok,t22571_ok,t22572_ok,t22573_ok,t22574_ok,t22575_ok]
  decide +kernel
def t2590 : CertTree := (.branch false t8646 [(1,t8647),(2,t8648),(3,t8649),(5,t8650),(6,t8651)])
theorem t2590_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,0,3,4,5] [] [] t2590 = true := by
  dsimp only [t2590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8646_ok,t8647_ok,t8648_ok,t8649_ok,t8650_ok,t8651_ok]
  decide +kernel
def t2589 : CertTree := (.dual 10002 [(153,p 0x2a5292294814a39528c5225962882),(229,p 0x2a5292294814a39320c51a58e1882),(1297,p 0x2a5292294814a38f1cc51658e1882),(993,p 0x54a524529018c61638a1082)] [])
theorem t2589_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,5,3,4,0] [] [] t2589 = true := by
  decide +kernel
def t2588 : CertTree := (.conflictDup 4 6 7 9)
theorem t2588_ok : checkTreeNode 11 72 6 [1,0,0,0,2,5,0,3,4,0] [] [] t2588 = true := by
  decide +kernel
def t2587 : CertTree := (.conflictDup 3 5 7 9)
theorem t2587_ok : checkTreeNode 11 72 6 [1,0,0,5,2,0,0,3,4,0] [] [] t2587 = true := by
  decide +kernel
def t2586 : CertTree := (.branch false t8640 [(1,t8641),(3,t8642),(5,t8643),(6,t8644),(9,t8645)])
theorem t2586_ok : checkTreeNode 11 72 6 [1,0,5,0,2,0,0,3,4,0] [] [] t2586 = true := by
  dsimp only [t2586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8640_ok,t8641_ok,t8642_ok,t8643_ok,t8644_ok,t8645_ok]
  decide +kernel
def t2585 : CertTree := (.advance 0 2 t8639)
theorem t2585_ok : checkTreeNode 11 72 6 [1,5,0,0,2,0,0,3,4,0] [] [] t2585 = true := by
  dsimp only [t2585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8639_ok]
  decide +kernel
def t2584 : CertTree := (.dual 30 [(1,p 0x54a524529055520c51e6962882),(2,p 0x54a52452905511cc51a5922082),(2,p 0x54a52452903cf18c51638e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t2584_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,0,3,4,0] [5] [] t2584 = true := by
  decide +kernel
def t2583 : CertTree := (.branch false t8633 [(1,t8634),(2,t8635),(3,t8636),(5,t8637),(8,t8638)])
theorem t2583_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,4,3,0,5] [] [] t2583 = true := by
  dsimp only [t2583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8633_ok,t8634_ok,t8635_ok,t8636_ok,t8637_ok,t8638_ok]
  decide +kernel
def t2582 : CertTree := (.dual 10002 [(153,p 0x2a5292294814a39528c5225962882),(229,p 0x2a5292294814a39320c51a58e1882),(1297,p 0x2a5292294814a38f1cc51658e1882),(993,p 0x54a524529018c61638a1082)] [])
theorem t2582_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,4,3,5,0] [] [] t2582 = true := by
  decide +kernel
def t2581 : CertTree := (.conflictDup 4 6 6 8)
theorem t2581_ok : checkTreeNode 11 72 6 [1,0,0,0,2,5,4,3,0,0] [] [] t2581 = true := by
  decide +kernel
def t2580 : CertTree := (.conflictDup 3 5 6 8)
theorem t2580_ok : checkTreeNode 11 72 6 [1,0,0,5,2,0,4,3,0,0] [] [] t2580 = true := by
  decide +kernel
def t2579 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t2579_ok : checkTreeNode 11 72 6 [1,0,5,0,2,0,4,3,0,0] [] [] t2579 = true := by
  decide +kernel
def t2578 : CertTree := (.dual 10003 [(268,p 0x2aa94940a49ca9262912c518828c2),(982,p 0x2aa94940a49c890628b2c418820c2),(179,p 0x2aa94940a49c88e628b24318818c2),(625,p 0x5494a42108),(3392,p 0x5294)] [])
theorem t2578_ok : checkTreeNode 11 72 6 [1,5,0,0,2,0,4,3,0,0] [] [] t2578 = true := by
  decide +kernel
def t2577 : CertTree := (.dual 30 [(1,p 0x555292814939520c51e6962882),(2,p 0x55529281493911cc51a5922082),(2,p 0x2aa94940f18c51638e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t2577_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,4,3,0,0] [5] [] t2577 = true := by
  decide +kernel
def t2576 : CertTree := (.advance 4 6 t8632)
theorem t2576_ok : checkTreeNode 11 72 6 [1,0,0,0,2,4,0,3,0,5] [] [] t2576 = true := by
  dsimp only [t2576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8632_ok]
  decide +kernel
def t2575 : CertTree := (.advance 4 6 t8631)
theorem t2575_ok : checkTreeNode 11 72 6 [1,0,0,0,2,4,0,3,5,0] [] [] t2575 = true := by
  dsimp only [t2575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8631_ok]
  decide +kernel
def t2574 : CertTree := (.dual 30 [(1,p 0x1554a4a0524e29261e6962882),(2,p 0xaaa525029271a5922082),(2,p 0x55529281638e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t2574_ok : checkTreeNode 11 72 6 [1,0,0,0,2,4,5,3,0,0] [] [] t2574 = true := by
  decide +kernel
def t2573 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614728839069a3082),(1429,p 0x154c94a038a1082),(4286,p 0x5294)] [])
theorem t2573_ok : checkTreeNode 11 72 6 [1,0,0,5,2,4,0,3,0,0] [] [] t2573 = true := by
  decide +kernel
def t2572 : CertTree := (.advance 4 6 t8630)
theorem t2572_ok : checkTreeNode 11 72 6 [1,0,5,0,2,4,0,3,0,0] [] [] t2572 = true := by
  dsimp only [t2572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8630_ok]
  decide +kernel
def t2571 : CertTree := (.conflictDup 0 2 4 6)
theorem t2571_ok : checkTreeNode 11 72 6 [1,5,0,0,2,4,0,3,0,0] [] [] t2571 = true := by
  decide +kernel
def t2570 : CertTree := (.dual 30 [(1,p 0x55529282a51cc20e51e6962882),(2,p 0x55529282a41cc1ce51a5922082),(2,p 0x2aa94940f1ce61638e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t2570_ok : checkTreeNode 11 72 6 [1,0,0,0,2,4,0,3,0,0] [5] [] t2570 = true := by
  decide +kernel
def t544 : CertTree := (.branch false t2584 [(1,t2585),(2,t2586),(3,t2587),(5,t2588),(6,t2589),(9,t2590)])
theorem t544_ok : checkTreeNode 11 72 5 [1,0,0,0,2,0,0,3,4,0] [] [] t544 = true := by
  dsimp only [t544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2584_ok,t2585_ok,t2586_ok,t2587_ok,t2588_ok,t2589_ok,t2590_ok]
  decide +kernel
def t543 : CertTree := (.branch false t2577 [(1,t2578),(2,t2579),(3,t2580),(5,t2581),(8,t2582),(9,t2583)])
theorem t543_ok : checkTreeNode 11 72 5 [1,0,0,0,2,0,4,3,0,0] [] [] t543 = true := by
  dsimp only [t543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2577_ok,t2578_ok,t2579_ok,t2580_ok,t2581_ok,t2582_ok,t2583_ok]
  decide +kernel
def t542 : CertTree := (.branch false t2570 [(1,t2571),(2,t2572),(3,t2573),(6,t2574),(8,t2575),(9,t2576)])
theorem t542_ok : checkTreeNode 11 72 5 [1,0,0,0,2,4,0,3,0,0] [] [] t542 = true := by
  dsimp only [t542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2570_ok,t2571_ok,t2572_ok,t2573_ok,t2574_ok,t2575_ok,t2576_ok]
  decide +kernel
end Pure11L72
