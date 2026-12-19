import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203434 : CertTree := (.conflictDup 4 7 7 10)
theorem t203434_ok : checkTreeNode 11 72 13 [5,9,1,0,2,6,11,12,4,3] [] [] t203434 = true := by
  decide +kernel
def t203433 : CertTree := (.conflictDup 0 2 3 5)
theorem t203433_ok : checkTreeNode 11 72 13 [5,9,1,12,2,6,11,0,4,3] [] [] t203433 = true := by
  decide +kernel
def t203432 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203432_ok : checkTreeNode 11 72 13 [5,9,1,0,2,6,11,0,4,3] [12] [] t203432 = true := by
  decide +kernel
def t177370 : CertTree := (.dual 10 [(2,p 0xd14830e1882),(1,p 0xa1082)] [])
theorem t177370_ok : checkTreeNode 11 72 12 [6,0,1,0,2,8,11,5,4,3] [] [] t177370 = true := by
  decide +kernel
def t177369 : CertTree := (.conflictDup 2 4 7 10)
theorem t177369_ok : checkTreeNode 11 72 12 [6,0,1,11,2,8,0,5,4,3] [] [] t177369 = true := by
  decide +kernel
def t177368 : CertTree := (.conflictDup 1 3 7 10)
theorem t177368_ok : checkTreeNode 11 72 12 [6,11,1,0,2,8,0,5,4,3] [] [] t177368 = true := by
  decide +kernel
def t177367 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t177367_ok : checkTreeNode 11 72 12 [6,0,1,0,2,8,0,5,4,3] [11] [] t177367 = true := by
  decide +kernel
def t177366 : CertTree := (.conflictDup 4 7 7 10)
theorem t177366_ok : checkTreeNode 11 72 12 [5,8,1,0,2,10,6,11,4,3] [] [] t177366 = true := by
  decide +kernel
def t177365 : CertTree := (.conflictDup 2 4 4 6)
theorem t177365_ok : checkTreeNode 11 72 12 [5,8,1,11,2,10,6,0,4,3] [] [] t177365 = true := by
  decide +kernel
def t177364 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t177364_ok : checkTreeNode 11 72 12 [5,8,1,0,2,10,6,0,4,3] [11] [] t177364 = true := by
  decide +kernel
def t177363 : CertTree := (.conflictDup 0 3 7 9)
theorem t177363_ok : checkTreeNode 11 72 12 [5,9,1,0,2,6,0,11,4,3] [] [] t177363 = true := by
  decide +kernel
def t177362 : CertTree := (.branch false t203432 [(3,t203433),(7,t203434)])
theorem t177362_ok : checkTreeNode 11 72 12 [5,9,1,0,2,6,11,0,4,3] [] [] t177362 = true := by
  dsimp only [t177362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203432_ok,t203433_ok,t203434_ok]
  decide +kernel
def t177361 : CertTree := (.conflictDup 0 2 2 5)
theorem t177361_ok : checkTreeNode 11 72 12 [5,9,1,11,2,6,0,0,4,3] [] [] t177361 = true := by
  decide +kernel
def t177360 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t177360_ok : checkTreeNode 11 72 12 [5,9,1,0,2,6,0,0,4,3] [11] [] t177360 = true := by
  decide +kernel
def t143045 : CertTree := (.branch false t177367 [(1,t177368),(3,t177369),(6,t177370)])
theorem t143045_ok : checkTreeNode 11 72 11 [6,0,1,0,2,8,0,5,4,3] [] [] t143045 = true := by
  dsimp only [t143045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177367_ok,t177368_ok,t177369_ok,t177370_ok]
  decide +kernel
def t143044 : CertTree := (.conflictDup 0 2 7 9)
theorem t143044_ok : checkTreeNode 11 72 11 [6,8,1,0,2,0,5,10,4,3] [] [] t143044 = true := by
  decide +kernel
def t143043 : CertTree := (.conflictDup 0 3 5 7)
theorem t143043_ok : checkTreeNode 11 72 11 [6,8,1,0,2,10,5,0,4,3] [] [] t143043 = true := by
  decide +kernel
def t143042 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t143042_ok : checkTreeNode 11 72 11 [6,8,1,10,2,0,5,0,4,3] [] [] t143042 = true := by
  decide +kernel
def t143041 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143041_ok : checkTreeNode 11 72 11 [6,8,1,0,2,0,5,0,4,3] [10] [] t143041 = true := by
  decide +kernel
def t143040 : CertTree := (.conflictDup 0 3 7 9)
theorem t143040_ok : checkTreeNode 11 72 11 [5,8,1,0,2,0,6,10,4,3] [] [] t143040 = true := by
  decide +kernel
def t143039 : CertTree := (.branch false t177364 [(3,t177365),(7,t177366)])
theorem t143039_ok : checkTreeNode 11 72 11 [5,8,1,0,2,10,6,0,4,3] [] [] t143039 = true := by
  dsimp only [t143039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177364_ok,t177365_ok,t177366_ok]
  decide +kernel
def t143038 : CertTree := (.conflictDup 0 2 2 5)
theorem t143038_ok : checkTreeNode 11 72 11 [5,8,1,10,2,0,6,0,4,3] [] [] t143038 = true := by
  decide +kernel
def t143037 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143037_ok : checkTreeNode 11 72 11 [5,8,1,0,2,0,6,0,4,3] [10] [] t143037 = true := by
  decide +kernel
def t143036 : CertTree := (.conflictDup 5 7 7 10)
theorem t143036_ok : checkTreeNode 11 72 11 [5,0,1,0,2,6,10,9,4,3] [] [] t143036 = true := by
  decide +kernel
def t143035 : CertTree := (.conflictDup 2 5 7 9)
theorem t143035_ok : checkTreeNode 11 72 11 [5,0,1,10,2,6,0,9,4,3] [] [] t143035 = true := by
  decide +kernel
def t143034 : CertTree := (.conflictDup 0 3 7 10)
theorem t143034_ok : checkTreeNode 11 72 11 [5,10,1,0,2,6,0,9,4,3] [] [] t143034 = true := by
  decide +kernel
def t143033 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143033_ok : checkTreeNode 11 72 11 [5,0,1,0,2,6,0,9,4,3] [10] [] t143033 = true := by
  decide +kernel
def t143032 : CertTree := (.conflictDup 4 7 7 10)
theorem t143032_ok : checkTreeNode 11 72 11 [5,0,1,0,2,6,9,10,4,3] [] [] t143032 = true := by
  decide +kernel
def t143031 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t143031_ok : checkTreeNode 11 72 11 [5,0,1,10,2,6,9,0,4,3] [] [] t143031 = true := by
  decide +kernel
def t143030 : CertTree := (.conflictDup 0 2 5 7)
theorem t143030_ok : checkTreeNode 11 72 11 [5,10,1,0,2,6,9,0,4,3] [] [] t143030 = true := by
  decide +kernel
def t143029 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143029_ok : checkTreeNode 11 72 11 [5,0,1,0,2,6,9,0,4,3] [10] [] t143029 = true := by
  decide +kernel
def t143028 : CertTree := (.branch false t177360 [(3,t177361),(6,t177362),(7,t177363)])
theorem t143028_ok : checkTreeNode 11 72 11 [5,9,1,0,2,6,0,0,4,3] [] [] t143028 = true := by
  dsimp only [t143028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177360_ok,t177361_ok,t177362_ok,t177363_ok]
  decide +kernel
def t143027 : CertTree := (.dual 4 [(1,p 0xf1cc5162906)] [])
theorem t143027_ok : checkTreeNode 11 72 11 [5,7,1,0,2,0,4,10,6,3] [] [] t143027 = true := by
  decide +kernel
def t143026 : CertTree := (.conflictDup 0 2 4 6)
theorem t143026_ok : checkTreeNode 11 72 11 [5,7,1,0,2,10,4,0,6,3] [] [] t143026 = true := by
  decide +kernel
def t143025 : CertTree := (.conflictDup 0 2 3 5)
theorem t143025_ok : checkTreeNode 11 72 11 [5,7,1,10,2,0,4,0,6,3] [] [] t143025 = true := by
  decide +kernel
def t143024 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143024_ok : checkTreeNode 11 72 11 [5,7,1,0,2,0,4,0,6,3] [10] [] t143024 = true := by
  decide +kernel
def t103596 : CertTree := (.conflictDup 4 7 7 9)
theorem t103596_ok : checkTreeNode 11 72 10 [3,0,1,0,4,2,9,8,7,5] [] [] t103596 = true := by
  decide +kernel
def t103595 : CertTree := (.conflictDup 3 6 7 9)
theorem t103595_ok : checkTreeNode 11 72 10 [3,0,1,9,4,2,0,8,7,5] [] [] t103595 = true := by
  decide +kernel
def t103594 : CertTree := (.conflictDup 0 2 8 10)
theorem t103594_ok : checkTreeNode 11 72 10 [3,9,1,0,4,2,0,8,7,5] [] [] t103594 = true := by
  decide +kernel
def t103593 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103593_ok : checkTreeNode 11 72 10 [3,0,1,0,4,2,0,8,7,5] [9] [] t103593 = true := by
  decide +kernel
def t103592 : CertTree := (.advance 4 6 t143045)
theorem t103592_ok : checkTreeNode 11 72 10 [6,0,1,0,2,8,0,5,4,3] [] [] t103592 = true := by
  dsimp only [t103592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143045_ok]
  decide +kernel
def t103591 : CertTree := (.branch false t143041 [(3,t143042),(5,t143043),(7,t143044)])
theorem t103591_ok : checkTreeNode 11 72 10 [6,8,1,0,2,0,5,0,4,3] [] [] t103591 = true := by
  dsimp only [t103591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143041_ok,t143042_ok,t143043_ok,t143044_ok]
  decide +kernel
def t103590 : CertTree := (.conflictDup 4 7 7 10)
theorem t103590_ok : checkTreeNode 11 72 10 [5,0,1,0,2,8,6,9,4,3] [] [] t103590 = true := by
  decide +kernel
def t103589 : CertTree := (.conflictDup 2 4 4 6)
theorem t103589_ok : checkTreeNode 11 72 10 [5,0,1,9,2,8,6,0,4,3] [] [] t103589 = true := by
  decide +kernel
def t103588 : CertTree := (.conflictDup 0 2 5 7)
theorem t103588_ok : checkTreeNode 11 72 10 [5,9,1,0,2,8,6,0,4,3] [] [] t103588 = true := by
  decide +kernel
def t103587 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103587_ok : checkTreeNode 11 72 10 [5,0,1,0,2,8,6,0,4,3] [9] [] t103587 = true := by
  decide +kernel
def t103586 : CertTree := (.branch false t143037 [(3,t143038),(5,t143039),(7,t143040)])
theorem t103586_ok : checkTreeNode 11 72 10 [5,8,1,0,2,0,6,0,4,3] [] [] t103586 = true := by
  dsimp only [t103586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143037_ok,t143038_ok,t143039_ok,t143040_ok]
  decide +kernel
def t103585 : CertTree := (.branch false t143033 [(1,t143034),(3,t143035),(6,t143036)])
theorem t103585_ok : checkTreeNode 11 72 10 [5,0,1,0,2,6,0,9,4,3] [] [] t103585 = true := by
  dsimp only [t103585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143033_ok,t143034_ok,t143035_ok,t143036_ok]
  decide +kernel
def t103584 : CertTree := (.branch false t143029 [(1,t143030),(3,t143031),(7,t143032)])
theorem t103584_ok : checkTreeNode 11 72 10 [5,0,1,0,2,6,9,0,4,3] [] [] t103584 = true := by
  dsimp only [t103584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143029_ok,t143030_ok,t143031_ok,t143032_ok]
  decide +kernel
def t103583 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t103583_ok : checkTreeNode 11 72 10 [5,0,1,9,2,6,0,0,4,3] [] [] t103583 = true := by
  decide +kernel
def t103582 : CertTree := (.advance 1 3 t143028)
theorem t103582_ok : checkTreeNode 11 72 10 [5,9,1,0,2,6,0,0,4,3] [] [] t103582 = true := by
  dsimp only [t103582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143028_ok]
  decide +kernel
def t103581 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103581_ok : checkTreeNode 11 72 10 [5,0,1,0,2,6,0,0,4,3] [9] [] t103581 = true := by
  decide +kernel
def t103580 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t103580_ok : checkTreeNode 11 72 10 [5,0,1,0,2,6,9,4,7,3] [] [] t103580 = true := by
  decide +kernel
def t103579 : CertTree := (.conflictDup 2 4 8 10)
theorem t103579_ok : checkTreeNode 11 72 10 [5,0,1,9,2,6,0,4,7,3] [] [] t103579 = true := by
  decide +kernel
def t103578 : CertTree := (.conflictDup 1 3 8 10)
theorem t103578_ok : checkTreeNode 11 72 10 [5,9,1,0,2,6,0,4,7,3] [] [] t103578 = true := by
  decide +kernel
def t103577 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103577_ok : checkTreeNode 11 72 10 [5,0,1,0,2,6,0,4,7,3] [9] [] t103577 = true := by
  decide +kernel
def t103576 : CertTree := (.conflictDup 0 3 8 10)
theorem t103576_ok : checkTreeNode 11 72 10 [5,6,1,0,2,8,0,4,9,3] [] [] t103576 = true := by
  decide +kernel
def t103575 : CertTree := (.dual 10001 [(588,p 0x15292814938949868c41852082102),(1177,p 0x2a52502527162906)] [])
theorem t103575_ok : checkTreeNode 11 72 10 [5,6,1,0,2,8,9,4,0,3] [] [] t103575 = true := by
  decide +kernel
def t103574 : CertTree := (.conflictDup 2 4 4 6)
theorem t103574_ok : checkTreeNode 11 72 10 [5,6,1,9,2,8,0,4,0,3] [] [] t103574 = true := by
  decide +kernel
def t103573 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t103573_ok : checkTreeNode 11 72 10 [5,6,1,0,2,8,0,4,0,3] [9] [] t103573 = true := by
  decide +kernel
def t103572 : CertTree := (.branch false t143024 [(3,t143025),(5,t143026),(7,t143027)])
theorem t103572_ok : checkTreeNode 11 72 10 [5,7,1,0,2,0,4,0,6,3] [] [] t103572 = true := by
  dsimp only [t103572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143024_ok,t143025_ok,t143026_ok,t143027_ok]
  decide +kernel
def t64462 : CertTree := (.branch false t103593 [(1,t103594),(3,t103595),(6,t103596)])
theorem t64462_ok : checkTreeNode 11 72 9 [3,0,1,0,4,2,0,8,7,5] [] [] t64462 = true := by
  dsimp only [t64462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103593_ok,t103594_ok,t103595_ok,t103596_ok]
  decide +kernel
def t64461 : CertTree := (.dual 9999 [(667,p 0x2a520e290614828f1c831a2882),(166,p 0x2a520e290614828d1883161882),(1500,p 0x1884)] [])
theorem t64461_ok : checkTreeNode 11 72 9 [3,0,1,0,4,2,8,0,7,5] [] [] t64461 = true := by
  decide +kernel
def t64460 : CertTree := (.conflictDup 3 5 8 10)
theorem t64460_ok : checkTreeNode 11 72 9 [3,0,1,8,4,2,0,0,7,5] [] [] t64460 = true := by
  decide +kernel
def t64459 : CertTree := (.conflictDup 0 3 8 10)
theorem t64459_ok : checkTreeNode 11 72 9 [3,8,1,0,4,2,0,0,7,5] [] [] t64459 = true := by
  decide +kernel
def t64458 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64458_ok : checkTreeNode 11 72 9 [3,0,1,0,4,2,0,0,7,5] [8] [] t64458 = true := by
  decide +kernel
def t64457 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64457_ok : checkTreeNode 11 72 9 [6,0,1,0,2,0,8,5,4,3] [] [] t64457 = true := by
  decide +kernel
def t64456 : CertTree := (.advance 7 9 t103592)
theorem t64456_ok : checkTreeNode 11 72 9 [6,0,1,0,2,8,0,5,4,3] [] [] t64456 = true := by
  dsimp only [t64456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103592_ok]
  decide +kernel
def t64455 : CertTree := (.conflictDup 2 4 7 9)
theorem t64455_ok : checkTreeNode 11 72 9 [6,0,1,8,2,0,0,5,4,3] [] [] t64455 = true := by
  decide +kernel
def t64454 : CertTree := (.conflictDup 1 3 7 9)
theorem t64454_ok : checkTreeNode 11 72 9 [6,8,1,0,2,0,0,5,4,3] [] [] t64454 = true := by
  decide +kernel
def t64453 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t64453_ok : checkTreeNode 11 72 9 [6,0,1,0,2,0,0,5,4,3] [8] [] t64453 = true := by
  decide +kernel
def t64452 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64452_ok : checkTreeNode 11 72 9 [6,0,1,0,2,0,5,8,4,3] [] [] t64452 = true := by
  decide +kernel
def t64451 : CertTree := (.dual 9999 [(667,p 0x2a520e290614828f1c831a2882),(166,p 0x2a520e290614828d1883161882),(1500,p 0x1884)] [])
theorem t64451_ok : checkTreeNode 11 72 9 [6,0,1,0,2,8,5,0,4,3] [] [] t64451 = true := by
  decide +kernel
def t64450 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t64450_ok : checkTreeNode 11 72 9 [6,0,1,8,2,0,5,0,4,3] [] [] t64450 = true := by
  decide +kernel
def t64449 : CertTree := (.advance 1 3 t103591)
theorem t64449_ok : checkTreeNode 11 72 9 [6,8,1,0,2,0,5,0,4,3] [] [] t64449 = true := by
  dsimp only [t64449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103591_ok]
  decide +kernel
def t64448 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64448_ok : checkTreeNode 11 72 9 [6,0,1,0,2,0,5,0,4,3] [8] [] t64448 = true := by
  decide +kernel
def t64447 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64447_ok : checkTreeNode 11 72 9 [5,0,1,0,2,0,8,6,4,3] [] [] t64447 = true := by
  decide +kernel
def t64446 : CertTree := (.conflictDup 4 6 7 9)
theorem t64446_ok : checkTreeNode 11 72 9 [5,0,1,0,2,8,0,6,4,3] [] [] t64446 = true := by
  decide +kernel
def t64445 : CertTree := (.conflictDup 3 5 7 9)
theorem t64445_ok : checkTreeNode 11 72 9 [5,0,1,8,2,0,0,6,4,3] [] [] t64445 = true := by
  decide +kernel
def t64444 : CertTree := (.conflictDup 0 2 7 10)
theorem t64444_ok : checkTreeNode 11 72 9 [5,8,1,0,2,0,0,6,4,3] [] [] t64444 = true := by
  decide +kernel
def t64443 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t64443_ok : checkTreeNode 11 72 9 [5,0,1,0,2,0,0,6,4,3] [8] [] t64443 = true := by
  decide +kernel
def t64442 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64442_ok : checkTreeNode 11 72 9 [5,0,1,0,2,0,6,8,4,3] [] [] t64442 = true := by
  decide +kernel
def t64441 : CertTree := (.branch false t103587 [(1,t103588),(3,t103589),(7,t103590)])
theorem t64441_ok : checkTreeNode 11 72 9 [5,0,1,0,2,8,6,0,4,3] [] [] t64441 = true := by
  dsimp only [t64441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103587_ok,t103588_ok,t103589_ok,t103590_ok]
  decide +kernel
def t64440 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t64440_ok : checkTreeNode 11 72 9 [5,0,1,8,2,0,6,0,4,3] [] [] t64440 = true := by
  decide +kernel
def t64439 : CertTree := (.advance 1 3 t103586)
theorem t64439_ok : checkTreeNode 11 72 9 [5,8,1,0,2,0,6,0,4,3] [] [] t64439 = true := by
  dsimp only [t64439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103586_ok]
  decide +kernel
def t64438 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64438_ok : checkTreeNode 11 72 9 [5,0,1,0,2,0,6,0,4,3] [8] [] t64438 = true := by
  decide +kernel
def t64437 : CertTree := (.branch false t103581 [(1,t103582),(3,t103583),(6,t103584),(7,t103585)])
theorem t64437_ok : checkTreeNode 11 72 9 [5,0,1,0,2,6,0,0,4,3] [] [] t64437 = true := by
  dsimp only [t64437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103581_ok,t103582_ok,t103583_ok,t103584_ok,t103585_ok]
  decide +kernel
def t64436 : CertTree := (.branch false t103577 [(1,t103578),(3,t103579),(6,t103580)])
theorem t64436_ok : checkTreeNode 11 72 9 [5,0,1,0,2,6,0,4,7,3] [] [] t64436 = true := by
  dsimp only [t64436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103577_ok,t103578_ok,t103579_ok,t103580_ok]
  decide +kernel
def t64435 : CertTree := (.conflictDup 0 2 8 10)
theorem t64435_ok : checkTreeNode 11 72 9 [5,6,1,0,2,0,0,4,8,3] [] [] t64435 = true := by
  decide +kernel
def t64434 : CertTree := (.conflictDup 0 3 6 8)
theorem t64434_ok : checkTreeNode 11 72 9 [5,6,1,0,2,0,8,4,0,3] [] [] t64434 = true := by
  decide +kernel
def t64433 : CertTree := (.branch false t103573 [(3,t103574),(6,t103575),(8,t103576)])
theorem t64433_ok : checkTreeNode 11 72 9 [5,6,1,0,2,8,0,4,0,3] [] [] t64433 = true := by
  dsimp only [t64433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103573_ok,t103574_ok,t103575_ok,t103576_ok]
  decide +kernel
def t64432 : CertTree := (.conflictDup 0 2 2 5)
theorem t64432_ok : checkTreeNode 11 72 9 [5,6,1,8,2,0,0,4,0,3] [] [] t64432 = true := by
  decide +kernel
def t64431 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t64431_ok : checkTreeNode 11 72 9 [5,6,1,0,2,0,0,4,0,3] [8] [] t64431 = true := by
  decide +kernel
def t64430 : CertTree := (.advance 8 10 t103572)
theorem t64430_ok : checkTreeNode 11 72 9 [5,7,1,0,2,0,4,0,6,3] [] [] t64430 = true := by
  dsimp only [t64430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103572_ok]
  decide +kernel
def t64429 : CertTree := (.conflictDup 0 2 8 10)
theorem t64429_ok : checkTreeNode 11 72 9 [5,6,1,0,2,0,4,0,8,3] [] [] t64429 = true := by
  decide +kernel
def t64428 : CertTree := (.conflictDup 0 3 6 8)
theorem t64428_ok : checkTreeNode 11 72 9 [5,6,1,0,2,0,4,8,0,3] [] [] t64428 = true := by
  decide +kernel
def t64427 : CertTree := (.conflictDup 0 3 5 7)
theorem t64427_ok : checkTreeNode 11 72 9 [5,6,1,0,2,8,4,0,0,3] [] [] t64427 = true := by
  decide +kernel
def t64426 : CertTree := (.conflictDup 0 2 2 5)
theorem t64426_ok : checkTreeNode 11 72 9 [5,6,1,8,2,0,4,0,0,3] [] [] t64426 = true := by
  decide +kernel
def t64425 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t64425_ok : checkTreeNode 11 72 9 [5,6,1,0,2,0,4,0,0,3] [8] [] t64425 = true := by
  decide +kernel
def t33476 : CertTree := (.branch false t64458 [(1,t64459),(3,t64460),(6,t64461),(7,t64462)])
theorem t33476_ok : checkTreeNode 11 72 8 [3,0,1,0,4,2,0,0,7,5] [] [] t33476 = true := by
  dsimp only [t33476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64458_ok,t64459_ok,t64460_ok,t64461_ok,t64462_ok]
  decide +kernel
def t33475 : CertTree := (.dual 9998 [(714,p 0xa94941528e614728f1c831a3082),(1429,p 0x94a41884)] [])
theorem t33475_ok : checkTreeNode 11 72 8 [3,0,1,0,4,2,0,7,0,5] [] [] t33475 = true := by
  decide +kernel
def t33474 : CertTree := (.dual 10000 [(714,p 0xaaa520e290614828f1c831a3082),(715,p 0x1525080e1882)] [])
theorem t33474_ok : checkTreeNode 11 72 8 [3,0,1,0,4,2,7,0,0,5] [] [] t33474 = true := by
  decide +kernel
def t33473 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33473_ok : checkTreeNode 11 72 8 [3,0,1,7,4,2,0,0,0,5] [] [] t33473 = true := by
  decide +kernel
def t33472 : CertTree := (.dual 11 [(1,p 0xaaa990730839468c41862082902),(3,p 0xaa239ce)] [])
theorem t33472_ok : checkTreeNode 11 72 8 [3,7,1,0,4,2,0,0,0,5] [] [] t33472 = true := by
  decide +kernel
def t33471 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33471_ok : checkTreeNode 11 72 8 [3,0,1,0,4,2,0,0,0,5] [7] [] t33471 = true := by
  decide +kernel
def t33470 : CertTree := (.branch false t64453 [(1,t64454),(3,t64455),(5,t64456),(6,t64457)])
theorem t33470_ok : checkTreeNode 11 72 8 [6,0,1,0,2,0,0,5,4,3] [] [] t33470 = true := by
  dsimp only [t33470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64453_ok,t64454_ok,t64455_ok,t64456_ok,t64457_ok]
  decide +kernel
def t33469 : CertTree := (.branch false t64448 [(1,t64449),(3,t64450),(5,t64451),(7,t64452)])
theorem t33469_ok : checkTreeNode 11 72 8 [6,0,1,0,2,0,5,0,4,3] [] [] t33469 = true := by
  dsimp only [t33469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64448_ok,t64449_ok,t64450_ok,t64451_ok,t64452_ok]
  decide +kernel
def t33468 : CertTree := (.branch false t64443 [(1,t64444),(3,t64445),(5,t64446),(6,t64447)])
theorem t33468_ok : checkTreeNode 11 72 8 [5,0,1,0,2,0,0,6,4,3] [] [] t33468 = true := by
  dsimp only [t33468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64443_ok,t64444_ok,t64445_ok,t64446_ok,t64447_ok]
  decide +kernel
def t33467 : CertTree := (.branch false t64438 [(1,t64439),(3,t64440),(5,t64441),(7,t64442)])
theorem t33467_ok : checkTreeNode 11 72 8 [5,0,1,0,2,0,6,0,4,3] [] [] t33467 = true := by
  dsimp only [t33467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64438_ok,t64439_ok,t64440_ok,t64441_ok,t64442_ok]
  decide +kernel
def t33466 : CertTree := (.advance 4 6 t64437)
theorem t33466_ok : checkTreeNode 11 72 8 [5,0,1,0,2,6,0,0,4,3] [] [] t33466 = true := by
  dsimp only [t33466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64437_ok]
  decide +kernel
def t33465 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33465_ok : checkTreeNode 11 72 8 [6,0,1,0,2,0,7,4,5,3] [] [] t33465 = true := by
  decide +kernel
def t33464 : CertTree := (.conflictDup 4 6 7 9)
theorem t33464_ok : checkTreeNode 11 72 8 [6,0,1,0,2,7,0,4,5,3] [] [] t33464 = true := by
  decide +kernel
def t33463 : CertTree := (.conflictDup 2 4 8 10)
theorem t33463_ok : checkTreeNode 11 72 8 [6,0,1,7,2,0,0,4,5,3] [] [] t33463 = true := by
  decide +kernel
def t33462 : CertTree := (.conflictDup 1 3 8 10)
theorem t33462_ok : checkTreeNode 11 72 8 [6,7,1,0,2,0,0,4,5,3] [] [] t33462 = true := by
  decide +kernel
def t33461 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33461_ok : checkTreeNode 11 72 8 [6,0,1,0,2,0,0,4,5,3] [7] [] t33461 = true := by
  decide +kernel
def t33460 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33460_ok : checkTreeNode 11 72 8 [5,0,1,0,2,0,7,4,6,3] [] [] t33460 = true := by
  decide +kernel
def t33459 : CertTree := (.conflictDup 4 6 8 10)
theorem t33459_ok : checkTreeNode 11 72 8 [5,0,1,0,2,7,0,4,6,3] [] [] t33459 = true := by
  decide +kernel
def t33458 : CertTree := (.conflictDup 3 5 8 10)
theorem t33458_ok : checkTreeNode 11 72 8 [5,0,1,7,2,0,0,4,6,3] [] [] t33458 = true := by
  decide +kernel
def t33457 : CertTree := (.conflictDup 0 3 7 10)
theorem t33457_ok : checkTreeNode 11 72 8 [5,7,1,0,2,0,0,4,6,3] [] [] t33457 = true := by
  decide +kernel
def t33456 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33456_ok : checkTreeNode 11 72 8 [5,0,1,0,2,0,0,4,6,3] [7] [] t33456 = true := by
  decide +kernel
def t33455 : CertTree := (.advance 4 6 t64436)
theorem t33455_ok : checkTreeNode 11 72 8 [5,0,1,0,2,6,0,4,7,3] [] [] t33455 = true := by
  dsimp only [t33455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64436_ok]
  decide +kernel
def t33454 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t33454_ok : checkTreeNode 11 72 8 [5,0,1,0,2,6,7,4,0,3] [] [] t33454 = true := by
  decide +kernel
def t33453 : CertTree := (.conflictDup 2 4 4 6)
theorem t33453_ok : checkTreeNode 11 72 8 [5,0,1,7,2,6,0,4,0,3] [] [] t33453 = true := by
  decide +kernel
def t33452 : CertTree := (.conflictDup 1 3 4 6)
theorem t33452_ok : checkTreeNode 11 72 8 [5,7,1,0,2,6,0,4,0,3] [] [] t33452 = true := by
  decide +kernel
def t33451 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33451_ok : checkTreeNode 11 72 8 [5,0,1,0,2,6,0,4,0,3] [7] [] t33451 = true := by
  decide +kernel
def t33450 : CertTree := (.branch false t64431 [(3,t64432),(5,t64433),(6,t64434),(8,t64435)])
theorem t33450_ok : checkTreeNode 11 72 8 [5,6,1,0,2,0,0,4,0,3] [] [] t33450 = true := by
  dsimp only [t33450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64431_ok,t64432_ok,t64433_ok,t64434_ok,t64435_ok]
  decide +kernel
def t33449 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33449_ok : checkTreeNode 11 72 8 [6,0,1,0,2,0,4,7,5,3] [] [] t33449 = true := by
  decide +kernel
def t33448 : CertTree := (.dual 13 [(1,p 0x2a520e290614828f1c831a2882),(1,p 0x21080e1882)] [])
theorem t33448_ok : checkTreeNode 11 72 8 [6,0,1,0,2,7,4,0,5,3] [] [] t33448 = true := by
  decide +kernel
def t33447 : CertTree := (.conflictDup 2 4 8 10)
theorem t33447_ok : checkTreeNode 11 72 8 [6,0,1,7,2,0,4,0,5,3] [] [] t33447 = true := by
  decide +kernel
def t33446 : CertTree := (.conflictDup 1 3 8 10)
theorem t33446_ok : checkTreeNode 11 72 8 [6,7,1,0,2,0,4,0,5,3] [] [] t33446 = true := by
  decide +kernel
def t33445 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33445_ok : checkTreeNode 11 72 8 [6,0,1,0,2,0,4,0,5,3] [7] [] t33445 = true := by
  decide +kernel
def t33444 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33444_ok : checkTreeNode 11 72 8 [5,0,1,0,2,0,4,7,6,3] [] [] t33444 = true := by
  decide +kernel
def t33443 : CertTree := (.conflictDup 4 6 8 10)
theorem t33443_ok : checkTreeNode 11 72 8 [5,0,1,0,2,7,4,0,6,3] [] [] t33443 = true := by
  decide +kernel
def t33442 : CertTree := (.conflictDup 3 5 8 10)
theorem t33442_ok : checkTreeNode 11 72 8 [5,0,1,7,2,0,4,0,6,3] [] [] t33442 = true := by
  decide +kernel
def t33441 : CertTree := (.advance 1 3 t64430)
theorem t33441_ok : checkTreeNode 11 72 8 [5,7,1,0,2,0,4,0,6,3] [] [] t33441 = true := by
  dsimp only [t33441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64430_ok]
  decide +kernel
def t33440 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33440_ok : checkTreeNode 11 72 8 [5,0,1,0,2,0,4,0,6,3] [7] [] t33440 = true := by
  decide +kernel
def t33439 : CertTree := (.branch false t64425 [(3,t64426),(5,t64427),(7,t64428),(8,t64429)])
theorem t33439_ok : checkTreeNode 11 72 8 [5,6,1,0,2,0,4,0,0,3] [] [] t33439 = true := by
  dsimp only [t33439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64425_ok,t64426_ok,t64427_ok,t64428_ok,t64429_ok]
  decide +kernel
def t14562 : CertTree := (.branch false t33471 [(1,t33472),(3,t33473),(6,t33474),(7,t33475),(8,t33476)])
theorem t14562_ok : checkTreeNode 11 72 7 [3,0,1,0,4,2,0,0,0,5] [] [] t14562 = true := by
  dsimp only [t14562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33471_ok,t33472_ok,t33473_ok,t33474_ok,t33475_ok,t33476_ok]
  decide +kernel
def t14561 : CertTree := (.dual 30 [(1,p 0x1520c51e31062cb),(2,p 0x111cc51a2906249),(2,p 0x3c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t14561_ok : checkTreeNode 11 72 7 [0,0,1,0,2,0,6,5,4,3] [] [] t14561 = true := by
  decide +kernel
def t14560 : CertTree := (.dual 10000 [(714,p 0x2a51cc28e51e390634d),(715,p 0x1c7),(3571,p 0x3)] [])
theorem t14560_ok : checkTreeNode 11 72 7 [0,0,1,0,2,6,0,5,4,3] [] [] t14560 = true := by
  decide +kernel
def t14559 : CertTree := (.conflictDup 2 4 8 10)
theorem t14559_ok : checkTreeNode 11 72 7 [0,0,1,6,2,0,0,5,4,3] [] [] t14559 = true := by
  decide +kernel
def t14558 : CertTree := (.conflictDup 1 3 8 10)
theorem t14558_ok : checkTreeNode 11 72 7 [0,6,1,0,2,0,0,5,4,3] [] [] t14558 = true := by
  decide +kernel
def t14557 : CertTree := (.advance 8 10 t33470)
theorem t14557_ok : checkTreeNode 11 72 7 [6,0,1,0,2,0,0,5,4,3] [] [] t14557 = true := by
  dsimp only [t14557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33470_ok]
  decide +kernel
def t14556 : CertTree := (.dual 30 [(1,p 0x55520c51e31062cb),(2,p 0x5511cc51a2906249),(2,p 0xf3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t14556_ok : checkTreeNode 11 72 7 [0,0,1,0,2,0,0,5,4,3] [6] [] t14556 = true := by
  decide +kernel
def t14555 : CertTree := (.dual 30 [(1,p 0x1520c51e31062cb),(2,p 0x111cc51a2906249),(2,p 0x3c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t14555_ok : checkTreeNode 11 72 7 [0,0,1,0,2,0,5,6,4,3] [] [] t14555 = true := by
  decide +kernel
def t14554 : CertTree := (.dual 10000 [(714,p 0x54a41c520c29051e390634d),(715,p 0x4a101c7),(3571,p 0x3)] [])
theorem t14554_ok : checkTreeNode 11 72 7 [0,0,1,0,2,6,5,0,4,3] [] [] t14554 = true := by
  decide +kernel
def t14553 : CertTree := (.conflictDup 2 4 8 10)
theorem t14553_ok : checkTreeNode 11 72 7 [0,0,1,6,2,0,5,0,4,3] [] [] t14553 = true := by
  decide +kernel
def t14552 : CertTree := (.conflictDup 1 3 8 10)
theorem t14552_ok : checkTreeNode 11 72 7 [0,6,1,0,2,0,5,0,4,3] [] [] t14552 = true := by
  decide +kernel
def t14551 : CertTree := (.advance 8 10 t33469)
theorem t14551_ok : checkTreeNode 11 72 7 [6,0,1,0,2,0,5,0,4,3] [] [] t14551 = true := by
  dsimp only [t14551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33469_ok]
  decide +kernel
def t14550 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t14550_ok : checkTreeNode 11 72 7 [0,0,1,0,2,0,5,0,4,3] [6] [] t14550 = true := by
  decide +kernel
def t14549 : CertTree := (.advance 8 10 t33468)
theorem t14549_ok : checkTreeNode 11 72 7 [5,0,1,0,2,0,0,6,4,3] [] [] t14549 = true := by
  dsimp only [t14549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33468_ok]
  decide +kernel
def t14548 : CertTree := (.advance 8 10 t33467)
theorem t14548_ok : checkTreeNode 11 72 7 [5,0,1,0,2,0,6,0,4,3] [] [] t14548 = true := by
  dsimp only [t14548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33467_ok]
  decide +kernel
def t14547 : CertTree := (.advance 8 10 t33466)
theorem t14547_ok : checkTreeNode 11 72 7 [5,0,1,0,2,6,0,0,4,3] [] [] t14547 = true := by
  dsimp only [t14547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33466_ok]
  decide +kernel
def t14546 : CertTree := (.conflictDup 2 4 8 10)
theorem t14546_ok : checkTreeNode 11 72 7 [5,0,1,6,2,0,0,0,4,3] [] [] t14546 = true := by
  decide +kernel
def t14545 : CertTree := (.conflictDup 1 3 8 10)
theorem t14545_ok : checkTreeNode 11 72 7 [5,6,1,0,2,0,0,0,4,3] [] [] t14545 = true := by
  decide +kernel
def t14544 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t14544_ok : checkTreeNode 11 72 7 [5,0,1,0,2,0,0,0,4,3] [6] [] t14544 = true := by
  decide +kernel
def t14543 : CertTree := (.dual 30 [(1,p 0x1520c51e31062cb),(2,p 0x111cc51a2906249),(2,p 0x3c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t14543_ok : checkTreeNode 11 72 7 [0,0,1,0,2,0,6,4,5,3] [] [] t14543 = true := by
  decide +kernel
def t14542 : CertTree := (.conflictDup 4 6 8 10)
theorem t14542_ok : checkTreeNode 11 72 7 [0,0,1,0,2,6,0,4,5,3] [] [] t14542 = true := by
  decide +kernel
def t14541 : CertTree := (.conflictDup 3 5 8 10)
theorem t14541_ok : checkTreeNode 11 72 7 [0,0,1,6,2,0,0,4,5,3] [] [] t14541 = true := by
  decide +kernel
def t14540 : CertTree := (.dual 10000 [(625,p 0x2a890628d18830a410b),(312,p 0x2a890628b14830a4107),(313,p 0x2678e628b14830a4107),(938,p 0x1e68c6287)] [])
theorem t14540_ok : checkTreeNode 11 72 7 [0,6,1,0,2,0,0,4,5,3] [] [] t14540 = true := by
  decide +kernel
def t14539 : CertTree := (.branch false t33461 [(1,t33462),(3,t33463),(5,t33464),(6,t33465)])
theorem t14539_ok : checkTreeNode 11 72 7 [6,0,1,0,2,0,0,4,5,3] [] [] t14539 = true := by
  dsimp only [t14539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33461_ok,t33462_ok,t33463_ok,t33464_ok,t33465_ok]
  decide +kernel
def t14538 : CertTree := (.dual 30 [(1,p 0x55520c51e31062cb),(2,p 0x5511cc51a2906249),(2,p 0xf3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t14538_ok : checkTreeNode 11 72 7 [0,0,1,0,2,0,0,4,5,3] [6] [] t14538 = true := by
  decide +kernel
def t14537 : CertTree := (.branch false t33456 [(1,t33457),(3,t33458),(5,t33459),(6,t33460)])
theorem t14537_ok : checkTreeNode 11 72 7 [5,0,1,0,2,0,0,4,6,3] [] [] t14537 = true := by
  dsimp only [t14537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33456_ok,t33457_ok,t33458_ok,t33459_ok,t33460_ok]
  decide +kernel
def t14536 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14536_ok : checkTreeNode 11 72 7 [5,0,1,0,2,0,6,4,0,3] [] [] t14536 = true := by
  decide +kernel
def t14535 : CertTree := (.branch false t33451 [(1,t33452),(3,t33453),(6,t33454),(8,t33455)])
theorem t14535_ok : checkTreeNode 11 72 7 [5,0,1,0,2,6,0,4,0,3] [] [] t14535 = true := by
  dsimp only [t14535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33451_ok,t33452_ok,t33453_ok,t33454_ok,t33455_ok]
  decide +kernel
def t14534 : CertTree := (.dual 10002 [(313,p 0xa949415548314398818c3162882),(937,p 0xa949415447314318818c3162882),(1875,p 0x4a52)] [])
theorem t14534_ok : checkTreeNode 11 72 7 [5,0,1,6,2,0,0,4,0,3] [] [] t14534 = true := by
  decide +kernel
def t14533 : CertTree := (.advance 1 3 t33450)
theorem t14533_ok : checkTreeNode 11 72 7 [5,6,1,0,2,0,0,4,0,3] [] [] t14533 = true := by
  dsimp only [t14533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33450_ok]
  decide +kernel
def t14532 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t14532_ok : checkTreeNode 11 72 7 [5,0,1,0,2,0,0,4,0,3] [6] [] t14532 = true := by
  decide +kernel
def t14531 : CertTree := (.dual 10001 [(263,p 0x1520c51e31062cb),(790,p 0x111cc51a2906249),(789,p 0x3c631429081c7)] [])
theorem t14531_ok : checkTreeNode 11 72 7 [0,0,1,0,2,0,4,6,5,3] [] [] t14531 = true := by
  decide +kernel
def t14530 : CertTree := (.conflictDup 4 6 8 10)
theorem t14530_ok : checkTreeNode 11 72 7 [0,0,1,0,2,6,4,0,5,3] [] [] t14530 = true := by
  decide +kernel
def t14529 : CertTree := (.conflictDup 3 5 8 10)
theorem t14529_ok : checkTreeNode 11 72 7 [0,0,1,6,2,0,4,0,5,3] [] [] t14529 = true := by
  decide +kernel
def t14528 : CertTree := (.dual 10000 [(909,p 0x54a41ca90628f18830a410b),(909,p 0x108403),(4546,p 0x3)] [])
theorem t14528_ok : checkTreeNode 11 72 7 [0,6,1,0,2,0,4,0,5,3] [] [] t14528 = true := by
  decide +kernel
def t14527 : CertTree := (.branch false t33445 [(1,t33446),(3,t33447),(5,t33448),(7,t33449)])
theorem t14527_ok : checkTreeNode 11 72 7 [6,0,1,0,2,0,4,0,5,3] [] [] t14527 = true := by
  dsimp only [t14527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33445_ok,t33446_ok,t33447_ok,t33448_ok,t33449_ok]
  decide +kernel
def t14526 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t14526_ok : checkTreeNode 11 72 7 [0,0,1,0,2,0,4,0,5,3] [6] [] t14526 = true := by
  decide +kernel
def t14525 : CertTree := (.branch false t33440 [(1,t33441),(3,t33442),(5,t33443),(7,t33444)])
theorem t14525_ok : checkTreeNode 11 72 7 [5,0,1,0,2,0,4,0,6,3] [] [] t14525 = true := by
  dsimp only [t14525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33440_ok,t33441_ok,t33442_ok,t33443_ok,t33444_ok]
  decide +kernel
def t14524 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14524_ok : checkTreeNode 11 72 7 [5,0,1,0,2,0,4,6,0,3] [] [] t14524 = true := by
  decide +kernel
def t14523 : CertTree := (.dual 9998 [(513,p 0xaaa520e290614828f1c831a3082),(256,p 0xaaa520e290614828f1c83162082),(769,p 0x1521080e1882)] [])
theorem t14523_ok : checkTreeNode 11 72 7 [5,0,1,0,2,6,4,0,0,3] [] [] t14523 = true := by
  decide +kernel
def t14522 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882)] [])
theorem t14522_ok : checkTreeNode 11 72 7 [5,0,1,6,2,0,4,0,0,3] [] [] t14522 = true := by
  decide +kernel
def t14521 : CertTree := (.advance 1 3 t33439)
theorem t14521_ok : checkTreeNode 11 72 7 [5,6,1,0,2,0,4,0,0,3] [] [] t14521 = true := by
  dsimp only [t14521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33439_ok]
  decide +kernel
def t14520 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t14520_ok : checkTreeNode 11 72 7 [5,0,1,0,2,0,4,0,0,3] [6] [] t14520 = true := by
  decide +kernel
def t4822 : CertTree := (.advance 4 6 t14562)
theorem t4822_ok : checkTreeNode 11 72 6 [3,0,1,0,4,2,0,0,0,5] [] [] t4822 = true := by
  dsimp only [t4822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14562_ok]
  decide +kernel
def t4821 : CertTree := (.dual 9999 [(714,p 0x2a529255528e614728f1c831a3082),(476,p 0x529421080e1082),(953,p 0x14a5084201084),(476,p 0xa5281084),(3810,p 0x5294)] [])
theorem t4821_ok : checkTreeNode 11 72 6 [3,0,1,0,4,2,0,0,5,0] [] [] t4821 = true := by
  decide +kernel
def t4820 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614729118831a3082),(1429,p 0x55325280a1082),(4286,p 0x5294)] [])
theorem t4820_ok : checkTreeNode 11 72 6 [3,0,1,0,4,2,0,5,0,0] [] [] t4820 = true := by
  decide +kernel
def t4819 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t4819_ok : checkTreeNode 11 72 6 [3,0,1,0,4,2,5,0,0,0] [] [] t4819 = true := by
  decide +kernel
def t4818 : CertTree := (.conflictDup 2 4 4 6)
theorem t4818_ok : checkTreeNode 11 72 6 [3,0,1,5,4,2,0,0,0,0] [] [] t4818 = true := by
  decide +kernel
def t4817 : CertTree := (.conflictDup 1 3 4 6)
theorem t4817_ok : checkTreeNode 11 72 6 [3,5,1,0,4,2,0,0,0,0] [] [] t4817 = true := by
  decide +kernel
def t4816 : CertTree := (.dual 30 [(1,p 0x55555528e610728f1883162882),(2,p 0x55555520e60e728d1483122082),(2,p 0xaaaa9e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t4816_ok : checkTreeNode 11 72 6 [3,0,1,0,4,2,0,0,0,0] [5] [] t4816 = true := by
  decide +kernel
def t4815 : CertTree := (.branch false t14556 [(0,t14557),(1,t14558),(3,t14559),(5,t14560),(6,t14561)])
theorem t4815_ok : checkTreeNode 11 72 6 [0,0,1,0,2,0,0,5,4,3] [] [] t4815 = true := by
  dsimp only [t4815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14556_ok,t14557_ok,t14558_ok,t14559_ok,t14560_ok,t14561_ok]
  decide +kernel
def t4814 : CertTree := (.branch false t14550 [(0,t14551),(1,t14552),(3,t14553),(5,t14554),(7,t14555)])
theorem t4814_ok : checkTreeNode 11 72 6 [0,0,1,0,2,0,5,0,4,3] [] [] t4814 = true := by
  dsimp only [t4814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14550_ok,t14551_ok,t14552_ok,t14553_ok,t14554_ok,t14555_ok]
  decide +kernel
def t4813 : CertTree := (.conflictDup 4 6 8 10)
theorem t4813_ok : checkTreeNode 11 72 6 [0,0,1,0,2,5,0,0,4,3] [] [] t4813 = true := by
  decide +kernel
def t4812 : CertTree := (.conflictDup 3 5 8 10)
theorem t4812_ok : checkTreeNode 11 72 6 [0,0,1,5,2,0,0,0,4,3] [] [] t4812 = true := by
  decide +kernel
def t4811 : CertTree := (.dual 10002 [(1667,p 0xaa678e628b14830a4107),(1666,p 0x89e68c6285),(1667,p 0x3)] [])
theorem t4811_ok : checkTreeNode 11 72 6 [0,5,1,0,2,0,0,0,4,3] [] [] t4811 = true := by
  decide +kernel
def t4810 : CertTree := (.branch false t14544 [(1,t14545),(3,t14546),(5,t14547),(6,t14548),(7,t14549)])
theorem t4810_ok : checkTreeNode 11 72 6 [5,0,1,0,2,0,0,0,4,3] [] [] t4810 = true := by
  dsimp only [t4810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14544_ok,t14545_ok,t14546_ok,t14547_ok,t14548_ok,t14549_ok]
  decide +kernel
def t4809 : CertTree := (.dual 30 [(1,p 0x1555520c51e31062cb),(2,p 0x155511cc51a2906249),(2,p 0x54f3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t4809_ok : checkTreeNode 11 72 6 [0,0,1,0,2,0,0,0,4,3] [5] [] t4809 = true := by
  decide +kernel
def t4808 : CertTree := (.branch false t14538 [(0,t14539),(1,t14540),(3,t14541),(5,t14542),(6,t14543)])
theorem t4808_ok : checkTreeNode 11 72 6 [0,0,1,0,2,0,0,4,5,3] [] [] t4808 = true := by
  dsimp only [t4808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14538_ok,t14539_ok,t14540_ok,t14541_ok,t14542_ok,t14543_ok]
  decide +kernel
def t4807 : CertTree := (.dual 10002 [(1176,p 0x15292814939120c51a29062c7),(295,p 0x15292814939120c51629061c7),(294,p 0x54a4a02908145),(1176,p 0x143)] [])
theorem t4807_ok : checkTreeNode 11 72 6 [0,0,1,0,2,0,5,4,0,3] [] [] t4807 = true := by
  decide +kernel
def t4806 : CertTree := (.dual 16 [(2,p 0x1529282a41cc20e51a31062c7),(1,p 0x2a4a501c3),(1,p 0x4a521c3)] [])
theorem t4806_ok : checkTreeNode 11 72 6 [0,0,1,0,2,5,0,4,0,3] [] [] t4806 = true := by
  decide +kernel
def t4805 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731031862cb),(2,p 0xa9494154473143188249),(2,p 0x54a4a079e318a1c7),(1,p 0x29291e318c145),(9,p 0x3)] [])
theorem t4805_ok : checkTreeNode 11 72 6 [0,0,1,5,2,0,0,4,0,3] [] [] t4805 = true := by
  decide +kernel
def t4804 : CertTree := (.dual 10 [(1,p 0x1529282a890628d18830a410b),(1,p 0x1529282268c6287),(2,p 0x3)] [])
theorem t4804_ok : checkTreeNode 11 72 6 [0,5,1,0,2,0,0,4,0,3] [] [] t4804 = true := by
  decide +kernel
def t4803 : CertTree := (.branch false t14532 [(1,t14533),(3,t14534),(5,t14535),(6,t14536),(8,t14537)])
theorem t4803_ok : checkTreeNode 11 72 6 [5,0,1,0,2,0,0,4,0,3] [] [] t4803 = true := by
  dsimp only [t4803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14532_ok,t14533_ok,t14534_ok,t14535_ok,t14536_ok,t14537_ok]
  decide +kernel
def t4802 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e31062cb),(2,p 0x2a52505511cc51a2906249),(2,p 0xa94940f3c631429081c7),(1,p 0x52523c63182108145),(9,p 0x3)] [])
theorem t4802_ok : checkTreeNode 11 72 6 [0,0,1,0,2,0,0,4,0,3] [5] [] t4802 = true := by
  decide +kernel
def t4801 : CertTree := (.branch false t14526 [(0,t14527),(1,t14528),(3,t14529),(5,t14530),(7,t14531)])
theorem t4801_ok : checkTreeNode 11 72 6 [0,0,1,0,2,0,4,0,5,3] [] [] t4801 = true := by
  dsimp only [t4801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14526_ok,t14527_ok,t14528_ok,t14529_ok,t14530_ok,t14531_ok]
  decide +kernel
def t4800 : CertTree := (.dual 10002 [(1176,p 0x15292814939120c51a29062c7),(295,p 0x15292814939120c51629061c7),(294,p 0x54a4a02908145),(1176,p 0x143)] [])
theorem t4800_ok : checkTreeNode 11 72 6 [0,0,1,0,2,0,4,5,0,3] [] [] t4800 = true := by
  decide +kernel
def t4799 : CertTree := (.dual 10006 [(313,p 0x1554a41c520c29051e39062cb),(312,p 0x1554a41c520c21051e31062cb),(313,p 0x1554a41c520c21051e31062c7),(937,p 0x5252143),(5000,p 0x3)] [])
theorem t4799_ok : checkTreeNode 11 72 6 [0,0,1,0,2,5,4,0,0,3] [] [] t4799 = true := by
  decide +kernel
def t4798 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628731031862cb),(2,p 0xaaa520e4473143188249),(2,p 0x1529081e318a1c7),(1,p 0xa4a4318c145),(9,p 0x3)] [])
theorem t4798_ok : checkTreeNode 11 72 6 [0,0,1,5,2,0,4,0,0,3] [] [] t4798 = true := by
  decide +kernel
def t4797 : CertTree := (.dual 10002 [(345,p 0x1554a41ca94628f1c830e410b),(517,p 0x1554a41c890628b14830a4107),(345,p 0x1554941c78e628b14830a4107),(1724,p 0x129483),(3966,p 0x3)] [])
theorem t4797_ok : checkTreeNode 11 72 6 [0,5,1,0,2,0,4,0,0,3] [] [] t4797 = true := by
  decide +kernel
def t4796 : CertTree := (.branch false t14520 [(1,t14521),(3,t14522),(5,t14523),(7,t14524),(8,t14525)])
theorem t4796_ok : checkTreeNode 11 72 6 [5,0,1,0,2,0,4,0,0,3] [] [] t4796 = true := by
  dsimp only [t4796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14520_ok,t14521_ok,t14522_ok,t14523_ok,t14524_ok,t14525_ok]
  decide +kernel
def t4795 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e31062cb),(2,p 0x2aa9483911cc51a2906249),(2,p 0x2a52103c631429081c7),(1,p 0x1494863182108145),(9,p 0x3)] [])
theorem t4795_ok : checkTreeNode 11 72 6 [0,0,1,0,2,0,4,0,0,3] [5] [] t4795 = true := by
  decide +kernel
def t1228 : CertTree := (.dual 10000 [(714,p 0x55554a41c520c44f1c83122082),(1429,p 0x2aaa2420e34910830e1882),(1428,p 0x2a4a52)] [])
theorem t1228_ok : checkTreeNode 11 72 5 [3,0,1,0,0,2,4,0,0,0] [] [] t1228 = true := by
  decide +kernel
def t1227 : CertTree := (.branch false t4816 [(1,t4817),(3,t4818),(6,t4819),(7,t4820),(8,t4821),(9,t4822)])
theorem t1227_ok : checkTreeNode 11 72 5 [3,0,1,0,4,2,0,0,0,0] [] [] t1227 = true := by
  dsimp only [t1227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4816_ok,t4817_ok,t4818_ok,t4819_ok,t4820_ok,t4821_ok,t4822_ok]
  decide +kernel
def t1226 : CertTree := (.dual 10000 [(263,p 0x55555524e61e39481ca3162882),(921,p 0x55555520e61a314818a3122082),(132,p 0x5555531ce61a314818a3122082),(263,p 0x5554d11ce616294814a3122082),(526,p 0x5494a439ce),(658,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t1226_ok : checkTreeNode 11 72 5 [3,0,1,4,0,2,0,0,0,0] [] [] t1226 = true := by
  decide +kernel
def t1225 : CertTree := (.dual 10000 [(208,p 0x55555324e62268c41862083102),(209,p 0x5554d11ce61a48841842082102),(1041,p 0x155534473986922106),(2292,p 0x155513c73986922106),(417,p 0x154c8420294a),(1875,p 0xa5284210)] [])
theorem t1225_ok : checkTreeNode 11 72 5 [3,4,1,0,0,2,0,0,0,0] [] [] t1225 = true := by
  decide +kernel
def t1224 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc44f1883162882),(2,p 0xaaaaaa41cc3cd1483122082),(2,p 0x2aaaa78e730d14840e1882),(1,p 0x1529290e738b10840a1082),(9,p 0x5294)] [])
theorem t1224_ok : checkTreeNode 11 72 5 [3,0,1,0,0,2,0,0,0,0] [4] [] t1224 = true := by
  decide +kernel
def t1223 : CertTree := (.branch false t4809 [(0,t4810),(1,t4811),(3,t4812),(5,t4813),(6,t4814),(7,t4815)])
theorem t1223_ok : checkTreeNode 11 72 5 [0,0,1,0,2,0,0,0,4,3] [] [] t1223 = true := by
  dsimp only [t1223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4809_ok,t4810_ok,t4811_ok,t4812_ok,t4813_ok,t4814_ok,t4815_ok]
  decide +kernel
def t1222 : CertTree := (.branch false t4802 [(0,t4803),(1,t4804),(3,t4805),(5,t4806),(6,t4807),(8,t4808)])
theorem t1222_ok : checkTreeNode 11 72 5 [0,0,1,0,2,0,0,4,0,3] [] [] t1222 = true := by
  dsimp only [t1222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4802_ok,t4803_ok,t4804_ok,t4805_ok,t4806_ok,t4807_ok,t4808_ok]
  decide +kernel
def t1221 : CertTree := (.branch false t4795 [(0,t4796),(1,t4797),(3,t4798),(5,t4799),(7,t4800),(8,t4801)])
theorem t1221_ok : checkTreeNode 11 72 5 [0,0,1,0,2,0,4,0,0,3] [] [] t1221 = true := by
  dsimp only [t1221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4795_ok,t4796_ok,t4797_ok,t4798_ok,t4799_ok,t4800_ok,t4801_ok]
  decide +kernel
end Pure11L72
