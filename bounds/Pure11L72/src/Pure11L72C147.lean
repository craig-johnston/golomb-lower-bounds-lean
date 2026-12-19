import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210648 : CertTree := (.conflictDup 0 3 8 10)
theorem t210648_ok : checkTreeNode 11 72 14 [1,5,11,8,0,3,7,2,13,4] [] [] t210648 = true := by
  decide +kernel
def t210647 : CertTree := (.conflictDup 0 4 4 8)
theorem t210647_ok : checkTreeNode 11 72 14 [1,5,11,8,13,3,7,2,0,4] [] [] t210647 = true := by
  decide +kernel
def t210646 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t210646_ok : checkTreeNode 11 72 14 [1,5,11,8,0,3,7,2,0,4] [13] [] t210646 = true := by
  decide +kernel
def t189304 : CertTree := (.conflictDup 3 6 6 9)
theorem t189304_ok : checkTreeNode 11 72 13 [1,0,8,6,10,3,12,2,5,4] [] [] t189304 = true := by
  decide +kernel
def t189303 : CertTree := (.conflictDup 0 2 4 6)
theorem t189303_ok : checkTreeNode 11 72 13 [1,12,8,6,10,3,0,2,5,4] [] [] t189303 = true := by
  decide +kernel
def t189302 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189302_ok : checkTreeNode 11 72 13 [1,0,8,6,10,3,0,2,5,4] [12] [] t189302 = true := by
  decide +kernel
def t189301 : CertTree := (.conflictDup 2 4 6 8)
theorem t189301_ok : checkTreeNode 11 72 13 [1,0,6,8,10,3,12,2,5,4] [] [] t189301 = true := by
  decide +kernel
def t189300 : CertTree := (.conflictDup 0 2 4 6)
theorem t189300_ok : checkTreeNode 11 72 13 [1,12,6,8,10,3,0,2,5,4] [] [] t189300 = true := by
  decide +kernel
def t189299 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189299_ok : checkTreeNode 11 72 13 [1,0,6,8,10,3,0,2,5,4] [12] [] t189299 = true := by
  decide +kernel
def t189298 : CertTree := (.conflictDup 2 5 6 9)
theorem t189298_ok : checkTreeNode 11 72 13 [1,0,6,10,5,3,12,2,7,4] [] [] t189298 = true := by
  decide +kernel
def t189297 : CertTree := (.conflictDup 0 2 7 10)
theorem t189297_ok : checkTreeNode 11 72 13 [1,12,6,10,5,3,0,2,7,4] [] [] t189297 = true := by
  decide +kernel
def t189296 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189296_ok : checkTreeNode 11 72 13 [1,0,6,10,5,3,0,2,7,4] [12] [] t189296 = true := by
  decide +kernel
def t189295 : CertTree := (.conflictDup 5 7 7 10)
theorem t189295_ok : checkTreeNode 11 72 13 [1,6,10,0,5,3,12,2,9,4] [] [] t189295 = true := by
  decide +kernel
def t189294 : CertTree := (.conflictDup 0 3 3 5)
theorem t189294_ok : checkTreeNode 11 72 13 [1,6,10,12,5,3,0,2,9,4] [] [] t189294 = true := by
  decide +kernel
def t189293 : CertTree := (.dual 10005 [(556,p 0xa94730a39478c41862083102),(555,p 0x78e73073943108),(556,p 0x3c73982908)] [])
theorem t189293_ok : checkTreeNode 11 72 13 [1,6,10,0,5,3,0,2,9,4] [12] [] t189293 = true := by
  decide +kernel
def t189292 : CertTree := (.conflictDup 0 3 8 10)
theorem t189292_ok : checkTreeNode 11 72 13 [1,6,9,5,0,3,8,2,12,4] [] [] t189292 = true := by
  decide +kernel
def t189291 : CertTree := (.conflictDup 1 3 4 6)
theorem t189291_ok : checkTreeNode 11 72 13 [1,6,9,5,12,3,8,2,0,4] [] [] t189291 = true := by
  decide +kernel
def t189290 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t189290_ok : checkTreeNode 11 72 13 [1,6,9,5,0,3,8,2,0,4] [12] [] t189290 = true := by
  decide +kernel
def t189289 : CertTree := (.conflictDup 0 4 5 9)
theorem t189289_ok : checkTreeNode 11 72 13 [1,5,10,8,0,3,12,2,7,4] [] [] t189289 = true := by
  decide +kernel
def t189288 : CertTree := (.conflictDup 1 3 4 6)
theorem t189288_ok : checkTreeNode 11 72 13 [1,5,10,8,12,3,0,2,7,4] [] [] t189288 = true := by
  decide +kernel
def t189287 : CertTree := (.dual 10002 [(1667,p 0x2a41cc3462902946),(1666,p 0x294a)] [])
theorem t189287_ok : checkTreeNode 11 72 13 [1,5,10,8,0,3,0,2,7,4] [12] [] t189287 = true := by
  decide +kernel
def t189286 : CertTree := (.branch false t210646 [(4,t210647),(8,t210648)])
theorem t189286_ok : checkTreeNode 11 72 13 [1,5,11,8,0,3,7,2,0,4] [] [] t189286 = true := by
  dsimp only [t189286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210646_ok,t210647_ok,t210648_ok]
  decide +kernel
def t189285 : CertTree := (.conflictDup 2 4 8 10)
theorem t189285_ok : checkTreeNode 11 72 13 [1,5,9,7,0,3,8,2,12,4] [] [] t189285 = true := by
  decide +kernel
def t189284 : CertTree := (.conflictDup 0 3 4 6)
theorem t189284_ok : checkTreeNode 11 72 13 [1,5,9,7,12,3,8,2,0,4] [] [] t189284 = true := by
  decide +kernel
def t189283 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t189283_ok : checkTreeNode 11 72 13 [1,5,9,7,0,3,8,2,0,4] [12] [] t189283 = true := by
  decide +kernel
def t159081 : CertTree := (.branch false t189302 [(1,t189303),(6,t189304)])
theorem t159081_ok : checkTreeNode 11 72 12 [1,0,8,6,10,3,0,2,5,4] [] [] t159081 = true := by
  dsimp only [t159081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189302_ok,t189303_ok,t189304_ok]
  decide +kernel
def t159080 : CertTree := (.branch false t189299 [(1,t189300),(6,t189301)])
theorem t159080_ok : checkTreeNode 11 72 12 [1,0,6,8,10,3,0,2,5,4] [] [] t159080 = true := by
  dsimp only [t159080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189299_ok,t189300_ok,t189301_ok]
  decide +kernel
def t159079 : CertTree := (.branch false t189296 [(1,t189297),(6,t189298)])
theorem t159079_ok : checkTreeNode 11 72 12 [1,0,6,10,5,3,0,2,7,4] [] [] t159079 = true := by
  dsimp only [t159079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189296_ok,t189297_ok,t189298_ok]
  decide +kernel
def t159078 : CertTree := (.branch false t189293 [(3,t189294),(6,t189295)])
theorem t159078_ok : checkTreeNode 11 72 12 [1,6,10,0,5,3,0,2,9,4] [] [] t159078 = true := by
  dsimp only [t159078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189293_ok,t189294_ok,t189295_ok]
  decide +kernel
def t159077 : CertTree := (.branch false t189290 [(4,t189291),(8,t189292)])
theorem t159077_ok : checkTreeNode 11 72 12 [1,6,9,5,0,3,8,2,0,4] [] [] t159077 = true := by
  dsimp only [t159077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189290_ok,t189291_ok,t189292_ok]
  decide +kernel
def t159076 : CertTree := (.branch false t189287 [(4,t189288),(6,t189289)])
theorem t159076_ok : checkTreeNode 11 72 12 [1,5,10,8,0,3,0,2,7,4] [] [] t159076 = true := by
  dsimp only [t159076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189287_ok,t189288_ok,t189289_ok]
  decide +kernel
def t159075 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t159075_ok : checkTreeNode 11 72 12 [1,5,0,8,0,3,7,2,11,4] [] [] t159075 = true := by
  decide +kernel
def t159074 : CertTree := (.dual 16 [(1,p 0xa94940a49c524c34518828c2),(1,p 0xa94940a49c524c24418820c2)] [])
theorem t159074_ok : checkTreeNode 11 72 12 [1,5,0,8,11,3,7,2,0,4] [] [] t159074 = true := by
  decide +kernel
def t159073 : CertTree := (.advance 5 8 t189286)
theorem t159073_ok : checkTreeNode 11 72 12 [1,5,11,8,0,3,7,2,0,4] [] [] t159073 = true := by
  dsimp only [t159073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189286_ok]
  decide +kernel
def t159072 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t159072_ok : checkTreeNode 11 72 12 [1,5,0,8,0,3,7,2,0,4] [11] [] t159072 = true := by
  decide +kernel
def t159071 : CertTree := (.conflictDup 2 4 7 10)
theorem t159071_ok : checkTreeNode 11 72 12 [1,5,8,9,7,3,0,2,11,4] [] [] t159071 = true := by
  decide +kernel
def t159070 : CertTree := (.conflictDup 1 3 6 8)
theorem t159070_ok : checkTreeNode 11 72 12 [1,5,8,9,7,3,11,2,0,4] [] [] t159070 = true := by
  decide +kernel
def t159069 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t159069_ok : checkTreeNode 11 72 12 [1,5,8,9,7,3,0,2,0,4] [11] [] t159069 = true := by
  decide +kernel
def t159068 : CertTree := (.branch false t189283 [(4,t189284),(8,t189285)])
theorem t159068_ok : checkTreeNode 11 72 12 [1,5,9,7,0,3,8,2,0,4] [] [] t159068 = true := by
  dsimp only [t159068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189283_ok,t189284_ok,t189285_ok]
  decide +kernel
def t122572 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t122572_ok : checkTreeNode 11 72 11 [1,0,8,6,0,3,10,2,5,4] [] [] t122572 = true := by
  decide +kernel
def t122571 : CertTree := (.advance 7 10 t159081)
theorem t122571_ok : checkTreeNode 11 72 11 [1,0,8,6,10,3,0,2,5,4] [] [] t122571 = true := by
  dsimp only [t122571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159081_ok]
  decide +kernel
def t122570 : CertTree := (.conflictDup 0 2 7 10)
theorem t122570_ok : checkTreeNode 11 72 11 [1,10,8,6,0,3,0,2,5,4] [] [] t122570 = true := by
  decide +kernel
def t122569 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t122569_ok : checkTreeNode 11 72 11 [1,0,8,6,0,3,0,2,5,4] [10] [] t122569 = true := by
  decide +kernel
def t122568 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t122568_ok : checkTreeNode 11 72 11 [1,0,6,8,0,3,10,2,5,4] [] [] t122568 = true := by
  decide +kernel
def t122567 : CertTree := (.advance 7 10 t159080)
theorem t122567_ok : checkTreeNode 11 72 11 [1,0,6,8,10,3,0,2,5,4] [] [] t122567 = true := by
  dsimp only [t122567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159080_ok]
  decide +kernel
def t122566 : CertTree := (.conflictDup 0 2 7 10)
theorem t122566_ok : checkTreeNode 11 72 11 [1,10,6,8,0,3,0,2,5,4] [] [] t122566 = true := by
  decide +kernel
def t122565 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t122565_ok : checkTreeNode 11 72 11 [1,0,6,8,0,3,0,2,5,4] [10] [] t122565 = true := by
  decide +kernel
def t122564 : CertTree := (.conflictDup 5 7 7 10)
theorem t122564_ok : checkTreeNode 11 72 11 [1,0,6,0,5,3,10,2,7,4] [] [] t122564 = true := by
  decide +kernel
def t122563 : CertTree := (.advance 8 10 t159079)
theorem t122563_ok : checkTreeNode 11 72 11 [1,0,6,10,5,3,0,2,7,4] [] [] t122563 = true := by
  dsimp only [t122563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159079_ok]
  decide +kernel
def t122562 : CertTree := (.conflictDup 0 2 8 10)
theorem t122562_ok : checkTreeNode 11 72 11 [1,10,6,0,5,3,0,2,7,4] [] [] t122562 = true := by
  decide +kernel
def t122561 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122561_ok : checkTreeNode 11 72 11 [1,0,6,0,5,3,0,2,7,4] [10] [] t122561 = true := by
  decide +kernel
def t122560 : CertTree := (.conflictDup 5 7 8 10)
theorem t122560_ok : checkTreeNode 11 72 11 [1,6,0,0,5,3,10,2,9,4] [] [] t122560 = true := by
  decide +kernel
def t122559 : CertTree := (.conflictDup 3 5 7 10)
theorem t122559_ok : checkTreeNode 11 72 11 [1,6,0,10,5,3,0,2,9,4] [] [] t122559 = true := by
  decide +kernel
def t122558 : CertTree := (.advance 7 9 t159078)
theorem t122558_ok : checkTreeNode 11 72 11 [1,6,10,0,5,3,0,2,9,4] [] [] t122558 = true := by
  dsimp only [t122558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159078_ok]
  decide +kernel
def t122557 : CertTree := (.dual 10000 [(3333,p 0x111ce61218c6),(6667,p 0x1218c6)] [])
theorem t122557_ok : checkTreeNode 11 72 11 [1,6,0,0,5,3,0,2,9,4] [10] [] t122557 = true := by
  decide +kernel
def t122556 : CertTree := (.conflictDup 3 5 8 10)
theorem t122556_ok : checkTreeNode 11 72 11 [1,6,0,9,5,3,0,2,10,4] [] [] t122556 = true := by
  decide +kernel
def t122555 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t122555_ok : checkTreeNode 11 72 11 [1,6,0,9,5,3,10,2,0,4] [] [] t122555 = true := by
  decide +kernel
def t122554 : CertTree := (.conflictDup 0 3 3 6)
theorem t122554_ok : checkTreeNode 11 72 11 [1,6,10,9,5,3,0,2,0,4] [] [] t122554 = true := by
  decide +kernel
def t122553 : CertTree := (.dual 13 [(1,p 0x54a4a0a94730839439c834518828c2),(1,p 0x1529281e39cc1c318818c2)] [])
theorem t122553_ok : checkTreeNode 11 72 11 [1,6,0,9,5,3,0,2,0,4] [10] [] t122553 = true := by
  decide +kernel
def t122552 : CertTree := (.conflictDup 0 3 7 10)
theorem t122552_ok : checkTreeNode 11 72 11 [1,6,9,0,5,3,0,2,10,4] [] [] t122552 = true := by
  decide +kernel
def t122551 : CertTree := (.conflictDup 1 3 5 8)
theorem t122551_ok : checkTreeNode 11 72 11 [1,6,9,0,5,3,10,2,0,4] [] [] t122551 = true := by
  decide +kernel
def t122550 : CertTree := (.conflictDup 1 3 3 5)
theorem t122550_ok : checkTreeNode 11 72 11 [1,6,9,10,5,3,0,2,0,4] [] [] t122550 = true := by
  decide +kernel
def t122549 : CertTree := (.dual 8 [(1,p 0x1529282241cc1ce51a2106),(1,p 0xa9494111ce61a2106)] [])
theorem t122549_ok : checkTreeNode 11 72 11 [1,6,9,0,5,3,0,2,0,4] [10] [] t122549 = true := by
  decide +kernel
def t122548 : CertTree := (.conflictDup 3 6 8 10)
theorem t122548_ok : checkTreeNode 11 72 11 [1,7,0,5,6,3,0,2,10,4] [] [] t122548 = true := by
  decide +kernel
def t122547 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t122547_ok : checkTreeNode 11 72 11 [1,7,0,5,6,3,10,2,0,4] [] [] t122547 = true := by
  decide +kernel
def t122546 : CertTree := (.dual 8 [(1,p 0x2a525044839839ca),(1,p 0x1529282239cc)] [])
theorem t122546_ok : checkTreeNode 11 72 11 [1,7,10,5,6,3,0,2,0,4] [] [] t122546 = true := by
  decide +kernel
def t122545 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t122545_ok : checkTreeNode 11 72 11 [1,7,0,5,6,3,0,2,0,4] [10] [] t122545 = true := by
  decide +kernel
def t122544 : CertTree := (.advance 5 7 t159077)
theorem t122544_ok : checkTreeNode 11 72 11 [1,6,9,5,0,3,8,2,0,4] [] [] t122544 = true := by
  dsimp only [t122544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159077_ok]
  decide +kernel
def t122543 : CertTree := (.conflictDup 1 3 7 9)
theorem t122543_ok : checkTreeNode 11 72 11 [1,7,5,0,6,3,0,2,10,4] [] [] t122543 = true := by
  decide +kernel
def t122542 : CertTree := (.conflictDup 1 3 6 8)
theorem t122542_ok : checkTreeNode 11 72 11 [1,7,5,0,6,3,10,2,0,4] [] [] t122542 = true := by
  decide +kernel
def t122541 : CertTree := (.dual 8 [(1,p 0x2a525044839839ca),(1,p 0x1529282239cc)] [])
theorem t122541_ok : checkTreeNode 11 72 11 [1,7,5,10,6,3,0,2,0,4] [] [] t122541 = true := by
  decide +kernel
def t122540 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t122540_ok : checkTreeNode 11 72 11 [1,7,5,0,6,3,0,2,0,4] [10] [] t122540 = true := by
  decide +kernel
def t122539 : CertTree := (.conflictDup 5 7 7 10)
theorem t122539_ok : checkTreeNode 11 72 11 [1,5,0,8,0,3,10,2,7,4] [] [] t122539 = true := by
  decide +kernel
def t122538 : CertTree := (.conflictDup 4 6 7 10)
theorem t122538_ok : checkTreeNode 11 72 11 [1,5,0,8,10,3,0,2,7,4] [] [] t122538 = true := by
  decide +kernel
def t122537 : CertTree := (.advance 8 10 t159076)
theorem t122537_ok : checkTreeNode 11 72 11 [1,5,10,8,0,3,0,2,7,4] [] [] t122537 = true := by
  dsimp only [t122537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159076_ok]
  decide +kernel
def t122536 : CertTree := (.dual 10000 [(455,p 0x1524e61a314824418820c2),(227,p 0x1320e61a314824418820c2),(454,p 0x1320e61a314824418818c2),(1591,p 0x10738d14a40e18c4),(228,p 0x39ce18a50e18c4),(227,p 0x294a)] [])
theorem t122536_ok : checkTreeNode 11 72 11 [1,5,0,8,0,3,0,2,7,4] [10] [] t122536 = true := by
  decide +kernel
def t122535 : CertTree := (.branch false t159072 [(2,t159073),(4,t159074),(8,t159075)])
theorem t122535_ok : checkTreeNode 11 72 11 [1,5,0,8,0,3,7,2,0,4] [] [] t122535 = true := by
  dsimp only [t122535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159072_ok,t159073_ok,t159074_ok,t159075_ok]
  decide +kernel
def t122534 : CertTree := (.branch false t159069 [(6,t159070),(8,t159071)])
theorem t122534_ok : checkTreeNode 11 72 11 [1,5,8,9,7,3,0,2,0,4] [] [] t122534 = true := by
  dsimp only [t122534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159069_ok,t159070_ok,t159071_ok]
  decide +kernel
def t122533 : CertTree := (.advance 5 7 t159068)
theorem t122533_ok : checkTreeNode 11 72 11 [1,5,9,7,0,3,8,2,0,4] [] [] t122533 = true := by
  dsimp only [t122533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159068_ok]
  decide +kernel
def t122532 : CertTree := (.conflictDup 2 4 7 10)
theorem t122532_ok : checkTreeNode 11 72 11 [1,5,7,9,8,3,0,2,10,4] [] [] t122532 = true := by
  decide +kernel
def t122531 : CertTree := (.conflictDup 1 3 6 8)
theorem t122531_ok : checkTreeNode 11 72 11 [1,5,7,9,8,3,10,2,0,4] [] [] t122531 = true := by
  decide +kernel
def t122530 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t122530_ok : checkTreeNode 11 72 11 [1,5,7,9,8,3,0,2,0,4] [10] [] t122530 = true := by
  decide +kernel
def t83916 : CertTree := (.branch false t122569 [(1,t122570),(4,t122571),(6,t122572)])
theorem t83916_ok : checkTreeNode 11 72 10 [1,0,8,6,0,3,0,2,5,4] [] [] t83916 = true := by
  dsimp only [t83916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122569_ok,t122570_ok,t122571_ok,t122572_ok]
  decide +kernel
def t83915 : CertTree := (.branch false t122565 [(1,t122566),(4,t122567),(6,t122568)])
theorem t83915_ok : checkTreeNode 11 72 10 [1,0,6,8,0,3,0,2,5,4] [] [] t83915 = true := by
  dsimp only [t83915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122565_ok,t122566_ok,t122567_ok,t122568_ok]
  decide +kernel
def t83914 : CertTree := (.branch false t122561 [(1,t122562),(3,t122563),(6,t122564)])
theorem t83914_ok : checkTreeNode 11 72 10 [1,0,6,0,5,3,0,2,7,4] [] [] t83914 = true := by
  dsimp only [t83914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122561_ok,t122562_ok,t122563_ok,t122564_ok]
  decide +kernel
def t83913 : CertTree := (.branch false t122557 [(2,t122558),(3,t122559),(6,t122560)])
theorem t83913_ok : checkTreeNode 11 72 10 [1,6,0,0,5,3,0,2,9,4] [] [] t83913 = true := by
  dsimp only [t83913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122557_ok,t122558_ok,t122559_ok,t122560_ok]
  decide +kernel
def t83912 : CertTree := (.dual 9998 [(333,p 0x54a4a0524e29261492913c618830c2),(1667,p 0xa94940d1c318818c2)] [])
theorem t83912_ok : checkTreeNode 11 72 10 [1,6,0,0,5,3,9,2,0,4] [] [] t83912 = true := by
  decide +kernel
def t83911 : CertTree := (.branch false t122553 [(2,t122554),(6,t122555),(8,t122556)])
theorem t83911_ok : checkTreeNode 11 72 10 [1,6,0,9,5,3,0,2,0,4] [] [] t83911 = true := by
  dsimp only [t83911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122553_ok,t122554_ok,t122555_ok,t122556_ok]
  decide +kernel
def t83910 : CertTree := (.branch false t122549 [(3,t122550),(6,t122551),(8,t122552)])
theorem t83910_ok : checkTreeNode 11 72 10 [1,6,9,0,5,3,0,2,0,4] [] [] t83910 = true := by
  dsimp only [t83910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122549_ok,t122550_ok,t122551_ok,t122552_ok]
  decide +kernel
def t83909 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t83909_ok : checkTreeNode 11 72 10 [1,6,0,0,5,3,0,2,0,4] [9] [] t83909 = true := by
  decide +kernel
def t83908 : CertTree := (.branch false t122545 [(2,t122546),(6,t122547),(8,t122548)])
theorem t83908_ok : checkTreeNode 11 72 10 [1,7,0,5,6,3,0,2,0,4] [] [] t83908 = true := by
  dsimp only [t83908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122545_ok,t122546_ok,t122547_ok,t122548_ok]
  decide +kernel
def t83907 : CertTree := (.conflictDup 5 7 8 10)
theorem t83907_ok : checkTreeNode 11 72 10 [1,6,0,5,0,3,9,2,8,4] [] [] t83907 = true := by
  decide +kernel
def t83906 : CertTree := (.conflictDup 4 6 8 10)
theorem t83906_ok : checkTreeNode 11 72 10 [1,6,0,5,9,3,0,2,8,4] [] [] t83906 = true := by
  decide +kernel
def t83905 : CertTree := (.conflictDup 2 4 7 10)
theorem t83905_ok : checkTreeNode 11 72 10 [1,6,9,5,0,3,0,2,8,4] [] [] t83905 = true := by
  decide +kernel
def t83904 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t83904_ok : checkTreeNode 11 72 10 [1,6,0,5,0,3,0,2,8,4] [9] [] t83904 = true := by
  decide +kernel
def t83903 : CertTree := (.conflictDup 5 8 8 10)
theorem t83903_ok : checkTreeNode 11 72 10 [1,6,0,5,0,3,8,2,9,4] [] [] t83903 = true := by
  decide +kernel
def t83902 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t83902_ok : checkTreeNode 11 72 10 [1,6,0,5,9,3,8,2,0,4] [] [] t83902 = true := by
  decide +kernel
def t83901 : CertTree := (.advance 6 8 t122544)
theorem t83901_ok : checkTreeNode 11 72 10 [1,6,9,5,0,3,8,2,0,4] [] [] t83901 = true := by
  dsimp only [t83901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122544_ok]
  decide +kernel
def t83900 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t83900_ok : checkTreeNode 11 72 10 [1,6,0,5,0,3,8,2,0,4] [9] [] t83900 = true := by
  decide +kernel
def t83899 : CertTree := (.conflictDup 3 5 8 10)
theorem t83899_ok : checkTreeNode 11 72 10 [1,6,0,5,8,3,0,2,9,4] [] [] t83899 = true := by
  decide +kernel
def t83898 : CertTree := (.conflictDup 4 6 6 8)
theorem t83898_ok : checkTreeNode 11 72 10 [1,6,0,5,8,3,9,2,0,4] [] [] t83898 = true := by
  decide +kernel
def t83897 : CertTree := (.conflictDup 0 3 3 6)
theorem t83897_ok : checkTreeNode 11 72 10 [1,6,9,5,8,3,0,2,0,4] [] [] t83897 = true := by
  decide +kernel
def t83896 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83896_ok : checkTreeNode 11 72 10 [1,6,0,5,8,3,0,2,0,4] [9] [] t83896 = true := by
  decide +kernel
def t83895 : CertTree := (.branch false t122540 [(3,t122541),(6,t122542),(8,t122543)])
theorem t83895_ok : checkTreeNode 11 72 10 [1,7,5,0,6,3,0,2,0,4] [] [] t83895 = true := by
  dsimp only [t83895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122540_ok,t122541_ok,t122542_ok,t122543_ok]
  decide +kernel
def t83894 : CertTree := (.branch false t122536 [(2,t122537),(4,t122538),(6,t122539)])
theorem t83894_ok : checkTreeNode 11 72 10 [1,5,0,8,0,3,0,2,7,4] [] [] t83894 = true := by
  dsimp only [t83894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122536_ok,t122537_ok,t122538_ok,t122539_ok]
  decide +kernel
def t83893 : CertTree := (.advance 5 7 t122535)
theorem t83893_ok : checkTreeNode 11 72 10 [1,5,0,8,0,3,7,2,0,4] [] [] t83893 = true := by
  dsimp only [t83893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122535_ok]
  decide +kernel
def t83892 : CertTree := (.conflictDup 3 5 7 10)
theorem t83892_ok : checkTreeNode 11 72 10 [1,5,0,8,7,3,0,2,9,4] [] [] t83892 = true := by
  decide +kernel
def t83891 : CertTree := (.dual 9 [(1,p 0x15292814938a4984a4a2c518828c2)] [])
theorem t83891_ok : checkTreeNode 11 72 10 [1,5,0,8,7,3,9,2,0,4] [] [] t83891 = true := by
  decide +kernel
def t83890 : CertTree := (.conflictDup 0 3 3 5)
theorem t83890_ok : checkTreeNode 11 72 10 [1,5,9,8,7,3,0,2,0,4] [] [] t83890 = true := by
  decide +kernel
def t83889 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t83889_ok : checkTreeNode 11 72 10 [1,5,0,8,7,3,0,2,0,4] [9] [] t83889 = true := by
  decide +kernel
def t83888 : CertTree := (.conflictDup 1 3 8 10)
theorem t83888_ok : checkTreeNode 11 72 10 [1,5,8,0,7,3,0,2,9,4] [] [] t83888 = true := by
  decide +kernel
def t83887 : CertTree := (.conflictDup 0 3 5 8)
theorem t83887_ok : checkTreeNode 11 72 10 [1,5,8,0,7,3,9,2,0,4] [] [] t83887 = true := by
  decide +kernel
def t83886 : CertTree := (.advance 4 6 t122534)
theorem t83886_ok : checkTreeNode 11 72 10 [1,5,8,9,7,3,0,2,0,4] [] [] t83886 = true := by
  dsimp only [t83886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122534_ok]
  decide +kernel
def t83885 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t83885_ok : checkTreeNode 11 72 10 [1,5,8,0,7,3,0,2,0,4] [9] [] t83885 = true := by
  decide +kernel
def t83884 : CertTree := (.conflictDup 5 7 8 10)
theorem t83884_ok : checkTreeNode 11 72 10 [1,5,0,7,0,3,9,2,8,4] [] [] t83884 = true := by
  decide +kernel
def t83883 : CertTree := (.conflictDup 4 6 8 10)
theorem t83883_ok : checkTreeNode 11 72 10 [1,5,0,7,9,3,0,2,8,4] [] [] t83883 = true := by
  decide +kernel
def t83882 : CertTree := (.conflictDup 1 3 7 10)
theorem t83882_ok : checkTreeNode 11 72 10 [1,5,9,7,0,3,0,2,8,4] [] [] t83882 = true := by
  decide +kernel
def t83881 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t83881_ok : checkTreeNode 11 72 10 [1,5,0,7,0,3,0,2,8,4] [9] [] t83881 = true := by
  decide +kernel
def t83880 : CertTree := (.conflictDup 5 8 8 10)
theorem t83880_ok : checkTreeNode 11 72 10 [1,5,0,7,0,3,8,2,9,4] [] [] t83880 = true := by
  decide +kernel
def t83879 : CertTree := (.dual 9 [(1,p 0x15292814938a4984a4a2c518828c2)] [])
theorem t83879_ok : checkTreeNode 11 72 10 [1,5,0,7,9,3,8,2,0,4] [] [] t83879 = true := by
  decide +kernel
def t83878 : CertTree := (.advance 6 8 t122533)
theorem t83878_ok : checkTreeNode 11 72 10 [1,5,9,7,0,3,8,2,0,4] [] [] t83878 = true := by
  dsimp only [t83878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122533_ok]
  decide +kernel
def t83877 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t83877_ok : checkTreeNode 11 72 10 [1,5,0,7,0,3,8,2,0,4] [9] [] t83877 = true := by
  decide +kernel
def t83876 : CertTree := (.conflictDup 3 5 7 10)
theorem t83876_ok : checkTreeNode 11 72 10 [1,5,0,7,8,3,0,2,9,4] [] [] t83876 = true := by
  decide +kernel
def t83875 : CertTree := (.conflictDup 4 6 6 8)
theorem t83875_ok : checkTreeNode 11 72 10 [1,5,0,7,8,3,9,2,0,4] [] [] t83875 = true := by
  decide +kernel
def t83874 : CertTree := (.conflictDup 0 3 3 5)
theorem t83874_ok : checkTreeNode 11 72 10 [1,5,9,7,8,3,0,2,0,4] [] [] t83874 = true := by
  decide +kernel
def t83873 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t83873_ok : checkTreeNode 11 72 10 [1,5,0,7,8,3,0,2,0,4] [9] [] t83873 = true := by
  decide +kernel
def t83872 : CertTree := (.conflictDup 1 3 8 10)
theorem t83872_ok : checkTreeNode 11 72 10 [1,5,8,7,0,3,0,2,9,4] [] [] t83872 = true := by
  decide +kernel
def t83871 : CertTree := (.conflictDup 0 3 5 8)
theorem t83871_ok : checkTreeNode 11 72 10 [1,5,8,7,0,3,9,2,0,4] [] [] t83871 = true := by
  decide +kernel
def t83870 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t83870_ok : checkTreeNode 11 72 10 [1,5,8,7,9,3,0,2,0,4] [] [] t83870 = true := by
  decide +kernel
def t83869 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t83869_ok : checkTreeNode 11 72 10 [1,5,8,7,0,3,0,2,0,4] [9] [] t83869 = true := by
  decide +kernel
def t83868 : CertTree := (.conflictDup 0 3 8 10)
theorem t83868_ok : checkTreeNode 11 72 10 [1,5,7,0,8,3,0,2,9,4] [] [] t83868 = true := by
  decide +kernel
def t83867 : CertTree := (.conflictDup 4 6 6 8)
theorem t83867_ok : checkTreeNode 11 72 10 [1,5,7,0,8,3,9,2,0,4] [] [] t83867 = true := by
  decide +kernel
def t83866 : CertTree := (.branch false t122530 [(6,t122531),(8,t122532)])
theorem t83866_ok : checkTreeNode 11 72 10 [1,5,7,9,8,3,0,2,0,4] [] [] t83866 = true := by
  dsimp only [t83866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122530_ok,t122531_ok,t122532_ok]
  decide +kernel
def t83865 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t83865_ok : checkTreeNode 11 72 10 [1,5,7,0,8,3,0,2,0,4] [9] [] t83865 = true := by
  decide +kernel
def t83864 : CertTree := (.conflictDup 0 3 8 10)
theorem t83864_ok : checkTreeNode 11 72 10 [1,5,7,8,0,3,0,2,9,4] [] [] t83864 = true := by
  decide +kernel
def t83863 : CertTree := (.conflictDup 1 3 5 7)
theorem t83863_ok : checkTreeNode 11 72 10 [1,5,7,8,0,3,9,2,0,4] [] [] t83863 = true := by
  decide +kernel
def t83862 : CertTree := (.conflictDup 1 3 4 6)
theorem t83862_ok : checkTreeNode 11 72 10 [1,5,7,8,9,3,0,2,0,4] [] [] t83862 = true := by
  decide +kernel
def t83861 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t83861_ok : checkTreeNode 11 72 10 [1,5,7,8,0,3,0,2,0,4] [9] [] t83861 = true := by
  decide +kernel
def t49877 : CertTree := (.conflictDup 5 7 7 10)
theorem t49877_ok : checkTreeNode 11 72 9 [1,0,0,6,0,3,8,2,5,4] [] [] t49877 = true := by
  decide +kernel
def t49876 : CertTree := (.conflictDup 4 6 7 10)
theorem t49876_ok : checkTreeNode 11 72 9 [1,0,0,6,8,3,0,2,5,4] [] [] t49876 = true := by
  decide +kernel
def t49875 : CertTree := (.advance 8 10 t83916)
theorem t49875_ok : checkTreeNode 11 72 9 [1,0,8,6,0,3,0,2,5,4] [] [] t49875 = true := by
  dsimp only [t49875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83916_ok]
  decide +kernel
def t49874 : CertTree := (.conflictDup 0 2 8 10)
theorem t49874_ok : checkTreeNode 11 72 9 [1,8,0,6,0,3,0,2,5,4] [] [] t49874 = true := by
  decide +kernel
def t49873 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t49873_ok : checkTreeNode 11 72 9 [1,0,0,6,0,3,0,2,5,4] [8] [] t49873 = true := by
  decide +kernel
def t49872 : CertTree := (.conflictDup 5 7 7 10)
theorem t49872_ok : checkTreeNode 11 72 9 [1,0,6,0,0,3,8,2,5,4] [] [] t49872 = true := by
  decide +kernel
def t49871 : CertTree := (.conflictDup 4 6 7 10)
theorem t49871_ok : checkTreeNode 11 72 9 [1,0,6,0,8,3,0,2,5,4] [] [] t49871 = true := by
  decide +kernel
def t49870 : CertTree := (.advance 8 10 t83915)
theorem t49870_ok : checkTreeNode 11 72 9 [1,0,6,8,0,3,0,2,5,4] [] [] t49870 = true := by
  dsimp only [t49870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83915_ok]
  decide +kernel
def t49869 : CertTree := (.conflictDup 0 2 8 10)
theorem t49869_ok : checkTreeNode 11 72 9 [1,8,6,0,0,3,0,2,5,4] [] [] t49869 = true := by
  decide +kernel
def t49868 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t49868_ok : checkTreeNode 11 72 9 [1,0,6,0,0,3,0,2,5,4] [8] [] t49868 = true := by
  decide +kernel
def t49867 : CertTree := (.advance 7 9 t83914)
theorem t49867_ok : checkTreeNode 11 72 9 [1,0,6,0,5,3,0,2,7,4] [] [] t49867 = true := by
  dsimp only [t49867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83914_ok]
  decide +kernel
def t49866 : CertTree := (.branch false t83909 [(2,t83910),(3,t83911),(6,t83912),(8,t83913)])
theorem t49866_ok : checkTreeNode 11 72 9 [1,6,0,0,5,3,0,2,0,4] [] [] t49866 = true := by
  dsimp only [t49866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83909_ok,t83910_ok,t83911_ok,t83912_ok,t83913_ok]
  decide +kernel
def t49865 : CertTree := (.advance 4 6 t83908)
theorem t49865_ok : checkTreeNode 11 72 9 [1,7,0,5,6,3,0,2,0,4] [] [] t49865 = true := by
  dsimp only [t49865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83908_ok]
  decide +kernel
def t49864 : CertTree := (.branch false t83904 [(2,t83905),(4,t83906),(6,t83907)])
theorem t49864_ok : checkTreeNode 11 72 9 [1,6,0,5,0,3,0,2,8,4] [] [] t49864 = true := by
  dsimp only [t49864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83904_ok,t83905_ok,t83906_ok,t83907_ok]
  decide +kernel
def t49863 : CertTree := (.branch false t83900 [(2,t83901),(4,t83902),(8,t83903)])
theorem t49863_ok : checkTreeNode 11 72 9 [1,6,0,5,0,3,8,2,0,4] [] [] t49863 = true := by
  dsimp only [t49863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83900_ok,t83901_ok,t83902_ok,t83903_ok]
  decide +kernel
def t49862 : CertTree := (.branch false t83896 [(2,t83897),(6,t83898),(8,t83899)])
theorem t49862_ok : checkTreeNode 11 72 9 [1,6,0,5,8,3,0,2,0,4] [] [] t49862 = true := by
  dsimp only [t49862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83896_ok,t83897_ok,t83898_ok,t83899_ok]
  decide +kernel
def t49861 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t49861_ok : checkTreeNode 11 72 9 [1,6,8,5,0,3,0,2,0,4] [] [] t49861 = true := by
  decide +kernel
def t49860 : CertTree := (.dual 10 [(1,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824318818c2)] [])
theorem t49860_ok : checkTreeNode 11 72 9 [1,6,0,5,0,3,0,2,0,4] [8] [] t49860 = true := by
  decide +kernel
def t49859 : CertTree := (.advance 4 6 t83895)
theorem t49859_ok : checkTreeNode 11 72 9 [1,7,5,0,6,3,0,2,0,4] [] [] t49859 = true := by
  dsimp only [t49859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83895_ok]
  decide +kernel
def t49858 : CertTree := (.conflictDup 0 3 8 10)
theorem t49858_ok : checkTreeNode 11 72 9 [1,6,5,0,0,3,0,2,8,4] [] [] t49858 = true := by
  decide +kernel
def t49857 : CertTree := (.conflictDup 1 3 5 7)
theorem t49857_ok : checkTreeNode 11 72 9 [1,6,5,0,0,3,8,2,0,4] [] [] t49857 = true := by
  decide +kernel
def t49856 : CertTree := (.conflictDup 1 3 4 6)
theorem t49856_ok : checkTreeNode 11 72 9 [1,6,5,0,8,3,0,2,0,4] [] [] t49856 = true := by
  decide +kernel
def t49855 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t49855_ok : checkTreeNode 11 72 9 [1,6,5,8,0,3,0,2,0,4] [] [] t49855 = true := by
  decide +kernel
def t49854 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t49854_ok : checkTreeNode 11 72 9 [1,6,5,0,0,3,0,2,0,4] [8] [] t49854 = true := by
  decide +kernel
def t49853 : CertTree := (.conflictDup 5 7 8 10)
theorem t49853_ok : checkTreeNode 11 72 9 [1,5,0,0,0,3,8,2,7,4] [] [] t49853 = true := by
  decide +kernel
def t49852 : CertTree := (.conflictDup 4 6 8 10)
theorem t49852_ok : checkTreeNode 11 72 9 [1,5,0,0,8,3,0,2,7,4] [] [] t49852 = true := by
  decide +kernel
def t49851 : CertTree := (.advance 7 9 t83894)
theorem t49851_ok : checkTreeNode 11 72 9 [1,5,0,8,0,3,0,2,7,4] [] [] t49851 = true := by
  dsimp only [t49851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83894_ok]
  decide +kernel
def t49850 : CertTree := (.conflictDup 1 3 7 10)
theorem t49850_ok : checkTreeNode 11 72 9 [1,5,8,0,0,3,0,2,7,4] [] [] t49850 = true := by
  decide +kernel
def t49849 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t49849_ok : checkTreeNode 11 72 9 [1,5,0,0,0,3,0,2,7,4] [8] [] t49849 = true := by
  decide +kernel
def t49848 : CertTree := (.conflictDup 5 8 8 10)
theorem t49848_ok : checkTreeNode 11 72 9 [1,5,0,0,0,3,7,2,8,4] [] [] t49848 = true := by
  decide +kernel
def t49847 : CertTree := (.dual 4 [(1,p 0xa94940d24318818c2)] [])
theorem t49847_ok : checkTreeNode 11 72 9 [1,5,0,0,8,3,7,2,0,4] [] [] t49847 = true := by
  decide +kernel
def t49846 : CertTree := (.advance 6 8 t83893)
theorem t49846_ok : checkTreeNode 11 72 9 [1,5,0,8,0,3,7,2,0,4] [] [] t49846 = true := by
  dsimp only [t49846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83893_ok]
  decide +kernel
def t49845 : CertTree := (.dual 2 [(1,p 0x132528162108),(1,p 0x162108)] [])
theorem t49845_ok : checkTreeNode 11 72 9 [1,5,8,0,0,3,7,2,0,4] [] [] t49845 = true := by
  decide +kernel
def t49844 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t49844_ok : checkTreeNode 11 72 9 [1,5,0,0,0,3,7,2,0,4] [8] [] t49844 = true := by
  decide +kernel
def t49843 : CertTree := (.conflictDup 4 6 7 9)
theorem t49843_ok : checkTreeNode 11 72 9 [1,5,0,0,7,3,0,2,8,4] [] [] t49843 = true := by
  decide +kernel
def t49842 : CertTree := (.conflictDup 4 6 6 8)
theorem t49842_ok : checkTreeNode 11 72 9 [1,5,0,0,7,3,8,2,0,4] [] [] t49842 = true := by
  decide +kernel
def t49841 : CertTree := (.branch false t83889 [(2,t83890),(6,t83891),(8,t83892)])
theorem t49841_ok : checkTreeNode 11 72 9 [1,5,0,8,7,3,0,2,0,4] [] [] t49841 = true := by
  dsimp only [t49841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83889_ok,t83890_ok,t83891_ok,t83892_ok]
  decide +kernel
def t49840 : CertTree := (.branch false t83885 [(3,t83886),(6,t83887),(8,t83888)])
theorem t49840_ok : checkTreeNode 11 72 9 [1,5,8,0,7,3,0,2,0,4] [] [] t49840 = true := by
  dsimp only [t49840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83885_ok,t83886_ok,t83887_ok,t83888_ok]
  decide +kernel
def t49839 : CertTree := (.dual 10005 [(556,p 0xa94941528e614728f34618830c2),(555,p 0xa94940f1ce60e728d1c318818c2),(556,p 0x54a4a078e730b1c318818c2)] [])
theorem t49839_ok : checkTreeNode 11 72 9 [1,5,0,0,7,3,0,2,0,4] [8] [] t49839 = true := by
  decide +kernel
def t49838 : CertTree := (.branch false t83881 [(2,t83882),(4,t83883),(6,t83884)])
theorem t49838_ok : checkTreeNode 11 72 9 [1,5,0,7,0,3,0,2,8,4] [] [] t49838 = true := by
  dsimp only [t49838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83881_ok,t83882_ok,t83883_ok,t83884_ok]
  decide +kernel
def t49837 : CertTree := (.branch false t83877 [(2,t83878),(4,t83879),(8,t83880)])
theorem t49837_ok : checkTreeNode 11 72 9 [1,5,0,7,0,3,8,2,0,4] [] [] t49837 = true := by
  dsimp only [t49837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83877_ok,t83878_ok,t83879_ok,t83880_ok]
  decide +kernel
def t49836 : CertTree := (.branch false t83873 [(2,t83874),(6,t83875),(8,t83876)])
theorem t49836_ok : checkTreeNode 11 72 9 [1,5,0,7,8,3,0,2,0,4] [] [] t49836 = true := by
  dsimp only [t49836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83873_ok,t83874_ok,t83875_ok,t83876_ok]
  decide +kernel
def t49835 : CertTree := (.branch false t83869 [(4,t83870),(6,t83871),(8,t83872)])
theorem t49835_ok : checkTreeNode 11 72 9 [1,5,8,7,0,3,0,2,0,4] [] [] t49835 = true := by
  dsimp only [t49835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83869_ok,t83870_ok,t83871_ok,t83872_ok]
  decide +kernel
def t49834 : CertTree := (.dual 10 [(1,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824318818c2)] [])
theorem t49834_ok : checkTreeNode 11 72 9 [1,5,0,7,0,3,0,2,0,4] [8] [] t49834 = true := by
  decide +kernel
def t49833 : CertTree := (.conflictDup 1 3 8 10)
theorem t49833_ok : checkTreeNode 11 72 9 [1,5,7,0,0,3,0,2,8,4] [] [] t49833 = true := by
  decide +kernel
def t49832 : CertTree := (.conflictDup 0 3 5 8)
theorem t49832_ok : checkTreeNode 11 72 9 [1,5,7,0,0,3,8,2,0,4] [] [] t49832 = true := by
  decide +kernel
def t49831 : CertTree := (.branch false t83865 [(3,t83866),(6,t83867),(8,t83868)])
theorem t49831_ok : checkTreeNode 11 72 9 [1,5,7,0,8,3,0,2,0,4] [] [] t49831 = true := by
  dsimp only [t49831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83865_ok,t83866_ok,t83867_ok,t83868_ok]
  decide +kernel
def t49830 : CertTree := (.branch false t83861 [(4,t83862),(6,t83863),(8,t83864)])
theorem t49830_ok : checkTreeNode 11 72 9 [1,5,7,8,0,3,0,2,0,4] [] [] t49830 = true := by
  dsimp only [t49830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83861_ok,t83862_ok,t83863_ok,t83864_ok]
  decide +kernel
def t49829 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t49829_ok : checkTreeNode 11 72 9 [1,5,7,0,0,3,0,2,0,4] [8] [] t49829 = true := by
  decide +kernel
def t25470 : CertTree := (.branch false t49873 [(1,t49874),(2,t49875),(4,t49876),(6,t49877)])
theorem t25470_ok : checkTreeNode 11 72 8 [1,0,0,6,0,3,0,2,5,4] [] [] t25470 = true := by
  dsimp only [t25470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49873_ok,t49874_ok,t49875_ok,t49876_ok,t49877_ok]
  decide +kernel
def t25469 : CertTree := (.branch false t49868 [(1,t49869),(3,t49870),(4,t49871),(6,t49872)])
theorem t25469_ok : checkTreeNode 11 72 8 [1,0,6,0,0,3,0,2,5,4] [] [] t25469 = true := by
  dsimp only [t25469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49868_ok,t49869_ok,t49870_ok,t49871_ok,t49872_ok]
  decide +kernel
def t25468 : CertTree := (.conflictDup 3 5 8 10)
theorem t25468_ok : checkTreeNode 11 72 8 [1,0,0,6,5,3,0,2,7,4] [] [] t25468 = true := by
  decide +kernel
def t25467 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t25467_ok : checkTreeNode 11 72 8 [1,0,0,6,5,3,7,2,0,4] [] [] t25467 = true := by
  decide +kernel
def t25466 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t25466_ok : checkTreeNode 11 72 8 [1,0,7,6,5,3,0,2,0,4] [] [] t25466 = true := by
  decide +kernel
def t25465 : CertTree := (.conflictDup 0 2 4 6)
theorem t25465_ok : checkTreeNode 11 72 8 [1,7,0,6,5,3,0,2,0,4] [] [] t25465 = true := by
  decide +kernel
def t25464 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t25464_ok : checkTreeNode 11 72 8 [1,0,0,6,5,3,0,2,0,4] [7] [] t25464 = true := by
  decide +kernel
def t25463 : CertTree := (.advance 4 6 t49867)
theorem t25463_ok : checkTreeNode 11 72 8 [1,0,6,0,5,3,0,2,7,4] [] [] t25463 = true := by
  dsimp only [t25463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49867_ok]
  decide +kernel
def t25462 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t25462_ok : checkTreeNode 11 72 8 [1,0,6,0,5,3,7,2,0,4] [] [] t25462 = true := by
  decide +kernel
def t25461 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t25461_ok : checkTreeNode 11 72 8 [1,0,6,7,5,3,0,2,0,4] [] [] t25461 = true := by
  decide +kernel
def t25460 : CertTree := (.conflictDup 0 2 4 6)
theorem t25460_ok : checkTreeNode 11 72 8 [1,7,6,0,5,3,0,2,0,4] [] [] t25460 = true := by
  decide +kernel
def t25459 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t25459_ok : checkTreeNode 11 72 8 [1,0,6,0,5,3,0,2,0,4] [7] [] t25459 = true := by
  decide +kernel
def t25458 : CertTree := (.advance 4 6 t49866)
theorem t25458_ok : checkTreeNode 11 72 8 [1,6,0,0,5,3,0,2,0,4] [] [] t25458 = true := by
  dsimp only [t25458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49866_ok]
  decide +kernel
def t25457 : CertTree := (.conflictDup 5 7 8 10)
theorem t25457_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,7,2,6,4] [] [] t25457 = true := by
  decide +kernel
def t25456 : CertTree := (.conflictDup 4 6 8 10)
theorem t25456_ok : checkTreeNode 11 72 8 [1,0,0,5,7,3,0,2,6,4] [] [] t25456 = true := by
  decide +kernel
def t25455 : CertTree := (.conflictDup 2 4 7 10)
theorem t25455_ok : checkTreeNode 11 72 8 [1,0,7,5,0,3,0,2,6,4] [] [] t25455 = true := by
  decide +kernel
def t25454 : CertTree := (.conflictDup 0 2 7 9)
theorem t25454_ok : checkTreeNode 11 72 8 [1,7,0,5,0,3,0,2,6,4] [] [] t25454 = true := by
  decide +kernel
def t25453 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t25453_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,0,2,6,4] [7] [] t25453 = true := by
  decide +kernel
def t25452 : CertTree := (.conflictDup 3 5 8 10)
theorem t25452_ok : checkTreeNode 11 72 8 [1,0,0,5,6,3,0,2,7,4] [] [] t25452 = true := by
  decide +kernel
def t25451 : CertTree := (.conflictDup 4 6 6 8)
theorem t25451_ok : checkTreeNode 11 72 8 [1,0,0,5,6,3,7,2,0,4] [] [] t25451 = true := by
  decide +kernel
def t25450 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t25450_ok : checkTreeNode 11 72 8 [1,0,7,5,6,3,0,2,0,4] [] [] t25450 = true := by
  decide +kernel
def t25449 : CertTree := (.advance 0 2 t49865)
theorem t25449_ok : checkTreeNode 11 72 8 [1,7,0,5,6,3,0,2,0,4] [] [] t25449 = true := by
  dsimp only [t25449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49865_ok]
  decide +kernel
def t25448 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t25448_ok : checkTreeNode 11 72 8 [1,0,0,5,6,3,0,2,0,4] [7] [] t25448 = true := by
  decide +kernel
def t25447 : CertTree := (.conflictDup 2 4 8 10)
theorem t25447_ok : checkTreeNode 11 72 8 [1,0,6,5,0,3,0,2,7,4] [] [] t25447 = true := by
  decide +kernel
def t25446 : CertTree := (.dual 10003 [(1071,p 0x54a4a0524e252622314814a3122082),(358,p 0x54a4a0524e252622294814a3122082),(357,p 0x14a50e1882)] [])
theorem t25446_ok : checkTreeNode 11 72 8 [1,0,6,5,0,3,7,2,0,4] [] [] t25446 = true := by
  decide +kernel
def t25445 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t25445_ok : checkTreeNode 11 72 8 [1,0,6,5,7,3,0,2,0,4] [] [] t25445 = true := by
  decide +kernel
def t25444 : CertTree := (.dual 5 [(1,p 0x1529282641cc3462902946)] [])
theorem t25444_ok : checkTreeNode 11 72 8 [1,7,6,5,0,3,0,2,0,4] [] [] t25444 = true := by
  decide +kernel
def t25443 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t25443_ok : checkTreeNode 11 72 8 [1,0,6,5,0,3,0,2,0,4] [7] [] t25443 = true := by
  decide +kernel
def t25442 : CertTree := (.branch false t49860 [(2,t49861),(4,t49862),(6,t49863),(8,t49864)])
theorem t25442_ok : checkTreeNode 11 72 8 [1,6,0,5,0,3,0,2,0,4] [] [] t25442 = true := by
  dsimp only [t25442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49860_ok,t49861_ok,t49862_ok,t49863_ok,t49864_ok]
  decide +kernel
def t25441 : CertTree := (.conflictDup 5 7 8 10)
theorem t25441_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,7,2,6,4] [] [] t25441 = true := by
  decide +kernel
def t25440 : CertTree := (.conflictDup 4 6 8 10)
theorem t25440_ok : checkTreeNode 11 72 8 [1,0,5,0,7,3,0,2,6,4] [] [] t25440 = true := by
  decide +kernel
def t25439 : CertTree := (.conflictDup 2 4 7 10)
theorem t25439_ok : checkTreeNode 11 72 8 [1,0,5,7,0,3,0,2,6,4] [] [] t25439 = true := by
  decide +kernel
def t25438 : CertTree := (.conflictDup 1 3 7 10)
theorem t25438_ok : checkTreeNode 11 72 8 [1,7,5,0,0,3,0,2,6,4] [] [] t25438 = true := by
  decide +kernel
def t25437 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t25437_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,0,2,6,4] [7] [] t25437 = true := by
  decide +kernel
def t25436 : CertTree := (.conflictDup 4 6 7 9)
theorem t25436_ok : checkTreeNode 11 72 8 [1,0,5,0,6,3,0,2,7,4] [] [] t25436 = true := by
  decide +kernel
def t25435 : CertTree := (.conflictDup 4 6 6 8)
theorem t25435_ok : checkTreeNode 11 72 8 [1,0,5,0,6,3,7,2,0,4] [] [] t25435 = true := by
  decide +kernel
def t25434 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t25434_ok : checkTreeNode 11 72 8 [1,0,5,7,6,3,0,2,0,4] [] [] t25434 = true := by
  decide +kernel
def t25433 : CertTree := (.advance 0 2 t49859)
theorem t25433_ok : checkTreeNode 11 72 8 [1,7,5,0,6,3,0,2,0,4] [] [] t25433 = true := by
  dsimp only [t25433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49859_ok]
  decide +kernel
def t25432 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t25432_ok : checkTreeNode 11 72 8 [1,0,5,0,6,3,0,2,0,4] [7] [] t25432 = true := by
  decide +kernel
def t25431 : CertTree := (.conflictDup 2 4 8 10)
theorem t25431_ok : checkTreeNode 11 72 8 [1,0,5,6,0,3,0,2,7,4] [] [] t25431 = true := by
  decide +kernel
def t25430 : CertTree := (.dual 10003 [(1071,p 0x54a4a0524e252622314814a3122082),(358,p 0x54a4a0524e252622294814a3122082),(357,p 0x14a50e1882)] [])
theorem t25430_ok : checkTreeNode 11 72 8 [1,0,5,6,0,3,7,2,0,4] [] [] t25430 = true := by
  decide +kernel
def t25429 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t25429_ok : checkTreeNode 11 72 8 [1,0,5,6,7,3,0,2,0,4] [] [] t25429 = true := by
  decide +kernel
def t25428 : CertTree := (.dual 5 [(1,p 0x1529282641cc3462902946)] [])
theorem t25428_ok : checkTreeNode 11 72 8 [1,7,5,6,0,3,0,2,0,4] [] [] t25428 = true := by
  decide +kernel
def t25427 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t25427_ok : checkTreeNode 11 72 8 [1,0,5,6,0,3,0,2,0,4] [7] [] t25427 = true := by
  decide +kernel
def t25426 : CertTree := (.branch false t49854 [(3,t49855),(4,t49856),(6,t49857),(8,t49858)])
theorem t25426_ok : checkTreeNode 11 72 8 [1,6,5,0,0,3,0,2,0,4] [] [] t25426 = true := by
  dsimp only [t25426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49854_ok,t49855_ok,t49856_ok,t49857_ok,t49858_ok]
  decide +kernel
def t25425 : CertTree := (.branch false t49849 [(2,t49850),(3,t49851),(4,t49852),(6,t49853)])
theorem t25425_ok : checkTreeNode 11 72 8 [1,5,0,0,0,3,0,2,7,4] [] [] t25425 = true := by
  dsimp only [t25425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49849_ok,t49850_ok,t49851_ok,t49852_ok,t49853_ok]
  decide +kernel
def t25424 : CertTree := (.branch false t49844 [(2,t49845),(3,t49846),(4,t49847),(8,t49848)])
theorem t25424_ok : checkTreeNode 11 72 8 [1,5,0,0,0,3,7,2,0,4] [] [] t25424 = true := by
  dsimp only [t25424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49844_ok,t49845_ok,t49846_ok,t49847_ok,t49848_ok]
  decide +kernel
def t25423 : CertTree := (.branch false t49839 [(2,t49840),(3,t49841),(6,t49842),(8,t49843)])
theorem t25423_ok : checkTreeNode 11 72 8 [1,5,0,0,7,3,0,2,0,4] [] [] t25423 = true := by
  dsimp only [t25423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49839_ok,t49840_ok,t49841_ok,t49842_ok,t49843_ok]
  decide +kernel
def t25422 : CertTree := (.branch false t49834 [(2,t49835),(4,t49836),(6,t49837),(8,t49838)])
theorem t25422_ok : checkTreeNode 11 72 8 [1,5,0,7,0,3,0,2,0,4] [] [] t25422 = true := by
  dsimp only [t25422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49834_ok,t49835_ok,t49836_ok,t49837_ok,t49838_ok]
  decide +kernel
def t25421 : CertTree := (.branch false t49829 [(3,t49830),(4,t49831),(6,t49832),(8,t49833)])
theorem t25421_ok : checkTreeNode 11 72 8 [1,5,7,0,0,3,0,2,0,4] [] [] t25421 = true := by
  dsimp only [t25421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49829_ok,t49830_ok,t49831_ok,t49832_ok,t49833_ok]
  decide +kernel
def t25420 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t25420_ok : checkTreeNode 11 72 8 [1,5,0,0,0,3,0,2,0,4] [7] [] t25420 = true := by
  decide +kernel
def t10330 : CertTree := (.conflictDup 5 7 8 10)
theorem t10330_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,6,2,5,4] [] [] t10330 = true := by
  decide +kernel
def t10329 : CertTree := (.conflictDup 4 6 8 10)
theorem t10329_ok : checkTreeNode 11 72 7 [1,0,0,0,6,3,0,2,5,4] [] [] t10329 = true := by
  decide +kernel
def t10328 : CertTree := (.advance 7 9 t25470)
theorem t10328_ok : checkTreeNode 11 72 7 [1,0,0,6,0,3,0,2,5,4] [] [] t10328 = true := by
  dsimp only [t10328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25470_ok]
  decide +kernel
def t10327 : CertTree := (.advance 7 9 t25469)
theorem t10327_ok : checkTreeNode 11 72 7 [1,0,6,0,0,3,0,2,5,4] [] [] t10327 = true := by
  dsimp only [t10327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25469_ok]
  decide +kernel
def t10326 : CertTree := (.conflictDup 0 2 7 9)
theorem t10326_ok : checkTreeNode 11 72 7 [1,6,0,0,0,3,0,2,5,4] [] [] t10326 = true := by
  decide +kernel
def t10325 : CertTree := (.dual 30 [(1,p 0x54a39889e6962882),(2,p 0x54839879a5922082),(2,p 0x3c739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t10325_ok : checkTreeNode 11 72 7 [1,0,0,0,0,3,0,2,5,4] [6] [] t10325 = true := by
  decide +kernel
def t10324 : CertTree := (.conflictDup 4 6 7 9)
theorem t10324_ok : checkTreeNode 11 72 7 [1,0,0,0,5,3,0,2,6,4] [] [] t10324 = true := by
  decide +kernel
def t10323 : CertTree := (.conflictDup 4 6 6 8)
theorem t10323_ok : checkTreeNode 11 72 7 [1,0,0,0,5,3,6,2,0,4] [] [] t10323 = true := by
  decide +kernel
def t10322 : CertTree := (.branch false t25464 [(1,t25465),(2,t25466),(6,t25467),(8,t25468)])
theorem t10322_ok : checkTreeNode 11 72 7 [1,0,0,6,5,3,0,2,0,4] [] [] t10322 = true := by
  dsimp only [t10322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25464_ok,t25465_ok,t25466_ok,t25467_ok,t25468_ok]
  decide +kernel
def t10321 : CertTree := (.branch false t25459 [(1,t25460),(3,t25461),(6,t25462),(8,t25463)])
theorem t10321_ok : checkTreeNode 11 72 7 [1,0,6,0,5,3,0,2,0,4] [] [] t10321 = true := by
  dsimp only [t10321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25459_ok,t25460_ok,t25461_ok,t25462_ok,t25463_ok]
  decide +kernel
def t10320 : CertTree := (.advance 0 2 t25458)
theorem t10320_ok : checkTreeNode 11 72 7 [1,6,0,0,5,3,0,2,0,4] [] [] t10320 = true := by
  dsimp only [t10320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25458_ok]
  decide +kernel
def t10319 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t10319_ok : checkTreeNode 11 72 7 [1,0,0,0,5,3,0,2,0,4] [6] [] t10319 = true := by
  decide +kernel
def t10318 : CertTree := (.branch false t25453 [(1,t25454),(2,t25455),(4,t25456),(6,t25457)])
theorem t10318_ok : checkTreeNode 11 72 7 [1,0,0,5,0,3,0,2,6,4] [] [] t10318 = true := by
  dsimp only [t10318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25453_ok,t25454_ok,t25455_ok,t25456_ok,t25457_ok]
  decide +kernel
def t10317 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t10317_ok : checkTreeNode 11 72 7 [1,0,0,5,0,3,6,2,0,4] [] [] t10317 = true := by
  decide +kernel
def t10316 : CertTree := (.branch false t25448 [(1,t25449),(2,t25450),(6,t25451),(8,t25452)])
theorem t10316_ok : checkTreeNode 11 72 7 [1,0,0,5,6,3,0,2,0,4] [] [] t10316 = true := by
  dsimp only [t10316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25448_ok,t25449_ok,t25450_ok,t25451_ok,t25452_ok]
  decide +kernel
def t10315 : CertTree := (.branch false t25443 [(1,t25444),(4,t25445),(6,t25446),(8,t25447)])
theorem t10315_ok : checkTreeNode 11 72 7 [1,0,6,5,0,3,0,2,0,4] [] [] t10315 = true := by
  dsimp only [t10315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25443_ok,t25444_ok,t25445_ok,t25446_ok,t25447_ok]
  decide +kernel
def t10314 : CertTree := (.advance 0 2 t25442)
theorem t10314_ok : checkTreeNode 11 72 7 [1,6,0,5,0,3,0,2,0,4] [] [] t10314 = true := by
  dsimp only [t10314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25442_ok]
  decide +kernel
def t10313 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t10313_ok : checkTreeNode 11 72 7 [1,0,0,5,0,3,0,2,0,4] [6] [] t10313 = true := by
  decide +kernel
def t10312 : CertTree := (.branch false t25437 [(1,t25438),(3,t25439),(4,t25440),(6,t25441)])
theorem t10312_ok : checkTreeNode 11 72 7 [1,0,5,0,0,3,0,2,6,4] [] [] t10312 = true := by
  dsimp only [t10312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25437_ok,t25438_ok,t25439_ok,t25440_ok,t25441_ok]
  decide +kernel
def t10311 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c44f1483122082),(1,p 0x525234910830e1882)] [])
theorem t10311_ok : checkTreeNode 11 72 7 [1,0,5,0,0,3,6,2,0,4] [] [] t10311 = true := by
  decide +kernel
def t10310 : CertTree := (.branch false t25432 [(1,t25433),(3,t25434),(6,t25435),(8,t25436)])
theorem t10310_ok : checkTreeNode 11 72 7 [1,0,5,0,6,3,0,2,0,4] [] [] t10310 = true := by
  dsimp only [t10310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25432_ok,t25433_ok,t25434_ok,t25435_ok,t25436_ok]
  decide +kernel
def t10309 : CertTree := (.branch false t25427 [(1,t25428),(4,t25429),(6,t25430),(8,t25431)])
theorem t10309_ok : checkTreeNode 11 72 7 [1,0,5,6,0,3,0,2,0,4] [] [] t10309 = true := by
  dsimp only [t10309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25427_ok,t25428_ok,t25429_ok,t25430_ok,t25431_ok]
  decide +kernel
def t10308 : CertTree := (.advance 0 2 t25426)
theorem t10308_ok : checkTreeNode 11 72 7 [1,6,5,0,0,3,0,2,0,4] [] [] t10308 = true := by
  dsimp only [t10308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25426_ok]
  decide +kernel
def t10307 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t10307_ok : checkTreeNode 11 72 7 [1,0,5,0,0,3,0,2,0,4] [6] [] t10307 = true := by
  decide +kernel
def t10306 : CertTree := (.branch false t25420 [(2,t25421),(3,t25422),(4,t25423),(6,t25424),(8,t25425)])
theorem t10306_ok : checkTreeNode 11 72 7 [1,5,0,0,0,3,0,2,0,4] [] [] t10306 = true := by
  dsimp only [t10306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25420_ok,t25421_ok,t25422_ok,t25423_ok,t25424_ok,t25425_ok]
  decide +kernel
def t3254 : CertTree := (.branch false t10325 [(1,t10326),(2,t10327),(3,t10328),(4,t10329),(6,t10330)])
theorem t3254_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,0,2,5,4] [] [] t3254 = true := by
  dsimp only [t3254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10325_ok,t10326_ok,t10327_ok,t10328_ok,t10329_ok,t10330_ok]
  decide +kernel
def t3253 : CertTree := (.dual 10001 [(435,p 0x15292814938a4988a26922082),(652,p 0x15292814938a49889a4922082),(435,p 0x5494a069248e1882),(869,p 0x59238a1082)] [])
theorem t3253_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,5,2,0,4] [] [] t3253 = true := by
  decide +kernel
def t3252 : CertTree := (.branch false t10319 [(1,t10320),(2,t10321),(3,t10322),(6,t10323),(8,t10324)])
theorem t3252_ok : checkTreeNode 11 72 6 [1,0,0,0,5,3,0,2,0,4] [] [] t3252 = true := by
  dsimp only [t3252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10319_ok,t10320_ok,t10321_ok,t10322_ok,t10323_ok,t10324_ok]
  decide +kernel
def t3251 : CertTree := (.branch false t10313 [(1,t10314),(2,t10315),(4,t10316),(6,t10317),(8,t10318)])
theorem t3251_ok : checkTreeNode 11 72 6 [1,0,0,5,0,3,0,2,0,4] [] [] t3251 = true := by
  dsimp only [t3251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10313_ok,t10314_ok,t10315_ok,t10316_ok,t10317_ok,t10318_ok]
  decide +kernel
def t3250 : CertTree := (.branch false t10307 [(1,t10308),(3,t10309),(4,t10310),(6,t10311),(8,t10312)])
theorem t3250_ok : checkTreeNode 11 72 6 [1,0,5,0,0,3,0,2,0,4] [] [] t3250 = true := by
  dsimp only [t3250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10307_ok,t10308_ok,t10309_ok,t10310_ok,t10311_ok,t10312_ok]
  decide +kernel
def t3249 : CertTree := (.advance 0 2 t10306)
theorem t3249_ok : checkTreeNode 11 72 6 [1,5,0,0,0,3,0,2,0,4] [] [] t3249 = true := by
  dsimp only [t3249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10306_ok]
  decide +kernel
def t3248 : CertTree := (.dual 30 [(1,p 0x2a525054a39889e6962882),(2,p 0x2a525054839879a5922082),(2,p 0x2a52503c739869638e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t3248_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,0,2,0,4] [5] [] t3248 = true := by
  decide +kernel
def t718 : CertTree := (.conflictDup 0 2 7 9)
theorem t718_ok : checkTreeNode 11 72 5 [1,4,0,0,0,0,0,2,3,0] [] [] t718 = true := by
  decide +kernel
def t717 : CertTree := (.dual 30 [(1,p 0xa94a48a520aaa89e6962882),(2,p 0xa94a48a520aa279a5922082),(2,p 0xa94a48a52079e69638e1882),(1,p 0xa94a48f34b10840a1082),(9,p 0x5294)] [])
theorem t717_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,0,2,3,0] [4] [] t717 = true := by
  decide +kernel
def t708 : CertTree := (.branch false t3248 [(1,t3249),(2,t3250),(3,t3251),(4,t3252),(6,t3253),(8,t3254)])
theorem t708_ok : checkTreeNode 11 72 5 [1,0,0,0,0,3,0,2,0,4] [] [] t708 = true := by
  dsimp only [t708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3248_ok,t3249_ok,t3250_ok,t3251_ok,t3252_ok,t3253_ok,t3254_ok]
  decide +kernel
end Pure11L72
