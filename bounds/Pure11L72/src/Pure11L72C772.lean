import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230123 : CertTree := (.conflictDup 2 5 6 10)
theorem t230123_ok : checkTreeNode 11 72 18 [1,4,14,7,9,6,17,3,8,2] [12] [] t230123 = true := by
  decide +kernel
def t230122 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t230122_ok : checkTreeNode 11 72 18 [1,4,14,7,9,6,0,3,8,2] [17,12] [] t230122 = true := by
  decide +kernel
def t229304 : CertTree := (.branch false t230122 [(6,t230123)])
theorem t229304_ok : checkTreeNode 11 72 17 [1,4,14,7,9,6,0,3,8,2] [12] [] t229304 = true := by
  dsimp only [t229304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230122_ok,t230123_ok]
  decide +kernel
def t227287 : CertTree := (.conflictDup 3 6 6 9)
theorem t227287_ok : checkTreeNode 11 72 16 [1,4,13,11,8,6,15,3,7,2] [] [] t227287 = true := by
  decide +kernel
def t227286 : CertTree := (.dual 2 [(1,p 0x41ce)] [])
theorem t227286_ok : checkTreeNode 11 72 16 [1,4,13,11,8,6,0,3,7,2] [15] [] t227286 = true := by
  decide +kernel
def t227285 : CertTree := (.advance 3 5 t229304)
theorem t227285_ok : checkTreeNode 11 72 16 [1,4,14,7,9,6,0,3,8,2] [12] [] t227285 = true := by
  dsimp only [t227285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229304_ok]
  decide +kernel
def t223611 : CertTree := (.conflictDup 0 4 7 10)
theorem t223611_ok : checkTreeNode 11 72 15 [1,8,4,6,11,0,7,14,3,2] [] [] t223611 = true := by
  decide +kernel
def t223610 : CertTree := (.conflictDup 2 5 5 7)
theorem t223610_ok : checkTreeNode 11 72 15 [1,8,4,6,11,14,7,0,3,2] [] [] t223610 = true := by
  decide +kernel
def t223609 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t223609_ok : checkTreeNode 11 72 15 [1,8,4,6,11,0,7,0,3,2] [14] [] t223609 = true := by
  decide +kernel
def t223497 : CertTree := (.branch false t227286 [(6,t227287)])
theorem t223497_ok : checkTreeNode 11 72 15 [1,4,13,11,8,6,0,3,7,2] [] [] t223497 = true := by
  dsimp only [t223497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227286_ok,t227287_ok]
  decide +kernel
def t223496 : CertTree := (.conflictDup 4 6 6 8)
theorem t223496_ok : checkTreeNode 11 72 15 [1,4,0,8,11,6,14,3,7,2] [13] [] t223496 = true := by
  decide +kernel
def t223495 : CertTree := (.conflictDup 0 3 3 5)
theorem t223495_ok : checkTreeNode 11 72 15 [1,4,14,8,11,6,0,3,7,2] [13] [] t223495 = true := by
  decide +kernel
def t223494 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t223494_ok : checkTreeNode 11 72 15 [1,4,0,8,11,6,0,3,7,2] [14,13] [] t223494 = true := by
  decide +kernel
def t223493 : CertTree := (.conflictDup 4 6 6 9)
theorem t223493_ok : checkTreeNode 11 72 15 [1,4,0,7,14,6,9,3,8,2] [] [] t223493 = true := by
  decide +kernel
def t223492 : CertTree := (.conflictDup 0 4 5 9)
theorem t223492_ok : checkTreeNode 11 72 15 [1,4,14,7,0,6,9,3,8,2] [] [] t223492 = true := by
  decide +kernel
def t223491 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t223491_ok : checkTreeNode 11 72 15 [1,4,0,7,0,6,9,3,8,2] [14] [] t223491 = true := by
  decide +kernel
def t223490 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t223490_ok : checkTreeNode 11 72 15 [1,4,0,7,9,6,14,3,8,2] [12] [] t223490 = true := by
  decide +kernel
def t223489 : CertTree := (.advance 4 6 t227285)
theorem t223489_ok : checkTreeNode 11 72 15 [1,4,14,7,9,6,0,3,8,2] [12] [] t223489 = true := by
  dsimp only [t223489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227285_ok]
  decide +kernel
def t223488 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t223488_ok : checkTreeNode 11 72 15 [1,4,0,7,9,6,0,3,8,2] [14,12] [] t223488 = true := by
  decide +kernel
def t214749 : CertTree := (.branch false t223609 [(5,t223610),(7,t223611)])
theorem t214749_ok : checkTreeNode 11 72 14 [1,8,4,6,11,0,7,0,3,2] [] [] t214749 = true := by
  dsimp only [t214749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223609_ok,t223610_ok,t223611_ok]
  decide +kernel
def t214585 : CertTree := (.conflictDup 4 6 7 10)
theorem t214585_ok : checkTreeNode 11 72 14 [1,4,7,0,10,8,6,3,13,2] [] [] t214585 = true := by
  decide +kernel
def t214584 : CertTree := (.conflictDup 1 4 4 7)
theorem t214584_ok : checkTreeNode 11 72 14 [1,4,7,13,10,8,6,3,0,2] [] [] t214584 = true := by
  decide +kernel
def t214583 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t214583_ok : checkTreeNode 11 72 14 [1,4,7,0,10,8,6,3,0,2] [13] [] t214583 = true := by
  decide +kernel
def t214582 : CertTree := (.conflictDup 4 6 7 10)
theorem t214582_ok : checkTreeNode 11 72 14 [1,4,7,0,8,10,6,3,13,2] [] [] t214582 = true := by
  decide +kernel
def t214581 : CertTree := (.conflictDup 1 4 4 7)
theorem t214581_ok : checkTreeNode 11 72 14 [1,4,7,13,8,10,6,3,0,2] [] [] t214581 = true := by
  decide +kernel
def t214580 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t214580_ok : checkTreeNode 11 72 14 [1,4,7,0,8,10,6,3,0,2] [13] [] t214580 = true := by
  decide +kernel
def t214579 : CertTree := (.conflictDup 3 5 7 10)
theorem t214579_ok : checkTreeNode 11 72 14 [1,4,7,10,8,0,6,3,13,2] [] [] t214579 = true := by
  decide +kernel
def t214578 : CertTree := (.conflictDup 0 4 5 8)
theorem t214578_ok : checkTreeNode 11 72 14 [1,4,7,10,8,13,6,3,0,2] [] [] t214578 = true := by
  decide +kernel
def t214577 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t214577_ok : checkTreeNode 11 72 14 [1,4,7,10,8,0,6,3,0,2] [13] [] t214577 = true := by
  decide +kernel
def t214576 : CertTree := (.conflictDup 2 4 8 10)
theorem t214576_ok : checkTreeNode 11 72 14 [1,4,7,8,10,0,6,3,13,2] [] [] t214576 = true := by
  decide +kernel
def t214575 : CertTree := (.conflictDup 1 4 5 7)
theorem t214575_ok : checkTreeNode 11 72 14 [1,4,7,8,10,13,6,3,0,2] [] [] t214575 = true := by
  decide +kernel
def t214574 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t214574_ok : checkTreeNode 11 72 14 [1,4,7,8,10,0,6,3,0,2] [13] [] t214574 = true := by
  decide +kernel
def t214573 : CertTree := (.conflictDup 3 6 6 10)
theorem t214573_ok : checkTreeNode 11 72 14 [1,4,0,11,8,6,13,3,7,2] [] [] t214573 = true := by
  decide +kernel
def t214572 : CertTree := (.advance 4 6 t223497)
theorem t214572_ok : checkTreeNode 11 72 14 [1,4,13,11,8,6,0,3,7,2] [] [] t214572 = true := by
  dsimp only [t214572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223497_ok]
  decide +kernel
def t214571 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t214571_ok : checkTreeNode 11 72 14 [1,4,0,11,8,6,0,3,7,2] [13] [] t214571 = true := by
  decide +kernel
def t214570 : CertTree := (.conflictDup 3 5 6 9)
theorem t214570_ok : checkTreeNode 11 72 14 [1,4,0,8,13,6,11,3,7,2] [] [] t214570 = true := by
  decide +kernel
def t214569 : CertTree := (.conflictDup 2 4 6 9)
theorem t214569_ok : checkTreeNode 11 72 14 [1,4,13,8,0,6,11,3,7,2] [] [] t214569 = true := by
  decide +kernel
def t214568 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t214568_ok : checkTreeNode 11 72 14 [1,4,0,8,0,6,11,3,7,2] [13] [] t214568 = true := by
  decide +kernel
def t214567 : CertTree := (.conflictDup 3 6 6 10)
theorem t214567_ok : checkTreeNode 11 72 14 [1,4,0,8,11,6,13,3,7,2] [] [] t214567 = true := by
  decide +kernel
def t214566 : CertTree := (.conflictDup 1 3 4 6)
theorem t214566_ok : checkTreeNode 11 72 14 [1,4,13,8,11,6,0,3,7,2] [] [] t214566 = true := by
  decide +kernel
def t214565 : CertTree := (.branch false t223494 [(2,t223495),(6,t223496)])
theorem t214565_ok : checkTreeNode 11 72 14 [1,4,0,8,11,6,0,3,7,2] [13] [] t214565 = true := by
  dsimp only [t214565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223494_ok,t223495_ok,t223496_ok]
  decide +kernel
def t214564 : CertTree := (.conflictDup 1 4 6 9)
theorem t214564_ok : checkTreeNode 11 72 14 [1,4,11,8,0,6,13,3,7,2] [] [] t214564 = true := by
  decide +kernel
def t214563 : CertTree := (.conflictDup 2 4 4 6)
theorem t214563_ok : checkTreeNode 11 72 14 [1,4,11,8,13,6,0,3,7,2] [] [] t214563 = true := by
  decide +kernel
def t214562 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t214562_ok : checkTreeNode 11 72 14 [1,4,11,8,0,6,0,3,7,2] [13] [] t214562 = true := by
  decide +kernel
def t214561 : CertTree := (.branch false t223491 [(2,t223492),(4,t223493)])
theorem t214561_ok : checkTreeNode 11 72 14 [1,4,0,7,0,6,9,3,8,2] [] [] t214561 = true := by
  dsimp only [t214561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223491_ok,t223492_ok,t223493_ok]
  decide +kernel
def t214560 : CertTree := (.branch false t223488 [(2,t223489),(6,t223490)])
theorem t214560_ok : checkTreeNode 11 72 14 [1,4,0,7,9,6,0,3,8,2] [12] [] t214560 = true := by
  dsimp only [t214560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223488_ok,t223489_ok,t223490_ok]
  decide +kernel
def t196657 : CertTree := (.conflictDup 3 5 6 9)
theorem t196657_ok : checkTreeNode 11 72 13 [1,0,4,6,12,9,7,8,3,2] [] [] t196657 = true := by
  decide +kernel
def t196656 : CertTree := (.conflictDup 0 2 7 10)
theorem t196656_ok : checkTreeNode 11 72 13 [1,12,4,6,0,9,7,8,3,2] [] [] t196656 = true := by
  decide +kernel
def t196655 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t196655_ok : checkTreeNode 11 72 13 [1,0,4,6,0,9,7,8,3,2] [12] [] t196655 = true := by
  decide +kernel
def t196654 : CertTree := (.advance 0 3 t214749)
theorem t196654_ok : checkTreeNode 11 72 13 [1,8,4,6,11,0,7,0,3,2] [] [] t196654 = true := by
  dsimp only [t196654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214749_ok]
  decide +kernel
def t196653 : CertTree := (.conflictDup 2 5 6 10)
theorem t196653_ok : checkTreeNode 11 72 13 [1,0,4,6,12,7,9,8,3,2] [] [] t196653 = true := by
  decide +kernel
def t196652 : CertTree := (.conflictDup 0 2 7 10)
theorem t196652_ok : checkTreeNode 11 72 13 [1,12,4,6,0,7,9,8,3,2] [] [] t196652 = true := by
  decide +kernel
def t196651 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t196651_ok : checkTreeNode 11 72 13 [1,0,4,6,0,7,9,8,3,2] [12] [] t196651 = true := by
  decide +kernel
def t196650 : CertTree := (.conflictDup 2 5 5 7)
theorem t196650_ok : checkTreeNode 11 72 13 [1,0,4,6,9,7,12,8,3,2] [] [] t196650 = true := by
  decide +kernel
def t196649 : CertTree := (.conflictDup 0 2 7 10)
theorem t196649_ok : checkTreeNode 11 72 13 [1,12,4,6,9,7,0,8,3,2] [] [] t196649 = true := by
  decide +kernel
def t196648 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t196648_ok : checkTreeNode 11 72 13 [1,0,4,6,9,7,0,8,3,2] [12] [] t196648 = true := by
  decide +kernel
def t196372 : CertTree := (.branch false t214583 [(3,t214584),(8,t214585)])
theorem t196372_ok : checkTreeNode 11 72 13 [1,4,7,0,10,8,6,3,0,2] [] [] t196372 = true := by
  dsimp only [t196372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214583_ok,t214584_ok,t214585_ok]
  decide +kernel
def t196371 : CertTree := (.branch false t214580 [(3,t214581),(8,t214582)])
theorem t196371_ok : checkTreeNode 11 72 13 [1,4,7,0,8,10,6,3,0,2] [] [] t196371 = true := by
  dsimp only [t196371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214580_ok,t214581_ok,t214582_ok]
  decide +kernel
def t196370 : CertTree := (.branch false t214577 [(5,t214578),(8,t214579)])
theorem t196370_ok : checkTreeNode 11 72 13 [1,4,7,10,8,0,6,3,0,2] [] [] t196370 = true := by
  dsimp only [t196370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214577_ok,t214578_ok,t214579_ok]
  decide +kernel
def t196369 : CertTree := (.branch false t214574 [(5,t214575),(8,t214576)])
theorem t196369_ok : checkTreeNode 11 72 13 [1,4,7,8,10,0,6,3,0,2] [] [] t196369 = true := by
  dsimp only [t196369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214574_ok,t214575_ok,t214576_ok]
  decide +kernel
def t196368 : CertTree := (.branch false t214571 [(2,t214572),(6,t214573)])
theorem t196368_ok : checkTreeNode 11 72 13 [1,4,0,11,8,6,0,3,7,2] [] [] t196368 = true := by
  dsimp only [t196368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214571_ok,t214572_ok,t214573_ok]
  decide +kernel
def t196367 : CertTree := (.branch false t214568 [(2,t214569),(4,t214570)])
theorem t196367_ok : checkTreeNode 11 72 13 [1,4,0,8,0,6,11,3,7,2] [] [] t196367 = true := by
  dsimp only [t196367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214568_ok,t214569_ok,t214570_ok]
  decide +kernel
def t196366 : CertTree := (.branch false t214565 [(2,t214566),(6,t214567)])
theorem t196366_ok : checkTreeNode 11 72 13 [1,4,0,8,11,6,0,3,7,2] [] [] t196366 = true := by
  dsimp only [t196366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214565_ok,t214566_ok,t214567_ok]
  decide +kernel
def t196365 : CertTree := (.branch false t214562 [(4,t214563),(6,t214564)])
theorem t196365_ok : checkTreeNode 11 72 13 [1,4,11,8,0,6,0,3,7,2] [] [] t196365 = true := by
  dsimp only [t196365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214562_ok,t214563_ok,t214564_ok]
  decide +kernel
def t196364 : CertTree := (.advance 7 10 t214561)
theorem t196364_ok : checkTreeNode 11 72 13 [1,4,0,7,0,6,9,3,8,2] [] [] t196364 = true := by
  dsimp only [t196364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214561_ok]
  decide +kernel
def t196363 : CertTree := (.conflictDup 4 6 6 8)
theorem t196363_ok : checkTreeNode 11 72 13 [1,4,0,7,9,6,12,3,8,2] [] [] t196363 = true := by
  decide +kernel
def t196362 : CertTree := (.conflictDup 1 3 3 5)
theorem t196362_ok : checkTreeNode 11 72 13 [1,4,12,7,9,6,0,3,8,2] [] [] t196362 = true := by
  decide +kernel
def t196361 : CertTree := (.advance 7 10 t214560)
theorem t196361_ok : checkTreeNode 11 72 13 [1,4,0,7,9,6,0,3,8,2] [12] [] t196361 = true := by
  dsimp only [t196361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214560_ok]
  decide +kernel
def t168263 : CertTree := (.branch false t196655 [(1,t196656),(4,t196657)])
theorem t168263_ok : checkTreeNode 11 72 12 [1,0,4,6,0,9,7,8,3,2] [] [] t168263 = true := by
  dsimp only [t168263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196655_ok,t196656_ok,t196657_ok]
  decide +kernel
def t168262 : CertTree := (.conflictDup 2 5 6 10)
theorem t168262_ok : checkTreeNode 11 72 12 [1,0,4,6,11,8,7,9,3,2] [] [] t168262 = true := by
  decide +kernel
def t168261 : CertTree := (.conflictDup 0 2 7 9)
theorem t168261_ok : checkTreeNode 11 72 12 [1,11,4,6,0,8,7,9,3,2] [] [] t168261 = true := by
  decide +kernel
def t168260 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t168260_ok : checkTreeNode 11 72 12 [1,0,4,6,0,8,7,9,3,2] [11] [] t168260 = true := by
  decide +kernel
def t168259 : CertTree := (.conflictDup 5 7 7 10)
theorem t168259_ok : checkTreeNode 11 72 12 [1,0,4,6,8,9,7,11,3,2] [] [] t168259 = true := by
  decide +kernel
def t168258 : CertTree := (.conflictDup 0 3 5 7)
theorem t168258_ok : checkTreeNode 11 72 12 [1,11,4,6,8,9,7,0,3,2] [] [] t168258 = true := by
  decide +kernel
def t168257 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t168257_ok : checkTreeNode 11 72 12 [1,0,4,6,8,9,7,0,3,2] [11] [] t168257 = true := by
  decide +kernel
def t168256 : CertTree := (.conflictDup 1 4 6 8)
theorem t168256_ok : checkTreeNode 11 72 12 [1,8,4,6,0,0,7,11,3,2] [] [] t168256 = true := by
  decide +kernel
def t168255 : CertTree := (.conflictDup 1 4 5 7)
theorem t168255_ok : checkTreeNode 11 72 12 [1,8,4,6,0,11,7,0,3,2] [] [] t168255 = true := by
  decide +kernel
def t168254 : CertTree := (.advance 1 3 t196654)
theorem t168254_ok : checkTreeNode 11 72 12 [1,8,4,6,11,0,7,0,3,2] [] [] t168254 = true := by
  dsimp only [t168254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196654_ok]
  decide +kernel
def t168253 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t168253_ok : checkTreeNode 11 72 12 [1,8,4,6,0,0,7,0,3,2] [11] [] t168253 = true := by
  decide +kernel
def t168252 : CertTree := (.branch false t196651 [(1,t196652),(4,t196653)])
theorem t168252_ok : checkTreeNode 11 72 12 [1,0,4,6,0,7,9,8,3,2] [] [] t168252 = true := by
  dsimp only [t168252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196651_ok,t196652_ok,t196653_ok]
  decide +kernel
def t168251 : CertTree := (.branch false t196648 [(1,t196649),(6,t196650)])
theorem t168251_ok : checkTreeNode 11 72 12 [1,0,4,6,9,7,0,8,3,2] [] [] t168251 = true := by
  dsimp only [t168251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196648_ok,t196649_ok,t196650_ok]
  decide +kernel
def t168250 : CertTree := (.conflictDup 3 5 6 8)
theorem t168250_ok : checkTreeNode 11 72 12 [1,0,4,6,11,7,8,9,3,2] [] [] t168250 = true := by
  decide +kernel
def t168249 : CertTree := (.conflictDup 0 2 7 9)
theorem t168249_ok : checkTreeNode 11 72 12 [1,11,4,6,0,7,8,9,3,2] [] [] t168249 = true := by
  decide +kernel
def t168248 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t168248_ok : checkTreeNode 11 72 12 [1,0,4,6,0,7,8,9,3,2] [11] [] t168248 = true := by
  decide +kernel
def t168247 : CertTree := (.conflictDup 5 7 7 10)
theorem t168247_ok : checkTreeNode 11 72 12 [1,0,4,6,8,7,9,11,3,2] [] [] t168247 = true := by
  decide +kernel
def t168246 : CertTree := (.conflictDup 0 3 5 7)
theorem t168246_ok : checkTreeNode 11 72 12 [1,11,4,6,8,7,9,0,3,2] [] [] t168246 = true := by
  decide +kernel
def t168245 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t168245_ok : checkTreeNode 11 72 12 [1,0,4,6,8,7,9,0,3,2] [11] [] t168245 = true := by
  decide +kernel
def t168244 : CertTree := (.dual 2 [(1,p 0xf1ce6162948)] [])
theorem t168244_ok : checkTreeNode 11 72 12 [1,8,4,6,0,7,0,11,3,2] [] [] t168244 = true := by
  decide +kernel
def t168243 : CertTree := (.conflictDup 1 4 5 7)
theorem t168243_ok : checkTreeNode 11 72 12 [1,8,4,6,0,7,11,0,3,2] [] [] t168243 = true := by
  decide +kernel
def t168242 : CertTree := (.conflictDup 1 4 4 6)
theorem t168242_ok : checkTreeNode 11 72 12 [1,8,4,6,11,7,0,0,3,2] [] [] t168242 = true := by
  decide +kernel
def t168241 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t168241_ok : checkTreeNode 11 72 12 [1,8,4,6,0,7,0,0,3,2] [11] [] t168241 = true := by
  decide +kernel
def t168240 : CertTree := (.conflictDup 2 6 6 10)
theorem t168240_ok : checkTreeNode 11 72 12 [1,0,4,6,7,8,11,9,3,2] [] [] t168240 = true := by
  decide +kernel
def t168239 : CertTree := (.conflictDup 0 2 7 9)
theorem t168239_ok : checkTreeNode 11 72 12 [1,11,4,6,7,8,0,9,3,2] [] [] t168239 = true := by
  decide +kernel
def t168238 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t168238_ok : checkTreeNode 11 72 12 [1,0,4,6,7,8,0,9,3,2] [11] [] t168238 = true := by
  decide +kernel
def t167919 : CertTree := (.conflictDup 5 7 8 10)
theorem t167919_ok : checkTreeNode 11 72 12 [1,4,0,10,8,7,6,3,11,2] [] [] t167919 = true := by
  decide +kernel
def t167918 : CertTree := (.conflictDup 0 3 5 8)
theorem t167918_ok : checkTreeNode 11 72 12 [1,4,11,10,8,7,6,3,0,2] [] [] t167918 = true := by
  decide +kernel
def t167917 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167917_ok : checkTreeNode 11 72 12 [1,4,0,10,8,7,6,3,0,2] [11] [] t167917 = true := by
  decide +kernel
def t167916 : CertTree := (.conflictDup 5 7 8 10)
theorem t167916_ok : checkTreeNode 11 72 12 [1,4,0,8,10,7,6,3,11,2] [] [] t167916 = true := by
  decide +kernel
def t167915 : CertTree := (.conflictDup 0 3 5 8)
theorem t167915_ok : checkTreeNode 11 72 12 [1,4,11,8,10,7,6,3,0,2] [] [] t167915 = true := by
  decide +kernel
def t167914 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167914_ok : checkTreeNode 11 72 12 [1,4,0,8,10,7,6,3,0,2] [11] [] t167914 = true := by
  decide +kernel
def t167913 : CertTree := (.conflictDup 5 7 8 10)
theorem t167913_ok : checkTreeNode 11 72 12 [1,4,10,8,0,7,6,3,11,2] [] [] t167913 = true := by
  decide +kernel
def t167912 : CertTree := (.conflictDup 2 4 4 6)
theorem t167912_ok : checkTreeNode 11 72 12 [1,4,10,8,11,7,6,3,0,2] [] [] t167912 = true := by
  decide +kernel
def t167911 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t167911_ok : checkTreeNode 11 72 12 [1,4,10,8,0,7,6,3,0,2] [11] [] t167911 = true := by
  decide +kernel
def t167910 : CertTree := (.conflictDup 5 7 7 10)
theorem t167910_ok : checkTreeNode 11 72 12 [1,4,0,8,7,10,6,3,11,2] [] [] t167910 = true := by
  decide +kernel
def t167909 : CertTree := (.conflictDup 2 4 5 8)
theorem t167909_ok : checkTreeNode 11 72 12 [1,4,11,8,7,10,6,3,0,2] [] [] t167909 = true := by
  decide +kernel
def t167908 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167908_ok : checkTreeNode 11 72 12 [1,4,0,8,7,10,6,3,0,2] [11] [] t167908 = true := by
  decide +kernel
def t167907 : CertTree := (.conflictDup 0 3 8 10)
theorem t167907_ok : checkTreeNode 11 72 12 [1,4,8,0,7,10,6,3,11,2] [] [] t167907 = true := by
  decide +kernel
def t167906 : CertTree := (.conflictDup 2 4 5 8)
theorem t167906_ok : checkTreeNode 11 72 12 [1,4,8,11,7,10,6,3,0,2] [] [] t167906 = true := by
  decide +kernel
def t167905 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t167905_ok : checkTreeNode 11 72 12 [1,4,8,0,7,10,6,3,0,2] [11] [] t167905 = true := by
  decide +kernel
def t167904 : CertTree := (.conflictDup 0 3 8 10)
theorem t167904_ok : checkTreeNode 11 72 12 [1,4,8,10,7,0,6,3,11,2] [] [] t167904 = true := by
  decide +kernel
def t167903 : CertTree := (.conflictDup 3 5 5 7)
theorem t167903_ok : checkTreeNode 11 72 12 [1,4,8,10,7,11,6,3,0,2] [] [] t167903 = true := by
  decide +kernel
def t167902 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167902_ok : checkTreeNode 11 72 12 [1,4,8,10,7,0,6,3,0,2] [11] [] t167902 = true := by
  decide +kernel
def t167901 : CertTree := (.conflictDup 4 6 6 9)
theorem t167901_ok : checkTreeNode 11 72 12 [1,4,0,7,11,8,6,3,10,2] [] [] t167901 = true := by
  decide +kernel
def t167900 : CertTree := (.conflictDup 1 3 7 10)
theorem t167900_ok : checkTreeNode 11 72 12 [1,4,11,7,0,8,6,3,10,2] [] [] t167900 = true := by
  decide +kernel
def t167899 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t167899_ok : checkTreeNode 11 72 12 [1,4,0,7,0,8,6,3,10,2] [11] [] t167899 = true := by
  decide +kernel
def t167898 : CertTree := (.conflictDup 5 7 7 10)
theorem t167898_ok : checkTreeNode 11 72 12 [1,4,0,7,8,10,6,3,11,2] [] [] t167898 = true := by
  decide +kernel
def t167897 : CertTree := (.conflictDup 0 3 5 7)
theorem t167897_ok : checkTreeNode 11 72 12 [1,4,11,7,8,10,6,3,0,2] [] [] t167897 = true := by
  decide +kernel
def t167896 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167896_ok : checkTreeNode 11 72 12 [1,4,0,7,8,10,6,3,0,2] [11] [] t167896 = true := by
  decide +kernel
def t167895 : CertTree := (.conflictDup 0 3 8 10)
theorem t167895_ok : checkTreeNode 11 72 12 [1,4,8,7,10,0,6,3,11,2] [] [] t167895 = true := by
  decide +kernel
def t167894 : CertTree := (.conflictDup 0 4 5 8)
theorem t167894_ok : checkTreeNode 11 72 12 [1,4,8,7,10,11,6,3,0,2] [] [] t167894 = true := by
  decide +kernel
def t167893 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167893_ok : checkTreeNode 11 72 12 [1,4,8,7,10,0,6,3,0,2] [11] [] t167893 = true := by
  decide +kernel
def t167892 : CertTree := (.advance 0 3 t196372)
theorem t167892_ok : checkTreeNode 11 72 12 [1,4,7,0,10,8,6,3,0,2] [] [] t167892 = true := by
  dsimp only [t167892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196372_ok]
  decide +kernel
def t167891 : CertTree := (.advance 0 3 t196371)
theorem t167891_ok : checkTreeNode 11 72 12 [1,4,7,0,8,10,6,3,0,2] [] [] t167891 = true := by
  dsimp only [t167891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196371_ok]
  decide +kernel
def t167890 : CertTree := (.advance 0 3 t196370)
theorem t167890_ok : checkTreeNode 11 72 12 [1,4,7,10,8,0,6,3,0,2] [] [] t167890 = true := by
  dsimp only [t167890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196370_ok]
  decide +kernel
def t167889 : CertTree := (.advance 0 3 t196369)
theorem t167889_ok : checkTreeNode 11 72 12 [1,4,7,8,10,0,6,3,0,2] [] [] t167889 = true := by
  dsimp only [t167889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196369_ok]
  decide +kernel
def t167888 : CertTree := (.conflictDup 4 6 6 8)
theorem t167888_ok : checkTreeNode 11 72 12 [1,4,0,0,8,6,11,3,7,2] [] [] t167888 = true := by
  decide +kernel
def t167887 : CertTree := (.advance 7 10 t196368)
theorem t167887_ok : checkTreeNode 11 72 12 [1,4,0,11,8,6,0,3,7,2] [] [] t167887 = true := by
  dsimp only [t167887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196368_ok]
  decide +kernel
def t167886 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t167886_ok : checkTreeNode 11 72 12 [1,4,11,0,8,6,0,3,7,2] [] [] t167886 = true := by
  decide +kernel
def t167885 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t167885_ok : checkTreeNode 11 72 12 [1,4,0,0,8,6,0,3,7,2] [11] [] t167885 = true := by
  decide +kernel
def t167884 : CertTree := (.advance 7 10 t196367)
theorem t167884_ok : checkTreeNode 11 72 12 [1,4,0,8,0,6,11,3,7,2] [] [] t167884 = true := by
  dsimp only [t167884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196367_ok]
  decide +kernel
def t167883 : CertTree := (.advance 7 10 t196366)
theorem t167883_ok : checkTreeNode 11 72 12 [1,4,0,8,11,6,0,3,7,2] [] [] t167883 = true := by
  dsimp only [t167883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196366_ok]
  decide +kernel
def t167882 : CertTree := (.advance 7 10 t196365)
theorem t167882_ok : checkTreeNode 11 72 12 [1,4,11,8,0,6,0,3,7,2] [] [] t167882 = true := by
  dsimp only [t167882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196365_ok]
  decide +kernel
def t167881 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t167881_ok : checkTreeNode 11 72 12 [1,4,0,8,0,6,0,3,7,2] [11] [] t167881 = true := by
  decide +kernel
def t167880 : CertTree := (.conflictDup 5 7 8 10)
theorem t167880_ok : checkTreeNode 11 72 12 [1,4,0,9,8,6,7,3,11,2] [] [] t167880 = true := by
  decide +kernel
def t167879 : CertTree := (.conflictDup 0 3 5 8)
theorem t167879_ok : checkTreeNode 11 72 12 [1,4,11,9,8,6,7,3,0,2] [] [] t167879 = true := by
  decide +kernel
def t167878 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167878_ok : checkTreeNode 11 72 12 [1,4,0,9,8,6,7,3,0,2] [11] [] t167878 = true := by
  decide +kernel
def t167877 : CertTree := (.conflictDup 5 7 8 10)
theorem t167877_ok : checkTreeNode 11 72 12 [1,4,0,8,9,6,7,3,11,2] [] [] t167877 = true := by
  decide +kernel
def t167876 : CertTree := (.conflictDup 0 3 5 8)
theorem t167876_ok : checkTreeNode 11 72 12 [1,4,11,8,9,6,7,3,0,2] [] [] t167876 = true := by
  decide +kernel
def t167875 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167875_ok : checkTreeNode 11 72 12 [1,4,0,8,9,6,7,3,0,2] [11] [] t167875 = true := by
  decide +kernel
def t167874 : CertTree := (.advance 6 8 t196364)
theorem t167874_ok : checkTreeNode 11 72 12 [1,4,0,7,0,6,9,3,8,2] [] [] t167874 = true := by
  dsimp only [t167874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196364_ok]
  decide +kernel
def t167873 : CertTree := (.branch false t196361 [(2,t196362),(6,t196363)])
theorem t167873_ok : checkTreeNode 11 72 12 [1,4,0,7,9,6,0,3,8,2] [] [] t167873 = true := by
  dsimp only [t167873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196361_ok,t196362_ok,t196363_ok]
  decide +kernel
def t131700 : CertTree := (.advance 7 9 t168263)
theorem t131700_ok : checkTreeNode 11 72 11 [1,0,4,6,0,9,7,8,3,2] [] [] t131700 = true := by
  dsimp only [t131700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168263_ok]
  decide +kernel
def t131699 : CertTree := (.branch false t168260 [(1,t168261),(4,t168262)])
theorem t131699_ok : checkTreeNode 11 72 11 [1,0,4,6,0,8,7,9,3,2] [] [] t131699 = true := by
  dsimp only [t131699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168260_ok,t168261_ok,t168262_ok]
  decide +kernel
def t131698 : CertTree := (.branch false t168257 [(1,t168258),(7,t168259)])
theorem t131698_ok : checkTreeNode 11 72 11 [1,0,4,6,8,9,7,0,3,2] [] [] t131698 = true := by
  dsimp only [t131698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168257_ok,t168258_ok,t168259_ok]
  decide +kernel
def t131697 : CertTree := (.branch false t168253 [(4,t168254),(5,t168255),(7,t168256)])
theorem t131697_ok : checkTreeNode 11 72 11 [1,8,4,6,0,0,7,0,3,2] [] [] t131697 = true := by
  dsimp only [t131697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168253_ok,t168254_ok,t168255_ok,t168256_ok]
  decide +kernel
def t131696 : CertTree := (.advance 7 9 t168252)
theorem t131696_ok : checkTreeNode 11 72 11 [1,0,4,6,0,7,9,8,3,2] [] [] t131696 = true := by
  dsimp only [t131696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168252_ok]
  decide +kernel
def t131695 : CertTree := (.advance 7 9 t168251)
theorem t131695_ok : checkTreeNode 11 72 11 [1,0,4,6,9,7,0,8,3,2] [] [] t131695 = true := by
  dsimp only [t131695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168251_ok]
  decide +kernel
def t131694 : CertTree := (.branch false t168248 [(1,t168249),(4,t168250)])
theorem t131694_ok : checkTreeNode 11 72 11 [1,0,4,6,0,7,8,9,3,2] [] [] t131694 = true := by
  dsimp only [t131694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168248_ok,t168249_ok,t168250_ok]
  decide +kernel
def t131693 : CertTree := (.branch false t168245 [(1,t168246),(7,t168247)])
theorem t131693_ok : checkTreeNode 11 72 11 [1,0,4,6,8,7,9,0,3,2] [] [] t131693 = true := by
  dsimp only [t131693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168245_ok,t168246_ok,t168247_ok]
  decide +kernel
def t131692 : CertTree := (.branch false t168241 [(4,t168242),(6,t168243),(7,t168244)])
theorem t131692_ok : checkTreeNode 11 72 11 [1,8,4,6,0,7,0,0,3,2] [] [] t131692 = true := by
  dsimp only [t131692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168241_ok,t168242_ok,t168243_ok,t168244_ok]
  decide +kernel
def t131691 : CertTree := (.branch false t168238 [(1,t168239),(6,t168240)])
theorem t131691_ok : checkTreeNode 11 72 11 [1,0,4,6,7,8,0,9,3,2] [] [] t131691 = true := by
  dsimp only [t131691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168238_ok,t168239_ok,t168240_ok]
  decide +kernel
def t131350 : CertTree := (.conflictDup 4 6 7 10)
theorem t131350_ok : checkTreeNode 11 72 11 [1,4,0,0,8,7,6,3,10,2] [] [] t131350 = true := by
  decide +kernel
def t131349 : CertTree := (.branch false t167917 [(2,t167918),(8,t167919)])
theorem t131349_ok : checkTreeNode 11 72 11 [1,4,0,10,8,7,6,3,0,2] [] [] t131349 = true := by
  dsimp only [t131349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167917_ok,t167918_ok,t167919_ok]
  decide +kernel
def t131348 : CertTree := (.conflictDup 0 3 4 6)
theorem t131348_ok : checkTreeNode 11 72 11 [1,4,10,0,8,7,6,3,0,2] [] [] t131348 = true := by
  decide +kernel
def t131347 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t131347_ok : checkTreeNode 11 72 11 [1,4,0,0,8,7,6,3,0,2] [10] [] t131347 = true := by
  decide +kernel
def t131346 : CertTree := (.conflictDup 5 7 7 9)
theorem t131346_ok : checkTreeNode 11 72 11 [1,4,0,8,0,7,6,3,10,2] [] [] t131346 = true := by
  decide +kernel
def t131345 : CertTree := (.branch false t167914 [(2,t167915),(8,t167916)])
theorem t131345_ok : checkTreeNode 11 72 11 [1,4,0,8,10,7,6,3,0,2] [] [] t131345 = true := by
  dsimp only [t131345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167914_ok,t167915_ok,t167916_ok]
  decide +kernel
def t131344 : CertTree := (.branch false t167911 [(4,t167912),(8,t167913)])
theorem t131344_ok : checkTreeNode 11 72 11 [1,4,10,8,0,7,6,3,0,2] [] [] t131344 = true := by
  dsimp only [t131344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167911_ok,t167912_ok,t167913_ok]
  decide +kernel
def t131343 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t131343_ok : checkTreeNode 11 72 11 [1,4,0,8,0,7,6,3,0,2] [10] [] t131343 = true := by
  decide +kernel
def t131342 : CertTree := (.conflictDup 4 6 7 10)
theorem t131342_ok : checkTreeNode 11 72 11 [1,4,0,0,7,8,6,3,10,2] [] [] t131342 = true := by
  decide +kernel
def t131341 : CertTree := (.conflictDup 3 5 5 8)
theorem t131341_ok : checkTreeNode 11 72 11 [1,4,0,10,7,8,6,3,0,2] [] [] t131341 = true := by
  decide +kernel
def t131340 : CertTree := (.conflictDup 1 3 5 7)
theorem t131340_ok : checkTreeNode 11 72 11 [1,4,10,0,7,8,6,3,0,2] [] [] t131340 = true := by
  decide +kernel
def t131339 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t131339_ok : checkTreeNode 11 72 11 [1,4,0,0,7,8,6,3,0,2] [10] [] t131339 = true := by
  decide +kernel
def t131338 : CertTree := (.conflictDup 3 5 7 10)
theorem t131338_ok : checkTreeNode 11 72 11 [1,4,0,8,7,0,6,3,10,2] [] [] t131338 = true := by
  decide +kernel
def t131337 : CertTree := (.branch false t167908 [(2,t167909),(8,t167910)])
theorem t131337_ok : checkTreeNode 11 72 11 [1,4,0,8,7,10,6,3,0,2] [] [] t131337 = true := by
  dsimp only [t131337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167908_ok,t167909_ok,t167910_ok]
  decide +kernel
def t131336 : CertTree := (.conflictDup 0 3 3 5)
theorem t131336_ok : checkTreeNode 11 72 11 [1,4,10,8,7,0,6,3,0,2] [] [] t131336 = true := by
  decide +kernel
def t131335 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t131335_ok : checkTreeNode 11 72 11 [1,4,0,8,7,0,6,3,0,2] [10] [] t131335 = true := by
  decide +kernel
def t131334 : CertTree := (.conflictDup 1 3 8 10)
theorem t131334_ok : checkTreeNode 11 72 11 [1,4,8,0,7,0,6,3,10,2] [] [] t131334 = true := by
  decide +kernel
def t131333 : CertTree := (.branch false t167905 [(3,t167906),(8,t167907)])
theorem t131333_ok : checkTreeNode 11 72 11 [1,4,8,0,7,10,6,3,0,2] [] [] t131333 = true := by
  dsimp only [t131333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167905_ok,t167906_ok,t167907_ok]
  decide +kernel
def t131332 : CertTree := (.branch false t167902 [(5,t167903),(8,t167904)])
theorem t131332_ok : checkTreeNode 11 72 11 [1,4,8,10,7,0,6,3,0,2] [] [] t131332 = true := by
  dsimp only [t131332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167902_ok,t167903_ok,t167904_ok]
  decide +kernel
def t131331 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t131331_ok : checkTreeNode 11 72 11 [1,4,8,0,7,0,6,3,0,2] [10] [] t131331 = true := by
  decide +kernel
def t131330 : CertTree := (.branch false t167899 [(2,t167900),(4,t167901)])
theorem t131330_ok : checkTreeNode 11 72 11 [1,4,0,7,0,8,6,3,10,2] [] [] t131330 = true := by
  dsimp only [t131330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167899_ok,t167900_ok,t167901_ok]
  decide +kernel
def t131329 : CertTree := (.conflictDup 3 5 5 8)
theorem t131329_ok : checkTreeNode 11 72 11 [1,4,0,7,10,8,6,3,0,2] [] [] t131329 = true := by
  decide +kernel
def t131328 : CertTree := (.conflictDup 2 4 5 8)
theorem t131328_ok : checkTreeNode 11 72 11 [1,4,10,7,0,8,6,3,0,2] [] [] t131328 = true := by
  decide +kernel
def t131327 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t131327_ok : checkTreeNode 11 72 11 [1,4,0,7,0,8,6,3,0,2] [10] [] t131327 = true := by
  decide +kernel
def t131326 : CertTree := (.conflictDup 3 5 7 10)
theorem t131326_ok : checkTreeNode 11 72 11 [1,4,0,7,8,0,6,3,10,2] [] [] t131326 = true := by
  decide +kernel
def t131325 : CertTree := (.branch false t167896 [(2,t167897),(8,t167898)])
theorem t131325_ok : checkTreeNode 11 72 11 [1,4,0,7,8,10,6,3,0,2] [] [] t131325 = true := by
  dsimp only [t131325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167896_ok,t167897_ok,t167898_ok]
  decide +kernel
def t131324 : CertTree := (.conflictDup 0 3 3 5)
theorem t131324_ok : checkTreeNode 11 72 11 [1,4,10,7,8,0,6,3,0,2] [] [] t131324 = true := by
  decide +kernel
def t131323 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t131323_ok : checkTreeNode 11 72 11 [1,4,0,7,8,0,6,3,0,2] [10] [] t131323 = true := by
  decide +kernel
def t131322 : CertTree := (.conflictDup 1 3 8 10)
theorem t131322_ok : checkTreeNode 11 72 11 [1,4,8,7,0,0,6,3,10,2] [] [] t131322 = true := by
  decide +kernel
def t131321 : CertTree := (.conflictDup 1 4 5 8)
theorem t131321_ok : checkTreeNode 11 72 11 [1,4,8,7,0,10,6,3,0,2] [] [] t131321 = true := by
  decide +kernel
def t131320 : CertTree := (.branch false t167893 [(5,t167894),(8,t167895)])
theorem t131320_ok : checkTreeNode 11 72 11 [1,4,8,7,10,0,6,3,0,2] [] [] t131320 = true := by
  dsimp only [t131320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167893_ok,t167894_ok,t167895_ok]
  decide +kernel
def t131319 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t131319_ok : checkTreeNode 11 72 11 [1,4,8,7,0,0,6,3,0,2] [10] [] t131319 = true := by
  decide +kernel
def t131318 : CertTree := (.conflictDup 0 3 8 10)
theorem t131318_ok : checkTreeNode 11 72 11 [1,4,7,0,0,8,6,3,10,2] [] [] t131318 = true := by
  decide +kernel
def t131317 : CertTree := (.advance 1 3 t167892)
theorem t131317_ok : checkTreeNode 11 72 11 [1,4,7,0,10,8,6,3,0,2] [] [] t131317 = true := by
  dsimp only [t131317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167892_ok]
  decide +kernel
def t131316 : CertTree := (.conflictDup 2 4 5 8)
theorem t131316_ok : checkTreeNode 11 72 11 [1,4,7,10,0,8,6,3,0,2] [] [] t131316 = true := by
  decide +kernel
def t131315 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t131315_ok : checkTreeNode 11 72 11 [1,4,7,0,0,8,6,3,0,2] [10] [] t131315 = true := by
  decide +kernel
def t131314 : CertTree := (.conflictDup 0 3 8 10)
theorem t131314_ok : checkTreeNode 11 72 11 [1,4,7,0,8,0,6,3,10,2] [] [] t131314 = true := by
  decide +kernel
def t131313 : CertTree := (.advance 1 3 t167891)
theorem t131313_ok : checkTreeNode 11 72 11 [1,4,7,0,8,10,6,3,0,2] [] [] t131313 = true := by
  dsimp only [t131313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167891_ok]
  decide +kernel
def t131312 : CertTree := (.advance 1 3 t167890)
theorem t131312_ok : checkTreeNode 11 72 11 [1,4,7,10,8,0,6,3,0,2] [] [] t131312 = true := by
  dsimp only [t131312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167890_ok]
  decide +kernel
def t131311 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t131311_ok : checkTreeNode 11 72 11 [1,4,7,0,8,0,6,3,0,2] [10] [] t131311 = true := by
  decide +kernel
def t131310 : CertTree := (.conflictDup 0 3 8 10)
theorem t131310_ok : checkTreeNode 11 72 11 [1,4,7,8,0,0,6,3,10,2] [] [] t131310 = true := by
  decide +kernel
def t131309 : CertTree := (.conflictDup 1 4 5 8)
theorem t131309_ok : checkTreeNode 11 72 11 [1,4,7,8,0,10,6,3,0,2] [] [] t131309 = true := by
  decide +kernel
def t131308 : CertTree := (.advance 1 3 t167889)
theorem t131308_ok : checkTreeNode 11 72 11 [1,4,7,8,10,0,6,3,0,2] [] [] t131308 = true := by
  dsimp only [t131308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167889_ok]
  decide +kernel
def t131307 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t131307_ok : checkTreeNode 11 72 11 [1,4,7,8,0,0,6,3,0,2] [10] [] t131307 = true := by
  decide +kernel
def t131306 : CertTree := (.branch false t167885 [(2,t167886),(3,t167887),(6,t167888)])
theorem t131306_ok : checkTreeNode 11 72 11 [1,4,0,0,8,6,0,3,7,2] [] [] t131306 = true := by
  dsimp only [t131306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167885_ok,t167886_ok,t167887_ok,t167888_ok]
  decide +kernel
def t131305 : CertTree := (.branch false t167881 [(2,t167882),(4,t167883),(6,t167884)])
theorem t131305_ok : checkTreeNode 11 72 11 [1,4,0,8,0,6,0,3,7,2] [] [] t131305 = true := by
  dsimp only [t131305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167881_ok,t167882_ok,t167883_ok,t167884_ok]
  decide +kernel
def t131304 : CertTree := (.branch false t167878 [(2,t167879),(8,t167880)])
theorem t131304_ok : checkTreeNode 11 72 11 [1,4,0,9,8,6,7,3,0,2] [] [] t131304 = true := by
  dsimp only [t131304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167878_ok,t167879_ok,t167880_ok]
  decide +kernel
def t131303 : CertTree := (.branch false t167875 [(2,t167876),(8,t167877)])
theorem t131303_ok : checkTreeNode 11 72 11 [1,4,0,8,9,6,7,3,0,2] [] [] t131303 = true := by
  dsimp only [t131303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167875_ok,t167876_ok,t167877_ok]
  decide +kernel
def t131302 : CertTree := (.conflictDup 4 6 7 9)
theorem t131302_ok : checkTreeNode 11 72 11 [1,4,0,9,7,6,8,3,10,2] [] [] t131302 = true := by
  decide +kernel
def t131301 : CertTree := (.conflictDup 1 3 5 7)
theorem t131301_ok : checkTreeNode 11 72 11 [1,4,10,9,7,6,8,3,0,2] [] [] t131301 = true := by
  decide +kernel
def t131300 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t131300_ok : checkTreeNode 11 72 11 [1,4,0,9,7,6,8,3,0,2] [10] [] t131300 = true := by
  decide +kernel
def t131299 : CertTree := (.conflictDup 4 6 6 8)
theorem t131299_ok : checkTreeNode 11 72 11 [1,4,0,8,7,6,10,3,9,2] [] [] t131299 = true := by
  decide +kernel
def t131298 : CertTree := (.conflictDup 1 3 7 10)
theorem t131298_ok : checkTreeNode 11 72 11 [1,4,10,8,7,6,0,3,9,2] [] [] t131298 = true := by
  decide +kernel
def t131297 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t131297_ok : checkTreeNode 11 72 11 [1,4,0,8,7,6,0,3,9,2] [10] [] t131297 = true := by
  decide +kernel
def t131296 : CertTree := (.advance 7 9 t167874)
theorem t131296_ok : checkTreeNode 11 72 11 [1,4,0,7,0,6,9,3,8,2] [] [] t131296 = true := by
  dsimp only [t131296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167874_ok]
  decide +kernel
def t131295 : CertTree := (.advance 7 9 t167873)
theorem t131295_ok : checkTreeNode 11 72 11 [1,4,0,7,9,6,0,3,8,2] [] [] t131295 = true := by
  dsimp only [t131295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167873_ok]
  decide +kernel
def t131294 : CertTree := (.conflictDup 4 6 7 10)
theorem t131294_ok : checkTreeNode 11 72 11 [1,4,0,7,9,6,8,3,10,2] [] [] t131294 = true := by
  decide +kernel
def t131293 : CertTree := (.conflictDup 2 4 5 8)
theorem t131293_ok : checkTreeNode 11 72 11 [1,4,10,7,9,6,8,3,0,2] [] [] t131293 = true := by
  decide +kernel
def t131292 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t131292_ok : checkTreeNode 11 72 11 [1,4,0,7,9,6,8,3,0,2] [10] [] t131292 = true := by
  decide +kernel
def t131291 : CertTree := (.conflictDup 0 3 8 10)
theorem t131291_ok : checkTreeNode 11 72 11 [1,4,7,9,8,6,0,3,10,2] [] [] t131291 = true := by
  decide +kernel
def t131290 : CertTree := (.conflictDup 2 4 5 7)
theorem t131290_ok : checkTreeNode 11 72 11 [1,4,7,9,8,6,10,3,0,2] [] [] t131290 = true := by
  decide +kernel
def t131289 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t131289_ok : checkTreeNode 11 72 11 [1,4,7,9,8,6,0,3,0,2] [10] [] t131289 = true := by
  decide +kernel
def t92067 : CertTree := (.advance 2 4 t131700)
theorem t92067_ok : checkTreeNode 11 72 10 [1,0,4,6,0,9,7,8,3,2] [] [] t92067 = true := by
  dsimp only [t92067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131700_ok]
  decide +kernel
def t92066 : CertTree := (.conflictDup 3 5 6 8)
theorem t92066_ok : checkTreeNode 11 72 10 [1,0,4,6,9,0,7,8,3,2] [] [] t92066 = true := by
  decide +kernel
def t92065 : CertTree := (.conflictDup 1 3 7 10)
theorem t92065_ok : checkTreeNode 11 72 10 [1,9,4,6,0,0,7,8,3,2] [] [] t92065 = true := by
  decide +kernel
def t92064 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t92064_ok : checkTreeNode 11 72 10 [1,0,4,6,0,0,7,8,3,2] [9] [] t92064 = true := by
  decide +kernel
def t92063 : CertTree := (.advance 2 4 t131699)
theorem t92063_ok : checkTreeNode 11 72 10 [1,0,4,6,0,8,7,9,3,2] [] [] t92063 = true := by
  dsimp only [t92063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131699_ok]
  decide +kernel
def t92062 : CertTree := (.conflictDup 3 5 5 7)
theorem t92062_ok : checkTreeNode 11 72 10 [1,0,4,6,9,8,7,0,3,2] [] [] t92062 = true := by
  decide +kernel
def t92061 : CertTree := (.conflictDup 0 2 2 4)
theorem t92061_ok : checkTreeNode 11 72 10 [1,9,4,6,0,8,7,0,3,2] [] [] t92061 = true := by
  decide +kernel
def t92060 : CertTree := (.dual 10003 [(53,p 0x2a520e25061e39481ca31a3082),(263,p 0x2a520e21061e314818a3122082),(947,p 0x2a520e21061e314814a3122082),(53,p 0x2a4a0e21061e314814a3122082),(263,p 0x29081a314814a3122082),(158,p 0x14a50a1082)] [])
theorem t92060_ok : checkTreeNode 11 72 10 [1,0,4,6,0,8,7,0,3,2] [9] [] t92060 = true := by
  decide +kernel
def t92059 : CertTree := (.conflictDup 3 5 7 10)
theorem t92059_ok : checkTreeNode 11 72 10 [1,0,4,6,8,0,7,9,3,2] [] [] t92059 = true := by
  decide +kernel
def t92058 : CertTree := (.advance 2 4 t131698)
theorem t92058_ok : checkTreeNode 11 72 10 [1,0,4,6,8,9,7,0,3,2] [] [] t92058 = true := by
  dsimp only [t92058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131698_ok]
  decide +kernel
def t92057 : CertTree := (.conflictDup 0 3 3 5)
theorem t92057_ok : checkTreeNode 11 72 10 [1,9,4,6,8,0,7,0,3,2] [] [] t92057 = true := by
  decide +kernel
def t92056 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t92056_ok : checkTreeNode 11 72 10 [1,0,4,6,8,0,7,0,3,2] [9] [] t92056 = true := by
  decide +kernel
def t92055 : CertTree := (.advance 2 4 t131697)
theorem t92055_ok : checkTreeNode 11 72 10 [1,8,4,6,0,0,7,0,3,2] [] [] t92055 = true := by
  dsimp only [t92055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131697_ok]
  decide +kernel
def t92054 : CertTree := (.advance 2 4 t131696)
theorem t92054_ok : checkTreeNode 11 72 10 [1,0,4,6,0,7,9,8,3,2] [] [] t92054 = true := by
  dsimp only [t92054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131696_ok]
  decide +kernel
def t92053 : CertTree := (.advance 2 4 t131695)
theorem t92053_ok : checkTreeNode 11 72 10 [1,0,4,6,9,7,0,8,3,2] [] [] t92053 = true := by
  dsimp only [t92053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131695_ok]
  decide +kernel
def t92052 : CertTree := (.conflictDup 1 3 7 10)
theorem t92052_ok : checkTreeNode 11 72 10 [1,9,4,6,0,7,0,8,3,2] [] [] t92052 = true := by
  decide +kernel
def t92051 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t92051_ok : checkTreeNode 11 72 10 [1,0,4,6,0,7,0,8,3,2] [9] [] t92051 = true := by
  decide +kernel
def t92050 : CertTree := (.advance 2 4 t131694)
theorem t92050_ok : checkTreeNode 11 72 10 [1,0,4,6,0,7,8,9,3,2] [] [] t92050 = true := by
  dsimp only [t92050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131694_ok]
  decide +kernel
def t92049 : CertTree := (.conflictDup 3 5 5 7)
theorem t92049_ok : checkTreeNode 11 72 10 [1,0,4,6,9,7,8,0,3,2] [] [] t92049 = true := by
  decide +kernel
def t92048 : CertTree := (.conflictDup 0 2 2 4)
theorem t92048_ok : checkTreeNode 11 72 10 [1,9,4,6,0,7,8,0,3,2] [] [] t92048 = true := by
  decide +kernel
def t92047 : CertTree := (.dual 10003 [(53,p 0x2a520e25061e39481ca31a3082),(263,p 0x2a520e21061e314818a3122082),(947,p 0x2a520e21061e314814a3122082),(53,p 0x2a4a0e21061e314814a3122082),(263,p 0x29081a314814a3122082),(158,p 0x14a50a1082)] [])
theorem t92047_ok : checkTreeNode 11 72 10 [1,0,4,6,0,7,8,0,3,2] [9] [] t92047 = true := by
  decide +kernel
def t92046 : CertTree := (.conflictDup 3 5 7 10)
theorem t92046_ok : checkTreeNode 11 72 10 [1,0,4,6,8,7,0,9,3,2] [] [] t92046 = true := by
  decide +kernel
def t92045 : CertTree := (.advance 2 4 t131693)
theorem t92045_ok : checkTreeNode 11 72 10 [1,0,4,6,8,7,9,0,3,2] [] [] t92045 = true := by
  dsimp only [t92045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131693_ok]
  decide +kernel
def t92044 : CertTree := (.conflictDup 0 3 3 5)
theorem t92044_ok : checkTreeNode 11 72 10 [1,9,4,6,8,7,0,0,3,2] [] [] t92044 = true := by
  decide +kernel
def t92043 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92043_ok : checkTreeNode 11 72 10 [1,0,4,6,8,7,0,0,3,2] [9] [] t92043 = true := by
  decide +kernel
def t92042 : CertTree := (.advance 2 4 t131692)
theorem t92042_ok : checkTreeNode 11 72 10 [1,8,4,6,0,7,0,0,3,2] [] [] t92042 = true := by
  dsimp only [t92042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131692_ok]
  decide +kernel
def t92041 : CertTree := (.conflictDup 2 5 6 8)
theorem t92041_ok : checkTreeNode 11 72 10 [1,0,4,6,7,0,8,9,3,2] [] [] t92041 = true := by
  decide +kernel
def t92040 : CertTree := (.conflictDup 2 5 5 7)
theorem t92040_ok : checkTreeNode 11 72 10 [1,0,4,6,7,9,8,0,3,2] [] [] t92040 = true := by
  decide +kernel
def t92039 : CertTree := (.conflictDup 1 3 3 5)
theorem t92039_ok : checkTreeNode 11 72 10 [1,9,4,6,7,0,8,0,3,2] [] [] t92039 = true := by
  decide +kernel
def t92038 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t92038_ok : checkTreeNode 11 72 10 [1,0,4,6,7,0,8,0,3,2] [9] [] t92038 = true := by
  decide +kernel
def t92037 : CertTree := (.advance 2 4 t131691)
theorem t92037_ok : checkTreeNode 11 72 10 [1,0,4,6,7,8,0,9,3,2] [] [] t92037 = true := by
  dsimp only [t92037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131691_ok]
  decide +kernel
def t92036 : CertTree := (.conflictDup 2 5 5 7)
theorem t92036_ok : checkTreeNode 11 72 10 [1,0,4,6,7,8,9,0,3,2] [] [] t92036 = true := by
  decide +kernel
def t92035 : CertTree := (.conflictDup 1 3 3 5)
theorem t92035_ok : checkTreeNode 11 72 10 [1,9,4,6,7,8,0,0,3,2] [] [] t92035 = true := by
  decide +kernel
def t92034 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92034_ok : checkTreeNode 11 72 10 [1,0,4,6,7,8,0,0,3,2] [9] [] t92034 = true := by
  decide +kernel
def t91657 : CertTree := (.branch false t131347 [(2,t131348),(3,t131349),(8,t131350)])
theorem t91657_ok : checkTreeNode 11 72 10 [1,4,0,0,8,7,6,3,0,2] [] [] t91657 = true := by
  dsimp only [t91657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131347_ok,t131348_ok,t131349_ok,t131350_ok]
  decide +kernel
def t91656 : CertTree := (.branch false t131343 [(2,t131344),(4,t131345),(8,t131346)])
theorem t91656_ok : checkTreeNode 11 72 10 [1,4,0,8,0,7,6,3,0,2] [] [] t91656 = true := by
  dsimp only [t91656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131343_ok,t131344_ok,t131345_ok,t131346_ok]
  decide +kernel
def t91655 : CertTree := (.branch false t131339 [(2,t131340),(3,t131341),(8,t131342)])
theorem t91655_ok : checkTreeNode 11 72 10 [1,4,0,0,7,8,6,3,0,2] [] [] t91655 = true := by
  dsimp only [t91655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131339_ok,t131340_ok,t131341_ok,t131342_ok]
  decide +kernel
def t91654 : CertTree := (.branch false t131335 [(2,t131336),(5,t131337),(8,t131338)])
theorem t91654_ok : checkTreeNode 11 72 10 [1,4,0,8,7,0,6,3,0,2] [] [] t91654 = true := by
  dsimp only [t91654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131335_ok,t131336_ok,t131337_ok,t131338_ok]
  decide +kernel
def t91653 : CertTree := (.branch false t131331 [(3,t131332),(5,t131333),(8,t131334)])
theorem t91653_ok : checkTreeNode 11 72 10 [1,4,8,0,7,0,6,3,0,2] [] [] t91653 = true := by
  dsimp only [t91653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131331_ok,t131332_ok,t131333_ok,t131334_ok]
  decide +kernel
def t91652 : CertTree := (.branch false t131327 [(2,t131328),(4,t131329),(8,t131330)])
theorem t91652_ok : checkTreeNode 11 72 10 [1,4,0,7,0,8,6,3,0,2] [] [] t91652 = true := by
  dsimp only [t91652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131327_ok,t131328_ok,t131329_ok,t131330_ok]
  decide +kernel
def t91651 : CertTree := (.branch false t131323 [(2,t131324),(5,t131325),(8,t131326)])
theorem t91651_ok : checkTreeNode 11 72 10 [1,4,0,7,8,0,6,3,0,2] [] [] t91651 = true := by
  dsimp only [t91651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131323_ok,t131324_ok,t131325_ok,t131326_ok]
  decide +kernel
def t91650 : CertTree := (.branch false t131319 [(4,t131320),(5,t131321),(8,t131322)])
theorem t91650_ok : checkTreeNode 11 72 10 [1,4,8,7,0,0,6,3,0,2] [] [] t91650 = true := by
  dsimp only [t91650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131319_ok,t131320_ok,t131321_ok,t131322_ok]
  decide +kernel
def t91649 : CertTree := (.branch false t131315 [(3,t131316),(4,t131317),(8,t131318)])
theorem t91649_ok : checkTreeNode 11 72 10 [1,4,7,0,0,8,6,3,0,2] [] [] t91649 = true := by
  dsimp only [t91649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131315_ok,t131316_ok,t131317_ok,t131318_ok]
  decide +kernel
def t91648 : CertTree := (.branch false t131311 [(3,t131312),(5,t131313),(8,t131314)])
theorem t91648_ok : checkTreeNode 11 72 10 [1,4,7,0,8,0,6,3,0,2] [] [] t91648 = true := by
  dsimp only [t91648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131311_ok,t131312_ok,t131313_ok,t131314_ok]
  decide +kernel
def t91647 : CertTree := (.branch false t131307 [(4,t131308),(5,t131309),(8,t131310)])
theorem t91647_ok : checkTreeNode 11 72 10 [1,4,7,8,0,0,6,3,0,2] [] [] t91647 = true := by
  dsimp only [t91647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131307_ok,t131308_ok,t131309_ok,t131310_ok]
  decide +kernel
def t91646 : CertTree := (.advance 7 9 t131306)
theorem t91646_ok : checkTreeNode 11 72 10 [1,4,0,0,8,6,0,3,7,2] [] [] t91646 = true := by
  dsimp only [t91646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131306_ok]
  decide +kernel
def t91645 : CertTree := (.advance 7 9 t131305)
theorem t91645_ok : checkTreeNode 11 72 10 [1,4,0,8,0,6,0,3,7,2] [] [] t91645 = true := by
  dsimp only [t91645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131305_ok]
  decide +kernel
def t91644 : CertTree := (.conflictDup 4 6 7 10)
theorem t91644_ok : checkTreeNode 11 72 10 [1,4,0,0,8,6,7,3,9,2] [] [] t91644 = true := by
  decide +kernel
def t91643 : CertTree := (.advance 6 8 t131304)
theorem t91643_ok : checkTreeNode 11 72 10 [1,4,0,9,8,6,7,3,0,2] [] [] t91643 = true := by
  dsimp only [t91643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131304_ok]
  decide +kernel
def t91642 : CertTree := (.conflictDup 1 3 5 7)
theorem t91642_ok : checkTreeNode 11 72 10 [1,4,9,0,8,6,7,3,0,2] [] [] t91642 = true := by
  decide +kernel
def t91641 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t91641_ok : checkTreeNode 11 72 10 [1,4,0,0,8,6,7,3,0,2] [9] [] t91641 = true := by
  decide +kernel
def t91640 : CertTree := (.dual 1 [(1,p 0x529418c6)] [])
theorem t91640_ok : checkTreeNode 11 72 10 [1,4,0,8,0,6,7,3,9,2] [] [] t91640 = true := by
  decide +kernel
def t91639 : CertTree := (.advance 6 8 t131303)
theorem t91639_ok : checkTreeNode 11 72 10 [1,4,0,8,9,6,7,3,0,2] [] [] t91639 = true := by
  dsimp only [t91639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131303_ok]
  decide +kernel
def t91638 : CertTree := (.conflictDup 1 3 5 7)
theorem t91638_ok : checkTreeNode 11 72 10 [1,4,9,8,0,6,7,3,0,2] [] [] t91638 = true := by
  decide +kernel
def t91637 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t91637_ok : checkTreeNode 11 72 10 [1,4,0,8,0,6,7,3,0,2] [9] [] t91637 = true := by
  decide +kernel
def t91636 : CertTree := (.conflictDup 6 8 8 10)
theorem t91636_ok : checkTreeNode 11 72 10 [1,4,0,0,7,6,8,3,9,2] [] [] t91636 = true := by
  decide +kernel
def t91635 : CertTree := (.branch false t131300 [(2,t131301),(8,t131302)])
theorem t91635_ok : checkTreeNode 11 72 10 [1,4,0,9,7,6,8,3,0,2] [] [] t91635 = true := by
  dsimp only [t91635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131300_ok,t131301_ok,t131302_ok]
  decide +kernel
def t91634 : CertTree := (.conflictDup 0 3 5 7)
theorem t91634_ok : checkTreeNode 11 72 10 [1,4,9,0,7,6,8,3,0,2] [] [] t91634 = true := by
  decide +kernel
def t91633 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t91633_ok : checkTreeNode 11 72 10 [1,4,0,0,7,6,8,3,0,2] [9] [] t91633 = true := by
  decide +kernel
def t91632 : CertTree := (.branch false t131297 [(2,t131298),(6,t131299)])
theorem t91632_ok : checkTreeNode 11 72 10 [1,4,0,8,7,6,0,3,9,2] [] [] t91632 = true := by
  dsimp only [t91632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131297_ok,t131298_ok,t131299_ok]
  decide +kernel
def t91631 : CertTree := (.conflictDup 3 5 5 7)
theorem t91631_ok : checkTreeNode 11 72 10 [1,4,0,8,7,6,9,3,0,2] [] [] t91631 = true := by
  decide +kernel
def t91630 : CertTree := (.conflictDup 1 3 4 6)
theorem t91630_ok : checkTreeNode 11 72 10 [1,4,9,8,7,6,0,3,0,2] [] [] t91630 = true := by
  decide +kernel
def t91629 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t91629_ok : checkTreeNode 11 72 10 [1,4,0,8,7,6,0,3,0,2] [9] [] t91629 = true := by
  decide +kernel
def t91628 : CertTree := (.advance 8 10 t131296)
theorem t91628_ok : checkTreeNode 11 72 10 [1,4,0,7,0,6,9,3,8,2] [] [] t91628 = true := by
  dsimp only [t91628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131296_ok]
  decide +kernel
def t91627 : CertTree := (.advance 8 10 t131295)
theorem t91627_ok : checkTreeNode 11 72 10 [1,4,0,7,9,6,0,3,8,2] [] [] t91627 = true := by
  dsimp only [t91627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131295_ok]
  decide +kernel
def t91626 : CertTree := (.conflictDup 1 3 7 10)
theorem t91626_ok : checkTreeNode 11 72 10 [1,4,9,7,0,6,0,3,8,2] [] [] t91626 = true := by
  decide +kernel
def t91625 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t91625_ok : checkTreeNode 11 72 10 [1,4,0,7,0,6,0,3,8,2] [9] [] t91625 = true := by
  decide +kernel
def t91624 : CertTree := (.conflictDup 6 8 8 10)
theorem t91624_ok : checkTreeNode 11 72 10 [1,4,0,7,0,6,8,3,9,2] [] [] t91624 = true := by
  decide +kernel
def t91623 : CertTree := (.branch false t131292 [(2,t131293),(8,t131294)])
theorem t91623_ok : checkTreeNode 11 72 10 [1,4,0,7,9,6,8,3,0,2] [] [] t91623 = true := by
  dsimp only [t91623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131292_ok,t131293_ok,t131294_ok]
  decide +kernel
def t91622 : CertTree := (.conflictDup 0 3 5 7)
theorem t91622_ok : checkTreeNode 11 72 10 [1,4,9,7,0,6,8,3,0,2] [] [] t91622 = true := by
  decide +kernel
def t91621 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t91621_ok : checkTreeNode 11 72 10 [1,4,0,7,0,6,8,3,0,2] [9] [] t91621 = true := by
  decide +kernel
def t91620 : CertTree := (.conflictDup 4 6 7 10)
theorem t91620_ok : checkTreeNode 11 72 10 [1,4,0,7,8,6,0,3,9,2] [] [] t91620 = true := by
  decide +kernel
def t91619 : CertTree := (.conflictDup 3 5 5 7)
theorem t91619_ok : checkTreeNode 11 72 10 [1,4,0,7,8,6,9,3,0,2] [] [] t91619 = true := by
  decide +kernel
def t91618 : CertTree := (.conflictDup 0 3 4 6)
theorem t91618_ok : checkTreeNode 11 72 10 [1,4,9,7,8,6,0,3,0,2] [] [] t91618 = true := by
  decide +kernel
def t91617 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t91617_ok : checkTreeNode 11 72 10 [1,4,0,7,8,6,0,3,0,2] [9] [] t91617 = true := by
  decide +kernel
def t91616 : CertTree := (.conflictDup 1 3 7 9)
theorem t91616_ok : checkTreeNode 11 72 10 [1,4,8,7,0,6,0,3,9,2] [] [] t91616 = true := by
  decide +kernel
def t91615 : CertTree := (.conflictDup 1 3 6 8)
theorem t91615_ok : checkTreeNode 11 72 10 [1,4,8,7,0,6,9,3,0,2] [] [] t91615 = true := by
  decide +kernel
def t91614 : CertTree := (.conflictDup 2 4 4 6)
theorem t91614_ok : checkTreeNode 11 72 10 [1,4,8,7,9,6,0,3,0,2] [] [] t91614 = true := by
  decide +kernel
def t91613 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t91613_ok : checkTreeNode 11 72 10 [1,4,8,7,0,6,0,3,0,2] [9] [] t91613 = true := by
  decide +kernel
def t91612 : CertTree := (.conflictDup 1 3 8 10)
theorem t91612_ok : checkTreeNode 11 72 10 [1,4,7,0,8,6,0,3,9,2] [] [] t91612 = true := by
  decide +kernel
def t91611 : CertTree := (.conflictDup 0 3 6 8)
theorem t91611_ok : checkTreeNode 11 72 10 [1,4,7,0,8,6,9,3,0,2] [] [] t91611 = true := by
  decide +kernel
def t91610 : CertTree := (.branch false t131289 [(6,t131290),(8,t131291)])
theorem t91610_ok : checkTreeNode 11 72 10 [1,4,7,9,8,6,0,3,0,2] [] [] t91610 = true := by
  dsimp only [t91610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131289_ok,t131290_ok,t131291_ok]
  decide +kernel
def t91609 : CertTree := (.dual 9998 [(789,p 0x54a4a0a90730839468a41852082902),(264,p 0xa9494111ce6162106),(789,p 0x2a52504473982908),(263,p 0xa94940839c2908)] [])
theorem t91609_ok : checkTreeNode 11 72 10 [1,4,7,0,8,6,0,3,0,2] [9] [] t91609 = true := by
  decide +kernel
def t91608 : CertTree := (.conflictDup 1 3 8 10)
theorem t91608_ok : checkTreeNode 11 72 10 [1,4,7,8,0,6,0,3,9,2] [] [] t91608 = true := by
  decide +kernel
def t91607 : CertTree := (.conflictDup 0 3 6 8)
theorem t91607_ok : checkTreeNode 11 72 10 [1,4,7,8,0,6,9,3,0,2] [] [] t91607 = true := by
  decide +kernel
def t91606 : CertTree := (.conflictDup 2 4 4 6)
theorem t91606_ok : checkTreeNode 11 72 10 [1,4,7,8,9,6,0,3,0,2] [] [] t91606 = true := by
  decide +kernel
def t91605 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t91605_ok : checkTreeNode 11 72 10 [1,4,7,8,0,6,0,3,0,2] [9] [] t91605 = true := by
  decide +kernel
def t55742 : CertTree := (.branch false t92064 [(1,t92065),(4,t92066),(5,t92067)])
theorem t55742_ok : checkTreeNode 11 72 9 [1,0,4,6,0,0,7,8,3,2] [] [] t55742 = true := by
  dsimp only [t55742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92064_ok,t92065_ok,t92066_ok,t92067_ok]
  decide +kernel
def t55741 : CertTree := (.branch false t92060 [(1,t92061),(4,t92062),(7,t92063)])
theorem t55741_ok : checkTreeNode 11 72 9 [1,0,4,6,0,8,7,0,3,2] [] [] t55741 = true := by
  dsimp only [t55741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92060_ok,t92061_ok,t92062_ok,t92063_ok]
  decide +kernel
def t55740 : CertTree := (.branch false t92056 [(1,t92057),(5,t92058),(7,t92059)])
theorem t55740_ok : checkTreeNode 11 72 9 [1,0,4,6,8,0,7,0,3,2] [] [] t55740 = true := by
  dsimp only [t55740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92056_ok,t92057_ok,t92058_ok,t92059_ok]
  decide +kernel
def t55739 : CertTree := (.advance 0 2 t92055)
theorem t55739_ok : checkTreeNode 11 72 9 [1,8,4,6,0,0,7,0,3,2] [] [] t55739 = true := by
  dsimp only [t55739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92055_ok]
  decide +kernel
def t55738 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55738_ok : checkTreeNode 11 72 9 [1,0,4,6,0,0,7,0,3,2] [8] [] t55738 = true := by
  decide +kernel
def t55737 : CertTree := (.branch false t92051 [(1,t92052),(4,t92053),(6,t92054)])
theorem t55737_ok : checkTreeNode 11 72 9 [1,0,4,6,0,7,0,8,3,2] [] [] t55737 = true := by
  dsimp only [t55737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92051_ok,t92052_ok,t92053_ok,t92054_ok]
  decide +kernel
def t55736 : CertTree := (.branch false t92047 [(1,t92048),(4,t92049),(7,t92050)])
theorem t55736_ok : checkTreeNode 11 72 9 [1,0,4,6,0,7,8,0,3,2] [] [] t55736 = true := by
  dsimp only [t55736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92047_ok,t92048_ok,t92049_ok,t92050_ok]
  decide +kernel
def t55735 : CertTree := (.branch false t92043 [(1,t92044),(6,t92045),(7,t92046)])
theorem t55735_ok : checkTreeNode 11 72 9 [1,0,4,6,8,7,0,0,3,2] [] [] t55735 = true := by
  dsimp only [t55735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92043_ok,t92044_ok,t92045_ok,t92046_ok]
  decide +kernel
def t55734 : CertTree := (.advance 0 2 t92042)
theorem t55734_ok : checkTreeNode 11 72 9 [1,8,4,6,0,7,0,0,3,2] [] [] t55734 = true := by
  dsimp only [t55734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92042_ok]
  decide +kernel
def t55733 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55733_ok : checkTreeNode 11 72 9 [1,0,4,6,0,7,0,0,3,2] [8] [] t55733 = true := by
  decide +kernel
def t55732 : CertTree := (.conflictDup 3 5 7 10)
theorem t55732_ok : checkTreeNode 11 72 9 [1,0,4,6,7,0,0,8,3,2] [] [] t55732 = true := by
  decide +kernel
def t55731 : CertTree := (.branch false t92038 [(1,t92039),(5,t92040),(7,t92041)])
theorem t55731_ok : checkTreeNode 11 72 9 [1,0,4,6,7,0,8,0,3,2] [] [] t55731 = true := by
  dsimp only [t55731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92038_ok,t92039_ok,t92040_ok,t92041_ok]
  decide +kernel
def t55730 : CertTree := (.branch false t92034 [(1,t92035),(6,t92036),(7,t92037)])
theorem t55730_ok : checkTreeNode 11 72 9 [1,0,4,6,7,8,0,0,3,2] [] [] t55730 = true := by
  dsimp only [t55730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92034_ok,t92035_ok,t92036_ok,t92037_ok]
  decide +kernel
def t55729 : CertTree := (.conflictDup 0 3 3 5)
theorem t55729_ok : checkTreeNode 11 72 9 [1,8,4,6,7,0,0,0,3,2] [] [] t55729 = true := by
  decide +kernel
def t55728 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t55728_ok : checkTreeNode 11 72 9 [1,0,4,6,7,0,0,0,3,2] [8] [] t55728 = true := by
  decide +kernel
def t55349 : CertTree := (.conflictDup 5 7 7 10)
theorem t55349_ok : checkTreeNode 11 72 9 [1,4,0,0,0,7,6,3,8,2] [] [] t55349 = true := by
  decide +kernel
def t55348 : CertTree := (.advance 6 8 t91657)
theorem t55348_ok : checkTreeNode 11 72 9 [1,4,0,0,8,7,6,3,0,2] [] [] t55348 = true := by
  dsimp only [t55348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91657_ok]
  decide +kernel
def t55347 : CertTree := (.advance 6 8 t91656)
theorem t55347_ok : checkTreeNode 11 72 9 [1,4,0,8,0,7,6,3,0,2] [] [] t55347 = true := by
  dsimp only [t55347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91656_ok]
  decide +kernel
def t55346 : CertTree := (.conflictDup 0 3 5 7)
theorem t55346_ok : checkTreeNode 11 72 9 [1,4,8,0,0,7,6,3,0,2] [] [] t55346 = true := by
  decide +kernel
def t55345 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t55345_ok : checkTreeNode 11 72 9 [1,4,0,0,0,7,6,3,0,2] [8] [] t55345 = true := by
  decide +kernel
def t55344 : CertTree := (.dual 4 [(1,p 0x78c628b1c318818c2),(1,p 0x18c61218c6),(1,p 0x2108)] [])
theorem t55344_ok : checkTreeNode 11 72 9 [1,4,0,0,7,0,6,3,8,2] [] [] t55344 = true := by
  decide +kernel
def t55343 : CertTree := (.advance 6 8 t91655)
theorem t55343_ok : checkTreeNode 11 72 9 [1,4,0,0,7,8,6,3,0,2] [] [] t55343 = true := by
  dsimp only [t55343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91655_ok]
  decide +kernel
def t55342 : CertTree := (.advance 6 8 t91654)
theorem t55342_ok : checkTreeNode 11 72 9 [1,4,0,8,7,0,6,3,0,2] [] [] t55342 = true := by
  dsimp only [t55342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91654_ok]
  decide +kernel
def t55341 : CertTree := (.advance 6 8 t91653)
theorem t55341_ok : checkTreeNode 11 72 9 [1,4,8,0,7,0,6,3,0,2] [] [] t55341 = true := by
  dsimp only [t55341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91653_ok]
  decide +kernel
def t55340 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t55340_ok : checkTreeNode 11 72 9 [1,4,0,0,7,0,6,3,0,2] [8] [] t55340 = true := by
  decide +kernel
def t55339 : CertTree := (.dual 1 [(1,p 0x34529418c6)] [])
theorem t55339_ok : checkTreeNode 11 72 9 [1,4,0,7,0,0,6,3,8,2] [] [] t55339 = true := by
  decide +kernel
def t55338 : CertTree := (.advance 6 8 t91652)
theorem t55338_ok : checkTreeNode 11 72 9 [1,4,0,7,0,8,6,3,0,2] [] [] t55338 = true := by
  dsimp only [t55338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91652_ok]
  decide +kernel
def t55337 : CertTree := (.advance 6 8 t91651)
theorem t55337_ok : checkTreeNode 11 72 9 [1,4,0,7,8,0,6,3,0,2] [] [] t55337 = true := by
  dsimp only [t55337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91651_ok]
  decide +kernel
def t55336 : CertTree := (.advance 6 8 t91650)
theorem t55336_ok : checkTreeNode 11 72 9 [1,4,8,7,0,0,6,3,0,2] [] [] t55336 = true := by
  dsimp only [t55336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91650_ok]
  decide +kernel
def t55335 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t55335_ok : checkTreeNode 11 72 9 [1,4,0,7,0,0,6,3,0,2] [8] [] t55335 = true := by
  decide +kernel
def t55334 : CertTree := (.conflictDup 1 3 7 9)
theorem t55334_ok : checkTreeNode 11 72 9 [1,4,7,0,0,0,6,3,8,2] [] [] t55334 = true := by
  decide +kernel
def t55333 : CertTree := (.advance 6 8 t91649)
theorem t55333_ok : checkTreeNode 11 72 9 [1,4,7,0,0,8,6,3,0,2] [] [] t55333 = true := by
  dsimp only [t55333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91649_ok]
  decide +kernel
def t55332 : CertTree := (.advance 6 8 t91648)
theorem t55332_ok : checkTreeNode 11 72 9 [1,4,7,0,8,0,6,3,0,2] [] [] t55332 = true := by
  dsimp only [t55332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91648_ok]
  decide +kernel
def t55331 : CertTree := (.advance 6 8 t91647)
theorem t55331_ok : checkTreeNode 11 72 9 [1,4,7,8,0,0,6,3,0,2] [] [] t55331 = true := by
  dsimp only [t55331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91647_ok]
  decide +kernel
def t55330 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t55330_ok : checkTreeNode 11 72 9 [1,4,7,0,0,0,6,3,0,2] [8] [] t55330 = true := by
  decide +kernel
def t55329 : CertTree := (.dual 10000 [(1667,p 0x34b1c318818c2),(1666,p 0x3491c318818c2),(1667,p 0x162108)] [])
theorem t55329_ok : checkTreeNode 11 72 9 [1,4,0,0,0,6,8,3,7,2] [] [] t55329 = true := by
  decide +kernel
def t55328 : CertTree := (.advance 8 10 t91646)
theorem t55328_ok : checkTreeNode 11 72 9 [1,4,0,0,8,6,0,3,7,2] [] [] t55328 = true := by
  dsimp only [t55328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91646_ok]
  decide +kernel
def t55327 : CertTree := (.advance 8 10 t91645)
theorem t55327_ok : checkTreeNode 11 72 9 [1,4,0,8,0,6,0,3,7,2] [] [] t55327 = true := by
  dsimp only [t55327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91645_ok]
  decide +kernel
def t55326 : CertTree := (.conflictDup 1 3 7 10)
theorem t55326_ok : checkTreeNode 11 72 9 [1,4,8,0,0,6,0,3,7,2] [] [] t55326 = true := by
  decide +kernel
def t55325 : CertTree := (.dual 10000 [(1667,p 0x2239cc34b1c318818c2),(1666,p 0x1e39cc3491c318818c2),(1667,p 0x1ce7162108)] [])
theorem t55325_ok : checkTreeNode 11 72 9 [1,4,0,0,0,6,0,3,7,2] [8] [] t55325 = true := by
  decide +kernel
def t55324 : CertTree := (.conflictDup 6 8 8 10)
theorem t55324_ok : checkTreeNode 11 72 9 [1,4,0,0,0,6,7,3,8,2] [] [] t55324 = true := by
  decide +kernel
def t55323 : CertTree := (.branch false t91641 [(2,t91642),(3,t91643),(8,t91644)])
theorem t55323_ok : checkTreeNode 11 72 9 [1,4,0,0,8,6,7,3,0,2] [] [] t55323 = true := by
  dsimp only [t55323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91641_ok,t91642_ok,t91643_ok,t91644_ok]
  decide +kernel
def t55322 : CertTree := (.branch false t91637 [(2,t91638),(4,t91639),(8,t91640)])
theorem t55322_ok : checkTreeNode 11 72 9 [1,4,0,8,0,6,7,3,0,2] [] [] t55322 = true := by
  dsimp only [t55322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91637_ok,t91638_ok,t91639_ok,t91640_ok]
  decide +kernel
def t55321 : CertTree := (.conflictDup 0 3 5 7)
theorem t55321_ok : checkTreeNode 11 72 9 [1,4,8,0,0,6,7,3,0,2] [] [] t55321 = true := by
  decide +kernel
def t55320 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t55320_ok : checkTreeNode 11 72 9 [1,4,0,0,0,6,7,3,0,2] [8] [] t55320 = true := by
  decide +kernel
def t55319 : CertTree := (.conflictDup 4 6 7 10)
theorem t55319_ok : checkTreeNode 11 72 9 [1,4,0,0,7,6,0,3,8,2] [] [] t55319 = true := by
  decide +kernel
def t55318 : CertTree := (.branch false t91633 [(2,t91634),(3,t91635),(8,t91636)])
theorem t55318_ok : checkTreeNode 11 72 9 [1,4,0,0,7,6,8,3,0,2] [] [] t55318 = true := by
  dsimp only [t55318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91633_ok,t91634_ok,t91635_ok,t91636_ok]
  decide +kernel
def t55317 : CertTree := (.branch false t91629 [(2,t91630),(6,t91631),(8,t91632)])
theorem t55317_ok : checkTreeNode 11 72 9 [1,4,0,8,7,6,0,3,0,2] [] [] t55317 = true := by
  dsimp only [t55317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91629_ok,t91630_ok,t91631_ok,t91632_ok]
  decide +kernel
def t55316 : CertTree := (.conflictDup 0 3 4 6)
theorem t55316_ok : checkTreeNode 11 72 9 [1,4,8,0,7,6,0,3,0,2] [] [] t55316 = true := by
  decide +kernel
def t55315 : CertTree := (.dual 4 [(1,p 0x54a4a0890730d24318818c2)] [])
theorem t55315_ok : checkTreeNode 11 72 9 [1,4,0,0,7,6,0,3,0,2] [8] [] t55315 = true := by
  decide +kernel
def t55314 : CertTree := (.branch false t91625 [(2,t91626),(4,t91627),(6,t91628)])
theorem t55314_ok : checkTreeNode 11 72 9 [1,4,0,7,0,6,0,3,8,2] [] [] t55314 = true := by
  dsimp only [t55314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91625_ok,t91626_ok,t91627_ok,t91628_ok]
  decide +kernel
def t55313 : CertTree := (.branch false t91621 [(2,t91622),(4,t91623),(8,t91624)])
theorem t55313_ok : checkTreeNode 11 72 9 [1,4,0,7,0,6,8,3,0,2] [] [] t55313 = true := by
  dsimp only [t55313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91621_ok,t91622_ok,t91623_ok,t91624_ok]
  decide +kernel
def t55312 : CertTree := (.branch false t91617 [(2,t91618),(6,t91619),(8,t91620)])
theorem t55312_ok : checkTreeNode 11 72 9 [1,4,0,7,8,6,0,3,0,2] [] [] t55312 = true := by
  dsimp only [t55312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91617_ok,t91618_ok,t91619_ok,t91620_ok]
  decide +kernel
def t55311 : CertTree := (.branch false t91613 [(4,t91614),(6,t91615),(8,t91616)])
theorem t55311_ok : checkTreeNode 11 72 9 [1,4,8,7,0,6,0,3,0,2] [] [] t55311 = true := by
  dsimp only [t55311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91613_ok,t91614_ok,t91615_ok,t91616_ok]
  decide +kernel
def t55310 : CertTree := (.dual 4 [(1,p 0xa94941120e61a314824318818c2)] [])
theorem t55310_ok : checkTreeNode 11 72 9 [1,4,0,7,0,6,0,3,0,2] [8] [] t55310 = true := by
  decide +kernel
def t55309 : CertTree := (.conflictDup 1 3 7 9)
theorem t55309_ok : checkTreeNode 11 72 9 [1,4,7,0,0,6,0,3,8,2] [] [] t55309 = true := by
  decide +kernel
def t55308 : CertTree := (.conflictDup 1 3 6 8)
theorem t55308_ok : checkTreeNode 11 72 9 [1,4,7,0,0,6,8,3,0,2] [] [] t55308 = true := by
  decide +kernel
def t55307 : CertTree := (.branch false t91609 [(3,t91610),(6,t91611),(8,t91612)])
theorem t55307_ok : checkTreeNode 11 72 9 [1,4,7,0,8,6,0,3,0,2] [] [] t55307 = true := by
  dsimp only [t55307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91609_ok,t91610_ok,t91611_ok,t91612_ok]
  decide +kernel
def t55306 : CertTree := (.branch false t91605 [(4,t91606),(6,t91607),(8,t91608)])
theorem t55306_ok : checkTreeNode 11 72 9 [1,4,7,8,0,6,0,3,0,2] [] [] t55306 = true := by
  dsimp only [t55306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91605_ok,t91606_ok,t91607_ok,t91608_ok]
  decide +kernel
def t55305 : CertTree := (.dual 16 [(2,p 0xa94941120e61e68841842082102),(1,p 0x2a52504483986922106),(1,p 0x14948f1ce61a2108),(1,p 0x29291a2108)] [])
theorem t55305_ok : checkTreeNode 11 72 9 [1,4,7,0,0,6,0,3,0,2] [8] [] t55305 = true := by
  decide +kernel
def t28800 : CertTree := (.conflictDup 2 4 7 9)
theorem t28800_ok : checkTreeNode 11 72 8 [1,0,4,6,0,0,0,7,3,2] [] [] t28800 = true := by
  decide +kernel
def t28799 : CertTree := (.branch false t55738 [(1,t55739),(4,t55740),(5,t55741),(7,t55742)])
theorem t28799_ok : checkTreeNode 11 72 8 [1,0,4,6,0,0,7,0,3,2] [] [] t28799 = true := by
  dsimp only [t28799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55738_ok,t55739_ok,t55740_ok,t55741_ok,t55742_ok]
  decide +kernel
def t28798 : CertTree := (.branch false t55733 [(1,t55734),(4,t55735),(6,t55736),(7,t55737)])
theorem t28798_ok : checkTreeNode 11 72 8 [1,0,4,6,0,7,0,0,3,2] [] [] t28798 = true := by
  dsimp only [t28798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55733_ok,t55734_ok,t55735_ok,t55736_ok,t55737_ok]
  decide +kernel
def t28797 : CertTree := (.branch false t55728 [(1,t55729),(5,t55730),(6,t55731),(7,t55732)])
theorem t28797_ok : checkTreeNode 11 72 8 [1,0,4,6,7,0,0,0,3,2] [] [] t28797 = true := by
  dsimp only [t28797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55728_ok,t55729_ok,t55730_ok,t55731_ok,t55732_ok]
  decide +kernel
def t28796 : CertTree := (.dual 1 [(1,p 0x2279a294a)] [])
theorem t28796_ok : checkTreeNode 11 72 8 [1,7,4,6,0,0,0,0,3,2] [] [] t28796 = true := by
  decide +kernel
def t28795 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t28795_ok : checkTreeNode 11 72 8 [1,0,4,6,0,0,0,0,3,2] [7] [] t28795 = true := by
  decide +kernel
def t28511 : CertTree := (.conflictDup 6 8 8 10)
theorem t28511_ok : checkTreeNode 11 72 8 [1,4,0,0,0,0,6,3,7,2] [] [] t28511 = true := by
  decide +kernel
def t28510 : CertTree := (.branch false t55345 [(2,t55346),(3,t55347),(4,t55348),(8,t55349)])
theorem t28510_ok : checkTreeNode 11 72 8 [1,4,0,0,0,7,6,3,0,2] [] [] t28510 = true := by
  dsimp only [t28510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55345_ok,t55346_ok,t55347_ok,t55348_ok,t55349_ok]
  decide +kernel
def t28509 : CertTree := (.branch false t55340 [(2,t55341),(3,t55342),(5,t55343),(8,t55344)])
theorem t28509_ok : checkTreeNode 11 72 8 [1,4,0,0,7,0,6,3,0,2] [] [] t28509 = true := by
  dsimp only [t28509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55340_ok,t55341_ok,t55342_ok,t55343_ok,t55344_ok]
  decide +kernel
def t28508 : CertTree := (.branch false t55335 [(2,t55336),(4,t55337),(5,t55338),(8,t55339)])
theorem t28508_ok : checkTreeNode 11 72 8 [1,4,0,7,0,0,6,3,0,2] [] [] t28508 = true := by
  dsimp only [t28508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55335_ok,t55336_ok,t55337_ok,t55338_ok,t55339_ok]
  decide +kernel
def t28507 : CertTree := (.branch false t55330 [(3,t55331),(4,t55332),(5,t55333),(8,t55334)])
theorem t28507_ok : checkTreeNode 11 72 8 [1,4,7,0,0,0,6,3,0,2] [] [] t28507 = true := by
  dsimp only [t28507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55330_ok,t55331_ok,t55332_ok,t55333_ok,t55334_ok]
  decide +kernel
def t28506 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t28506_ok : checkTreeNode 11 72 8 [1,4,0,0,0,0,6,3,0,2] [7] [] t28506 = true := by
  decide +kernel
def t28505 : CertTree := (.branch false t55325 [(2,t55326),(3,t55327),(4,t55328),(6,t55329)])
theorem t28505_ok : checkTreeNode 11 72 8 [1,4,0,0,0,6,0,3,7,2] [] [] t28505 = true := by
  dsimp only [t28505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55325_ok,t55326_ok,t55327_ok,t55328_ok,t55329_ok]
  decide +kernel
def t28504 : CertTree := (.branch false t55320 [(2,t55321),(3,t55322),(4,t55323),(8,t55324)])
theorem t28504_ok : checkTreeNode 11 72 8 [1,4,0,0,0,6,7,3,0,2] [] [] t28504 = true := by
  dsimp only [t28504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55320_ok,t55321_ok,t55322_ok,t55323_ok,t55324_ok]
  decide +kernel
def t28503 : CertTree := (.branch false t55315 [(2,t55316),(3,t55317),(6,t55318),(8,t55319)])
theorem t28503_ok : checkTreeNode 11 72 8 [1,4,0,0,7,6,0,3,0,2] [] [] t28503 = true := by
  dsimp only [t28503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55315_ok,t55316_ok,t55317_ok,t55318_ok,t55319_ok]
  decide +kernel
def t28502 : CertTree := (.branch false t55310 [(2,t55311),(4,t55312),(6,t55313),(8,t55314)])
theorem t28502_ok : checkTreeNode 11 72 8 [1,4,0,7,0,6,0,3,0,2] [] [] t28502 = true := by
  dsimp only [t28502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55310_ok,t55311_ok,t55312_ok,t55313_ok,t55314_ok]
  decide +kernel
def t28501 : CertTree := (.branch false t55305 [(3,t55306),(4,t55307),(6,t55308),(8,t55309)])
theorem t28501_ok : checkTreeNode 11 72 8 [1,4,7,0,0,6,0,3,0,2] [] [] t28501 = true := by
  dsimp only [t28501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55305_ok,t55306_ok,t55307_ok,t55308_ok,t55309_ok]
  decide +kernel
def t28500 : CertTree := (.dual 4 [(1,p 0x1529282241cc34d24318818c2)] [])
theorem t28500_ok : checkTreeNode 11 72 8 [1,4,0,0,0,6,0,3,0,2] [7] [] t28500 = true := by
  decide +kernel
def t12048 : CertTree := (.branch false t28795 [(1,t28796),(4,t28797),(5,t28798),(6,t28799),(7,t28800)])
theorem t12048_ok : checkTreeNode 11 72 7 [1,0,4,6,0,0,0,0,3,2] [] [] t12048 = true := by
  dsimp only [t12048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28795_ok,t28796_ok,t28797_ok,t28798_ok,t28799_ok,t28800_ok]
  decide +kernel
def t12047 : CertTree := (.dual 1 [(1,p 0x89e6962108)] [])
theorem t12047_ok : checkTreeNode 11 72 7 [1,6,4,0,0,0,0,0,3,2] [] [] t12047 = true := by
  decide +kernel
def t12046 : CertTree := (.dual 10 [(1,p 0x155513cd1483122082),(1,p 0x153cf34b10830e1882),(1,p 0x1a294a)] [])
theorem t12046_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,0,0,3,2] [6] [] t12046 = true := by
  decide +kernel
def t11892 : CertTree := (.dual 1 [(1,p 0x79a59218c6)] [])
theorem t11892_ok : checkTreeNode 11 72 7 [1,4,0,0,0,0,0,3,6,2] [] [] t11892 = true := by
  decide +kernel
def t11891 : CertTree := (.branch false t28506 [(2,t28507),(3,t28508),(4,t28509),(5,t28510),(8,t28511)])
theorem t11891_ok : checkTreeNode 11 72 7 [1,4,0,0,0,0,6,3,0,2] [] [] t11891 = true := by
  dsimp only [t11891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28506_ok,t28507_ok,t28508_ok,t28509_ok,t28510_ok,t28511_ok]
  decide +kernel
def t11890 : CertTree := (.branch false t28500 [(2,t28501),(3,t28502),(4,t28503),(6,t28504),(8,t28505)])
theorem t11890_ok : checkTreeNode 11 72 7 [1,4,0,0,0,6,0,3,0,2] [] [] t11890 = true := by
  dsimp only [t11890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28500_ok,t28501_ok,t28502_ok,t28503_ok,t28504_ok,t28505_ok]
  decide +kernel
end Pure11L72
