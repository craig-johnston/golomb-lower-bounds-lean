import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230463 : CertTree := (.conflictDup 1 4 7 10)
theorem t230463_ok : checkTreeNode 11 72 19 [1,8,5,11,12,3,7,18,4,2] [17] [] t230463 = true := by
  decide +kernel
def t230462 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t230462_ok : checkTreeNode 11 72 19 [1,8,5,11,12,3,7,0,4,2] [18,17] [] t230462 = true := by
  decide +kernel
def t230461 : CertTree := (.conflictDup 4 7 7 10)
theorem t230461_ok : checkTreeNode 11 72 19 [1,9,5,7,13,3,8,18,4,2] [17] [] t230461 = true := by
  decide +kernel
def t230460 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230460_ok : checkTreeNode 11 72 19 [1,9,5,7,13,3,8,0,4,2] [18,17] [] t230460 = true := by
  decide +kernel
def t230103 : CertTree := (.conflictDup 3 5 7 10)
theorem t230103_ok : checkTreeNode 11 72 18 [1,8,5,11,12,3,7,17,4,2] [] [] t230103 = true := by
  decide +kernel
def t230102 : CertTree := (.branch false t230462 [(7,t230463)])
theorem t230102_ok : checkTreeNode 11 72 18 [1,8,5,11,12,3,7,0,4,2] [17] [] t230102 = true := by
  dsimp only [t230102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230462_ok,t230463_ok]
  decide +kernel
def t230101 : CertTree := (.conflictDup 2 5 7 10)
theorem t230101_ok : checkTreeNode 11 72 18 [1,8,5,11,7,3,12,17,4,2] [] [] t230101 = true := by
  decide +kernel
def t230100 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t230100_ok : checkTreeNode 11 72 18 [1,8,5,11,7,3,12,0,4,2] [17] [] t230100 = true := by
  decide +kernel
def t230099 : CertTree := (.conflictDup 3 6 7 10)
theorem t230099_ok : checkTreeNode 11 72 18 [1,9,5,7,13,3,8,17,4,2] [] [] t230099 = true := by
  decide +kernel
def t230098 : CertTree := (.branch false t230460 [(7,t230461)])
theorem t230098_ok : checkTreeNode 11 72 18 [1,9,5,7,13,3,8,0,4,2] [17] [] t230098 = true := by
  dsimp only [t230098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230460_ok,t230461_ok]
  decide +kernel
def t229243 : CertTree := (.branch false t230102 [(7,t230103)])
theorem t229243_ok : checkTreeNode 11 72 17 [1,8,5,11,12,3,7,0,4,2] [] [] t229243 = true := by
  dsimp only [t229243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230102_ok,t230103_ok]
  decide +kernel
def t229242 : CertTree := (.branch false t230100 [(7,t230101)])
theorem t229242_ok : checkTreeNode 11 72 17 [1,8,5,11,7,3,12,0,4,2] [] [] t229242 = true := by
  dsimp only [t229242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230100_ok,t230101_ok]
  decide +kernel
def t229241 : CertTree := (.branch false t230098 [(7,t230099)])
theorem t229241_ok : checkTreeNode 11 72 17 [1,9,5,7,13,3,8,0,4,2] [] [] t229241 = true := by
  dsimp only [t229241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230098_ok,t230099_ok]
  decide +kernel
def t227182 : CertTree := (.advance 2 4 t229243)
theorem t227182_ok : checkTreeNode 11 72 16 [1,8,5,11,12,3,7,0,4,2] [] [] t227182 = true := by
  dsimp only [t227182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229243_ok]
  decide +kernel
def t227181 : CertTree := (.advance 2 4 t229242)
theorem t227181_ok : checkTreeNode 11 72 16 [1,8,5,11,7,3,12,0,4,2] [] [] t227181 = true := by
  dsimp only [t227181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229242_ok]
  decide +kernel
def t227180 : CertTree := (.advance 4 6 t229241)
theorem t227180_ok : checkTreeNode 11 72 16 [1,9,5,7,13,3,8,0,4,2] [] [] t227180 = true := by
  dsimp only [t227180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229241_ok]
  decide +kernel
def t223278 : CertTree := (.advance 4 6 t227182)
theorem t223278_ok : checkTreeNode 11 72 15 [1,8,5,11,12,3,7,0,4,2] [] [] t223278 = true := by
  dsimp only [t223278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227182_ok]
  decide +kernel
def t223277 : CertTree := (.advance 5 7 t227181)
theorem t223277_ok : checkTreeNode 11 72 15 [1,8,5,11,7,3,12,0,4,2] [] [] t223277 = true := by
  dsimp only [t223277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227181_ok]
  decide +kernel
def t223276 : CertTree := (.advance 0 3 t227180)
theorem t223276_ok : checkTreeNode 11 72 15 [1,9,5,7,13,3,8,0,4,2] [] [] t223276 = true := by
  dsimp only [t223276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227180_ok]
  decide +kernel
def t214066 : CertTree := (.advance 0 3 t223278)
theorem t214066_ok : checkTreeNode 11 72 14 [1,8,5,11,12,3,7,0,4,2] [] [] t214066 = true := by
  dsimp only [t214066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223278_ok]
  decide +kernel
def t214065 : CertTree := (.advance 0 3 t223277)
theorem t214065_ok : checkTreeNode 11 72 14 [1,8,5,11,7,3,12,0,4,2] [] [] t214065 = true := by
  dsimp only [t214065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223277_ok]
  decide +kernel
def t214064 : CertTree := (.conflictDup 1 4 6 8)
theorem t214064_ok : checkTreeNode 11 72 14 [1,9,5,7,0,3,8,13,4,2] [] [] t214064 = true := by
  decide +kernel
def t214063 : CertTree := (.advance 1 3 t223276)
theorem t214063_ok : checkTreeNode 11 72 14 [1,9,5,7,13,3,8,0,4,2] [] [] t214063 = true := by
  dsimp only [t214063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223276_ok]
  decide +kernel
def t214062 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t214062_ok : checkTreeNode 11 72 14 [1,9,5,7,0,3,8,0,4,2] [13] [] t214062 = true := by
  decide +kernel
def t195600 : CertTree := (.conflictDup 4 7 7 10)
theorem t195600_ok : checkTreeNode 11 72 13 [1,0,5,9,8,3,7,12,4,2] [] [] t195600 = true := by
  decide +kernel
def t195599 : CertTree := (.conflictDup 0 3 4 7)
theorem t195599_ok : checkTreeNode 11 72 13 [1,12,5,9,8,3,7,0,4,2] [] [] t195599 = true := by
  decide +kernel
def t195598 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t195598_ok : checkTreeNode 11 72 13 [1,0,5,9,8,3,7,0,4,2] [12] [] t195598 = true := by
  decide +kernel
def t195597 : CertTree := (.conflictDup 4 6 7 9)
theorem t195597_ok : checkTreeNode 11 72 13 [1,8,5,0,12,3,7,11,4,2] [] [] t195597 = true := by
  decide +kernel
def t195596 : CertTree := (.conflictDup 2 4 7 10)
theorem t195596_ok : checkTreeNode 11 72 13 [1,8,5,12,0,3,7,11,4,2] [] [] t195596 = true := by
  decide +kernel
def t195595 : CertTree := (.dual 2 [(1,p 0x5922106)] [])
theorem t195595_ok : checkTreeNode 11 72 13 [1,8,5,0,0,3,7,11,4,2] [12] [] t195595 = true := by
  decide +kernel
def t195594 : CertTree := (.conflictDup 2 4 7 9)
theorem t195594_ok : checkTreeNode 11 72 13 [1,8,5,11,0,3,7,12,4,2] [] [] t195594 = true := by
  decide +kernel
def t195593 : CertTree := (.advance 1 3 t214066)
theorem t195593_ok : checkTreeNode 11 72 13 [1,8,5,11,12,3,7,0,4,2] [] [] t195593 = true := by
  dsimp only [t195593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214066_ok]
  decide +kernel
def t195592 : CertTree := (.dual 11 [(1,p 0x2a520e25061e3148),(3,p 0x8420314a)] [])
theorem t195592_ok : checkTreeNode 11 72 13 [1,8,5,11,0,3,7,0,4,2] [12] [] t195592 = true := by
  decide +kernel
def t195591 : CertTree := (.conflictDup 4 7 7 10)
theorem t195591_ok : checkTreeNode 11 72 13 [1,0,5,9,7,3,8,12,4,2] [] [] t195591 = true := by
  decide +kernel
def t195590 : CertTree := (.conflictDup 0 3 4 7)
theorem t195590_ok : checkTreeNode 11 72 13 [1,12,5,9,7,3,8,0,4,2] [] [] t195590 = true := by
  decide +kernel
def t195589 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t195589_ok : checkTreeNode 11 72 13 [1,0,5,9,7,3,8,0,4,2] [12] [] t195589 = true := by
  decide +kernel
def t195588 : CertTree := (.conflictDup 5 7 7 9)
theorem t195588_ok : checkTreeNode 11 72 13 [1,8,5,0,7,3,12,11,4,2] [] [] t195588 = true := by
  decide +kernel
def t195587 : CertTree := (.conflictDup 2 4 7 10)
theorem t195587_ok : checkTreeNode 11 72 13 [1,8,5,12,7,3,0,11,4,2] [] [] t195587 = true := by
  decide +kernel
def t195586 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t195586_ok : checkTreeNode 11 72 13 [1,8,5,0,7,3,0,11,4,2] [12] [] t195586 = true := by
  decide +kernel
def t195585 : CertTree := (.conflictDup 3 5 7 10)
theorem t195585_ok : checkTreeNode 11 72 13 [1,8,5,11,7,3,0,12,4,2] [] [] t195585 = true := by
  decide +kernel
def t195584 : CertTree := (.advance 1 3 t214065)
theorem t195584_ok : checkTreeNode 11 72 13 [1,8,5,11,7,3,12,0,4,2] [] [] t195584 = true := by
  dsimp only [t195584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214065_ok]
  decide +kernel
def t195583 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t195583_ok : checkTreeNode 11 72 13 [1,8,5,11,7,3,0,0,4,2] [12] [] t195583 = true := by
  decide +kernel
def t195582 : CertTree := (.branch false t214062 [(4,t214063),(7,t214064)])
theorem t195582_ok : checkTreeNode 11 72 13 [1,9,5,7,0,3,8,0,4,2] [] [] t195582 = true := by
  dsimp only [t195582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214062_ok,t214063_ok,t214064_ok]
  decide +kernel
def t166882 : CertTree := (.branch false t195598 [(1,t195599),(7,t195600)])
theorem t166882_ok : checkTreeNode 11 72 12 [1,0,5,9,8,3,7,0,4,2] [] [] t166882 = true := by
  dsimp only [t166882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195598_ok,t195599_ok,t195600_ok]
  decide +kernel
def t166881 : CertTree := (.conflictDup 3 5 7 10)
theorem t166881_ok : checkTreeNode 11 72 12 [1,0,5,8,9,3,7,11,4,2] [] [] t166881 = true := by
  decide +kernel
def t166880 : CertTree := (.conflictDup 0 2 4 6)
theorem t166880_ok : checkTreeNode 11 72 12 [1,11,5,8,9,3,7,0,4,2] [] [] t166880 = true := by
  decide +kernel
def t166879 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166879_ok : checkTreeNode 11 72 12 [1,0,5,8,9,3,7,0,4,2] [11] [] t166879 = true := by
  decide +kernel
def t166878 : CertTree := (.branch false t195595 [(3,t195596),(4,t195597)])
theorem t166878_ok : checkTreeNode 11 72 12 [1,8,5,0,0,3,7,11,4,2] [] [] t166878 = true := by
  dsimp only [t166878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195595_ok,t195596_ok,t195597_ok]
  decide +kernel
def t166877 : CertTree := (.conflictDup 0 3 4 6)
theorem t166877_ok : checkTreeNode 11 72 12 [1,8,5,0,11,3,7,0,4,2] [] [] t166877 = true := by
  decide +kernel
def t166876 : CertTree := (.branch false t195592 [(4,t195593),(7,t195594)])
theorem t166876_ok : checkTreeNode 11 72 12 [1,8,5,11,0,3,7,0,4,2] [] [] t166876 = true := by
  dsimp only [t166876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195592_ok,t195593_ok,t195594_ok]
  decide +kernel
def t166875 : CertTree := (.dual 4 [(1,p 0x54841c6922106),(2,p 0x162108)] [])
theorem t166875_ok : checkTreeNode 11 72 12 [1,8,5,0,0,3,7,0,4,2] [11] [] t166875 = true := by
  decide +kernel
def t166874 : CertTree := (.branch false t195589 [(1,t195590),(7,t195591)])
theorem t166874_ok : checkTreeNode 11 72 12 [1,0,5,9,7,3,8,0,4,2] [] [] t166874 = true := by
  dsimp only [t166874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195589_ok,t195590_ok,t195591_ok]
  decide +kernel
def t166873 : CertTree := (.conflictDup 3 5 7 9)
theorem t166873_ok : checkTreeNode 11 72 12 [1,0,5,8,7,3,9,11,4,2] [] [] t166873 = true := by
  decide +kernel
def t166872 : CertTree := (.conflictDup 0 2 5 7)
theorem t166872_ok : checkTreeNode 11 72 12 [1,11,5,8,7,3,9,0,4,2] [] [] t166872 = true := by
  decide +kernel
def t166871 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166871_ok : checkTreeNode 11 72 12 [1,0,5,8,7,3,9,0,4,2] [11] [] t166871 = true := by
  decide +kernel
def t166870 : CertTree := (.branch false t195586 [(3,t195587),(6,t195588)])
theorem t166870_ok : checkTreeNode 11 72 12 [1,8,5,0,7,3,0,11,4,2] [] [] t166870 = true := by
  dsimp only [t166870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195586_ok,t195587_ok,t195588_ok]
  decide +kernel
def t166869 : CertTree := (.conflictDup 0 3 5 7)
theorem t166869_ok : checkTreeNode 11 72 12 [1,8,5,0,7,3,11,0,4,2] [] [] t166869 = true := by
  decide +kernel
def t166868 : CertTree := (.branch false t195583 [(6,t195584),(7,t195585)])
theorem t166868_ok : checkTreeNode 11 72 12 [1,8,5,11,7,3,0,0,4,2] [] [] t166868 = true := by
  dsimp only [t166868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195583_ok,t195584_ok,t195585_ok]
  decide +kernel
def t166867 : CertTree := (.dual 3 [(1,p 0xa9e39cc1ce5162106)] [])
theorem t166867_ok : checkTreeNode 11 72 12 [1,8,5,0,7,3,0,0,4,2] [11] [] t166867 = true := by
  decide +kernel
def t166866 : CertTree := (.advance 2 4 t195582)
theorem t166866_ok : checkTreeNode 11 72 12 [1,9,5,7,0,3,8,0,4,2] [] [] t166866 = true := by
  dsimp only [t166866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195582_ok]
  decide +kernel
def t130369 : CertTree := (.advance 4 6 t166882)
theorem t130369_ok : checkTreeNode 11 72 11 [1,0,5,9,8,3,7,0,4,2] [] [] t130369 = true := by
  dsimp only [t130369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166882_ok]
  decide +kernel
def t130368 : CertTree := (.branch false t166879 [(1,t166880),(7,t166881)])
theorem t130368_ok : checkTreeNode 11 72 11 [1,0,5,8,9,3,7,0,4,2] [] [] t130368 = true := by
  dsimp only [t130368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166879_ok,t166880_ok,t166881_ok]
  decide +kernel
def t130367 : CertTree := (.branch false t166875 [(3,t166876),(4,t166877),(7,t166878)])
theorem t130367_ok : checkTreeNode 11 72 11 [1,8,5,0,0,3,7,0,4,2] [] [] t130367 = true := by
  dsimp only [t130367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166875_ok,t166876_ok,t166877_ok,t166878_ok]
  decide +kernel
def t130366 : CertTree := (.advance 5 7 t166874)
theorem t130366_ok : checkTreeNode 11 72 11 [1,0,5,9,7,3,8,0,4,2] [] [] t130366 = true := by
  dsimp only [t130366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166874_ok]
  decide +kernel
def t130365 : CertTree := (.branch false t166871 [(1,t166872),(7,t166873)])
theorem t130365_ok : checkTreeNode 11 72 11 [1,0,5,8,7,3,9,0,4,2] [] [] t130365 = true := by
  dsimp only [t130365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166871_ok,t166872_ok,t166873_ok]
  decide +kernel
def t130364 : CertTree := (.branch false t166867 [(3,t166868),(6,t166869),(7,t166870)])
theorem t130364_ok : checkTreeNode 11 72 11 [1,8,5,0,7,3,0,0,4,2] [] [] t130364 = true := by
  dsimp only [t130364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166867_ok,t166868_ok,t166869_ok,t166870_ok]
  decide +kernel
def t130363 : CertTree := (.conflictDup 4 6 7 9)
theorem t130363_ok : checkTreeNode 11 72 11 [1,0,5,7,10,3,8,9,4,2] [] [] t130363 = true := by
  decide +kernel
def t130362 : CertTree := (.conflictDup 1 3 7 10)
theorem t130362_ok : checkTreeNode 11 72 11 [1,10,5,7,0,3,8,9,4,2] [] [] t130362 = true := by
  decide +kernel
def t130361 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t130361_ok : checkTreeNode 11 72 11 [1,0,5,7,0,3,8,9,4,2] [10] [] t130361 = true := by
  decide +kernel
def t130360 : CertTree := (.advance 5 7 t166866)
theorem t130360_ok : checkTreeNode 11 72 11 [1,9,5,7,0,3,8,0,4,2] [] [] t130360 = true := by
  dsimp only [t130360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166866_ok]
  decide +kernel
def t130359 : CertTree := (.conflictDup 0 3 7 9)
theorem t130359_ok : checkTreeNode 11 72 11 [1,8,5,7,0,3,0,10,4,2] [] [] t130359 = true := by
  decide +kernel
def t130358 : CertTree := (.conflictDup 1 3 5 7)
theorem t130358_ok : checkTreeNode 11 72 11 [1,8,5,7,0,3,10,0,4,2] [] [] t130358 = true := by
  decide +kernel
def t130357 : CertTree := (.conflictDup 1 3 4 6)
theorem t130357_ok : checkTreeNode 11 72 11 [1,8,5,7,10,3,0,0,4,2] [] [] t130357 = true := by
  decide +kernel
def t130356 : CertTree := (.dual 8 [(1,p 0xaa239cc3452902946),(1,p 0x11447398314a),(2,p 0x44739c294a)] [])
theorem t130356_ok : checkTreeNode 11 72 11 [1,8,5,7,0,3,0,0,4,2] [10] [] t130356 = true := by
  decide +kernel
def t130355 : CertTree := (.conflictDup 2 4 7 9)
theorem t130355_ok : checkTreeNode 11 72 11 [1,7,5,9,0,3,0,10,4,2] [] [] t130355 = true := by
  decide +kernel
def t130354 : CertTree := (.conflictDup 0 3 5 7)
theorem t130354_ok : checkTreeNode 11 72 11 [1,7,5,9,0,3,10,0,4,2] [] [] t130354 = true := by
  decide +kernel
def t130353 : CertTree := (.conflictDup 0 3 4 6)
theorem t130353_ok : checkTreeNode 11 72 11 [1,7,5,9,10,3,0,0,4,2] [] [] t130353 = true := by
  decide +kernel
def t130352 : CertTree := (.dual 8 [(1,p 0xaa239cc3452902946),(1,p 0x11447398314a),(2,p 0x44739c294a)] [])
theorem t130352_ok : checkTreeNode 11 72 11 [1,7,5,9,0,3,0,0,4,2] [10] [] t130352 = true := by
  decide +kernel
def t90771 : CertTree := (.dual 8 [(1,p 0xf14830e1882),(1,p 0x14840e1882)] [])
theorem t90771_ok : checkTreeNode 11 72 10 [1,0,5,0,8,3,7,9,4,2] [] [] t90771 = true := by
  decide +kernel
def t90770 : CertTree := (.advance 5 7 t130369)
theorem t90770_ok : checkTreeNode 11 72 10 [1,0,5,9,8,3,7,0,4,2] [] [] t90770 = true := by
  dsimp only [t90770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130369_ok]
  decide +kernel
def t90769 : CertTree := (.conflictDup 0 2 5 7)
theorem t90769_ok : checkTreeNode 11 72 10 [1,9,5,0,8,3,7,0,4,2] [] [] t90769 = true := by
  decide +kernel
def t90768 : CertTree := (.dual 10 [(1,p 0x2a520e290610828f1883122082),(1,p 0x10840a1082)] [])
theorem t90768_ok : checkTreeNode 11 72 10 [1,0,5,0,8,3,7,0,4,2] [9] [] t90768 = true := by
  decide +kernel
def t90767 : CertTree := (.conflictDup 2 4 7 9)
theorem t90767_ok : checkTreeNode 11 72 10 [1,0,5,8,0,3,7,9,4,2] [] [] t90767 = true := by
  decide +kernel
def t90766 : CertTree := (.advance 5 7 t130368)
theorem t90766_ok : checkTreeNode 11 72 10 [1,0,5,8,9,3,7,0,4,2] [] [] t90766 = true := by
  dsimp only [t90766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130368_ok]
  decide +kernel
def t90765 : CertTree := (.conflictDup 0 2 5 7)
theorem t90765_ok : checkTreeNode 11 72 10 [1,9,5,8,0,3,7,0,4,2] [] [] t90765 = true := by
  decide +kernel
def t90764 : CertTree := (.dual 10001 [(159,p 0x2a520e29061e39481ca31e3882),(952,p 0x2a520e29061e394818a3122082),(1111,p 0xa1082)] [])
theorem t90764_ok : checkTreeNode 11 72 10 [1,0,5,8,0,3,7,0,4,2] [9] [] t90764 = true := by
  decide +kernel
def t90763 : CertTree := (.advance 5 7 t130367)
theorem t90763_ok : checkTreeNode 11 72 10 [1,8,5,0,0,3,7,0,4,2] [] [] t90763 = true := by
  dsimp only [t90763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130367_ok]
  decide +kernel
def t90762 : CertTree := (.conflictDup 5 7 7 9)
theorem t90762_ok : checkTreeNode 11 72 10 [1,0,5,0,7,3,9,8,4,2] [] [] t90762 = true := by
  decide +kernel
def t90761 : CertTree := (.conflictDup 2 4 7 10)
theorem t90761_ok : checkTreeNode 11 72 10 [1,0,5,9,7,3,0,8,4,2] [] [] t90761 = true := by
  decide +kernel
def t90760 : CertTree := (.conflictDup 1 3 7 10)
theorem t90760_ok : checkTreeNode 11 72 10 [1,9,5,0,7,3,0,8,4,2] [] [] t90760 = true := by
  decide +kernel
def t90759 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(1429,p 0x78e730b10830e1882)] [])
theorem t90759_ok : checkTreeNode 11 72 10 [1,0,5,0,7,3,0,8,4,2] [9] [] t90759 = true := by
  decide +kernel
def t90758 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t90758_ok : checkTreeNode 11 72 10 [1,0,5,0,7,3,8,9,4,2] [] [] t90758 = true := by
  decide +kernel
def t90757 : CertTree := (.advance 4 6 t130366)
theorem t90757_ok : checkTreeNode 11 72 10 [1,0,5,9,7,3,8,0,4,2] [] [] t90757 = true := by
  dsimp only [t90757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130366_ok]
  decide +kernel
def t90756 : CertTree := (.conflictDup 0 2 4 6)
theorem t90756_ok : checkTreeNode 11 72 10 [1,9,5,0,7,3,8,0,4,2] [] [] t90756 = true := by
  decide +kernel
def t90755 : CertTree := (.dual 10000 [(769,p 0x2a520e290612828f1883122082),(385,p 0xa90838b10830e1882),(1923,p 0x10840a1082)] [])
theorem t90755_ok : checkTreeNode 11 72 10 [1,0,5,0,7,3,8,0,4,2] [9] [] t90755 = true := by
  decide +kernel
def t90754 : CertTree := (.conflictDup 3 5 7 10)
theorem t90754_ok : checkTreeNode 11 72 10 [1,0,5,8,7,3,0,9,4,2] [] [] t90754 = true := by
  decide +kernel
def t90753 : CertTree := (.advance 4 6 t130365)
theorem t90753_ok : checkTreeNode 11 72 10 [1,0,5,8,7,3,9,0,4,2] [] [] t90753 = true := by
  dsimp only [t90753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130365_ok]
  decide +kernel
def t90752 : CertTree := (.conflictDup 0 2 4 6)
theorem t90752_ok : checkTreeNode 11 72 10 [1,9,5,8,7,3,0,0,4,2] [] [] t90752 = true := by
  decide +kernel
def t90751 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t90751_ok : checkTreeNode 11 72 10 [1,0,5,8,7,3,0,0,4,2] [9] [] t90751 = true := by
  decide +kernel
def t90750 : CertTree := (.advance 4 6 t130364)
theorem t90750_ok : checkTreeNode 11 72 10 [1,8,5,0,7,3,0,0,4,2] [] [] t90750 = true := by
  dsimp only [t90750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130364_ok]
  decide +kernel
def t90749 : CertTree := (.branch false t130361 [(1,t130362),(4,t130363)])
theorem t90749_ok : checkTreeNode 11 72 10 [1,0,5,7,0,3,8,9,4,2] [] [] t90749 = true := by
  dsimp only [t90749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130361_ok,t130362_ok,t130363_ok]
  decide +kernel
def t90748 : CertTree := (.conflictDup 2 4 4 6)
theorem t90748_ok : checkTreeNode 11 72 10 [1,0,5,7,9,3,8,0,4,2] [] [] t90748 = true := by
  decide +kernel
def t90747 : CertTree := (.advance 0 2 t130360)
theorem t90747_ok : checkTreeNode 11 72 10 [1,9,5,7,0,3,8,0,4,2] [] [] t90747 = true := by
  dsimp only [t90747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130360_ok]
  decide +kernel
def t90746 : CertTree := (.dual 10001 [(159,p 0x2a520e29061e39481ca31e3882),(952,p 0x2a520e29061e394818a3122082),(1111,p 0xa1082)] [])
theorem t90746_ok : checkTreeNode 11 72 10 [1,0,5,7,0,3,8,0,4,2] [9] [] t90746 = true := by
  decide +kernel
def t90745 : CertTree := (.conflictDup 3 5 7 10)
theorem t90745_ok : checkTreeNode 11 72 10 [1,0,5,7,8,3,0,9,4,2] [] [] t90745 = true := by
  decide +kernel
def t90744 : CertTree := (.conflictDup 2 4 5 7)
theorem t90744_ok : checkTreeNode 11 72 10 [1,0,5,7,8,3,9,0,4,2] [] [] t90744 = true := by
  decide +kernel
def t90743 : CertTree := (.conflictDup 0 3 3 5)
theorem t90743_ok : checkTreeNode 11 72 10 [1,9,5,7,8,3,0,0,4,2] [] [] t90743 = true := by
  decide +kernel
def t90742 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t90742_ok : checkTreeNode 11 72 10 [1,0,5,7,8,3,0,0,4,2] [9] [] t90742 = true := by
  decide +kernel
def t90741 : CertTree := (.branch false t130356 [(4,t130357),(6,t130358),(7,t130359)])
theorem t90741_ok : checkTreeNode 11 72 10 [1,8,5,7,0,3,0,0,4,2] [] [] t90741 = true := by
  dsimp only [t90741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130356_ok,t130357_ok,t130358_ok,t130359_ok]
  decide +kernel
def t90740 : CertTree := (.conflictDup 0 3 7 9)
theorem t90740_ok : checkTreeNode 11 72 10 [1,7,5,0,0,3,0,9,4,2] [] [] t90740 = true := by
  decide +kernel
def t90739 : CertTree := (.conflictDup 1 3 5 7)
theorem t90739_ok : checkTreeNode 11 72 10 [1,7,5,0,0,3,9,0,4,2] [] [] t90739 = true := by
  decide +kernel
def t90738 : CertTree := (.conflictDup 1 3 4 6)
theorem t90738_ok : checkTreeNode 11 72 10 [1,7,5,0,9,3,0,0,4,2] [] [] t90738 = true := by
  decide +kernel
def t90737 : CertTree := (.branch false t130352 [(4,t130353),(6,t130354),(7,t130355)])
theorem t90737_ok : checkTreeNode 11 72 10 [1,7,5,9,0,3,0,0,4,2] [] [] t90737 = true := by
  dsimp only [t90737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130352_ok,t130353_ok,t130354_ok,t130355_ok]
  decide +kernel
def t90736 : CertTree := (.dual 10000 [(3333,p 0x153c73986922106),(3334,p 0x1ce7162108)] [])
theorem t90736_ok : checkTreeNode 11 72 10 [1,7,5,0,0,3,0,0,4,2] [9] [] t90736 = true := by
  decide +kernel
def t54759 : CertTree := (.conflictDup 5 7 7 9)
theorem t54759_ok : checkTreeNode 11 72 9 [1,0,5,0,0,3,8,7,4,2] [] [] t54759 = true := by
  decide +kernel
def t54758 : CertTree := (.conflictDup 4 6 7 9)
theorem t54758_ok : checkTreeNode 11 72 9 [1,0,5,0,8,3,0,7,4,2] [] [] t54758 = true := by
  decide +kernel
def t54757 : CertTree := (.conflictDup 2 4 7 10)
theorem t54757_ok : checkTreeNode 11 72 9 [1,0,5,8,0,3,0,7,4,2] [] [] t54757 = true := by
  decide +kernel
def t54756 : CertTree := (.conflictDup 1 3 7 10)
theorem t54756_ok : checkTreeNode 11 72 9 [1,8,5,0,0,3,0,7,4,2] [] [] t54756 = true := by
  decide +kernel
def t54755 : CertTree := (.dual 10000 [(806,p 0x2a51cc44d1883122082),(323,p 0x2239cc34b10830e1882),(645,p 0x39ce34b10830e1882),(323,p 0x39ce34910830e1882)] [])
theorem t54755_ok : checkTreeNode 11 72 9 [1,0,5,0,0,3,0,7,4,2] [8] [] t54755 = true := by
  decide +kernel
def t54754 : CertTree := (.dual 10000 [(806,p 0x44d1883122082),(968,p 0x34b10830e1882),(323,p 0x34910830e1882)] [])
theorem t54754_ok : checkTreeNode 11 72 9 [1,0,5,0,0,3,7,8,4,2] [] [] t54754 = true := by
  decide +kernel
def t54753 : CertTree := (.branch false t90768 [(1,t90769),(3,t90770),(7,t90771)])
theorem t54753_ok : checkTreeNode 11 72 9 [1,0,5,0,8,3,7,0,4,2] [] [] t54753 = true := by
  dsimp only [t54753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90768_ok,t90769_ok,t90770_ok,t90771_ok]
  decide +kernel
def t54752 : CertTree := (.branch false t90764 [(1,t90765),(4,t90766),(7,t90767)])
theorem t54752_ok : checkTreeNode 11 72 9 [1,0,5,8,0,3,7,0,4,2] [] [] t54752 = true := by
  dsimp only [t54752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90764_ok,t90765_ok,t90766_ok,t90767_ok]
  decide +kernel
def t54751 : CertTree := (.advance 0 2 t90763)
theorem t54751_ok : checkTreeNode 11 72 9 [1,8,5,0,0,3,7,0,4,2] [] [] t54751 = true := by
  dsimp only [t54751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90763_ok]
  decide +kernel
def t54750 : CertTree := (.dual 5000 [(347,p 0x54a41c520c44f1883122082),(139,p 0x54a41c520c3cd1483122082),(139,p 0x12840d10840e1882),(764,p 0xb10840a1082)] [])
theorem t54750_ok : checkTreeNode 11 72 9 [1,0,5,0,0,3,7,0,4,2] [8] [] t54750 = true := by
  decide +kernel
def t54749 : CertTree := (.branch false t90759 [(1,t90760),(3,t90761),(6,t90762)])
theorem t54749_ok : checkTreeNode 11 72 9 [1,0,5,0,7,3,0,8,4,2] [] [] t54749 = true := by
  dsimp only [t54749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90759_ok,t90760_ok,t90761_ok,t90762_ok]
  decide +kernel
def t54748 : CertTree := (.branch false t90755 [(1,t90756),(3,t90757),(7,t90758)])
theorem t54748_ok : checkTreeNode 11 72 9 [1,0,5,0,7,3,8,0,4,2] [] [] t54748 = true := by
  dsimp only [t54748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90755_ok,t90756_ok,t90757_ok,t90758_ok]
  decide +kernel
def t54747 : CertTree := (.branch false t90751 [(1,t90752),(6,t90753),(7,t90754)])
theorem t54747_ok : checkTreeNode 11 72 9 [1,0,5,8,7,3,0,0,4,2] [] [] t54747 = true := by
  dsimp only [t54747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90751_ok,t90752_ok,t90753_ok,t90754_ok]
  decide +kernel
def t54746 : CertTree := (.advance 0 2 t90750)
theorem t54746_ok : checkTreeNode 11 72 9 [1,8,5,0,7,3,0,0,4,2] [] [] t54746 = true := by
  dsimp only [t54746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90750_ok]
  decide +kernel
def t54745 : CertTree := (.dual 10000 [(714,p 0x55524e60e728d1883122082),(1429,p 0x54f1ce60e728b10830e1882)] [])
theorem t54745_ok : checkTreeNode 11 72 9 [1,0,5,0,7,3,0,0,4,2] [8] [] t54745 = true := by
  decide +kernel
def t54744 : CertTree := (.conflictDup 2 4 7 9)
theorem t54744_ok : checkTreeNode 11 72 9 [1,0,5,7,0,3,0,8,4,2] [] [] t54744 = true := by
  decide +kernel
def t54743 : CertTree := (.branch false t90746 [(1,t90747),(4,t90748),(7,t90749)])
theorem t54743_ok : checkTreeNode 11 72 9 [1,0,5,7,0,3,8,0,4,2] [] [] t54743 = true := by
  dsimp only [t54743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90746_ok,t90747_ok,t90748_ok,t90749_ok]
  decide +kernel
def t54742 : CertTree := (.branch false t90742 [(1,t90743),(6,t90744),(7,t90745)])
theorem t54742_ok : checkTreeNode 11 72 9 [1,0,5,7,8,3,0,0,4,2] [] [] t54742 = true := by
  dsimp only [t54742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90742_ok,t90743_ok,t90744_ok,t90745_ok]
  decide +kernel
def t54741 : CertTree := (.advance 0 2 t90741)
theorem t54741_ok : checkTreeNode 11 72 9 [1,8,5,7,0,3,0,0,4,2] [] [] t54741 = true := by
  dsimp only [t54741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90741_ok]
  decide +kernel
def t54740 : CertTree := (.dual 10001 [(349,p 0x55520e61e314818a3122082),(814,p 0x55520e61e314814a3122082),(349,p 0x5511ce61e314814a3122082),(116,p 0x2a78e730d14a40e1882),(116,p 0x89e39cc18a50e1882)] [])
theorem t54740_ok : checkTreeNode 11 72 9 [1,0,5,7,0,3,0,0,4,2] [8] [] t54740 = true := by
  decide +kernel
def t54739 : CertTree := (.branch false t90736 [(3,t90737),(4,t90738),(6,t90739),(7,t90740)])
theorem t54739_ok : checkTreeNode 11 72 9 [1,7,5,0,0,3,0,0,4,2] [] [] t54739 = true := by
  dsimp only [t54739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90736_ok,t90737_ok,t90738_ok,t90739_ok,t90740_ok]
  decide +kernel
def t28191 : CertTree := (.branch false t54755 [(1,t54756),(3,t54757),(4,t54758),(6,t54759)])
theorem t28191_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,0,7,4,2] [] [] t28191 = true := by
  dsimp only [t28191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54755_ok,t54756_ok,t54757_ok,t54758_ok,t54759_ok]
  decide +kernel
def t28190 : CertTree := (.branch false t54750 [(1,t54751),(3,t54752),(4,t54753),(7,t54754)])
theorem t28190_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,7,0,4,2] [] [] t28190 = true := by
  dsimp only [t28190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54750_ok,t54751_ok,t54752_ok,t54753_ok,t54754_ok]
  decide +kernel
def t28189 : CertTree := (.branch false t54745 [(1,t54746),(3,t54747),(6,t54748),(7,t54749)])
theorem t28189_ok : checkTreeNode 11 72 8 [1,0,5,0,7,3,0,0,4,2] [] [] t28189 = true := by
  dsimp only [t28189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54745_ok,t54746_ok,t54747_ok,t54748_ok,t54749_ok]
  decide +kernel
def t28188 : CertTree := (.branch false t54740 [(1,t54741),(4,t54742),(6,t54743),(7,t54744)])
theorem t28188_ok : checkTreeNode 11 72 8 [1,0,5,7,0,3,0,0,4,2] [] [] t28188 = true := by
  dsimp only [t28188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54740_ok,t54741_ok,t54742_ok,t54743_ok,t54744_ok]
  decide +kernel
def t28187 : CertTree := (.advance 0 2 t54739)
theorem t28187_ok : checkTreeNode 11 72 8 [1,7,5,0,0,3,0,0,4,2] [] [] t28187 = true := by
  dsimp only [t28187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54739_ok]
  decide +kernel
def t28186 : CertTree := (.dual 9999 [(625,p 0xaaa51cc3cf1883122082),(625,p 0xa9e39cc3cd10830e1882),(781,p 0xa9e39cc34910830e1882),(156,p 0x89e39cc34910830e1882)] [])
theorem t28186_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,0,0,4,2] [7] [] t28186 = true := by
  decide +kernel
def t11727 : CertTree := (.branch false t28186 [(1,t28187),(3,t28188),(4,t28189),(6,t28190),(7,t28191)])
theorem t11727_ok : checkTreeNode 11 72 7 [1,0,5,0,0,3,0,0,4,2] [] [] t11727 = true := by
  dsimp only [t11727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28186_ok,t28187_ok,t28188_ok,t28189_ok,t28190_ok,t28191_ok]
  decide +kernel
def t3705 : CertTree := (.advance 8 10 t11727)
theorem t3705_ok : checkTreeNode 11 72 6 [1,0,5,0,0,3,0,0,4,2] [] [] t3705 = true := by
  dsimp only [t3705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11727_ok]
  decide +kernel
end Pure11L72
