import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229427 : CertTree := (.conflictDup 0 3 7 9)
theorem t229427_ok : checkTreeNode 11 72 17 [2,1,16,8,7,5,9,13,6,4] [11] [] t229427 = true := by
  decide +kernel
def t229426 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229426_ok : checkTreeNode 11 72 17 [2,1,0,8,7,5,9,13,6,4] [16,11] [] t229426 = true := by
  decide +kernel
def t227540 : CertTree := (.conflictDup 2 4 7 10)
theorem t227540_ok : checkTreeNode 11 72 16 [2,1,15,8,9,5,7,13,6,4] [11] [] t227540 = true := by
  decide +kernel
def t227539 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227539_ok : checkTreeNode 11 72 16 [2,1,0,8,9,5,7,13,6,4] [15,11] [] t227539 = true := by
  decide +kernel
def t227538 : CertTree := (.branch false t229426 [(2,t229427)])
theorem t227538_ok : checkTreeNode 11 72 16 [2,1,0,8,7,5,9,13,6,4] [11] [] t227538 = true := by
  dsimp only [t227538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229426_ok,t229427_ok]
  decide +kernel
def t227537 : CertTree := (.conflictDup 0 5 6 10)
theorem t227537_ok : checkTreeNode 11 72 16 [2,1,8,15,7,5,13,6,10,4] [] [] t227537 = true := by
  decide +kernel
def t227536 : CertTree := (.dual 1 [] [])
theorem t227536_ok : checkTreeNode 11 72 16 [2,1,8,0,7,5,13,6,10,4] [15] [] t227536 = true := by
  decide +kernel
def t223984 : CertTree := (.conflictDup 4 7 7 9)
theorem t223984_ok : checkTreeNode 11 72 15 [2,1,0,9,8,5,7,14,6,4] [11] [] t223984 = true := by
  decide +kernel
def t223983 : CertTree := (.conflictDup 0 3 3 5)
theorem t223983_ok : checkTreeNode 11 72 15 [2,1,14,9,8,5,7,0,6,4] [11] [] t223983 = true := by
  decide +kernel
def t223982 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t223982_ok : checkTreeNode 11 72 15 [2,1,0,9,8,5,7,0,6,4] [14,11] [] t223982 = true := by
  decide +kernel
def t223981 : CertTree := (.branch false t227539 [(2,t227540)])
theorem t223981_ok : checkTreeNode 11 72 15 [2,1,0,8,9,5,7,13,6,4] [11] [] t223981 = true := by
  dsimp only [t223981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227539_ok,t227540_ok]
  decide +kernel
def t223980 : CertTree := (.advance 3 5 t227538)
theorem t223980_ok : checkTreeNode 11 72 15 [2,1,0,8,7,5,9,13,6,4] [11] [] t223980 = true := by
  dsimp only [t223980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227538_ok]
  decide +kernel
def t223979 : CertTree := (.branch false t227536 [(3,t227537)])
theorem t223979_ok : checkTreeNode 11 72 15 [2,1,8,0,7,5,13,6,10,4] [] [] t223979 = true := by
  dsimp only [t223979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227536_ok,t227537_ok]
  decide +kernel
def t223978 : CertTree := (.conflictDup 1 4 7 10)
theorem t223978_ok : checkTreeNode 11 72 15 [2,1,8,14,7,5,10,6,13,4] [] [] t223978 = true := by
  decide +kernel
def t223977 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t223977_ok : checkTreeNode 11 72 15 [2,1,8,0,7,5,10,6,13,4] [14] [] t223977 = true := by
  decide +kernel
def t223976 : CertTree := (.conflictDup 2 5 5 9)
theorem t223976_ok : checkTreeNode 11 72 15 [2,1,7,14,11,5,12,6,9,4] [] [] t223976 = true := by
  decide +kernel
def t223975 : CertTree := (.dual 1 [] [])
theorem t223975_ok : checkTreeNode 11 72 15 [2,1,7,0,11,5,12,6,9,4] [14] [] t223975 = true := by
  decide +kernel
def t223974 : CertTree := (.conflictDup 1 4 7 10)
theorem t223974_ok : checkTreeNode 11 72 15 [2,1,14,8,7,5,6,10,9,4] [] [] t223974 = true := by
  decide +kernel
def t223973 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223973_ok : checkTreeNode 11 72 15 [2,1,0,8,7,5,6,10,9,4] [14] [] t223973 = true := by
  decide +kernel
def t215589 : CertTree := (.branch false t223982 [(2,t223983),(7,t223984)])
theorem t215589_ok : checkTreeNode 11 72 14 [2,1,0,9,8,5,7,0,6,4] [11] [] t215589 = true := by
  dsimp only [t215589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223982_ok,t223983_ok,t223984_ok]
  decide +kernel
def t215588 : CertTree := (.advance 4 6 t223981)
theorem t215588_ok : checkTreeNode 11 72 14 [2,1,0,8,9,5,7,13,6,4] [11] [] t215588 = true := by
  dsimp only [t215588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223981_ok]
  decide +kernel
def t215587 : CertTree := (.conflictDup 2 4 4 7)
theorem t215587_ok : checkTreeNode 11 72 14 [2,1,13,8,9,5,7,0,6,4] [11] [] t215587 = true := by
  decide +kernel
def t215586 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215586_ok : checkTreeNode 11 72 14 [2,1,0,8,9,5,7,0,6,4] [13,11] [] t215586 = true := by
  decide +kernel
def t215585 : CertTree := (.advance 5 7 t223980)
theorem t215585_ok : checkTreeNode 11 72 14 [2,1,0,8,7,5,9,13,6,4] [11] [] t215585 = true := by
  dsimp only [t215585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223980_ok]
  decide +kernel
def t215584 : CertTree := (.conflictDup 1 3 5 7)
theorem t215584_ok : checkTreeNode 11 72 14 [2,1,13,8,7,5,9,0,6,4] [11] [] t215584 = true := by
  decide +kernel
def t215583 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215583_ok : checkTreeNode 11 72 14 [2,1,0,8,7,5,9,0,6,4] [13,11] [] t215583 = true := by
  decide +kernel
def t215582 : CertTree := (.advance 8 10 t223979)
theorem t215582_ok : checkTreeNode 11 72 14 [2,1,8,0,7,5,13,6,10,4] [] [] t215582 = true := by
  dsimp only [t215582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223979_ok]
  decide +kernel
def t215581 : CertTree := (.conflictDup 3 5 7 10)
theorem t215581_ok : checkTreeNode 11 72 14 [2,1,8,13,7,5,0,6,10,4] [] [] t215581 = true := by
  decide +kernel
def t215580 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t215580_ok : checkTreeNode 11 72 14 [2,1,8,0,7,5,0,6,10,4] [13] [] t215580 = true := by
  decide +kernel
def t215579 : CertTree := (.branch false t223977 [(3,t223978)])
theorem t215579_ok : checkTreeNode 11 72 14 [2,1,8,0,7,5,10,6,13,4] [] [] t215579 = true := by
  dsimp only [t215579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223977_ok,t223978_ok]
  decide +kernel
def t215578 : CertTree := (.conflictDup 2 4 5 8)
theorem t215578_ok : checkTreeNode 11 72 14 [2,1,8,13,7,5,10,6,0,4] [] [] t215578 = true := by
  decide +kernel
def t215577 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t215577_ok : checkTreeNode 11 72 14 [2,1,8,0,7,5,10,6,0,4] [13] [] t215577 = true := by
  decide +kernel
def t215576 : CertTree := (.conflictDup 3 5 8 10)
theorem t215576_ok : checkTreeNode 11 72 14 [2,1,8,10,7,5,0,6,13,4] [] [] t215576 = true := by
  decide +kernel
def t215575 : CertTree := (.conflictDup 1 4 6 8)
theorem t215575_ok : checkTreeNode 11 72 14 [2,1,8,10,7,5,13,6,0,4] [] [] t215575 = true := by
  decide +kernel
def t215574 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t215574_ok : checkTreeNode 11 72 14 [2,1,8,10,7,5,0,6,0,4] [13] [] t215574 = true := by
  decide +kernel
def t215573 : CertTree := (.branch false t223975 [(3,t223976)])
theorem t215573_ok : checkTreeNode 11 72 14 [2,1,7,0,11,5,12,6,9,4] [] [] t215573 = true := by
  dsimp only [t215573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223975_ok,t223976_ok]
  decide +kernel
def t215572 : CertTree := (.conflictDup 4 6 8 10)
theorem t215572_ok : checkTreeNode 11 72 14 [2,1,7,11,12,5,9,6,13,4] [] [] t215572 = true := by
  decide +kernel
def t215571 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t215571_ok : checkTreeNode 11 72 14 [2,1,7,11,12,5,9,6,0,4] [13] [] t215571 = true := by
  decide +kernel
def t215570 : CertTree := (.branch false t223973 [(2,t223974)])
theorem t215570_ok : checkTreeNode 11 72 14 [2,1,0,8,7,5,6,10,9,4] [] [] t215570 = true := by
  dsimp only [t215570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223973_ok,t223974_ok]
  decide +kernel
def t198538 : CertTree := (.advance 4 6 t215589)
theorem t198538_ok : checkTreeNode 11 72 13 [2,1,0,9,8,5,7,0,6,4] [11] [] t198538 = true := by
  dsimp only [t198538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215589_ok]
  decide +kernel
def t198537 : CertTree := (.branch false t215586 [(2,t215587),(7,t215588)])
theorem t198537_ok : checkTreeNode 11 72 13 [2,1,0,8,9,5,7,0,6,4] [11] [] t198537 = true := by
  dsimp only [t198537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215586_ok,t215587_ok,t215588_ok]
  decide +kernel
def t198536 : CertTree := (.branch false t215583 [(2,t215584),(7,t215585)])
theorem t198536_ok : checkTreeNode 11 72 13 [2,1,0,8,7,5,9,0,6,4] [11] [] t198536 = true := by
  dsimp only [t198536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215583_ok,t215584_ok,t215585_ok]
  decide +kernel
def t198535 : CertTree := (.conflictDup 4 7 7 10)
theorem t198535_ok : checkTreeNode 11 72 13 [2,1,0,7,9,5,8,12,6,4] [11] [] t198535 = true := by
  decide +kernel
def t198534 : CertTree := (.conflictDup 1 3 5 7)
theorem t198534_ok : checkTreeNode 11 72 13 [2,1,12,7,9,5,8,0,6,4] [11] [] t198534 = true := by
  decide +kernel
def t198533 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198533_ok : checkTreeNode 11 72 13 [2,1,0,7,9,5,8,0,6,4] [12,11] [] t198533 = true := by
  decide +kernel
def t198532 : CertTree := (.conflictDup 4 7 7 10)
theorem t198532_ok : checkTreeNode 11 72 13 [2,1,0,7,8,5,9,12,6,4] [11] [] t198532 = true := by
  decide +kernel
def t198531 : CertTree := (.conflictDup 0 4 4 7)
theorem t198531_ok : checkTreeNode 11 72 13 [2,1,12,7,8,5,9,0,6,4] [11] [] t198531 = true := by
  decide +kernel
def t198530 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198530_ok : checkTreeNode 11 72 13 [2,1,0,7,8,5,9,0,6,4] [12,11] [] t198530 = true := by
  decide +kernel
def t198529 : CertTree := (.branch false t215580 [(3,t215581),(6,t215582)])
theorem t198529_ok : checkTreeNode 11 72 13 [2,1,8,0,7,5,0,6,10,4] [] [] t198529 = true := by
  dsimp only [t198529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215580_ok,t215581_ok,t215582_ok]
  decide +kernel
def t198528 : CertTree := (.branch false t215577 [(3,t215578),(8,t215579)])
theorem t198528_ok : checkTreeNode 11 72 13 [2,1,8,0,7,5,10,6,0,4] [] [] t198528 = true := by
  dsimp only [t198528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215577_ok,t215578_ok,t215579_ok]
  decide +kernel
def t198527 : CertTree := (.branch false t215574 [(6,t215575),(8,t215576)])
theorem t198527_ok : checkTreeNode 11 72 13 [2,1,8,10,7,5,0,6,0,4] [] [] t198527 = true := by
  dsimp only [t198527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215574_ok,t215575_ok,t215576_ok]
  decide +kernel
def t198526 : CertTree := (.conflictDup 4 6 6 8)
theorem t198526_ok : checkTreeNode 11 72 13 [2,1,7,0,12,5,11,6,9,4] [] [] t198526 = true := by
  decide +kernel
def t198525 : CertTree := (.conflictDup 2 4 7 10)
theorem t198525_ok : checkTreeNode 11 72 13 [2,1,7,12,0,5,11,6,9,4] [] [] t198525 = true := by
  decide +kernel
def t198524 : CertTree := (.dual 30 [(1,p 0x2278c41852082902),(2,p 0x1e68a41842082102),(2,p 0x1a2908),(1,p 0x162108)] [])
theorem t198524_ok : checkTreeNode 11 72 13 [2,1,7,0,0,5,11,6,9,4] [12] [] t198524 = true := by
  decide +kernel
def t198523 : CertTree := (.advance 8 10 t215573)
theorem t198523_ok : checkTreeNode 11 72 13 [2,1,7,0,11,5,12,6,9,4] [] [] t198523 = true := by
  dsimp only [t198523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215573_ok]
  decide +kernel
def t198522 : CertTree := (.conflictDup 2 4 7 10)
theorem t198522_ok : checkTreeNode 11 72 13 [2,1,7,12,11,5,0,6,9,4] [] [] t198522 = true := by
  decide +kernel
def t198521 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t198521_ok : checkTreeNode 11 72 13 [2,1,7,0,11,5,0,6,9,4] [12] [] t198521 = true := by
  decide +kernel
def t198520 : CertTree := (.conflictDup 4 6 8 10)
theorem t198520_ok : checkTreeNode 11 72 13 [2,1,7,0,11,5,9,6,12,4] [] [] t198520 = true := by
  decide +kernel
def t198519 : CertTree := (.conflictDup 1 4 5 8)
theorem t198519_ok : checkTreeNode 11 72 13 [2,1,7,12,11,5,9,6,0,4] [] [] t198519 = true := by
  decide +kernel
def t198518 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198518_ok : checkTreeNode 11 72 13 [2,1,7,0,11,5,9,6,0,4] [12] [] t198518 = true := by
  decide +kernel
def t198517 : CertTree := (.conflictDup 2 4 7 9)
theorem t198517_ok : checkTreeNode 11 72 13 [2,1,7,11,0,5,9,6,12,4] [] [] t198517 = true := by
  decide +kernel
def t198516 : CertTree := (.branch false t215571 [(8,t215572)])
theorem t198516_ok : checkTreeNode 11 72 13 [2,1,7,11,12,5,9,6,0,4] [] [] t198516 = true := by
  dsimp only [t198516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215571_ok,t215572_ok]
  decide +kernel
def t198515 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t198515_ok : checkTreeNode 11 72 13 [2,1,7,11,0,5,9,6,0,4] [12] [] t198515 = true := by
  decide +kernel
def t198514 : CertTree := (.conflictDup 5 7 7 9)
theorem t198514_ok : checkTreeNode 11 72 13 [2,1,7,0,9,5,12,6,11,4] [] [] t198514 = true := by
  decide +kernel
def t198513 : CertTree := (.conflictDup 3 5 7 10)
theorem t198513_ok : checkTreeNode 11 72 13 [2,1,7,12,9,5,0,6,11,4] [] [] t198513 = true := by
  decide +kernel
def t198512 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t198512_ok : checkTreeNode 11 72 13 [2,1,7,0,9,5,0,6,11,4] [12] [] t198512 = true := by
  decide +kernel
def t198511 : CertTree := (.conflictDup 5 7 8 10)
theorem t198511_ok : checkTreeNode 11 72 13 [2,1,7,0,9,5,11,6,12,4] [] [] t198511 = true := by
  decide +kernel
def t198510 : CertTree := (.conflictDup 0 4 5 8)
theorem t198510_ok : checkTreeNode 11 72 13 [2,1,7,12,9,5,11,6,0,4] [] [] t198510 = true := by
  decide +kernel
def t198509 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198509_ok : checkTreeNode 11 72 13 [2,1,7,0,9,5,11,6,0,4] [12] [] t198509 = true := by
  decide +kernel
def t198508 : CertTree := (.conflictDup 2 4 7 9)
theorem t198508_ok : checkTreeNode 11 72 13 [2,1,7,11,9,5,0,6,12,4] [] [] t198508 = true := by
  decide +kernel
def t198507 : CertTree := (.conflictDup 2 4 6 8)
theorem t198507_ok : checkTreeNode 11 72 13 [2,1,7,11,9,5,12,6,0,4] [] [] t198507 = true := by
  decide +kernel
def t198506 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t198506_ok : checkTreeNode 11 72 13 [2,1,7,11,9,5,0,6,0,4] [12] [] t198506 = true := by
  decide +kernel
def t198505 : CertTree := (.advance 8 10 t215570)
theorem t198505_ok : checkTreeNode 11 72 13 [2,1,0,8,7,5,6,10,9,4] [] [] t198505 = true := by
  dsimp only [t198505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215570_ok]
  decide +kernel
def t171043 : CertTree := (.conflictDup 4 6 6 8)
theorem t171043_ok : checkTreeNode 11 72 12 [2,1,0,8,11,5,9,7,6,4] [] [] t171043 = true := by
  decide +kernel
def t171042 : CertTree := (.conflictDup 0 4 6 9)
theorem t171042_ok : checkTreeNode 11 72 12 [2,1,11,8,0,5,9,7,6,4] [] [] t171042 = true := by
  decide +kernel
def t171041 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171041_ok : checkTreeNode 11 72 12 [2,1,0,8,0,5,9,7,6,4] [11] [] t171041 = true := by
  decide +kernel
def t171040 : CertTree := (.conflictDup 3 6 6 10)
theorem t171040_ok : checkTreeNode 11 72 12 [2,1,0,9,11,5,7,8,6,4] [] [] t171040 = true := by
  decide +kernel
def t171039 : CertTree := (.conflictDup 0 3 7 9)
theorem t171039_ok : checkTreeNode 11 72 12 [2,1,11,9,0,5,7,8,6,4] [] [] t171039 = true := by
  decide +kernel
def t171038 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171038_ok : checkTreeNode 11 72 12 [2,1,0,9,0,5,7,8,6,4] [11] [] t171038 = true := by
  decide +kernel
def t171037 : CertTree := (.conflictDup 3 5 7 10)
theorem t171037_ok : checkTreeNode 11 72 12 [2,1,0,11,8,5,7,9,6,4] [] [] t171037 = true := by
  decide +kernel
def t171036 : CertTree := (.conflictDup 1 3 5 7)
theorem t171036_ok : checkTreeNode 11 72 12 [2,1,11,0,8,5,7,9,6,4] [] [] t171036 = true := by
  decide +kernel
def t171035 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t171035_ok : checkTreeNode 11 72 12 [2,1,0,0,8,5,7,9,6,4] [11] [] t171035 = true := by
  decide +kernel
def t171034 : CertTree := (.conflictDup 3 5 7 9)
theorem t171034_ok : checkTreeNode 11 72 12 [2,1,0,9,8,5,7,11,6,4] [] [] t171034 = true := by
  decide +kernel
def t171033 : CertTree := (.conflictDup 1 3 5 7)
theorem t171033_ok : checkTreeNode 11 72 12 [2,1,11,9,8,5,7,0,6,4] [] [] t171033 = true := by
  decide +kernel
def t171032 : CertTree := (.advance 5 7 t198538)
theorem t171032_ok : checkTreeNode 11 72 12 [2,1,0,9,8,5,7,0,6,4] [11] [] t171032 = true := by
  dsimp only [t171032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198538_ok]
  decide +kernel
def t171031 : CertTree := (.conflictDup 3 5 7 10)
theorem t171031_ok : checkTreeNode 11 72 12 [2,1,0,8,11,5,7,9,6,4] [] [] t171031 = true := by
  decide +kernel
def t171030 : CertTree := (.conflictDup 2 4 7 10)
theorem t171030_ok : checkTreeNode 11 72 12 [2,1,11,8,0,5,7,9,6,4] [] [] t171030 = true := by
  decide +kernel
def t171029 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171029_ok : checkTreeNode 11 72 12 [2,1,0,8,0,5,7,9,6,4] [11] [] t171029 = true := by
  decide +kernel
def t171028 : CertTree := (.conflictDup 4 7 7 10)
theorem t171028_ok : checkTreeNode 11 72 12 [2,1,0,8,9,5,7,11,6,4] [] [] t171028 = true := by
  decide +kernel
def t171027 : CertTree := (.conflictDup 1 3 5 7)
theorem t171027_ok : checkTreeNode 11 72 12 [2,1,11,8,9,5,7,0,6,4] [] [] t171027 = true := by
  decide +kernel
def t171026 : CertTree := (.advance 5 7 t198537)
theorem t171026_ok : checkTreeNode 11 72 12 [2,1,0,8,9,5,7,0,6,4] [11] [] t171026 = true := by
  dsimp only [t171026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198537_ok]
  decide +kernel
def t171025 : CertTree := (.conflictDup 3 5 5 7)
theorem t171025_ok : checkTreeNode 11 72 12 [2,1,0,9,7,5,11,8,6,4] [] [] t171025 = true := by
  decide +kernel
def t171024 : CertTree := (.conflictDup 0 3 7 9)
theorem t171024_ok : checkTreeNode 11 72 12 [2,1,11,9,7,5,0,8,6,4] [] [] t171024 = true := by
  decide +kernel
def t171023 : CertTree := (.dual 10000 [(3333,p 0x1e39cc1c318818c2),(3334,p 0x39ce)] [])
theorem t171023_ok : checkTreeNode 11 72 12 [2,1,0,9,7,5,0,8,6,4] [11] [] t171023 = true := by
  decide +kernel
def t171022 : CertTree := (.conflictDup 3 6 6 9)
theorem t171022_ok : checkTreeNode 11 72 12 [2,1,0,11,7,5,8,9,6,4] [] [] t171022 = true := by
  decide +kernel
def t171021 : CertTree := (.conflictDup 1 3 4 6)
theorem t171021_ok : checkTreeNode 11 72 12 [2,1,11,0,7,5,8,9,6,4] [] [] t171021 = true := by
  decide +kernel
def t171020 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t171020_ok : checkTreeNode 11 72 12 [2,1,0,0,7,5,8,9,6,4] [11] [] t171020 = true := by
  decide +kernel
def t171019 : CertTree := (.conflictDup 3 6 7 10)
theorem t171019_ok : checkTreeNode 11 72 12 [2,1,0,9,7,5,8,11,6,4] [] [] t171019 = true := by
  decide +kernel
def t171018 : CertTree := (.conflictDup 2 4 4 7)
theorem t171018_ok : checkTreeNode 11 72 12 [2,1,11,9,7,5,8,0,6,4] [] [] t171018 = true := by
  decide +kernel
def t171017 : CertTree := (.dual 10000 [(3333,p 0x42101c318818c2),(6667,p 0x4210)] [])
theorem t171017_ok : checkTreeNode 11 72 12 [2,1,0,9,7,5,8,0,6,4] [11] [] t171017 = true := by
  decide +kernel
def t171016 : CertTree := (.conflictDup 4 7 7 10)
theorem t171016_ok : checkTreeNode 11 72 12 [2,1,0,8,7,5,9,11,6,4] [] [] t171016 = true := by
  decide +kernel
def t171015 : CertTree := (.conflictDup 0 3 5 7)
theorem t171015_ok : checkTreeNode 11 72 12 [2,1,11,8,7,5,9,0,6,4] [] [] t171015 = true := by
  decide +kernel
def t171014 : CertTree := (.advance 4 6 t198536)
theorem t171014_ok : checkTreeNode 11 72 12 [2,1,0,8,7,5,9,0,6,4] [11] [] t171014 = true := by
  dsimp only [t171014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198536_ok]
  decide +kernel
def t171013 : CertTree := (.conflictDup 3 6 6 9)
theorem t171013_ok : checkTreeNode 11 72 12 [2,1,0,7,11,5,8,9,6,4] [] [] t171013 = true := by
  decide +kernel
def t171012 : CertTree := (.conflictDup 1 4 7 10)
theorem t171012_ok : checkTreeNode 11 72 12 [2,1,11,7,0,5,8,9,6,4] [] [] t171012 = true := by
  decide +kernel
def t171011 : CertTree := (.dual 6 [(1,p 0x1e294824418820c2)] [])
theorem t171011_ok : checkTreeNode 11 72 12 [2,1,0,7,0,5,8,9,6,4] [11] [] t171011 = true := by
  decide +kernel
def t171010 : CertTree := (.conflictDup 3 6 7 10)
theorem t171010_ok : checkTreeNode 11 72 12 [2,1,0,7,9,5,8,11,6,4] [] [] t171010 = true := by
  decide +kernel
def t171009 : CertTree := (.conflictDup 0 3 4 6)
theorem t171009_ok : checkTreeNode 11 72 12 [2,1,11,7,9,5,8,0,6,4] [] [] t171009 = true := by
  decide +kernel
def t171008 : CertTree := (.branch false t198533 [(2,t198534),(7,t198535)])
theorem t171008_ok : checkTreeNode 11 72 12 [2,1,0,7,9,5,8,0,6,4] [11] [] t171008 = true := by
  dsimp only [t171008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198533_ok,t198534_ok,t198535_ok]
  decide +kernel
def t171007 : CertTree := (.conflictDup 3 6 6 8)
theorem t171007_ok : checkTreeNode 11 72 12 [2,1,0,7,8,5,9,11,6,4] [] [] t171007 = true := by
  decide +kernel
def t171006 : CertTree := (.conflictDup 0 3 5 7)
theorem t171006_ok : checkTreeNode 11 72 12 [2,1,11,7,8,5,9,0,6,4] [] [] t171006 = true := by
  decide +kernel
def t171005 : CertTree := (.branch false t198530 [(2,t198531),(7,t198532)])
theorem t171005_ok : checkTreeNode 11 72 12 [2,1,0,7,8,5,9,0,6,4] [11] [] t171005 = true := by
  dsimp only [t171005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198530_ok,t198531_ok,t198532_ok]
  decide +kernel
def t171004 : CertTree := (.advance 4 6 t198529)
theorem t171004_ok : checkTreeNode 11 72 12 [2,1,8,0,7,5,0,6,10,4] [] [] t171004 = true := by
  dsimp only [t171004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198529_ok]
  decide +kernel
def t171003 : CertTree := (.advance 4 6 t198528)
theorem t171003_ok : checkTreeNode 11 72 12 [2,1,8,0,7,5,10,6,0,4] [] [] t171003 = true := by
  dsimp only [t171003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198528_ok]
  decide +kernel
def t171002 : CertTree := (.advance 4 6 t198527)
theorem t171002_ok : checkTreeNode 11 72 12 [2,1,8,10,7,5,0,6,0,4] [] [] t171002 = true := by
  dsimp only [t171002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198527_ok]
  decide +kernel
def t171001 : CertTree := (.branch false t198524 [(3,t198525),(4,t198526)])
theorem t171001_ok : checkTreeNode 11 72 12 [2,1,7,0,0,5,11,6,9,4] [] [] t171001 = true := by
  dsimp only [t171001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198524_ok,t198525_ok,t198526_ok]
  decide +kernel
def t171000 : CertTree := (.branch false t198521 [(3,t198522),(6,t198523)])
theorem t171000_ok : checkTreeNode 11 72 12 [2,1,7,0,11,5,0,6,9,4] [] [] t171000 = true := by
  dsimp only [t171000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198521_ok,t198522_ok,t198523_ok]
  decide +kernel
def t170999 : CertTree := (.conflictDup 1 4 7 10)
theorem t170999_ok : checkTreeNode 11 72 12 [2,1,7,11,0,5,0,6,9,4] [] [] t170999 = true := by
  decide +kernel
def t170998 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t170998_ok : checkTreeNode 11 72 12 [2,1,7,0,0,5,0,6,9,4] [11] [] t170998 = true := by
  decide +kernel
def t170997 : CertTree := (.conflictDup 6 8 8 10)
theorem t170997_ok : checkTreeNode 11 72 12 [2,1,7,0,0,5,9,6,11,4] [] [] t170997 = true := by
  decide +kernel
def t170996 : CertTree := (.branch false t198518 [(3,t198519),(8,t198520)])
theorem t170996_ok : checkTreeNode 11 72 12 [2,1,7,0,11,5,9,6,0,4] [] [] t170996 = true := by
  dsimp only [t170996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198518_ok,t198519_ok,t198520_ok]
  decide +kernel
def t170995 : CertTree := (.branch false t198515 [(4,t198516),(8,t198517)])
theorem t170995_ok : checkTreeNode 11 72 12 [2,1,7,11,0,5,9,6,0,4] [] [] t170995 = true := by
  dsimp only [t170995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198515_ok,t198516_ok,t198517_ok]
  decide +kernel
def t170994 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t170994_ok : checkTreeNode 11 72 12 [2,1,7,0,0,5,9,6,0,4] [11] [] t170994 = true := by
  decide +kernel
def t170993 : CertTree := (.branch false t198512 [(3,t198513),(6,t198514)])
theorem t170993_ok : checkTreeNode 11 72 12 [2,1,7,0,9,5,0,6,11,4] [] [] t170993 = true := by
  dsimp only [t170993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198512_ok,t198513_ok,t198514_ok]
  decide +kernel
def t170992 : CertTree := (.branch false t198509 [(3,t198510),(8,t198511)])
theorem t170992_ok : checkTreeNode 11 72 12 [2,1,7,0,9,5,11,6,0,4] [] [] t170992 = true := by
  dsimp only [t170992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198509_ok,t198510_ok,t198511_ok]
  decide +kernel
def t170991 : CertTree := (.branch false t198506 [(6,t198507),(8,t198508)])
theorem t170991_ok : checkTreeNode 11 72 12 [2,1,7,11,9,5,0,6,0,4] [] [] t170991 = true := by
  dsimp only [t170991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198506_ok,t198507_ok,t198508_ok]
  decide +kernel
def t170990 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t170990_ok : checkTreeNode 11 72 12 [2,1,7,0,9,5,0,6,0,4] [11] [] t170990 = true := by
  decide +kernel
def t170989 : CertTree := (.conflictDup 1 4 7 9)
theorem t170989_ok : checkTreeNode 11 72 12 [2,1,7,9,0,5,0,6,11,4] [] [] t170989 = true := by
  decide +kernel
def t170988 : CertTree := (.conflictDup 1 4 6 8)
theorem t170988_ok : checkTreeNode 11 72 12 [2,1,7,9,0,5,11,6,0,4] [] [] t170988 = true := by
  decide +kernel
def t170987 : CertTree := (.conflictDup 2 4 4 6)
theorem t170987_ok : checkTreeNode 11 72 12 [2,1,7,9,11,5,0,6,0,4] [] [] t170987 = true := by
  decide +kernel
def t170986 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t170986_ok : checkTreeNode 11 72 12 [2,1,7,9,0,5,0,6,0,4] [11] [] t170986 = true := by
  decide +kernel
def t170985 : CertTree := (.advance 4 6 t198505)
theorem t170985_ok : checkTreeNode 11 72 12 [2,1,0,8,7,5,6,10,9,4] [] [] t170985 = true := by
  dsimp only [t170985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198505_ok]
  decide +kernel
def t135248 : CertTree := (.branch false t171041 [(2,t171042),(4,t171043)])
theorem t135248_ok : checkTreeNode 11 72 11 [2,1,0,8,0,5,9,7,6,4] [] [] t135248 = true := by
  dsimp only [t135248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171041_ok,t171042_ok,t171043_ok]
  decide +kernel
def t135247 : CertTree := (.branch false t171038 [(2,t171039),(4,t171040)])
theorem t135247_ok : checkTreeNode 11 72 11 [2,1,0,9,0,5,7,8,6,4] [] [] t135247 = true := by
  dsimp only [t135247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171038_ok,t171039_ok,t171040_ok]
  decide +kernel
def t135246 : CertTree := (.branch false t171035 [(2,t171036),(3,t171037)])
theorem t135246_ok : checkTreeNode 11 72 11 [2,1,0,0,8,5,7,9,6,4] [] [] t135246 = true := by
  dsimp only [t135246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171035_ok,t171036_ok,t171037_ok]
  decide +kernel
def t135245 : CertTree := (.branch false t171032 [(2,t171033),(7,t171034)])
theorem t135245_ok : checkTreeNode 11 72 11 [2,1,0,9,8,5,7,0,6,4] [] [] t135245 = true := by
  dsimp only [t135245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171032_ok,t171033_ok,t171034_ok]
  decide +kernel
def t135244 : CertTree := (.branch false t171029 [(2,t171030),(4,t171031)])
theorem t135244_ok : checkTreeNode 11 72 11 [2,1,0,8,0,5,7,9,6,4] [] [] t135244 = true := by
  dsimp only [t135244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171029_ok,t171030_ok,t171031_ok]
  decide +kernel
def t135243 : CertTree := (.branch false t171026 [(2,t171027),(7,t171028)])
theorem t135243_ok : checkTreeNode 11 72 11 [2,1,0,8,9,5,7,0,6,4] [] [] t135243 = true := by
  dsimp only [t135243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171026_ok,t171027_ok,t171028_ok]
  decide +kernel
def t135242 : CertTree := (.branch false t171023 [(2,t171024),(6,t171025)])
theorem t135242_ok : checkTreeNode 11 72 11 [2,1,0,9,7,5,0,8,6,4] [] [] t135242 = true := by
  dsimp only [t135242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171023_ok,t171024_ok,t171025_ok]
  decide +kernel
def t135241 : CertTree := (.branch false t171020 [(2,t171021),(3,t171022)])
theorem t135241_ok : checkTreeNode 11 72 11 [2,1,0,0,7,5,8,9,6,4] [] [] t135241 = true := by
  dsimp only [t135241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171020_ok,t171021_ok,t171022_ok]
  decide +kernel
def t135240 : CertTree := (.branch false t171017 [(2,t171018),(7,t171019)])
theorem t135240_ok : checkTreeNode 11 72 11 [2,1,0,9,7,5,8,0,6,4] [] [] t135240 = true := by
  dsimp only [t135240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171017_ok,t171018_ok,t171019_ok]
  decide +kernel
def t135239 : CertTree := (.branch false t171014 [(2,t171015),(7,t171016)])
theorem t135239_ok : checkTreeNode 11 72 11 [2,1,0,8,7,5,9,0,6,4] [] [] t135239 = true := by
  dsimp only [t135239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171014_ok,t171015_ok,t171016_ok]
  decide +kernel
def t135238 : CertTree := (.branch false t171011 [(2,t171012),(4,t171013)])
theorem t135238_ok : checkTreeNode 11 72 11 [2,1,0,7,0,5,8,9,6,4] [] [] t135238 = true := by
  dsimp only [t135238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171011_ok,t171012_ok,t171013_ok]
  decide +kernel
def t135237 : CertTree := (.branch false t171008 [(2,t171009),(7,t171010)])
theorem t135237_ok : checkTreeNode 11 72 11 [2,1,0,7,9,5,8,0,6,4] [] [] t135237 = true := by
  dsimp only [t135237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171008_ok,t171009_ok,t171010_ok]
  decide +kernel
def t135236 : CertTree := (.branch false t171005 [(2,t171006),(7,t171007)])
theorem t135236_ok : checkTreeNode 11 72 11 [2,1,0,7,8,5,9,0,6,4] [] [] t135236 = true := by
  dsimp only [t135236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171005_ok,t171006_ok,t171007_ok]
  decide +kernel
def t135235 : CertTree := (.conflictDup 4 6 6 8)
theorem t135235_ok : checkTreeNode 11 72 11 [2,1,0,8,10,5,9,6,7,4] [] [] t135235 = true := by
  decide +kernel
def t135234 : CertTree := (.conflictDup 1 3 8 10)
theorem t135234_ok : checkTreeNode 11 72 11 [2,1,10,8,0,5,9,6,7,4] [] [] t135234 = true := by
  decide +kernel
def t135233 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135233_ok : checkTreeNode 11 72 11 [2,1,0,8,0,5,9,6,7,4] [10] [] t135233 = true := by
  decide +kernel
def t135232 : CertTree := (.conflictDup 4 6 8 10)
theorem t135232_ok : checkTreeNode 11 72 11 [2,1,0,8,9,5,7,6,10,4] [] [] t135232 = true := by
  decide +kernel
def t135231 : CertTree := (.conflictDup 0 3 6 8)
theorem t135231_ok : checkTreeNode 11 72 11 [2,1,10,8,9,5,7,6,0,4] [] [] t135231 = true := by
  decide +kernel
def t135230 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135230_ok : checkTreeNode 11 72 11 [2,1,0,8,9,5,7,6,0,4] [10] [] t135230 = true := by
  decide +kernel
def t135229 : CertTree := (.conflictDup 6 8 8 10)
theorem t135229_ok : checkTreeNode 11 72 11 [2,1,0,9,7,5,8,6,10,4] [] [] t135229 = true := by
  decide +kernel
def t135228 : CertTree := (.conflictDup 2 4 5 8)
theorem t135228_ok : checkTreeNode 11 72 11 [2,1,10,9,7,5,8,6,0,4] [] [] t135228 = true := by
  decide +kernel
def t135227 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135227_ok : checkTreeNode 11 72 11 [2,1,0,9,7,5,8,6,0,4] [10] [] t135227 = true := by
  decide +kernel
def t135226 : CertTree := (.advance 0 3 t171004)
theorem t135226_ok : checkTreeNode 11 72 11 [2,1,8,0,7,5,0,6,10,4] [] [] t135226 = true := by
  dsimp only [t135226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171004_ok]
  decide +kernel
def t135225 : CertTree := (.advance 0 3 t171003)
theorem t135225_ok : checkTreeNode 11 72 11 [2,1,8,0,7,5,10,6,0,4] [] [] t135225 = true := by
  dsimp only [t135225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171003_ok]
  decide +kernel
def t135224 : CertTree := (.advance 0 3 t171002)
theorem t135224_ok : checkTreeNode 11 72 11 [2,1,8,10,7,5,0,6,0,4] [] [] t135224 = true := by
  dsimp only [t135224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171002_ok]
  decide +kernel
def t135223 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t135223_ok : checkTreeNode 11 72 11 [2,1,8,0,7,5,0,6,0,4] [10] [] t135223 = true := by
  decide +kernel
def t135222 : CertTree := (.branch false t170998 [(3,t170999),(4,t171000),(6,t171001)])
theorem t135222_ok : checkTreeNode 11 72 11 [2,1,7,0,0,5,0,6,9,4] [] [] t135222 = true := by
  dsimp only [t135222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170998_ok,t170999_ok,t171000_ok,t171001_ok]
  decide +kernel
def t135221 : CertTree := (.branch false t170994 [(3,t170995),(4,t170996),(8,t170997)])
theorem t135221_ok : checkTreeNode 11 72 11 [2,1,7,0,0,5,9,6,0,4] [] [] t135221 = true := by
  dsimp only [t135221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170994_ok,t170995_ok,t170996_ok,t170997_ok]
  decide +kernel
def t135220 : CertTree := (.branch false t170990 [(3,t170991),(6,t170992),(8,t170993)])
theorem t135220_ok : checkTreeNode 11 72 11 [2,1,7,0,9,5,0,6,0,4] [] [] t135220 = true := by
  dsimp only [t135220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170990_ok,t170991_ok,t170992_ok,t170993_ok]
  decide +kernel
def t135219 : CertTree := (.branch false t170986 [(4,t170987),(6,t170988),(8,t170989)])
theorem t135219_ok : checkTreeNode 11 72 11 [2,1,7,9,0,5,0,6,0,4] [] [] t135219 = true := by
  dsimp only [t135219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170986_ok,t170987_ok,t170988_ok,t170989_ok]
  decide +kernel
def t135218 : CertTree := (.conflictDup 3 5 7 10)
theorem t135218_ok : checkTreeNode 11 72 11 [2,1,0,10,9,5,6,7,8,4] [] [] t135218 = true := by
  decide +kernel
def t135217 : CertTree := (.conflictDup 0 3 6 8)
theorem t135217_ok : checkTreeNode 11 72 11 [2,1,10,0,9,5,6,7,8,4] [] [] t135217 = true := by
  decide +kernel
def t135216 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t135216_ok : checkTreeNode 11 72 11 [2,1,0,0,9,5,6,7,8,4] [10] [] t135216 = true := by
  decide +kernel
def t135215 : CertTree := (.conflictDup 3 5 7 10)
theorem t135215_ok : checkTreeNode 11 72 11 [2,1,0,9,10,5,6,7,8,4] [] [] t135215 = true := by
  decide +kernel
def t135214 : CertTree := (.conflictDup 2 4 7 10)
theorem t135214_ok : checkTreeNode 11 72 11 [2,1,10,9,0,5,6,7,8,4] [] [] t135214 = true := by
  decide +kernel
def t135213 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135213_ok : checkTreeNode 11 72 11 [2,1,0,9,0,5,6,7,8,4] [10] [] t135213 = true := by
  decide +kernel
def t135212 : CertTree := (.conflictDup 4 6 8 10)
theorem t135212_ok : checkTreeNode 11 72 11 [2,1,0,8,9,5,6,7,10,4] [] [] t135212 = true := by
  decide +kernel
def t135211 : CertTree := (.conflictDup 0 3 6 8)
theorem t135211_ok : checkTreeNode 11 72 11 [2,1,10,8,9,5,6,7,0,4] [] [] t135211 = true := by
  decide +kernel
def t135210 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135210_ok : checkTreeNode 11 72 11 [2,1,0,8,9,5,6,7,0,4] [10] [] t135210 = true := by
  decide +kernel
def t135209 : CertTree := (.conflictDup 3 5 7 9)
theorem t135209_ok : checkTreeNode 11 72 11 [2,1,0,10,7,5,6,8,9,4] [] [] t135209 = true := by
  decide +kernel
def t135208 : CertTree := (.conflictDup 0 3 8 10)
theorem t135208_ok : checkTreeNode 11 72 11 [2,1,10,0,7,5,6,8,9,4] [] [] t135208 = true := by
  decide +kernel
def t135207 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t135207_ok : checkTreeNode 11 72 11 [2,1,0,0,7,5,6,8,9,4] [10] [] t135207 = true := by
  decide +kernel
def t135206 : CertTree := (.conflictDup 6 8 8 10)
theorem t135206_ok : checkTreeNode 11 72 11 [2,1,0,9,7,5,6,8,10,4] [] [] t135206 = true := by
  decide +kernel
def t135205 : CertTree := (.conflictDup 2 4 5 8)
theorem t135205_ok : checkTreeNode 11 72 11 [2,1,10,9,7,5,6,8,0,4] [] [] t135205 = true := by
  decide +kernel
def t135204 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135204_ok : checkTreeNode 11 72 11 [2,1,0,9,7,5,6,8,0,4] [10] [] t135204 = true := by
  decide +kernel
def t135203 : CertTree := (.advance 5 7 t170985)
theorem t135203_ok : checkTreeNode 11 72 11 [2,1,0,8,7,5,6,10,9,4] [] [] t135203 = true := by
  dsimp only [t135203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170985_ok]
  decide +kernel
def t135202 : CertTree := (.conflictDup 0 3 8 10)
theorem t135202_ok : checkTreeNode 11 72 11 [2,1,10,8,7,5,6,0,9,4] [] [] t135202 = true := by
  decide +kernel
def t135201 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t135201_ok : checkTreeNode 11 72 11 [2,1,0,8,7,5,6,0,9,4] [10] [] t135201 = true := by
  decide +kernel
def t135200 : CertTree := (.conflictDup 4 7 7 10)
theorem t135200_ok : checkTreeNode 11 72 11 [2,1,0,7,10,5,6,9,8,4] [] [] t135200 = true := by
  decide +kernel
def t135199 : CertTree := (.conflictDup 2 4 7 9)
theorem t135199_ok : checkTreeNode 11 72 11 [2,1,10,7,0,5,6,9,8,4] [] [] t135199 = true := by
  decide +kernel
def t135198 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135198_ok : checkTreeNode 11 72 11 [2,1,0,7,0,5,6,9,8,4] [10] [] t135198 = true := by
  decide +kernel
def t135197 : CertTree := (.conflictDup 3 5 6 8)
theorem t135197_ok : checkTreeNode 11 72 11 [2,1,0,7,9,5,6,10,8,4] [] [] t135197 = true := by
  decide +kernel
def t135196 : CertTree := (.conflictDup 1 3 5 7)
theorem t135196_ok : checkTreeNode 11 72 11 [2,1,10,7,9,5,6,0,8,4] [] [] t135196 = true := by
  decide +kernel
def t135195 : CertTree := (.dual 10004 [(385,p 0x15290714830941442083c718830c2),(769,p 0x54941c4a0c24418820c2)] [])
theorem t135195_ok : checkTreeNode 11 72 11 [2,1,0,7,9,5,6,0,8,4] [10] [] t135195 = true := by
  decide +kernel
def t135194 : CertTree := (.conflictDup 4 7 7 10)
theorem t135194_ok : checkTreeNode 11 72 11 [2,1,0,7,10,5,6,8,9,4] [] [] t135194 = true := by
  decide +kernel
def t135193 : CertTree := (.conflictDup 0 3 8 10)
theorem t135193_ok : checkTreeNode 11 72 11 [2,1,10,7,0,5,6,8,9,4] [] [] t135193 = true := by
  decide +kernel
def t135192 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135192_ok : checkTreeNode 11 72 11 [2,1,0,7,0,5,6,8,9,4] [10] [] t135192 = true := by
  decide +kernel
def t96363 : CertTree := (.advance 8 10 t135248)
theorem t96363_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,9,7,6,4] [] [] t96363 = true := by
  dsimp only [t96363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135248_ok]
  decide +kernel
def t96362 : CertTree := (.conflictDup 3 5 7 10)
theorem t96362_ok : checkTreeNode 11 72 10 [2,1,0,8,9,5,0,7,6,4] [] [] t96362 = true := by
  decide +kernel
def t96361 : CertTree := (.conflictDup 1 3 8 10)
theorem t96361_ok : checkTreeNode 11 72 10 [2,1,9,8,0,5,0,7,6,4] [] [] t96361 = true := by
  decide +kernel
def t96360 : CertTree := (.dual 9 [(1,p 0x1120e61a29481c318818c2),(1,p 0xf1ce61a29481c318818c2),(1,p 0x3c7398314a1c318818c2),(1,p 0x739c294a)] [])
theorem t96360_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,0,7,6,4] [9] [] t96360 = true := by
  decide +kernel
def t96359 : CertTree := (.conflictDup 4 6 7 9)
theorem t96359_ok : checkTreeNode 11 72 10 [2,1,0,0,9,5,7,8,6,4] [] [] t96359 = true := by
  decide +kernel
def t96358 : CertTree := (.advance 8 10 t135247)
theorem t96358_ok : checkTreeNode 11 72 10 [2,1,0,9,0,5,7,8,6,4] [] [] t96358 = true := by
  dsimp only [t96358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135247_ok]
  decide +kernel
def t96357 : CertTree := (.conflictDup 1 3 8 10)
theorem t96357_ok : checkTreeNode 11 72 10 [2,1,9,0,0,5,7,8,6,4] [] [] t96357 = true := by
  decide +kernel
def t96356 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t96356_ok : checkTreeNode 11 72 10 [2,1,0,0,0,5,7,8,6,4] [9] [] t96356 = true := by
  decide +kernel
def t96355 : CertTree := (.advance 8 10 t135246)
theorem t96355_ok : checkTreeNode 11 72 10 [2,1,0,0,8,5,7,9,6,4] [] [] t96355 = true := by
  dsimp only [t96355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135246_ok]
  decide +kernel
def t96354 : CertTree := (.advance 8 10 t135245)
theorem t96354_ok : checkTreeNode 11 72 10 [2,1,0,9,8,5,7,0,6,4] [] [] t96354 = true := by
  dsimp only [t96354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135245_ok]
  decide +kernel
def t96353 : CertTree := (.conflictDup 1 3 8 10)
theorem t96353_ok : checkTreeNode 11 72 10 [2,1,9,0,8,5,7,0,6,4] [] [] t96353 = true := by
  decide +kernel
def t96352 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t96352_ok : checkTreeNode 11 72 10 [2,1,0,0,8,5,7,0,6,4] [9] [] t96352 = true := by
  decide +kernel
def t96351 : CertTree := (.advance 8 10 t135244)
theorem t96351_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,7,9,6,4] [] [] t96351 = true := by
  dsimp only [t96351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135244_ok]
  decide +kernel
def t96350 : CertTree := (.advance 8 10 t135243)
theorem t96350_ok : checkTreeNode 11 72 10 [2,1,0,8,9,5,7,0,6,4] [] [] t96350 = true := by
  dsimp only [t96350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135243_ok]
  decide +kernel
def t96349 : CertTree := (.conflictDup 1 3 8 10)
theorem t96349_ok : checkTreeNode 11 72 10 [2,1,9,8,0,5,7,0,6,4] [] [] t96349 = true := by
  decide +kernel
def t96348 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t96348_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,7,0,6,4] [9] [] t96348 = true := by
  decide +kernel
def t96347 : CertTree := (.conflictDup 5 7 7 9)
theorem t96347_ok : checkTreeNode 11 72 10 [2,1,0,0,7,5,9,8,6,4] [] [] t96347 = true := by
  decide +kernel
def t96346 : CertTree := (.advance 8 10 t135242)
theorem t96346_ok : checkTreeNode 11 72 10 [2,1,0,9,7,5,0,8,6,4] [] [] t96346 = true := by
  dsimp only [t96346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135242_ok]
  decide +kernel
def t96345 : CertTree := (.conflictDup 1 3 8 10)
theorem t96345_ok : checkTreeNode 11 72 10 [2,1,9,0,7,5,0,8,6,4] [] [] t96345 = true := by
  decide +kernel
def t96344 : CertTree := (.dual 9 [(1,p 0x890730b1c318818c2),(1,p 0x78e730b1c318818c2),(1,p 0x78e73091c318818c2),(1,p 0x739c2108)] [])
theorem t96344_ok : checkTreeNode 11 72 10 [2,1,0,0,7,5,0,8,6,4] [9] [] t96344 = true := by
  decide +kernel
def t96343 : CertTree := (.advance 8 10 t135241)
theorem t96343_ok : checkTreeNode 11 72 10 [2,1,0,0,7,5,8,9,6,4] [] [] t96343 = true := by
  dsimp only [t96343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135241_ok]
  decide +kernel
def t96342 : CertTree := (.advance 8 10 t135240)
theorem t96342_ok : checkTreeNode 11 72 10 [2,1,0,9,7,5,8,0,6,4] [] [] t96342 = true := by
  dsimp only [t96342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135240_ok]
  decide +kernel
def t96341 : CertTree := (.conflictDup 1 3 8 10)
theorem t96341_ok : checkTreeNode 11 72 10 [2,1,9,0,7,5,8,0,6,4] [] [] t96341 = true := by
  decide +kernel
def t96340 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t96340_ok : checkTreeNode 11 72 10 [2,1,0,0,7,5,8,0,6,4] [9] [] t96340 = true := by
  decide +kernel
def t96339 : CertTree := (.conflictDup 3 5 7 9)
theorem t96339_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,0,9,6,4] [] [] t96339 = true := by
  decide +kernel
def t96338 : CertTree := (.advance 8 10 t135239)
theorem t96338_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,9,0,6,4] [] [] t96338 = true := by
  dsimp only [t96338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135239_ok]
  decide +kernel
def t96337 : CertTree := (.conflictDup 1 3 8 10)
theorem t96337_ok : checkTreeNode 11 72 10 [2,1,9,8,7,5,0,0,6,4] [] [] t96337 = true := by
  decide +kernel
def t96336 : CertTree := (.dual 10000 [(3333,p 0xa9e39cc1c318818c2),(3334,p 0x39ce)] [])
theorem t96336_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,0,0,6,4] [9] [] t96336 = true := by
  decide +kernel
def t96335 : CertTree := (.conflictDup 5 7 7 9)
theorem t96335_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,9,8,6,4] [] [] t96335 = true := by
  decide +kernel
def t96334 : CertTree := (.conflictDup 4 6 7 9)
theorem t96334_ok : checkTreeNode 11 72 10 [2,1,0,7,9,5,0,8,6,4] [] [] t96334 = true := by
  decide +kernel
def t96333 : CertTree := (.conflictDup 1 3 8 10)
theorem t96333_ok : checkTreeNode 11 72 10 [2,1,9,7,0,5,0,8,6,4] [] [] t96333 = true := by
  decide +kernel
def t96332 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t96332_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,0,8,6,4] [9] [] t96332 = true := by
  decide +kernel
def t96331 : CertTree := (.advance 8 10 t135238)
theorem t96331_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,8,9,6,4] [] [] t96331 = true := by
  dsimp only [t96331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135238_ok]
  decide +kernel
def t96330 : CertTree := (.advance 8 10 t135237)
theorem t96330_ok : checkTreeNode 11 72 10 [2,1,0,7,9,5,8,0,6,4] [] [] t96330 = true := by
  dsimp only [t96330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135237_ok]
  decide +kernel
def t96329 : CertTree := (.conflictDup 1 3 8 10)
theorem t96329_ok : checkTreeNode 11 72 10 [2,1,9,7,0,5,8,0,6,4] [] [] t96329 = true := by
  decide +kernel
def t96328 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t96328_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,8,0,6,4] [9] [] t96328 = true := by
  decide +kernel
def t96327 : CertTree := (.conflictDup 3 5 7 9)
theorem t96327_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,0,9,6,4] [] [] t96327 = true := by
  decide +kernel
def t96326 : CertTree := (.advance 8 10 t135236)
theorem t96326_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,9,0,6,4] [] [] t96326 = true := by
  dsimp only [t96326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135236_ok]
  decide +kernel
def t96325 : CertTree := (.conflictDup 1 3 8 10)
theorem t96325_ok : checkTreeNode 11 72 10 [2,1,9,7,8,5,0,0,6,4] [] [] t96325 = true := by
  decide +kernel
def t96324 : CertTree := (.dual 10002 [(1667,p 0x1544739839ca24418820c2),(3333,p 0x2239ce)] [])
theorem t96324_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,0,0,6,4] [9] [] t96324 = true := by
  decide +kernel
def t96323 : CertTree := (.branch false t135233 [(2,t135234),(4,t135235)])
theorem t96323_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,9,6,7,4] [] [] t96323 = true := by
  dsimp only [t96323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135233_ok,t135234_ok,t135235_ok]
  decide +kernel
def t96322 : CertTree := (.conflictDup 3 5 7 10)
theorem t96322_ok : checkTreeNode 11 72 10 [2,1,0,8,9,5,0,6,7,4] [] [] t96322 = true := by
  decide +kernel
def t96321 : CertTree := (.conflictDup 2 4 7 10)
theorem t96321_ok : checkTreeNode 11 72 10 [2,1,9,8,0,5,0,6,7,4] [] [] t96321 = true := by
  decide +kernel
def t96320 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t96320_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,0,6,7,4] [9] [] t96320 = true := by
  decide +kernel
def t96319 : CertTree := (.conflictDup 6 8 8 10)
theorem t96319_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,7,6,9,4] [] [] t96319 = true := by
  decide +kernel
def t96318 : CertTree := (.branch false t135230 [(2,t135231),(8,t135232)])
theorem t96318_ok : checkTreeNode 11 72 10 [2,1,0,8,9,5,7,6,0,4] [] [] t96318 = true := by
  dsimp only [t96318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135230_ok,t135231_ok,t135232_ok]
  decide +kernel
def t96317 : CertTree := (.conflictDup 1 4 5 8)
theorem t96317_ok : checkTreeNode 11 72 10 [2,1,9,8,0,5,7,6,0,4] [] [] t96317 = true := by
  decide +kernel
def t96316 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96316_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,7,6,0,4] [9] [] t96316 = true := by
  decide +kernel
def t96315 : CertTree := (.conflictDup 5 7 8 10)
theorem t96315_ok : checkTreeNode 11 72 10 [2,1,0,0,7,5,8,6,9,4] [] [] t96315 = true := by
  decide +kernel
def t96314 : CertTree := (.branch false t135227 [(2,t135228),(8,t135229)])
theorem t96314_ok : checkTreeNode 11 72 10 [2,1,0,9,7,5,8,6,0,4] [] [] t96314 = true := by
  dsimp only [t96314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135227_ok,t135228_ok,t135229_ok]
  decide +kernel
def t96313 : CertTree := (.conflictDup 0 3 4 6)
theorem t96313_ok : checkTreeNode 11 72 10 [2,1,9,0,7,5,8,6,0,4] [] [] t96313 = true := by
  decide +kernel
def t96312 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t96312_ok : checkTreeNode 11 72 10 [2,1,0,0,7,5,8,6,0,4] [9] [] t96312 = true := by
  decide +kernel
def t96311 : CertTree := (.conflictDup 3 5 7 9)
theorem t96311_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,0,6,9,4] [] [] t96311 = true := by
  decide +kernel
def t96310 : CertTree := (.conflictDup 3 5 6 8)
theorem t96310_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,9,6,0,4] [] [] t96310 = true := by
  decide +kernel
def t96309 : CertTree := (.conflictDup 0 3 4 6)
theorem t96309_ok : checkTreeNode 11 72 10 [2,1,9,8,7,5,0,6,0,4] [] [] t96309 = true := by
  decide +kernel
def t96308 : CertTree := (.dual 5001 [(242,p 0x54a4a0a94730a39441c834618830c2),(484,p 0x1529282239cc24318818c2),(161,p 0xa94940739c18c6)] [])
theorem t96308_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,0,6,0,4] [9] [] t96308 = true := by
  decide +kernel
def t96307 : CertTree := (.branch false t135223 [(3,t135224),(6,t135225),(8,t135226)])
theorem t96307_ok : checkTreeNode 11 72 10 [2,1,8,0,7,5,0,6,0,4] [] [] t96307 = true := by
  dsimp only [t96307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135223_ok,t135224_ok,t135225_ok,t135226_ok]
  decide +kernel
def t96306 : CertTree := (.conflictDup 5 7 7 9)
theorem t96306_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,9,6,8,4] [] [] t96306 = true := by
  decide +kernel
def t96305 : CertTree := (.conflictDup 4 6 7 9)
theorem t96305_ok : checkTreeNode 11 72 10 [2,1,0,7,9,5,0,6,8,4] [] [] t96305 = true := by
  decide +kernel
def t96304 : CertTree := (.conflictDup 0 3 8 10)
theorem t96304_ok : checkTreeNode 11 72 10 [2,1,9,7,0,5,0,6,8,4] [] [] t96304 = true := by
  decide +kernel
def t96303 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t96303_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,0,6,8,4] [9] [] t96303 = true := by
  decide +kernel
def t96302 : CertTree := (.conflictDup 5 7 8 10)
theorem t96302_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,8,6,9,4] [] [] t96302 = true := by
  decide +kernel
def t96301 : CertTree := (.conflictDup 4 6 6 8)
theorem t96301_ok : checkTreeNode 11 72 10 [2,1,0,7,9,5,8,6,0,4] [] [] t96301 = true := by
  decide +kernel
def t96300 : CertTree := (.conflictDup 0 4 5 8)
theorem t96300_ok : checkTreeNode 11 72 10 [2,1,9,7,0,5,8,6,0,4] [] [] t96300 = true := by
  decide +kernel
def t96299 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96299_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,8,6,0,4] [9] [] t96299 = true := by
  decide +kernel
def t96298 : CertTree := (.conflictDup 4 6 8 10)
theorem t96298_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,0,6,9,4] [] [] t96298 = true := by
  decide +kernel
def t96297 : CertTree := (.conflictDup 3 5 6 8)
theorem t96297_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,9,6,0,4] [] [] t96297 = true := by
  decide +kernel
def t96296 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t96296_ok : checkTreeNode 11 72 10 [2,1,9,7,8,5,0,6,0,4] [] [] t96296 = true := by
  decide +kernel
def t96295 : CertTree := (.dual 5001 [(242,p 0x54a4a0a94730a39441c834618830c2),(484,p 0x1529282239cc24318818c2),(161,p 0xa94940739c18c6)] [])
theorem t96295_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,0,6,0,4] [9] [] t96295 = true := by
  decide +kernel
def t96294 : CertTree := (.advance 0 3 t135222)
theorem t96294_ok : checkTreeNode 11 72 10 [2,1,7,0,0,5,0,6,9,4] [] [] t96294 = true := by
  dsimp only [t96294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135222_ok]
  decide +kernel
def t96293 : CertTree := (.advance 0 3 t135221)
theorem t96293_ok : checkTreeNode 11 72 10 [2,1,7,0,0,5,9,6,0,4] [] [] t96293 = true := by
  dsimp only [t96293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135221_ok]
  decide +kernel
def t96292 : CertTree := (.advance 0 3 t135220)
theorem t96292_ok : checkTreeNode 11 72 10 [2,1,7,0,9,5,0,6,0,4] [] [] t96292 = true := by
  dsimp only [t96292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135220_ok]
  decide +kernel
def t96291 : CertTree := (.advance 0 3 t135219)
theorem t96291_ok : checkTreeNode 11 72 10 [2,1,7,9,0,5,0,6,0,4] [] [] t96291 = true := by
  dsimp only [t96291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135219_ok]
  decide +kernel
def t96290 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t96290_ok : checkTreeNode 11 72 10 [2,1,7,0,0,5,0,6,0,4] [9] [] t96290 = true := by
  decide +kernel
def t96289 : CertTree := (.branch false t135216 [(2,t135217),(3,t135218)])
theorem t96289_ok : checkTreeNode 11 72 10 [2,1,0,0,9,5,6,7,8,4] [] [] t96289 = true := by
  dsimp only [t96289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135216_ok,t135217_ok,t135218_ok]
  decide +kernel
def t96288 : CertTree := (.branch false t135213 [(2,t135214),(4,t135215)])
theorem t96288_ok : checkTreeNode 11 72 10 [2,1,0,9,0,5,6,7,8,4] [] [] t96288 = true := by
  dsimp only [t96288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135213_ok,t135214_ok,t135215_ok]
  decide +kernel
def t96287 : CertTree := (.conflictDup 0 3 8 10)
theorem t96287_ok : checkTreeNode 11 72 10 [2,1,9,0,0,5,6,7,8,4] [] [] t96287 = true := by
  decide +kernel
def t96286 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t96286_ok : checkTreeNode 11 72 10 [2,1,0,0,0,5,6,7,8,4] [9] [] t96286 = true := by
  decide +kernel
def t96285 : CertTree := (.conflictDup 6 8 8 10)
theorem t96285_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,6,7,9,4] [] [] t96285 = true := by
  decide +kernel
def t96284 : CertTree := (.branch false t135210 [(2,t135211),(8,t135212)])
theorem t96284_ok : checkTreeNode 11 72 10 [2,1,0,8,9,5,6,7,0,4] [] [] t96284 = true := by
  dsimp only [t96284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135210_ok,t135211_ok,t135212_ok]
  decide +kernel
def t96283 : CertTree := (.conflictDup 1 4 5 8)
theorem t96283_ok : checkTreeNode 11 72 10 [2,1,9,8,0,5,6,7,0,4] [] [] t96283 = true := by
  decide +kernel
def t96282 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96282_ok : checkTreeNode 11 72 10 [2,1,0,8,0,5,6,7,0,4] [9] [] t96282 = true := by
  decide +kernel
def t96281 : CertTree := (.branch false t135207 [(2,t135208),(3,t135209)])
theorem t96281_ok : checkTreeNode 11 72 10 [2,1,0,0,7,5,6,8,9,4] [] [] t96281 = true := by
  dsimp only [t96281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135207_ok,t135208_ok,t135209_ok]
  decide +kernel
def t96280 : CertTree := (.branch false t135204 [(2,t135205),(8,t135206)])
theorem t96280_ok : checkTreeNode 11 72 10 [2,1,0,9,7,5,6,8,0,4] [] [] t96280 = true := by
  dsimp only [t96280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135204_ok,t135205_ok,t135206_ok]
  decide +kernel
def t96279 : CertTree := (.conflictDup 0 3 4 6)
theorem t96279_ok : checkTreeNode 11 72 10 [2,1,9,0,7,5,6,8,0,4] [] [] t96279 = true := by
  decide +kernel
def t96278 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t96278_ok : checkTreeNode 11 72 10 [2,1,0,0,7,5,6,8,0,4] [9] [] t96278 = true := by
  decide +kernel
def t96277 : CertTree := (.branch false t135201 [(2,t135202),(7,t135203)])
theorem t96277_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,6,0,9,4] [] [] t96277 = true := by
  dsimp only [t96277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135201_ok,t135202_ok,t135203_ok]
  decide +kernel
def t96276 : CertTree := (.conflictDup 3 5 6 8)
theorem t96276_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,6,9,0,4] [] [] t96276 = true := by
  decide +kernel
def t96275 : CertTree := (.conflictDup 1 4 4 7)
theorem t96275_ok : checkTreeNode 11 72 10 [2,1,9,8,7,5,6,0,0,4] [] [] t96275 = true := by
  decide +kernel
def t96274 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t96274_ok : checkTreeNode 11 72 10 [2,1,0,8,7,5,6,0,0,4] [9] [] t96274 = true := by
  decide +kernel
def t96273 : CertTree := (.branch false t135198 [(2,t135199),(4,t135200)])
theorem t96273_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,6,9,8,4] [] [] t96273 = true := by
  dsimp only [t96273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135198_ok,t135199_ok,t135200_ok]
  decide +kernel
def t96272 : CertTree := (.branch false t135195 [(2,t135196),(7,t135197)])
theorem t96272_ok : checkTreeNode 11 72 10 [2,1,0,7,9,5,6,0,8,4] [] [] t96272 = true := by
  dsimp only [t96272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135195_ok,t135196_ok,t135197_ok]
  decide +kernel
def t96271 : CertTree := (.conflictDup 0 3 8 10)
theorem t96271_ok : checkTreeNode 11 72 10 [2,1,9,7,0,5,6,0,8,4] [] [] t96271 = true := by
  decide +kernel
def t96270 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t96270_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,6,0,8,4] [9] [] t96270 = true := by
  decide +kernel
def t96269 : CertTree := (.branch false t135192 [(2,t135193),(4,t135194)])
theorem t96269_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,6,8,9,4] [] [] t96269 = true := by
  dsimp only [t96269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135192_ok,t135193_ok,t135194_ok]
  decide +kernel
def t96268 : CertTree := (.conflictDup 4 6 6 8)
theorem t96268_ok : checkTreeNode 11 72 10 [2,1,0,7,9,5,6,8,0,4] [] [] t96268 = true := by
  decide +kernel
def t96267 : CertTree := (.conflictDup 0 4 5 8)
theorem t96267_ok : checkTreeNode 11 72 10 [2,1,9,7,0,5,6,8,0,4] [] [] t96267 = true := by
  decide +kernel
def t96266 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96266_ok : checkTreeNode 11 72 10 [2,1,0,7,0,5,6,8,0,4] [9] [] t96266 = true := by
  decide +kernel
def t96265 : CertTree := (.conflictDup 4 6 8 10)
theorem t96265_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,6,0,9,4] [] [] t96265 = true := by
  decide +kernel
def t96264 : CertTree := (.conflictDup 3 5 6 8)
theorem t96264_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,6,9,0,4] [] [] t96264 = true := by
  decide +kernel
def t96263 : CertTree := (.conflictDup 0 4 4 7)
theorem t96263_ok : checkTreeNode 11 72 10 [2,1,9,7,8,5,6,0,0,4] [] [] t96263 = true := by
  decide +kernel
def t96262 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t96262_ok : checkTreeNode 11 72 10 [2,1,0,7,8,5,6,0,0,4] [9] [] t96262 = true := by
  decide +kernel
def t58864 : CertTree := (.conflictDup 5 7 7 9)
theorem t58864_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,8,7,6,4] [] [] t58864 = true := by
  decide +kernel
def t58863 : CertTree := (.conflictDup 4 6 7 9)
theorem t58863_ok : checkTreeNode 11 72 9 [2,1,0,0,8,5,0,7,6,4] [] [] t58863 = true := by
  decide +kernel
def t58862 : CertTree := (.branch false t96360 [(2,t96361),(4,t96362),(6,t96363)])
theorem t58862_ok : checkTreeNode 11 72 9 [2,1,0,8,0,5,0,7,6,4] [] [] t58862 = true := by
  dsimp only [t58862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96360_ok,t96361_ok,t96362_ok,t96363_ok]
  decide +kernel
def t58861 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t58861_ok : checkTreeNode 11 72 9 [2,1,8,0,0,5,0,7,6,4] [] [] t58861 = true := by
  decide +kernel
def t58860 : CertTree := (.dual 10000 [(1667,p 0x2239cc34b1c318818c2),(1666,p 0x1e39cc3491c318818c2),(1667,p 0x1ce7162108)] [])
theorem t58860_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,0,7,6,4] [8] [] t58860 = true := by
  decide +kernel
def t58859 : CertTree := (.branch false t96356 [(2,t96357),(3,t96358),(4,t96359)])
theorem t58859_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,7,8,6,4] [] [] t58859 = true := by
  dsimp only [t58859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96356_ok,t96357_ok,t96358_ok,t96359_ok]
  decide +kernel
def t58858 : CertTree := (.branch false t96352 [(2,t96353),(3,t96354),(7,t96355)])
theorem t58858_ok : checkTreeNode 11 72 9 [2,1,0,0,8,5,7,0,6,4] [] [] t58858 = true := by
  dsimp only [t58858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96352_ok,t96353_ok,t96354_ok,t96355_ok]
  decide +kernel
def t58857 : CertTree := (.branch false t96348 [(2,t96349),(4,t96350),(7,t96351)])
theorem t58857_ok : checkTreeNode 11 72 9 [2,1,0,8,0,5,7,0,6,4] [] [] t58857 = true := by
  dsimp only [t58857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96348_ok,t96349_ok,t96350_ok,t96351_ok]
  decide +kernel
def t58856 : CertTree := (.dual 10000 [(10000,p 0x2108162108)] [])
theorem t58856_ok : checkTreeNode 11 72 9 [2,1,8,0,0,5,7,0,6,4] [] [] t58856 = true := by
  decide +kernel
def t58855 : CertTree := (.dual 10000 [(3333,p 0x42102c91c318818c2),(6667,p 0x2108162108)] [])
theorem t58855_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,7,0,6,4] [8] [] t58855 = true := by
  decide +kernel
def t58854 : CertTree := (.branch false t96344 [(2,t96345),(3,t96346),(6,t96347)])
theorem t58854_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,0,8,6,4] [] [] t58854 = true := by
  dsimp only [t58854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96344_ok,t96345_ok,t96346_ok,t96347_ok]
  decide +kernel
def t58853 : CertTree := (.branch false t96340 [(2,t96341),(3,t96342),(7,t96343)])
theorem t58853_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,8,0,6,4] [] [] t58853 = true := by
  dsimp only [t58853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96340_ok,t96341_ok,t96342_ok,t96343_ok]
  decide +kernel
def t58852 : CertTree := (.branch false t96336 [(2,t96337),(6,t96338),(7,t96339)])
theorem t58852_ok : checkTreeNode 11 72 9 [2,1,0,8,7,5,0,0,6,4] [] [] t58852 = true := by
  dsimp only [t58852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96336_ok,t96337_ok,t96338_ok,t96339_ok]
  decide +kernel
def t58851 : CertTree := (.dual 2 [(1,p 0x4c739c2108),(1,p 0x739c2108)] [])
theorem t58851_ok : checkTreeNode 11 72 9 [2,1,8,0,7,5,0,0,6,4] [] [] t58851 = true := by
  decide +kernel
def t58850 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t58850_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,0,0,6,4] [8] [] t58850 = true := by
  decide +kernel
def t58849 : CertTree := (.branch false t96332 [(2,t96333),(4,t96334),(6,t96335)])
theorem t58849_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,0,8,6,4] [] [] t58849 = true := by
  dsimp only [t58849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96332_ok,t96333_ok,t96334_ok,t96335_ok]
  decide +kernel
def t58848 : CertTree := (.branch false t96328 [(2,t96329),(4,t96330),(7,t96331)])
theorem t58848_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,8,0,6,4] [] [] t58848 = true := by
  dsimp only [t58848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96328_ok,t96329_ok,t96330_ok,t96331_ok]
  decide +kernel
def t58847 : CertTree := (.branch false t96324 [(2,t96325),(6,t96326),(7,t96327)])
theorem t58847_ok : checkTreeNode 11 72 9 [2,1,0,7,8,5,0,0,6,4] [] [] t58847 = true := by
  dsimp only [t58847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96324_ok,t96325_ok,t96326_ok,t96327_ok]
  decide +kernel
def t58846 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t58846_ok : checkTreeNode 11 72 9 [2,1,8,7,0,5,0,0,6,4] [] [] t58846 = true := by
  decide +kernel
def t58845 : CertTree := (.dual 6 [(1,p 0x55320e61e314824418820c2)] [])
theorem t58845_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,0,0,6,4] [8] [] t58845 = true := by
  decide +kernel
def t58844 : CertTree := (.conflictDup 5 7 7 9)
theorem t58844_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,8,6,7,4] [] [] t58844 = true := by
  decide +kernel
def t58843 : CertTree := (.conflictDup 4 6 7 9)
theorem t58843_ok : checkTreeNode 11 72 9 [2,1,0,0,8,5,0,6,7,4] [] [] t58843 = true := by
  decide +kernel
def t58842 : CertTree := (.branch false t96320 [(2,t96321),(4,t96322),(6,t96323)])
theorem t58842_ok : checkTreeNode 11 72 9 [2,1,0,8,0,5,0,6,7,4] [] [] t58842 = true := by
  dsimp only [t58842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96320_ok,t96321_ok,t96322_ok,t96323_ok]
  decide +kernel
def t58841 : CertTree := (.conflictDup 0 3 8 10)
theorem t58841_ok : checkTreeNode 11 72 9 [2,1,8,0,0,5,0,6,7,4] [] [] t58841 = true := by
  decide +kernel
def t58840 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t58840_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,0,6,7,4] [8] [] t58840 = true := by
  decide +kernel
def t58839 : CertTree := (.conflictDup 5 7 8 10)
theorem t58839_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,7,6,8,4] [] [] t58839 = true := by
  decide +kernel
def t58838 : CertTree := (.conflictDup 4 6 6 8)
theorem t58838_ok : checkTreeNode 11 72 9 [2,1,0,0,8,5,7,6,0,4] [] [] t58838 = true := by
  decide +kernel
def t58837 : CertTree := (.branch false t96316 [(2,t96317),(4,t96318),(8,t96319)])
theorem t58837_ok : checkTreeNode 11 72 9 [2,1,0,8,0,5,7,6,0,4] [] [] t58837 = true := by
  dsimp only [t58837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96316_ok,t96317_ok,t96318_ok,t96319_ok]
  decide +kernel
def t58836 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t58836_ok : checkTreeNode 11 72 9 [2,1,8,0,0,5,7,6,0,4] [] [] t58836 = true := by
  decide +kernel
def t58835 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t58835_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,7,6,0,4] [8] [] t58835 = true := by
  decide +kernel
def t58834 : CertTree := (.conflictDup 4 6 8 10)
theorem t58834_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,0,6,8,4] [] [] t58834 = true := by
  decide +kernel
def t58833 : CertTree := (.branch false t96312 [(2,t96313),(3,t96314),(8,t96315)])
theorem t58833_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,8,6,0,4] [] [] t58833 = true := by
  dsimp only [t58833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96312_ok,t96313_ok,t96314_ok,t96315_ok]
  decide +kernel
def t58832 : CertTree := (.branch false t96308 [(2,t96309),(6,t96310),(8,t96311)])
theorem t58832_ok : checkTreeNode 11 72 9 [2,1,0,8,7,5,0,6,0,4] [] [] t58832 = true := by
  dsimp only [t58832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96308_ok,t96309_ok,t96310_ok,t96311_ok]
  decide +kernel
def t58831 : CertTree := (.advance 1 3 t96307)
theorem t58831_ok : checkTreeNode 11 72 9 [2,1,8,0,7,5,0,6,0,4] [] [] t58831 = true := by
  dsimp only [t58831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96307_ok]
  decide +kernel
def t58830 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t58830_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,0,6,0,4] [8] [] t58830 = true := by
  decide +kernel
def t58829 : CertTree := (.branch false t96303 [(2,t96304),(4,t96305),(6,t96306)])
theorem t58829_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,0,6,8,4] [] [] t58829 = true := by
  dsimp only [t58829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96303_ok,t96304_ok,t96305_ok,t96306_ok]
  decide +kernel
def t58828 : CertTree := (.branch false t96299 [(2,t96300),(4,t96301),(8,t96302)])
theorem t58828_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,8,6,0,4] [] [] t58828 = true := by
  dsimp only [t58828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96299_ok,t96300_ok,t96301_ok,t96302_ok]
  decide +kernel
def t58827 : CertTree := (.branch false t96295 [(2,t96296),(6,t96297),(8,t96298)])
theorem t58827_ok : checkTreeNode 11 72 9 [2,1,0,7,8,5,0,6,0,4] [] [] t58827 = true := by
  dsimp only [t58827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96295_ok,t96296_ok,t96297_ok,t96298_ok]
  decide +kernel
def t58826 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t58826_ok : checkTreeNode 11 72 9 [2,1,8,7,0,5,0,6,0,4] [] [] t58826 = true := by
  decide +kernel
def t58825 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t58825_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,0,6,0,4] [8] [] t58825 = true := by
  decide +kernel
def t58824 : CertTree := (.branch false t96290 [(3,t96291),(4,t96292),(6,t96293),(8,t96294)])
theorem t58824_ok : checkTreeNode 11 72 9 [2,1,7,0,0,5,0,6,0,4] [] [] t58824 = true := by
  dsimp only [t58824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96290_ok,t96291_ok,t96292_ok,t96293_ok,t96294_ok]
  decide +kernel
def t58823 : CertTree := (.branch false t96286 [(2,t96287),(3,t96288),(4,t96289)])
theorem t58823_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,6,7,8,4] [] [] t58823 = true := by
  dsimp only [t58823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96286_ok,t96287_ok,t96288_ok,t96289_ok]
  decide +kernel
def t58822 : CertTree := (.conflictDup 4 6 6 8)
theorem t58822_ok : checkTreeNode 11 72 9 [2,1,0,0,8,5,6,7,0,4] [] [] t58822 = true := by
  decide +kernel
def t58821 : CertTree := (.branch false t96282 [(2,t96283),(4,t96284),(8,t96285)])
theorem t58821_ok : checkTreeNode 11 72 9 [2,1,0,8,0,5,6,7,0,4] [] [] t58821 = true := by
  dsimp only [t58821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96282_ok,t96283_ok,t96284_ok,t96285_ok]
  decide +kernel
def t58820 : CertTree := (.conflictDup 0 3 5 7)
theorem t58820_ok : checkTreeNode 11 72 9 [2,1,8,0,0,5,6,7,0,4] [] [] t58820 = true := by
  decide +kernel
def t58819 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t58819_ok : checkTreeNode 11 72 9 [2,1,0,0,0,5,6,7,0,4] [8] [] t58819 = true := by
  decide +kernel
def t58818 : CertTree := (.conflictDup 4 6 8 10)
theorem t58818_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,6,0,8,4] [] [] t58818 = true := by
  decide +kernel
def t58817 : CertTree := (.branch false t96278 [(2,t96279),(3,t96280),(8,t96281)])
theorem t58817_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,6,8,0,4] [] [] t58817 = true := by
  dsimp only [t58817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96278_ok,t96279_ok,t96280_ok,t96281_ok]
  decide +kernel
def t58816 : CertTree := (.branch false t96274 [(2,t96275),(7,t96276),(8,t96277)])
theorem t58816_ok : checkTreeNode 11 72 9 [2,1,0,8,7,5,6,0,0,4] [] [] t58816 = true := by
  dsimp only [t58816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96274_ok,t96275_ok,t96276_ok,t96277_ok]
  decide +kernel
def t58815 : CertTree := (.conflictDup 0 3 5 7)
theorem t58815_ok : checkTreeNode 11 72 9 [2,1,8,0,7,5,6,0,0,4] [] [] t58815 = true := by
  decide +kernel
def t58814 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t58814_ok : checkTreeNode 11 72 9 [2,1,0,0,7,5,6,0,0,4] [8] [] t58814 = true := by
  decide +kernel
def t58813 : CertTree := (.branch false t96270 [(2,t96271),(4,t96272),(7,t96273)])
theorem t58813_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,6,0,8,4] [] [] t58813 = true := by
  dsimp only [t58813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96270_ok,t96271_ok,t96272_ok,t96273_ok]
  decide +kernel
def t58812 : CertTree := (.branch false t96266 [(2,t96267),(4,t96268),(8,t96269)])
theorem t58812_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,6,8,0,4] [] [] t58812 = true := by
  dsimp only [t58812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96266_ok,t96267_ok,t96268_ok,t96269_ok]
  decide +kernel
def t58811 : CertTree := (.branch false t96262 [(2,t96263),(7,t96264),(8,t96265)])
theorem t58811_ok : checkTreeNode 11 72 9 [2,1,0,7,8,5,6,0,0,4] [] [] t58811 = true := by
  dsimp only [t58811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96262_ok,t96263_ok,t96264_ok,t96265_ok]
  decide +kernel
def t58810 : CertTree := (.conflictDup 0 3 5 7)
theorem t58810_ok : checkTreeNode 11 72 9 [2,1,8,7,0,5,6,0,0,4] [] [] t58810 = true := by
  decide +kernel
def t58809 : CertTree := (.dual 6 [(1,p 0xaaa4a0e21061e394824418820c2)] [])
theorem t58809_ok : checkTreeNode 11 72 9 [2,1,0,7,0,5,6,0,0,4] [8] [] t58809 = true := by
  decide +kernel
def t30005 : CertTree := (.branch false t58860 [(2,t58861),(3,t58862),(4,t58863),(6,t58864)])
theorem t30005_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,0,7,6,4] [] [] t30005 = true := by
  dsimp only [t30005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58860_ok,t58861_ok,t58862_ok,t58863_ok,t58864_ok]
  decide +kernel
def t30004 : CertTree := (.branch false t58855 [(2,t58856),(3,t58857),(4,t58858),(7,t58859)])
theorem t30004_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,7,0,6,4] [] [] t30004 = true := by
  dsimp only [t30004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58855_ok,t58856_ok,t58857_ok,t58858_ok,t58859_ok]
  decide +kernel
def t30003 : CertTree := (.branch false t58850 [(2,t58851),(3,t58852),(6,t58853),(7,t58854)])
theorem t30003_ok : checkTreeNode 11 72 8 [2,1,0,0,7,5,0,0,6,4] [] [] t30003 = true := by
  dsimp only [t30003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58850_ok,t58851_ok,t58852_ok,t58853_ok,t58854_ok]
  decide +kernel
def t30002 : CertTree := (.branch false t58845 [(2,t58846),(4,t58847),(6,t58848),(7,t58849)])
theorem t30002_ok : checkTreeNode 11 72 8 [2,1,0,7,0,5,0,0,6,4] [] [] t30002 = true := by
  dsimp only [t30002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58845_ok,t58846_ok,t58847_ok,t58848_ok,t58849_ok]
  decide +kernel
def t30001 : CertTree := (.conflictDup 0 3 8 10)
theorem t30001_ok : checkTreeNode 11 72 8 [2,1,7,0,0,5,0,0,6,4] [] [] t30001 = true := by
  decide +kernel
def t30000 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t30000_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,0,0,6,4] [7] [] t30000 = true := by
  decide +kernel
def t29999 : CertTree := (.branch false t58840 [(2,t58841),(3,t58842),(4,t58843),(6,t58844)])
theorem t29999_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,0,6,7,4] [] [] t29999 = true := by
  dsimp only [t29999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58840_ok,t58841_ok,t58842_ok,t58843_ok,t58844_ok]
  decide +kernel
def t29998 : CertTree := (.branch false t58835 [(2,t58836),(3,t58837),(4,t58838),(8,t58839)])
theorem t29998_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,7,6,0,4] [] [] t29998 = true := by
  dsimp only [t29998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58835_ok,t58836_ok,t58837_ok,t58838_ok,t58839_ok]
  decide +kernel
def t29997 : CertTree := (.branch false t58830 [(2,t58831),(3,t58832),(6,t58833),(8,t58834)])
theorem t29997_ok : checkTreeNode 11 72 8 [2,1,0,0,7,5,0,6,0,4] [] [] t29997 = true := by
  dsimp only [t29997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58830_ok,t58831_ok,t58832_ok,t58833_ok,t58834_ok]
  decide +kernel
def t29996 : CertTree := (.branch false t58825 [(2,t58826),(4,t58827),(6,t58828),(8,t58829)])
theorem t29996_ok : checkTreeNode 11 72 8 [2,1,0,7,0,5,0,6,0,4] [] [] t29996 = true := by
  dsimp only [t29996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58825_ok,t58826_ok,t58827_ok,t58828_ok,t58829_ok]
  decide +kernel
def t29995 : CertTree := (.advance 1 3 t58824)
theorem t29995_ok : checkTreeNode 11 72 8 [2,1,7,0,0,5,0,6,0,4] [] [] t29995 = true := by
  dsimp only [t29995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58824_ok]
  decide +kernel
def t29994 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t29994_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,0,6,0,4] [7] [] t29994 = true := by
  decide +kernel
def t29993 : CertTree := (.conflictDup 5 7 8 10)
theorem t29993_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,6,0,7,4] [] [] t29993 = true := by
  decide +kernel
def t29992 : CertTree := (.branch false t58819 [(2,t58820),(3,t58821),(4,t58822),(8,t58823)])
theorem t29992_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,6,7,0,4] [] [] t29992 = true := by
  dsimp only [t29992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58819_ok,t58820_ok,t58821_ok,t58822_ok,t58823_ok]
  decide +kernel
def t29991 : CertTree := (.branch false t58814 [(2,t58815),(3,t58816),(7,t58817),(8,t58818)])
theorem t29991_ok : checkTreeNode 11 72 8 [2,1,0,0,7,5,6,0,0,4] [] [] t29991 = true := by
  dsimp only [t29991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58814_ok,t58815_ok,t58816_ok,t58817_ok,t58818_ok]
  decide +kernel
def t29990 : CertTree := (.branch false t58809 [(2,t58810),(4,t58811),(7,t58812),(8,t58813)])
theorem t29990_ok : checkTreeNode 11 72 8 [2,1,0,7,0,5,6,0,0,4] [] [] t29990 = true := by
  dsimp only [t29990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58809_ok,t58810_ok,t58811_ok,t58812_ok,t58813_ok]
  decide +kernel
def t29989 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t29989_ok : checkTreeNode 11 72 8 [2,1,7,0,0,5,6,0,0,4] [] [] t29989 = true := by
  decide +kernel
def t29988 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t29988_ok : checkTreeNode 11 72 8 [2,1,0,0,0,5,6,0,0,4] [7] [] t29988 = true := by
  decide +kernel
def t12362 : CertTree := (.dual 1 [(1,p 0x4c84206962108)] [])
theorem t12362_ok : checkTreeNode 11 72 7 [2,1,6,0,0,0,5,0,0,4] [] [] t12362 = true := by
  decide +kernel
def t12361 : CertTree := (.dual 30 [(1,p 0x2aa94839544f34518828c2),(2,p 0x2aa9483913cd2c418820c2),(2,p 0xa94840f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t12361_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,5,0,0,4] [6] [] t12361 = true := by
  decide +kernel
def t12360 : CertTree := (.branch false t30000 [(2,t30001),(3,t30002),(4,t30003),(6,t30004),(7,t30005)])
theorem t12360_ok : checkTreeNode 11 72 7 [2,1,0,0,0,5,0,0,6,4] [] [] t12360 = true := by
  dsimp only [t12360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30000_ok,t30001_ok,t30002_ok,t30003_ok,t30004_ok,t30005_ok]
  decide +kernel
def t12359 : CertTree := (.branch false t29994 [(2,t29995),(3,t29996),(4,t29997),(6,t29998),(8,t29999)])
theorem t12359_ok : checkTreeNode 11 72 7 [2,1,0,0,0,5,0,6,0,4] [] [] t12359 = true := by
  dsimp only [t12359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29994_ok,t29995_ok,t29996_ok,t29997_ok,t29998_ok,t29999_ok]
  decide +kernel
def t12358 : CertTree := (.branch false t29988 [(2,t29989),(3,t29990),(4,t29991),(7,t29992),(8,t29993)])
theorem t12358_ok : checkTreeNode 11 72 7 [2,1,0,0,0,5,6,0,0,4] [] [] t12358 = true := by
  dsimp only [t12358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29988_ok,t29989_ok,t29990_ok,t29991_ok,t29992_ok,t29993_ok]
  decide +kernel
end Pure11L72
