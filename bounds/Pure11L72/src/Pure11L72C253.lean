import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t143049 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t143049_ok : checkTreeNode 11 72 11 [3,0,1,0,6,2,10,7,4,5] [] [] t143049 = true := by
  decide +kernel
def t143048 : CertTree := (.conflictDup 3 5 7 10)
theorem t143048_ok : checkTreeNode 11 72 11 [3,0,1,10,6,2,0,7,4,5] [] [] t143048 = true := by
  decide +kernel
def t143047 : CertTree := (.conflictDup 1 3 7 9)
theorem t143047_ok : checkTreeNode 11 72 11 [3,10,1,0,6,2,0,7,4,5] [] [] t143047 = true := by
  decide +kernel
def t143046 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143046_ok : checkTreeNode 11 72 11 [3,0,1,0,6,2,0,7,4,5] [10] [] t143046 = true := by
  decide +kernel
def t103605 : CertTree := (.branch false t143046 [(1,t143047),(3,t143048),(6,t143049)])
theorem t103605_ok : checkTreeNode 11 72 10 [3,0,1,0,6,2,0,7,4,5] [] [] t103605 = true := by
  dsimp only [t103605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143046_ok,t143047_ok,t143048_ok,t143049_ok]
  decide +kernel
def t103604 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t103604_ok : checkTreeNode 11 72 10 [3,0,1,0,5,2,9,8,4,6] [] [] t103604 = true := by
  decide +kernel
def t103603 : CertTree := (.conflictDup 2 4 8 10)
theorem t103603_ok : checkTreeNode 11 72 10 [3,0,1,9,5,2,0,8,4,6] [] [] t103603 = true := by
  decide +kernel
def t103602 : CertTree := (.conflictDup 1 3 8 10)
theorem t103602_ok : checkTreeNode 11 72 10 [3,9,1,0,5,2,0,8,4,6] [] [] t103602 = true := by
  decide +kernel
def t103601 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103601_ok : checkTreeNode 11 72 10 [3,0,1,0,5,2,0,8,4,6] [9] [] t103601 = true := by
  decide +kernel
def t103600 : CertTree := (.conflictDup 5 7 7 9)
theorem t103600_ok : checkTreeNode 11 72 10 [3,0,1,0,6,2,9,4,7,5] [] [] t103600 = true := by
  decide +kernel
def t103599 : CertTree := (.conflictDup 2 5 7 10)
theorem t103599_ok : checkTreeNode 11 72 10 [3,0,1,9,6,2,0,4,7,5] [] [] t103599 = true := by
  decide +kernel
def t103598 : CertTree := (.conflictDup 0 2 8 10)
theorem t103598_ok : checkTreeNode 11 72 10 [3,9,1,0,6,2,0,4,7,5] [] [] t103598 = true := by
  decide +kernel
def t103597 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103597_ok : checkTreeNode 11 72 10 [3,0,1,0,6,2,0,4,7,5] [9] [] t103597 = true := by
  decide +kernel
def t64483 : CertTree := (.advance 8 10 t103605)
theorem t64483_ok : checkTreeNode 11 72 9 [3,0,1,0,6,2,0,7,4,5] [] [] t64483 = true := by
  dsimp only [t64483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103605_ok]
  decide +kernel
def t64482 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t64482_ok : checkTreeNode 11 72 9 [3,0,1,0,0,2,5,8,4,6] [] [] t64482 = true := by
  decide +kernel
def t64481 : CertTree := (.conflictDup 4 6 8 10)
theorem t64481_ok : checkTreeNode 11 72 9 [3,0,1,0,8,2,5,0,4,6] [] [] t64481 = true := by
  decide +kernel
def t64480 : CertTree := (.dual 100 [(4,p 0x2a520e29061e39481ca3122082),(4,p 0x2a520e25061e39481ca3122082),(4,p 0x2a520e25061e314818a3122082),(7,p 0xe1882)] [])
theorem t64480_ok : checkTreeNode 11 72 9 [3,0,1,8,0,2,5,0,4,6] [] [] t64480 = true := by
  decide +kernel
def t64479 : CertTree := (.dual 10000 [(3333,p 0x4c841c6922106),(3334,p 0x162108)] [])
theorem t64479_ok : checkTreeNode 11 72 9 [3,8,1,0,0,2,5,0,4,6] [] [] t64479 = true := by
  decide +kernel
def t64478 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t64478_ok : checkTreeNode 11 72 9 [3,0,1,0,0,2,5,0,4,6] [8] [] t64478 = true := by
  decide +kernel
def t64477 : CertTree := (.branch false t103601 [(1,t103602),(3,t103603),(6,t103604)])
theorem t64477_ok : checkTreeNode 11 72 9 [3,0,1,0,5,2,0,8,4,6] [] [] t64477 = true := by
  dsimp only [t64477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103601_ok,t103602_ok,t103603_ok,t103604_ok]
  decide +kernel
def t64476 : CertTree := (.conflictDup 5 7 8 10)
theorem t64476_ok : checkTreeNode 11 72 9 [3,0,1,0,5,2,8,0,4,6] [] [] t64476 = true := by
  decide +kernel
def t64475 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t64475_ok : checkTreeNode 11 72 9 [3,0,1,8,5,2,0,0,4,6] [] [] t64475 = true := by
  decide +kernel
def t64474 : CertTree := (.dual 2 [(1,p 0x4cf1ce6122106)] [])
theorem t64474_ok : checkTreeNode 11 72 9 [3,8,1,0,5,2,0,0,4,6] [] [] t64474 = true := by
  decide +kernel
def t64473 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64473_ok : checkTreeNode 11 72 9 [3,0,1,0,5,2,0,0,4,6] [8] [] t64473 = true := by
  decide +kernel
def t64472 : CertTree := (.conflictDup 5 7 7 9)
theorem t64472_ok : checkTreeNode 11 72 9 [3,0,1,0,7,2,8,4,6,5] [] [] t64472 = true := by
  decide +kernel
def t64471 : CertTree := (.conflictDup 3 5 7 10)
theorem t64471_ok : checkTreeNode 11 72 9 [3,0,1,8,7,2,0,4,6,5] [] [] t64471 = true := by
  decide +kernel
def t64470 : CertTree := (.conflictDup 0 2 8 10)
theorem t64470_ok : checkTreeNode 11 72 9 [3,8,1,0,7,2,0,4,6,5] [] [] t64470 = true := by
  decide +kernel
def t64469 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64469_ok : checkTreeNode 11 72 9 [3,0,1,0,7,2,0,4,6,5] [8] [] t64469 = true := by
  decide +kernel
def t64468 : CertTree := (.branch false t103597 [(1,t103598),(3,t103599),(6,t103600)])
theorem t64468_ok : checkTreeNode 11 72 9 [3,0,1,0,6,2,0,4,7,5] [] [] t64468 = true := by
  dsimp only [t64468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103597_ok,t103598_ok,t103599_ok,t103600_ok]
  decide +kernel
def t64467 : CertTree := (.dual 8 [(1,p 0x88e730d24420c2104),(1,p 0x78e730d24420c2104),(1,p 0xf1ce61a2108),(1,p 0x1ce71a2108)] [])
theorem t64467_ok : checkTreeNode 11 72 9 [3,6,1,0,0,2,0,4,8,5] [] [] t64467 = true := by
  decide +kernel
def t64466 : CertTree := (.conflictDup 0 3 5 7)
theorem t64466_ok : checkTreeNode 11 72 9 [3,6,1,0,0,2,8,4,0,5] [] [] t64466 = true := by
  decide +kernel
def t64465 : CertTree := (.conflictDup 0 3 4 6)
theorem t64465_ok : checkTreeNode 11 72 9 [3,6,1,0,8,2,0,4,0,5] [] [] t64465 = true := by
  decide +kernel
def t64464 : CertTree := (.conflictDup 0 2 2 4)
theorem t64464_ok : checkTreeNode 11 72 9 [3,6,1,8,0,2,0,4,0,5] [] [] t64464 = true := by
  decide +kernel
def t64463 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t64463_ok : checkTreeNode 11 72 9 [3,6,1,0,0,2,0,4,0,5] [8] [] t64463 = true := by
  decide +kernel
def t33514 : CertTree := (.conflictDup 5 7 8 10)
theorem t33514_ok : checkTreeNode 11 72 8 [3,0,1,0,0,2,7,6,4,5] [] [] t33514 = true := by
  decide +kernel
def t33513 : CertTree := (.conflictDup 4 6 8 10)
theorem t33513_ok : checkTreeNode 11 72 8 [3,0,1,0,7,2,0,6,4,5] [] [] t33513 = true := by
  decide +kernel
def t33512 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t33512_ok : checkTreeNode 11 72 8 [3,0,1,7,0,2,0,6,4,5] [] [] t33512 = true := by
  decide +kernel
def t33511 : CertTree := (.conflictDup 0 2 7 9)
theorem t33511_ok : checkTreeNode 11 72 8 [3,7,1,0,0,2,0,6,4,5] [] [] t33511 = true := by
  decide +kernel
def t33510 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33510_ok : checkTreeNode 11 72 8 [3,0,1,0,0,2,0,6,4,5] [7] [] t33510 = true := by
  decide +kernel
def t33509 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t33509_ok : checkTreeNode 11 72 8 [3,0,1,0,0,2,6,7,4,5] [] [] t33509 = true := by
  decide +kernel
def t33508 : CertTree := (.conflictDup 4 6 8 10)
theorem t33508_ok : checkTreeNode 11 72 8 [3,0,1,0,7,2,6,0,4,5] [] [] t33508 = true := by
  decide +kernel
def t33507 : CertTree := (.conflictDup 2 4 5 7)
theorem t33507_ok : checkTreeNode 11 72 8 [3,0,1,7,0,2,6,0,4,5] [] [] t33507 = true := by
  decide +kernel
def t33506 : CertTree := (.conflictDup 1 3 5 7)
theorem t33506_ok : checkTreeNode 11 72 8 [3,7,1,0,0,2,6,0,4,5] [] [] t33506 = true := by
  decide +kernel
def t33505 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t33505_ok : checkTreeNode 11 72 8 [3,0,1,0,0,2,6,0,4,5] [7] [] t33505 = true := by
  decide +kernel
def t33504 : CertTree := (.advance 4 6 t64483)
theorem t33504_ok : checkTreeNode 11 72 8 [3,0,1,0,6,2,0,7,4,5] [] [] t33504 = true := by
  dsimp only [t33504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64483_ok]
  decide +kernel
def t33503 : CertTree := (.conflictDup 5 7 8 10)
theorem t33503_ok : checkTreeNode 11 72 8 [3,0,1,0,6,2,7,0,4,5] [] [] t33503 = true := by
  decide +kernel
def t33502 : CertTree := (.conflictDup 2 4 4 6)
theorem t33502_ok : checkTreeNode 11 72 8 [3,0,1,7,6,2,0,0,4,5] [] [] t33502 = true := by
  decide +kernel
def t33501 : CertTree := (.conflictDup 1 3 4 6)
theorem t33501_ok : checkTreeNode 11 72 8 [3,7,1,0,6,2,0,0,4,5] [] [] t33501 = true := by
  decide +kernel
def t33500 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t33500_ok : checkTreeNode 11 72 8 [3,0,1,0,6,2,0,0,4,5] [7] [] t33500 = true := by
  decide +kernel
def t33499 : CertTree := (.conflictDup 5 7 7 9)
theorem t33499_ok : checkTreeNode 11 72 8 [3,0,1,0,0,2,7,5,4,6] [] [] t33499 = true := by
  decide +kernel
def t33498 : CertTree := (.conflictDup 4 6 7 9)
theorem t33498_ok : checkTreeNode 11 72 8 [3,0,1,0,7,2,0,5,4,6] [] [] t33498 = true := by
  decide +kernel
def t33497 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t33497_ok : checkTreeNode 11 72 8 [3,0,1,7,0,2,0,5,4,6] [] [] t33497 = true := by
  decide +kernel
def t33496 : CertTree := (.conflictDup 0 2 8 10)
theorem t33496_ok : checkTreeNode 11 72 8 [3,7,1,0,0,2,0,5,4,6] [] [] t33496 = true := by
  decide +kernel
def t33495 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33495_ok : checkTreeNode 11 72 8 [3,0,1,0,0,2,0,5,4,6] [7] [] t33495 = true := by
  decide +kernel
def t33494 : CertTree := (.branch false t64478 [(1,t64479),(3,t64480),(4,t64481),(7,t64482)])
theorem t33494_ok : checkTreeNode 11 72 8 [3,0,1,0,0,2,5,0,4,6] [] [] t33494 = true := by
  dsimp only [t33494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64478_ok,t64479_ok,t64480_ok,t64481_ok,t64482_ok]
  decide +kernel
def t33493 : CertTree := (.branch false t64473 [(1,t64474),(3,t64475),(6,t64476),(7,t64477)])
theorem t33493_ok : checkTreeNode 11 72 8 [3,0,1,0,5,2,0,0,4,6] [] [] t33493 = true := by
  dsimp only [t33493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64473_ok,t64474_ok,t64475_ok,t64476_ok,t64477_ok]
  decide +kernel
def t33492 : CertTree := (.conflictDup 6 8 8 10)
theorem t33492_ok : checkTreeNode 11 72 8 [3,0,1,0,0,2,7,4,6,5] [] [] t33492 = true := by
  decide +kernel
def t33491 : CertTree := (.branch false t64469 [(1,t64470),(3,t64471),(6,t64472)])
theorem t33491_ok : checkTreeNode 11 72 8 [3,0,1,0,7,2,0,4,6,5] [] [] t33491 = true := by
  dsimp only [t33491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64469_ok,t64470_ok,t64471_ok,t64472_ok]
  decide +kernel
def t33490 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t33490_ok : checkTreeNode 11 72 8 [3,0,1,7,0,2,0,4,6,5] [] [] t33490 = true := by
  decide +kernel
def t33489 : CertTree := (.conflictDup 0 3 8 10)
theorem t33489_ok : checkTreeNode 11 72 8 [3,7,1,0,0,2,0,4,6,5] [] [] t33489 = true := by
  decide +kernel
def t33488 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33488_ok : checkTreeNode 11 72 8 [3,0,1,0,0,2,0,4,6,5] [7] [] t33488 = true := by
  decide +kernel
def t33487 : CertTree := (.advance 4 6 t64468)
theorem t33487_ok : checkTreeNode 11 72 8 [3,0,1,0,6,2,0,4,7,5] [] [] t33487 = true := by
  dsimp only [t33487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64468_ok]
  decide +kernel
def t33486 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t33486_ok : checkTreeNode 11 72 8 [3,0,1,0,6,2,7,4,0,5] [] [] t33486 = true := by
  decide +kernel
def t33485 : CertTree := (.conflictDup 2 4 4 6)
theorem t33485_ok : checkTreeNode 11 72 8 [3,0,1,7,6,2,0,4,0,5] [] [] t33485 = true := by
  decide +kernel
def t33484 : CertTree := (.conflictDup 1 3 4 6)
theorem t33484_ok : checkTreeNode 11 72 8 [3,7,1,0,6,2,0,4,0,5] [] [] t33484 = true := by
  decide +kernel
def t33483 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33483_ok : checkTreeNode 11 72 8 [3,0,1,0,6,2,0,4,0,5] [7] [] t33483 = true := by
  decide +kernel
def t33482 : CertTree := (.branch false t64463 [(3,t64464),(4,t64465),(6,t64466),(8,t64467)])
theorem t33482_ok : checkTreeNode 11 72 8 [3,6,1,0,0,2,0,4,0,5] [] [] t33482 = true := by
  dsimp only [t33482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64463_ok,t64464_ok,t64465_ok,t64466_ok,t64467_ok]
  decide +kernel
def t33481 : CertTree := (.conflictDup 6 8 8 10)
theorem t33481_ok : checkTreeNode 11 72 8 [3,0,1,0,0,2,7,4,5,6] [] [] t33481 = true := by
  decide +kernel
def t33480 : CertTree := (.conflictDup 4 6 7 9)
theorem t33480_ok : checkTreeNode 11 72 8 [3,0,1,0,7,2,0,4,5,6] [] [] t33480 = true := by
  decide +kernel
def t33479 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t33479_ok : checkTreeNode 11 72 8 [3,0,1,7,0,2,0,4,5,6] [] [] t33479 = true := by
  decide +kernel
def t33478 : CertTree := (.conflictDup 0 3 8 10)
theorem t33478_ok : checkTreeNode 11 72 8 [3,7,1,0,0,2,0,4,5,6] [] [] t33478 = true := by
  decide +kernel
def t33477 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33477_ok : checkTreeNode 11 72 8 [3,0,1,0,0,2,0,4,5,6] [7] [] t33477 = true := by
  decide +kernel
def t14598 : CertTree := (.branch false t33510 [(1,t33511),(3,t33512),(4,t33513),(6,t33514)])
theorem t14598_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,0,6,4,5] [] [] t14598 = true := by
  dsimp only [t14598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33510_ok,t33511_ok,t33512_ok,t33513_ok,t33514_ok]
  decide +kernel
def t14597 : CertTree := (.branch false t33505 [(1,t33506),(3,t33507),(4,t33508),(7,t33509)])
theorem t14597_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,6,0,4,5] [] [] t14597 = true := by
  dsimp only [t14597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33505_ok,t33506_ok,t33507_ok,t33508_ok,t33509_ok]
  decide +kernel
def t14596 : CertTree := (.branch false t33500 [(1,t33501),(3,t33502),(6,t33503),(7,t33504)])
theorem t14596_ok : checkTreeNode 11 72 7 [3,0,1,0,6,2,0,0,4,5] [] [] t14596 = true := by
  dsimp only [t14596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33500_ok,t33501_ok,t33502_ok,t33503_ok,t33504_ok]
  decide +kernel
def t14595 : CertTree := (.dual 10002 [(1333,p 0x55324e61e314818a3122082),(334,p 0x99e39cc18a5122082)] [])
theorem t14595_ok : checkTreeNode 11 72 7 [3,0,1,6,0,2,0,0,4,5] [] [] t14595 = true := by
  decide +kernel
def t14594 : CertTree := (.conflictDup 0 2 8 10)
theorem t14594_ok : checkTreeNode 11 72 7 [3,6,1,0,0,2,0,0,4,5] [] [] t14594 = true := by
  decide +kernel
def t14593 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14593_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,0,0,4,5] [6] [] t14593 = true := by
  decide +kernel
def t14592 : CertTree := (.branch false t33495 [(1,t33496),(3,t33497),(4,t33498),(6,t33499)])
theorem t14592_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,0,5,4,6] [] [] t14592 = true := by
  dsimp only [t14592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33495_ok,t33496_ok,t33497_ok,t33498_ok,t33499_ok]
  decide +kernel
def t14591 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14591_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,6,5,4,0] [] [] t14591 = true := by
  decide +kernel
def t14590 : CertTree := (.dual 10 [(1,p 0x15294914a41524e610728d1883122082),(1,p 0x2a529229480e738910830e1882),(3,p 0x5294)] [])
theorem t14590_ok : checkTreeNode 11 72 7 [3,0,1,0,6,2,0,5,4,0] [] [] t14590 = true := by
  decide +kernel
def t14589 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t14589_ok : checkTreeNode 11 72 7 [3,0,1,6,0,2,0,5,4,0] [] [] t14589 = true := by
  decide +kernel
def t14588 : CertTree := (.conflictDup 0 2 7 9)
theorem t14588_ok : checkTreeNode 11 72 7 [3,6,1,0,0,2,0,5,4,0] [] [] t14588 = true := by
  decide +kernel
def t14587 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t14587_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,0,5,4,0] [6] [] t14587 = true := by
  decide +kernel
def t14586 : CertTree := (.advance 5 7 t33494)
theorem t14586_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,5,0,4,6] [] [] t14586 = true := by
  dsimp only [t14586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33494_ok]
  decide +kernel
def t14585 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14585_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,5,6,4,0] [] [] t14585 = true := by
  decide +kernel
def t14584 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t14584_ok : checkTreeNode 11 72 7 [3,0,1,0,6,2,5,0,4,0] [] [] t14584 = true := by
  decide +kernel
def t14583 : CertTree := (.conflictDup 2 4 5 7)
theorem t14583_ok : checkTreeNode 11 72 7 [3,0,1,6,0,2,5,0,4,0] [] [] t14583 = true := by
  decide +kernel
def t14582 : CertTree := (.conflictDup 1 3 5 7)
theorem t14582_ok : checkTreeNode 11 72 7 [3,6,1,0,0,2,5,0,4,0] [] [] t14582 = true := by
  decide +kernel
def t14581 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14581_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,5,0,4,0] [6] [] t14581 = true := by
  decide +kernel
def t14580 : CertTree := (.advance 4 6 t33493)
theorem t14580_ok : checkTreeNode 11 72 7 [3,0,1,0,5,2,0,0,4,6] [] [] t14580 = true := by
  dsimp only [t14580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33493_ok]
  decide +kernel
def t14579 : CertTree := (.dual 10 [(1,p 0x15294914a41524e610728d1883122082),(1,p 0x2a529229480e738910830e1882),(3,p 0x5294)] [])
theorem t14579_ok : checkTreeNode 11 72 7 [3,0,1,0,5,2,0,6,4,0] [] [] t14579 = true := by
  decide +kernel
def t14578 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t14578_ok : checkTreeNode 11 72 7 [3,0,1,0,5,2,6,0,4,0] [] [] t14578 = true := by
  decide +kernel
def t14577 : CertTree := (.conflictDup 2 4 4 6)
theorem t14577_ok : checkTreeNode 11 72 7 [3,0,1,6,5,2,0,0,4,0] [] [] t14577 = true := by
  decide +kernel
def t14576 : CertTree := (.conflictDup 1 3 4 6)
theorem t14576_ok : checkTreeNode 11 72 7 [3,6,1,0,5,2,0,0,4,0] [] [] t14576 = true := by
  decide +kernel
def t14575 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t14575_ok : checkTreeNode 11 72 7 [3,0,1,0,5,2,0,0,4,0] [6] [] t14575 = true := by
  decide +kernel
def t14574 : CertTree := (.branch false t33488 [(1,t33489),(3,t33490),(4,t33491),(6,t33492)])
theorem t14574_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,0,4,6,5] [] [] t14574 = true := by
  dsimp only [t14574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33488_ok,t33489_ok,t33490_ok,t33491_ok,t33492_ok]
  decide +kernel
def t14573 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14573_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,6,4,0,5] [] [] t14573 = true := by
  decide +kernel
def t14572 : CertTree := (.branch false t33483 [(1,t33484),(3,t33485),(6,t33486),(8,t33487)])
theorem t14572_ok : checkTreeNode 11 72 7 [3,0,1,0,6,2,0,4,0,5] [] [] t14572 = true := by
  dsimp only [t14572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33483_ok,t33484_ok,t33485_ok,t33486_ok,t33487_ok]
  decide +kernel
def t14571 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t14571_ok : checkTreeNode 11 72 7 [3,0,1,6,0,2,0,4,0,5] [] [] t14571 = true := by
  decide +kernel
def t14570 : CertTree := (.advance 1 3 t33482)
theorem t14570_ok : checkTreeNode 11 72 7 [3,6,1,0,0,2,0,4,0,5] [] [] t14570 = true := by
  dsimp only [t14570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33482_ok]
  decide +kernel
def t14569 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t14569_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,0,4,0,5] [6] [] t14569 = true := by
  decide +kernel
def t14568 : CertTree := (.branch false t33477 [(1,t33478),(3,t33479),(4,t33480),(6,t33481)])
theorem t14568_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,0,4,5,6] [] [] t14568 = true := by
  dsimp only [t14568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33477_ok,t33478_ok,t33479_ok,t33480_ok,t33481_ok]
  decide +kernel
def t14567 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t14567_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,6,4,5,0] [] [] t14567 = true := by
  decide +kernel
def t14566 : CertTree := (.dual 10 [(1,p 0x15294914a41524e610728d1883122082),(1,p 0x2a529229480e738910830e1882),(3,p 0x5294)] [])
theorem t14566_ok : checkTreeNode 11 72 7 [3,0,1,0,6,2,0,4,5,0] [] [] t14566 = true := by
  decide +kernel
def t14565 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t14565_ok : checkTreeNode 11 72 7 [3,0,1,6,0,2,0,4,5,0] [] [] t14565 = true := by
  decide +kernel
def t14564 : CertTree := (.conflictDup 0 2 7 9)
theorem t14564_ok : checkTreeNode 11 72 7 [3,6,1,0,0,2,0,4,5,0] [] [] t14564 = true := by
  decide +kernel
def t14563 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t14563_ok : checkTreeNode 11 72 7 [3,0,1,0,0,2,0,4,5,0] [6] [] t14563 = true := by
  decide +kernel
def t4836 : CertTree := (.branch false t14593 [(1,t14594),(3,t14595),(4,t14596),(6,t14597),(7,t14598)])
theorem t4836_ok : checkTreeNode 11 72 6 [3,0,1,0,0,2,0,0,4,5] [] [] t4836 = true := by
  dsimp only [t4836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14593_ok,t14594_ok,t14595_ok,t14596_ok,t14597_ok,t14598_ok]
  decide +kernel
def t4835 : CertTree := (.branch false t14587 [(1,t14588),(3,t14589),(4,t14590),(6,t14591),(9,t14592)])
theorem t4835_ok : checkTreeNode 11 72 6 [3,0,1,0,0,2,0,5,4,0] [] [] t4835 = true := by
  dsimp only [t4835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14587_ok,t14588_ok,t14589_ok,t14590_ok,t14591_ok,t14592_ok]
  decide +kernel
def t4834 : CertTree := (.branch false t14581 [(1,t14582),(3,t14583),(4,t14584),(7,t14585),(9,t14586)])
theorem t4834_ok : checkTreeNode 11 72 6 [3,0,1,0,0,2,5,0,4,0] [] [] t4834 = true := by
  dsimp only [t4834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14581_ok,t14582_ok,t14583_ok,t14584_ok,t14585_ok,t14586_ok]
  decide +kernel
def t4833 : CertTree := (.branch false t14575 [(1,t14576),(3,t14577),(6,t14578),(7,t14579),(9,t14580)])
theorem t4833_ok : checkTreeNode 11 72 6 [3,0,1,0,5,2,0,0,4,0] [] [] t4833 = true := by
  dsimp only [t4833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14575_ok,t14576_ok,t14577_ok,t14578_ok,t14579_ok,t14580_ok]
  decide +kernel
def t4832 : CertTree := (.dual 10000 [(1207,p 0x2a529255324e61e314818a3122082),(172,p 0x2a529255320e61a314818a3122082),(173,p 0x1529492678e730d14a4122082),(172,p 0x2a529244f1ce60e1882)] [])
theorem t4832_ok : checkTreeNode 11 72 6 [3,0,1,5,0,2,0,0,4,0] [] [] t4832 = true := by
  decide +kernel
def t4831 : CertTree := (.dual 2 [(1,p 0xa94a4933c73986922106)] [])
theorem t4831_ok : checkTreeNode 11 72 6 [3,5,1,0,0,2,0,0,4,0] [] [] t4831 = true := by
  decide +kernel
def t4830 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f1883162882),(2,p 0x54a524aaa41cc3cd1483122082),(2,p 0x1529492a78e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t4830_ok : checkTreeNode 11 72 6 [3,0,1,0,0,2,0,0,4,0] [5] [] t4830 = true := by
  decide +kernel
def t4829 : CertTree := (.branch false t14569 [(1,t14570),(3,t14571),(4,t14572),(6,t14573),(8,t14574)])
theorem t4829_ok : checkTreeNode 11 72 6 [3,0,1,0,0,2,0,4,0,5] [] [] t4829 = true := by
  dsimp only [t4829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14569_ok,t14570_ok,t14571_ok,t14572_ok,t14573_ok,t14574_ok]
  decide +kernel
def t4828 : CertTree := (.branch false t14563 [(1,t14564),(3,t14565),(4,t14566),(6,t14567),(9,t14568)])
theorem t4828_ok : checkTreeNode 11 72 6 [3,0,1,0,0,2,0,4,5,0] [] [] t4828 = true := by
  dsimp only [t4828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14563_ok,t14564_ok,t14565_ok,t14566_ok,t14567_ok,t14568_ok]
  decide +kernel
def t4827 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c4a4c44d1483162882),(185,p 0x2aa94940a49c4a4c44b1483162882),(617,p 0x2aa94940a49c4a4c44b1483122082),(247,p 0x1554a4a0524e44b1483122082),(185,p 0x1554a4a0524e3cb1483122082),(62,p 0x2a4a5214a50e1882)] [])
theorem t4827_ok : checkTreeNode 11 72 6 [3,0,1,0,0,2,5,4,0,0] [] [] t4827 = true := by
  decide +kernel
def t4826 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614728f1c831a3082),(476,p 0x1525290e1082),(1429,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t4826_ok : checkTreeNode 11 72 6 [3,0,1,0,5,2,0,4,0,0] [] [] t4826 = true := by
  decide +kernel
def t4825 : CertTree := (.dual 10002 [(833,p 0x2aa94941524e61a314818a3122082),(834,p 0x2aa94941320e61a314814a3122082)] [])
theorem t4825_ok : checkTreeNode 11 72 6 [3,0,1,5,0,2,0,4,0,0] [] [] t4825 = true := by
  decide +kernel
def t4824 : CertTree := (.dual 10001 [(91,p 0x2aa94941324e62268c41852082902),(1454,p 0x2aa94941120e61a58841842082102),(819,p 0xaaa52504483986922106),(181,p 0xaa64a501ce71a2108),(2728,p 0xa528294a)] [])
theorem t4824_ok : checkTreeNode 11 72 6 [3,5,1,0,0,2,0,4,0,0] [] [] t4824 = true := by
  decide +kernel
def t4823 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f1883162882),(2,p 0x55529282a41cc3cd1483122082),(2,p 0x1554a4a078e730d14840e1882),(1,p 0x1529290e738b10840a1082),(9,p 0x5294)] [])
theorem t4823_ok : checkTreeNode 11 72 6 [3,0,1,0,0,2,0,4,0,0] [5] [] t4823 = true := by
  decide +kernel
def t1230 : CertTree := (.branch false t4830 [(1,t4831),(3,t4832),(4,t4833),(6,t4834),(7,t4835),(9,t4836)])
theorem t1230_ok : checkTreeNode 11 72 5 [3,0,1,0,0,2,0,0,4,0] [] [] t1230 = true := by
  dsimp only [t1230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4830_ok,t4831_ok,t4832_ok,t4833_ok,t4834_ok,t4835_ok,t4836_ok]
  decide +kernel
def t1229 : CertTree := (.branch false t4823 [(1,t4824),(3,t4825),(4,t4826),(6,t4827),(8,t4828),(9,t4829)])
theorem t1229_ok : checkTreeNode 11 72 5 [3,0,1,0,0,2,0,4,0,0] [] [] t1229 = true := by
  dsimp only [t1229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4823_ok,t4824_ok,t4825_ok,t4826_ok,t4827_ok,t4828_ok,t4829_ok]
  decide +kernel
end Pure11L72
