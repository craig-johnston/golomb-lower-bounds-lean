import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229598 : CertTree := (.conflictDup 3 6 6 10)
theorem t229598_ok : checkTreeNode 11 72 17 [4,13,1,11,9,6,16,2,5,3] [] [] t229598 = true := by
  decide +kernel
def t229597 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t229597_ok : checkTreeNode 11 72 17 [4,13,1,11,9,6,0,2,5,3] [16] [] t229597 = true := by
  decide +kernel
def t227987 : CertTree := (.branch false t229597 [(6,t229598)])
theorem t227987_ok : checkTreeNode 11 72 16 [4,13,1,11,9,6,0,2,5,3] [] [] t227987 = true := by
  dsimp only [t227987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229597_ok,t229598_ok]
  decide +kernel
def t224851 : CertTree := (.advance 4 6 t227987)
theorem t224851_ok : checkTreeNode 11 72 15 [4,13,1,11,9,6,0,2,5,3] [] [] t224851 = true := by
  dsimp only [t224851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227987_ok]
  decide +kernel
def t217866 : CertTree := (.conflictDup 3 5 6 9)
theorem t217866_ok : checkTreeNode 11 72 14 [4,0,1,11,9,6,13,2,5,3] [] [] t217866 = true := by
  decide +kernel
def t217865 : CertTree := (.advance 1 3 t224851)
theorem t217865_ok : checkTreeNode 11 72 14 [4,13,1,11,9,6,0,2,5,3] [] [] t217865 = true := by
  dsimp only [t217865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224851_ok]
  decide +kernel
def t217864 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t217864_ok : checkTreeNode 11 72 14 [4,0,1,11,9,6,0,2,5,3] [13] [] t217864 = true := by
  decide +kernel
def t217863 : CertTree := (.conflictDup 4 6 6 8)
theorem t217863_ok : checkTreeNode 11 72 14 [4,0,1,11,6,9,13,2,5,3] [] [] t217863 = true := by
  decide +kernel
def t217862 : CertTree := (.conflictDup 0 2 3 5)
theorem t217862_ok : checkTreeNode 11 72 14 [4,13,1,11,6,9,0,2,5,3] [] [] t217862 = true := by
  decide +kernel
def t217861 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t217861_ok : checkTreeNode 11 72 14 [4,0,1,11,6,9,0,2,5,3] [13] [] t217861 = true := by
  decide +kernel
def t203490 : CertTree := (.branch false t217864 [(1,t217865),(6,t217866)])
theorem t203490_ok : checkTreeNode 11 72 13 [4,0,1,11,9,6,0,2,5,3] [] [] t203490 = true := by
  dsimp only [t203490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217864_ok,t217865_ok,t217866_ok]
  decide +kernel
def t203489 : CertTree := (.branch false t217861 [(1,t217862),(6,t217863)])
theorem t203489_ok : checkTreeNode 11 72 13 [4,0,1,11,6,9,0,2,5,3] [] [] t203489 = true := by
  dsimp only [t203489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217861_ok,t217862_ok,t217863_ok]
  decide +kernel
def t203488 : CertTree := (.conflictDup 4 6 8 10)
theorem t203488_ok : checkTreeNode 11 72 13 [4,5,1,0,8,7,11,2,12,3] [] [] t203488 = true := by
  decide +kernel
def t203487 : CertTree := (.conflictDup 2 4 6 8)
theorem t203487_ok : checkTreeNode 11 72 13 [4,5,1,12,8,7,11,2,0,3] [] [] t203487 = true := by
  decide +kernel
def t203486 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203486_ok : checkTreeNode 11 72 13 [4,5,1,0,8,7,11,2,0,3] [12] [] t203486 = true := by
  decide +kernel
def t203485 : CertTree := (.conflictDup 4 6 8 10)
theorem t203485_ok : checkTreeNode 11 72 13 [4,5,1,0,7,8,11,2,12,3] [] [] t203485 = true := by
  decide +kernel
def t203484 : CertTree := (.conflictDup 2 4 6 8)
theorem t203484_ok : checkTreeNode 11 72 13 [4,5,1,12,7,8,11,2,0,3] [] [] t203484 = true := by
  decide +kernel
def t203483 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203483_ok : checkTreeNode 11 72 13 [4,5,1,0,7,8,11,2,0,3] [12] [] t203483 = true := by
  decide +kernel
def t203482 : CertTree := (.dual 2 [(1,p 0x122106)] [])
theorem t203482_ok : checkTreeNode 11 72 13 [3,5,1,0,7,10,11,2,12,4] [] [] t203482 = true := by
  decide +kernel
def t203481 : CertTree := (.conflictDup 2 4 6 8)
theorem t203481_ok : checkTreeNode 11 72 13 [3,5,1,12,7,10,11,2,0,4] [] [] t203481 = true := by
  decide +kernel
def t203480 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203480_ok : checkTreeNode 11 72 13 [3,5,1,0,7,10,11,2,0,4] [12] [] t203480 = true := by
  decide +kernel
def t177470 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t177470_ok : checkTreeNode 11 72 12 [4,0,1,0,9,6,11,2,5,3] [] [] t177470 = true := by
  decide +kernel
def t177469 : CertTree := (.advance 2 4 t203490)
theorem t177469_ok : checkTreeNode 11 72 12 [4,0,1,11,9,6,0,2,5,3] [] [] t177469 = true := by
  dsimp only [t177469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203490_ok]
  decide +kernel
def t177468 : CertTree := (.conflictDup 0 2 4 6)
theorem t177468_ok : checkTreeNode 11 72 12 [4,11,1,0,9,6,0,2,5,3] [] [] t177468 = true := by
  decide +kernel
def t177467 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t177467_ok : checkTreeNode 11 72 12 [4,0,1,0,9,6,0,2,5,3] [11] [] t177467 = true := by
  decide +kernel
def t177466 : CertTree := (.dual 10 [(2,p 0xd14830e1882),(1,p 0xa1082)] [])
theorem t177466_ok : checkTreeNode 11 72 12 [4,0,1,0,6,9,11,2,5,3] [] [] t177466 = true := by
  decide +kernel
def t177465 : CertTree := (.advance 2 4 t203489)
theorem t177465_ok : checkTreeNode 11 72 12 [4,0,1,11,6,9,0,2,5,3] [] [] t177465 = true := by
  dsimp only [t177465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203489_ok]
  decide +kernel
def t177464 : CertTree := (.conflictDup 0 2 4 6)
theorem t177464_ok : checkTreeNode 11 72 12 [4,11,1,0,6,9,0,2,5,3] [] [] t177464 = true := by
  decide +kernel
def t177463 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t177463_ok : checkTreeNode 11 72 12 [4,0,1,0,6,9,0,2,5,3] [11] [] t177463 = true := by
  decide +kernel
def t177462 : CertTree := (.dual 2 [(1,p 0x20e7122106)] [])
theorem t177462_ok : checkTreeNode 11 72 12 [4,5,1,0,8,7,0,2,11,3] [] [] t177462 = true := by
  decide +kernel
def t177461 : CertTree := (.branch false t203486 [(3,t203487),(8,t203488)])
theorem t177461_ok : checkTreeNode 11 72 12 [4,5,1,0,8,7,11,2,0,3] [] [] t177461 = true := by
  dsimp only [t177461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203486_ok,t203487_ok,t203488_ok]
  decide +kernel
def t177460 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t177460_ok : checkTreeNode 11 72 12 [4,5,1,11,8,7,0,2,0,3] [] [] t177460 = true := by
  decide +kernel
def t177459 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177459_ok : checkTreeNode 11 72 12 [4,5,1,0,8,7,0,2,0,3] [11] [] t177459 = true := by
  decide +kernel
def t177458 : CertTree := (.dual 2 [(1,p 0x20e7122106)] [])
theorem t177458_ok : checkTreeNode 11 72 12 [4,5,1,0,7,8,0,2,11,3] [] [] t177458 = true := by
  decide +kernel
def t177457 : CertTree := (.branch false t203483 [(3,t203484),(8,t203485)])
theorem t177457_ok : checkTreeNode 11 72 12 [4,5,1,0,7,8,11,2,0,3] [] [] t177457 = true := by
  dsimp only [t177457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203483_ok,t203484_ok,t203485_ok]
  decide +kernel
def t177456 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t177456_ok : checkTreeNode 11 72 12 [4,5,1,11,7,8,0,2,0,3] [] [] t177456 = true := by
  decide +kernel
def t177455 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177455_ok : checkTreeNode 11 72 12 [4,5,1,0,7,8,0,2,0,3] [11] [] t177455 = true := by
  decide +kernel
def t177454 : CertTree := (.conflictDup 4 6 7 9)
theorem t177454_ok : checkTreeNode 11 72 12 [3,6,1,0,8,5,0,2,11,4] [] [] t177454 = true := by
  decide +kernel
def t177453 : CertTree := (.conflictDup 4 6 6 8)
theorem t177453_ok : checkTreeNode 11 72 12 [3,6,1,0,8,5,11,2,0,4] [] [] t177453 = true := by
  decide +kernel
def t177452 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t177452_ok : checkTreeNode 11 72 12 [3,6,1,11,8,5,0,2,0,4] [] [] t177452 = true := by
  decide +kernel
def t177451 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177451_ok : checkTreeNode 11 72 12 [3,6,1,0,8,5,0,2,0,4] [11] [] t177451 = true := by
  decide +kernel
def t177450 : CertTree := (.conflictDup 4 6 7 9)
theorem t177450_ok : checkTreeNode 11 72 12 [3,6,1,0,5,8,0,2,11,4] [] [] t177450 = true := by
  decide +kernel
def t177449 : CertTree := (.conflictDup 4 6 6 8)
theorem t177449_ok : checkTreeNode 11 72 12 [3,6,1,0,5,8,11,2,0,4] [] [] t177449 = true := by
  decide +kernel
def t177448 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t177448_ok : checkTreeNode 11 72 12 [3,6,1,11,5,8,0,2,0,4] [] [] t177448 = true := by
  decide +kernel
def t177447 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177447_ok : checkTreeNode 11 72 12 [3,6,1,0,5,8,0,2,0,4] [11] [] t177447 = true := by
  decide +kernel
def t177446 : CertTree := (.conflictDup 4 6 7 10)
theorem t177446_ok : checkTreeNode 11 72 12 [3,5,1,0,7,10,0,2,11,4] [] [] t177446 = true := by
  decide +kernel
def t177445 : CertTree := (.branch false t203480 [(3,t203481),(8,t203482)])
theorem t177445_ok : checkTreeNode 11 72 12 [3,5,1,0,7,10,11,2,0,4] [] [] t177445 = true := by
  dsimp only [t177445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203480_ok,t203481_ok,t203482_ok]
  decide +kernel
def t177444 : CertTree := (.conflictDup 1 4 4 6)
theorem t177444_ok : checkTreeNode 11 72 12 [3,5,1,11,7,10,0,2,0,4] [] [] t177444 = true := by
  decide +kernel
def t177443 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177443_ok : checkTreeNode 11 72 12 [3,5,1,0,7,10,0,2,0,4] [11] [] t177443 = true := by
  decide +kernel
def t143183 : CertTree := (.branch false t177467 [(1,t177468),(3,t177469),(6,t177470)])
theorem t143183_ok : checkTreeNode 11 72 11 [4,0,1,0,9,6,0,2,5,3] [] [] t143183 = true := by
  dsimp only [t143183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177467_ok,t177468_ok,t177469_ok,t177470_ok]
  decide +kernel
def t143182 : CertTree := (.branch false t177463 [(1,t177464),(3,t177465),(6,t177466)])
theorem t143182_ok : checkTreeNode 11 72 11 [4,0,1,0,6,9,0,2,5,3] [] [] t143182 = true := by
  dsimp only [t143182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177463_ok,t177464_ok,t177465_ok,t177466_ok]
  decide +kernel
def t143181 : CertTree := (.conflictDup 4 6 6 8)
theorem t143181_ok : checkTreeNode 11 72 11 [4,0,1,0,7,5,10,2,6,3] [] [] t143181 = true := by
  decide +kernel
def t143180 : CertTree := (.conflictDup 2 4 7 10)
theorem t143180_ok : checkTreeNode 11 72 11 [4,0,1,10,7,5,0,2,6,3] [] [] t143180 = true := by
  decide +kernel
def t143179 : CertTree := (.conflictDup 1 3 7 10)
theorem t143179_ok : checkTreeNode 11 72 11 [4,10,1,0,7,5,0,2,6,3] [] [] t143179 = true := by
  decide +kernel
def t143178 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143178_ok : checkTreeNode 11 72 11 [4,0,1,0,7,5,0,2,6,3] [10] [] t143178 = true := by
  decide +kernel
def t143177 : CertTree := (.conflictDup 4 6 6 8)
theorem t143177_ok : checkTreeNode 11 72 11 [4,0,1,0,5,7,10,2,6,3] [] [] t143177 = true := by
  decide +kernel
def t143176 : CertTree := (.conflictDup 2 4 7 10)
theorem t143176_ok : checkTreeNode 11 72 11 [4,0,1,10,5,7,0,2,6,3] [] [] t143176 = true := by
  decide +kernel
def t143175 : CertTree := (.conflictDup 1 3 7 10)
theorem t143175_ok : checkTreeNode 11 72 11 [4,10,1,0,5,7,0,2,6,3] [] [] t143175 = true := by
  decide +kernel
def t143174 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143174_ok : checkTreeNode 11 72 11 [4,0,1,0,5,7,0,2,6,3] [10] [] t143174 = true := by
  decide +kernel
def t143173 : CertTree := (.branch false t177459 [(3,t177460),(6,t177461),(8,t177462)])
theorem t143173_ok : checkTreeNode 11 72 11 [4,5,1,0,8,7,0,2,0,3] [] [] t143173 = true := by
  dsimp only [t143173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177459_ok,t177460_ok,t177461_ok,t177462_ok]
  decide +kernel
def t143172 : CertTree := (.branch false t177455 [(3,t177456),(6,t177457),(8,t177458)])
theorem t143172_ok : checkTreeNode 11 72 11 [4,5,1,0,7,8,0,2,0,3] [] [] t143172 = true := by
  dsimp only [t143172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177455_ok,t177456_ok,t177457_ok,t177458_ok]
  decide +kernel
def t143171 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t143171_ok : checkTreeNode 11 72 11 [3,0,1,0,8,6,10,2,5,4] [] [] t143171 = true := by
  decide +kernel
def t143170 : CertTree := (.conflictDup 2 4 7 10)
theorem t143170_ok : checkTreeNode 11 72 11 [3,0,1,10,8,6,0,2,5,4] [] [] t143170 = true := by
  decide +kernel
def t143169 : CertTree := (.conflictDup 1 3 7 10)
theorem t143169_ok : checkTreeNode 11 72 11 [3,10,1,0,8,6,0,2,5,4] [] [] t143169 = true := by
  decide +kernel
def t143168 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143168_ok : checkTreeNode 11 72 11 [3,0,1,0,8,6,0,2,5,4] [10] [] t143168 = true := by
  decide +kernel
def t143167 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t143167_ok : checkTreeNode 11 72 11 [3,0,1,0,6,8,10,2,5,4] [] [] t143167 = true := by
  decide +kernel
def t143166 : CertTree := (.conflictDup 2 4 7 10)
theorem t143166_ok : checkTreeNode 11 72 11 [3,0,1,10,6,8,0,2,5,4] [] [] t143166 = true := by
  decide +kernel
def t143165 : CertTree := (.conflictDup 1 3 7 10)
theorem t143165_ok : checkTreeNode 11 72 11 [3,10,1,0,6,8,0,2,5,4] [] [] t143165 = true := by
  decide +kernel
def t143164 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143164_ok : checkTreeNode 11 72 11 [3,0,1,0,6,8,0,2,5,4] [10] [] t143164 = true := by
  decide +kernel
def t143163 : CertTree := (.branch false t177451 [(3,t177452),(6,t177453),(8,t177454)])
theorem t143163_ok : checkTreeNode 11 72 11 [3,6,1,0,8,5,0,2,0,4] [] [] t143163 = true := by
  dsimp only [t143163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177451_ok,t177452_ok,t177453_ok,t177454_ok]
  decide +kernel
def t143162 : CertTree := (.branch false t177447 [(3,t177448),(6,t177449),(8,t177450)])
theorem t143162_ok : checkTreeNode 11 72 11 [3,6,1,0,5,8,0,2,0,4] [] [] t143162 = true := by
  dsimp only [t143162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177447_ok,t177448_ok,t177449_ok,t177450_ok]
  decide +kernel
def t143161 : CertTree := (.dual 8 [(1,p 0x113c631458a41842082102),(1,p 0x44f18c5122106),(2,p 0x1e318c)] [])
theorem t143161_ok : checkTreeNode 11 72 11 [3,5,1,0,7,0,0,2,10,4] [] [] t143161 = true := by
  decide +kernel
def t143160 : CertTree := (.dual 10002 [(1667,p 0x54a4a04a4e44631458a41842082102),(833,p 0x4c94a0318c)] [])
theorem t143160_ok : checkTreeNode 11 72 11 [3,5,1,0,7,0,10,2,0,4] [] [] t143160 = true := by
  decide +kernel
def t143159 : CertTree := (.branch false t177443 [(3,t177444),(6,t177445),(8,t177446)])
theorem t143159_ok : checkTreeNode 11 72 11 [3,5,1,0,7,10,0,2,0,4] [] [] t143159 = true := by
  dsimp only [t143159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177443_ok,t177444_ok,t177445_ok,t177446_ok]
  decide +kernel
def t143158 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t143158_ok : checkTreeNode 11 72 11 [3,5,1,10,7,0,0,2,0,4] [] [] t143158 = true := by
  decide +kernel
def t143157 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t143157_ok : checkTreeNode 11 72 11 [3,5,1,0,7,0,0,2,0,4] [10] [] t143157 = true := by
  decide +kernel
def t103754 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t103754_ok : checkTreeNode 11 72 10 [4,0,1,0,0,6,9,2,5,3] [] [] t103754 = true := by
  decide +kernel
def t103753 : CertTree := (.advance 7 10 t143183)
theorem t103753_ok : checkTreeNode 11 72 10 [4,0,1,0,9,6,0,2,5,3] [] [] t103753 = true := by
  dsimp only [t103753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143183_ok]
  decide +kernel
def t103752 : CertTree := (.conflictDup 2 4 7 10)
theorem t103752_ok : checkTreeNode 11 72 10 [4,0,1,9,0,6,0,2,5,3] [] [] t103752 = true := by
  decide +kernel
def t103751 : CertTree := (.conflictDup 1 3 7 10)
theorem t103751_ok : checkTreeNode 11 72 10 [4,9,1,0,0,6,0,2,5,3] [] [] t103751 = true := by
  decide +kernel
def t103750 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t103750_ok : checkTreeNode 11 72 10 [4,0,1,0,0,6,0,2,5,3] [9] [] t103750 = true := by
  decide +kernel
def t103749 : CertTree := (.dual 16 [(3,p 0x88e628b14830e1882),(1,p 0xc630b14830e1882)] [])
theorem t103749_ok : checkTreeNode 11 72 10 [4,0,1,0,6,0,9,2,5,3] [] [] t103749 = true := by
  decide +kernel
def t103748 : CertTree := (.advance 7 10 t143182)
theorem t103748_ok : checkTreeNode 11 72 10 [4,0,1,0,6,9,0,2,5,3] [] [] t103748 = true := by
  dsimp only [t103748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143182_ok]
  decide +kernel
def t103747 : CertTree := (.conflictDup 2 4 7 10)
theorem t103747_ok : checkTreeNode 11 72 10 [4,0,1,9,6,0,0,2,5,3] [] [] t103747 = true := by
  decide +kernel
def t103746 : CertTree := (.conflictDup 1 3 7 10)
theorem t103746_ok : checkTreeNode 11 72 10 [4,9,1,0,6,0,0,2,5,3] [] [] t103746 = true := by
  decide +kernel
def t103745 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t103745_ok : checkTreeNode 11 72 10 [4,0,1,0,6,0,0,2,5,3] [9] [] t103745 = true := by
  decide +kernel
def t103744 : CertTree := (.branch false t143178 [(1,t143179),(3,t143180),(6,t143181)])
theorem t103744_ok : checkTreeNode 11 72 10 [4,0,1,0,7,5,0,2,6,3] [] [] t103744 = true := by
  dsimp only [t103744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143178_ok,t143179_ok,t143180_ok,t143181_ok]
  decide +kernel
def t103743 : CertTree := (.conflictDup 0 3 7 9)
theorem t103743_ok : checkTreeNode 11 72 10 [4,6,1,0,8,5,0,2,9,3] [] [] t103743 = true := by
  decide +kernel
def t103742 : CertTree := (.conflictDup 0 3 6 8)
theorem t103742_ok : checkTreeNode 11 72 10 [4,6,1,0,8,5,9,2,0,3] [] [] t103742 = true := by
  decide +kernel
def t103741 : CertTree := (.conflictDup 0 2 2 4)
theorem t103741_ok : checkTreeNode 11 72 10 [4,6,1,9,8,5,0,2,0,3] [] [] t103741 = true := by
  decide +kernel
def t103740 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t103740_ok : checkTreeNode 11 72 10 [4,6,1,0,8,5,0,2,0,3] [9] [] t103740 = true := by
  decide +kernel
def t103739 : CertTree := (.branch false t143174 [(1,t143175),(3,t143176),(6,t143177)])
theorem t103739_ok : checkTreeNode 11 72 10 [4,0,1,0,5,7,0,2,6,3] [] [] t103739 = true := by
  dsimp only [t103739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143174_ok,t143175_ok,t143176_ok,t143177_ok]
  decide +kernel
def t103738 : CertTree := (.conflictDup 0 3 7 9)
theorem t103738_ok : checkTreeNode 11 72 10 [4,6,1,0,5,8,0,2,9,3] [] [] t103738 = true := by
  decide +kernel
def t103737 : CertTree := (.conflictDup 0 3 6 8)
theorem t103737_ok : checkTreeNode 11 72 10 [4,6,1,0,5,8,9,2,0,3] [] [] t103737 = true := by
  decide +kernel
def t103736 : CertTree := (.conflictDup 0 2 2 4)
theorem t103736_ok : checkTreeNode 11 72 10 [4,6,1,9,5,8,0,2,0,3] [] [] t103736 = true := by
  decide +kernel
def t103735 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t103735_ok : checkTreeNode 11 72 10 [4,6,1,0,5,8,0,2,0,3] [9] [] t103735 = true := by
  decide +kernel
def t103734 : CertTree := (.advance 0 3 t143173)
theorem t103734_ok : checkTreeNode 11 72 10 [4,5,1,0,8,7,0,2,0,3] [] [] t103734 = true := by
  dsimp only [t103734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143173_ok]
  decide +kernel
def t103733 : CertTree := (.advance 0 3 t143172)
theorem t103733_ok : checkTreeNode 11 72 10 [4,5,1,0,7,8,0,2,0,3] [] [] t103733 = true := by
  dsimp only [t103733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143172_ok]
  decide +kernel
def t103732 : CertTree := (.branch false t143168 [(1,t143169),(3,t143170),(6,t143171)])
theorem t103732_ok : checkTreeNode 11 72 10 [3,0,1,0,8,6,0,2,5,4] [] [] t103732 = true := by
  dsimp only [t103732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143168_ok,t143169_ok,t143170_ok,t143171_ok]
  decide +kernel
def t103731 : CertTree := (.branch false t143164 [(1,t143165),(3,t143166),(6,t143167)])
theorem t103731_ok : checkTreeNode 11 72 10 [3,0,1,0,6,8,0,2,5,4] [] [] t103731 = true := by
  dsimp only [t103731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143164_ok,t143165_ok,t143166_ok,t143167_ok]
  decide +kernel
def t103730 : CertTree := (.advance 0 3 t143163)
theorem t103730_ok : checkTreeNode 11 72 10 [3,6,1,0,8,5,0,2,0,4] [] [] t103730 = true := by
  dsimp only [t103730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143163_ok]
  decide +kernel
def t103729 : CertTree := (.advance 0 3 t143162)
theorem t103729_ok : checkTreeNode 11 72 10 [3,6,1,0,5,8,0,2,0,4] [] [] t103729 = true := by
  dsimp only [t103729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143162_ok]
  decide +kernel
def t103728 : CertTree := (.branch false t143157 [(3,t143158),(5,t143159),(6,t143160),(8,t143161)])
theorem t103728_ok : checkTreeNode 11 72 10 [3,5,1,0,7,0,0,2,0,4] [] [] t103728 = true := by
  dsimp only [t103728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143157_ok,t143158_ok,t143159_ok,t143160_ok,t143161_ok]
  decide +kernel
def t64745 : CertTree := (.branch false t103750 [(1,t103751),(3,t103752),(4,t103753),(6,t103754)])
theorem t64745_ok : checkTreeNode 11 72 9 [4,0,1,0,0,6,0,2,5,3] [] [] t64745 = true := by
  dsimp only [t64745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103750_ok,t103751_ok,t103752_ok,t103753_ok,t103754_ok]
  decide +kernel
def t64744 : CertTree := (.branch false t103745 [(1,t103746),(3,t103747),(5,t103748),(6,t103749)])
theorem t64744_ok : checkTreeNode 11 72 9 [4,0,1,0,6,0,0,2,5,3] [] [] t64744 = true := by
  dsimp only [t64744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103745_ok,t103746_ok,t103747_ok,t103748_ok,t103749_ok]
  decide +kernel
def t64743 : CertTree := (.advance 8 10 t103744)
theorem t64743_ok : checkTreeNode 11 72 9 [4,0,1,0,7,5,0,2,6,3] [] [] t64743 = true := by
  dsimp only [t64743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103744_ok]
  decide +kernel
def t64742 : CertTree := (.conflictDup 6 8 8 10)
theorem t64742_ok : checkTreeNode 11 72 9 [4,0,1,0,6,5,8,2,7,3] [] [] t64742 = true := by
  decide +kernel
def t64741 : CertTree := (.conflictDup 2 4 7 9)
theorem t64741_ok : checkTreeNode 11 72 9 [4,0,1,8,6,5,0,2,7,3] [] [] t64741 = true := by
  decide +kernel
def t64740 : CertTree := (.conflictDup 0 2 7 10)
theorem t64740_ok : checkTreeNode 11 72 9 [4,8,1,0,6,5,0,2,7,3] [] [] t64740 = true := by
  decide +kernel
def t64739 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64739_ok : checkTreeNode 11 72 9 [4,0,1,0,6,5,0,2,7,3] [8] [] t64739 = true := by
  decide +kernel
def t64738 : CertTree := (.conflictDup 0 3 8 10)
theorem t64738_ok : checkTreeNode 11 72 9 [4,6,1,0,0,5,0,2,8,3] [] [] t64738 = true := by
  decide +kernel
def t64737 : CertTree := (.conflictDup 0 2 6 8)
theorem t64737_ok : checkTreeNode 11 72 9 [4,6,1,0,0,5,8,2,0,3] [] [] t64737 = true := by
  decide +kernel
def t64736 : CertTree := (.branch false t103740 [(3,t103741),(6,t103742),(8,t103743)])
theorem t64736_ok : checkTreeNode 11 72 9 [4,6,1,0,8,5,0,2,0,3] [] [] t64736 = true := by
  dsimp only [t64736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103740_ok,t103741_ok,t103742_ok,t103743_ok]
  decide +kernel
def t64735 : CertTree := (.dual 8 [(1,p 0xa94941120e61a2948),(1,p 0x2a5250448398314a)] [])
theorem t64735_ok : checkTreeNode 11 72 9 [4,6,1,8,0,5,0,2,0,3] [] [] t64735 = true := by
  decide +kernel
def t64734 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t64734_ok : checkTreeNode 11 72 9 [4,6,1,0,0,5,0,2,0,3] [8] [] t64734 = true := by
  decide +kernel
def t64733 : CertTree := (.advance 8 10 t103739)
theorem t64733_ok : checkTreeNode 11 72 9 [4,0,1,0,5,7,0,2,6,3] [] [] t64733 = true := by
  dsimp only [t64733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103739_ok]
  decide +kernel
def t64732 : CertTree := (.conflictDup 6 8 8 10)
theorem t64732_ok : checkTreeNode 11 72 9 [4,0,1,0,5,6,8,2,7,3] [] [] t64732 = true := by
  decide +kernel
def t64731 : CertTree := (.conflictDup 2 4 7 9)
theorem t64731_ok : checkTreeNode 11 72 9 [4,0,1,8,5,6,0,2,7,3] [] [] t64731 = true := by
  decide +kernel
def t64730 : CertTree := (.conflictDup 0 2 7 10)
theorem t64730_ok : checkTreeNode 11 72 9 [4,8,1,0,5,6,0,2,7,3] [] [] t64730 = true := by
  decide +kernel
def t64729 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t64729_ok : checkTreeNode 11 72 9 [4,0,1,0,5,6,0,2,7,3] [8] [] t64729 = true := by
  decide +kernel
def t64728 : CertTree := (.conflictDup 0 3 8 10)
theorem t64728_ok : checkTreeNode 11 72 9 [4,6,1,0,5,0,0,2,8,3] [] [] t64728 = true := by
  decide +kernel
def t64727 : CertTree := (.conflictDup 0 2 6 8)
theorem t64727_ok : checkTreeNode 11 72 9 [4,6,1,0,5,0,8,2,0,3] [] [] t64727 = true := by
  decide +kernel
def t64726 : CertTree := (.branch false t103735 [(3,t103736),(6,t103737),(8,t103738)])
theorem t64726_ok : checkTreeNode 11 72 9 [4,6,1,0,5,8,0,2,0,3] [] [] t64726 = true := by
  dsimp only [t64726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103735_ok,t103736_ok,t103737_ok,t103738_ok]
  decide +kernel
def t64725 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t64725_ok : checkTreeNode 11 72 9 [4,6,1,8,5,0,0,2,0,3] [] [] t64725 = true := by
  decide +kernel
def t64724 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t64724_ok : checkTreeNode 11 72 9 [4,6,1,0,5,0,0,2,0,3] [8] [] t64724 = true := by
  decide +kernel
def t64723 : CertTree := (.conflictDup 0 3 7 9)
theorem t64723_ok : checkTreeNode 11 72 9 [4,5,1,0,0,7,0,2,8,3] [] [] t64723 = true := by
  decide +kernel
def t64722 : CertTree := (.conflictDup 0 3 6 8)
theorem t64722_ok : checkTreeNode 11 72 9 [4,5,1,0,0,7,8,2,0,3] [] [] t64722 = true := by
  decide +kernel
def t64721 : CertTree := (.advance 0 2 t103734)
theorem t64721_ok : checkTreeNode 11 72 9 [4,5,1,0,8,7,0,2,0,3] [] [] t64721 = true := by
  dsimp only [t64721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103734_ok]
  decide +kernel
def t64720 : CertTree := (.conflictDup 0 2 2 4)
theorem t64720_ok : checkTreeNode 11 72 9 [4,5,1,8,0,7,0,2,0,3] [] [] t64720 = true := by
  decide +kernel
def t64719 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t64719_ok : checkTreeNode 11 72 9 [4,5,1,0,0,7,0,2,0,3] [8] [] t64719 = true := by
  decide +kernel
def t64718 : CertTree := (.conflictDup 0 3 7 9)
theorem t64718_ok : checkTreeNode 11 72 9 [4,5,1,0,7,0,0,2,8,3] [] [] t64718 = true := by
  decide +kernel
def t64717 : CertTree := (.conflictDup 0 3 6 8)
theorem t64717_ok : checkTreeNode 11 72 9 [4,5,1,0,7,0,8,2,0,3] [] [] t64717 = true := by
  decide +kernel
def t64716 : CertTree := (.advance 0 2 t103733)
theorem t64716_ok : checkTreeNode 11 72 9 [4,5,1,0,7,8,0,2,0,3] [] [] t64716 = true := by
  dsimp only [t64716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103733_ok]
  decide +kernel
def t64715 : CertTree := (.conflictDup 0 2 2 4)
theorem t64715_ok : checkTreeNode 11 72 9 [4,5,1,8,7,0,0,2,0,3] [] [] t64715 = true := by
  decide +kernel
def t64714 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t64714_ok : checkTreeNode 11 72 9 [4,5,1,0,7,0,0,2,0,3] [8] [] t64714 = true := by
  decide +kernel
def t64713 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t64713_ok : checkTreeNode 11 72 9 [3,0,1,0,0,6,8,2,5,4] [] [] t64713 = true := by
  decide +kernel
def t64712 : CertTree := (.advance 8 10 t103732)
theorem t64712_ok : checkTreeNode 11 72 9 [3,0,1,0,8,6,0,2,5,4] [] [] t64712 = true := by
  dsimp only [t64712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103732_ok]
  decide +kernel
def t64711 : CertTree := (.conflictDup 2 4 8 10)
theorem t64711_ok : checkTreeNode 11 72 9 [3,0,1,8,0,6,0,2,5,4] [] [] t64711 = true := by
  decide +kernel
def t64710 : CertTree := (.conflictDup 1 3 8 10)
theorem t64710_ok : checkTreeNode 11 72 9 [3,8,1,0,0,6,0,2,5,4] [] [] t64710 = true := by
  decide +kernel
def t64709 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t64709_ok : checkTreeNode 11 72 9 [3,0,1,0,0,6,0,2,5,4] [8] [] t64709 = true := by
  decide +kernel
def t64708 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64708_ok : checkTreeNode 11 72 9 [3,0,1,0,6,0,8,2,5,4] [] [] t64708 = true := by
  decide +kernel
def t64707 : CertTree := (.advance 8 10 t103731)
theorem t64707_ok : checkTreeNode 11 72 9 [3,0,1,0,6,8,0,2,5,4] [] [] t64707 = true := by
  dsimp only [t64707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103731_ok]
  decide +kernel
def t64706 : CertTree := (.conflictDup 2 4 8 10)
theorem t64706_ok : checkTreeNode 11 72 9 [3,0,1,8,6,0,0,2,5,4] [] [] t64706 = true := by
  decide +kernel
def t64705 : CertTree := (.conflictDup 1 3 8 10)
theorem t64705_ok : checkTreeNode 11 72 9 [3,8,1,0,6,0,0,2,5,4] [] [] t64705 = true := by
  decide +kernel
def t64704 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t64704_ok : checkTreeNode 11 72 9 [3,0,1,0,6,0,0,2,5,4] [8] [] t64704 = true := by
  decide +kernel
def t64703 : CertTree := (.conflictDup 0 3 7 9)
theorem t64703_ok : checkTreeNode 11 72 9 [3,6,1,0,0,5,0,2,8,4] [] [] t64703 = true := by
  decide +kernel
def t64702 : CertTree := (.conflictDup 0 3 6 8)
theorem t64702_ok : checkTreeNode 11 72 9 [3,6,1,0,0,5,8,2,0,4] [] [] t64702 = true := by
  decide +kernel
def t64701 : CertTree := (.advance 0 2 t103730)
theorem t64701_ok : checkTreeNode 11 72 9 [3,6,1,0,8,5,0,2,0,4] [] [] t64701 = true := by
  dsimp only [t64701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103730_ok]
  decide +kernel
def t64700 : CertTree := (.conflictDup 0 2 2 4)
theorem t64700_ok : checkTreeNode 11 72 9 [3,6,1,8,0,5,0,2,0,4] [] [] t64700 = true := by
  decide +kernel
def t64699 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t64699_ok : checkTreeNode 11 72 9 [3,6,1,0,0,5,0,2,0,4] [8] [] t64699 = true := by
  decide +kernel
def t64698 : CertTree := (.conflictDup 0 3 7 9)
theorem t64698_ok : checkTreeNode 11 72 9 [3,6,1,0,5,0,0,2,8,4] [] [] t64698 = true := by
  decide +kernel
def t64697 : CertTree := (.conflictDup 0 3 6 8)
theorem t64697_ok : checkTreeNode 11 72 9 [3,6,1,0,5,0,8,2,0,4] [] [] t64697 = true := by
  decide +kernel
def t64696 : CertTree := (.advance 0 2 t103729)
theorem t64696_ok : checkTreeNode 11 72 9 [3,6,1,0,5,8,0,2,0,4] [] [] t64696 = true := by
  dsimp only [t64696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103729_ok]
  decide +kernel
def t64695 : CertTree := (.conflictDup 0 2 2 4)
theorem t64695_ok : checkTreeNode 11 72 9 [3,6,1,8,5,0,0,2,0,4] [] [] t64695 = true := by
  decide +kernel
def t64694 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t64694_ok : checkTreeNode 11 72 9 [3,6,1,0,5,0,0,2,0,4] [8] [] t64694 = true := by
  decide +kernel
def t64693 : CertTree := (.advance 0 3 t103728)
theorem t64693_ok : checkTreeNode 11 72 9 [3,5,1,0,7,0,0,2,0,4] [] [] t64693 = true := by
  dsimp only [t64693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103728_ok]
  decide +kernel
def t33837 : CertTree := (.advance 8 10 t64745)
theorem t33837_ok : checkTreeNode 11 72 8 [4,0,1,0,0,6,0,2,5,3] [] [] t33837 = true := by
  dsimp only [t33837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64745_ok]
  decide +kernel
def t33836 : CertTree := (.advance 8 10 t64744)
theorem t33836_ok : checkTreeNode 11 72 8 [4,0,1,0,6,0,0,2,5,3] [] [] t33836 = true := by
  dsimp only [t33836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64744_ok]
  decide +kernel
def t33835 : CertTree := (.conflictDup 6 8 8 10)
theorem t33835_ok : checkTreeNode 11 72 8 [4,0,1,0,0,5,7,2,6,3] [] [] t33835 = true := by
  decide +kernel
def t33834 : CertTree := (.advance 7 9 t64743)
theorem t33834_ok : checkTreeNode 11 72 8 [4,0,1,0,7,5,0,2,6,3] [] [] t33834 = true := by
  dsimp only [t33834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64743_ok]
  decide +kernel
def t33833 : CertTree := (.conflictDup 2 4 7 9)
theorem t33833_ok : checkTreeNode 11 72 8 [4,0,1,7,0,5,0,2,6,3] [] [] t33833 = true := by
  decide +kernel
def t33832 : CertTree := (.conflictDup 0 2 7 10)
theorem t33832_ok : checkTreeNode 11 72 8 [4,7,1,0,0,5,0,2,6,3] [] [] t33832 = true := by
  decide +kernel
def t33831 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33831_ok : checkTreeNode 11 72 8 [4,0,1,0,0,5,0,2,6,3] [7] [] t33831 = true := by
  decide +kernel
def t33830 : CertTree := (.branch false t64739 [(1,t64740),(3,t64741),(6,t64742)])
theorem t33830_ok : checkTreeNode 11 72 8 [4,0,1,0,6,5,0,2,7,3] [] [] t33830 = true := by
  dsimp only [t33830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64739_ok,t64740_ok,t64741_ok,t64742_ok]
  decide +kernel
def t33829 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t33829_ok : checkTreeNode 11 72 8 [4,0,1,0,6,5,7,2,0,3] [] [] t33829 = true := by
  decide +kernel
def t33828 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33828_ok : checkTreeNode 11 72 8 [4,0,1,7,6,5,0,2,0,3] [] [] t33828 = true := by
  decide +kernel
def t33827 : CertTree := (.conflictDup 0 2 4 6)
theorem t33827_ok : checkTreeNode 11 72 8 [4,7,1,0,6,5,0,2,0,3] [] [] t33827 = true := by
  decide +kernel
def t33826 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33826_ok : checkTreeNode 11 72 8 [4,0,1,0,6,5,0,2,0,3] [7] [] t33826 = true := by
  decide +kernel
def t33825 : CertTree := (.branch false t64734 [(3,t64735),(4,t64736),(6,t64737),(8,t64738)])
theorem t33825_ok : checkTreeNode 11 72 8 [4,6,1,0,0,5,0,2,0,3] [] [] t33825 = true := by
  dsimp only [t33825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64734_ok,t64735_ok,t64736_ok,t64737_ok,t64738_ok]
  decide +kernel
def t33824 : CertTree := (.conflictDup 6 8 8 10)
theorem t33824_ok : checkTreeNode 11 72 8 [4,0,1,0,5,0,7,2,6,3] [] [] t33824 = true := by
  decide +kernel
def t33823 : CertTree := (.advance 7 9 t64733)
theorem t33823_ok : checkTreeNode 11 72 8 [4,0,1,0,5,7,0,2,6,3] [] [] t33823 = true := by
  dsimp only [t33823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64733_ok]
  decide +kernel
def t33822 : CertTree := (.conflictDup 2 4 7 9)
theorem t33822_ok : checkTreeNode 11 72 8 [4,0,1,7,5,0,0,2,6,3] [] [] t33822 = true := by
  decide +kernel
def t33821 : CertTree := (.conflictDup 0 2 7 10)
theorem t33821_ok : checkTreeNode 11 72 8 [4,7,1,0,5,0,0,2,6,3] [] [] t33821 = true := by
  decide +kernel
def t33820 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33820_ok : checkTreeNode 11 72 8 [4,0,1,0,5,0,0,2,6,3] [7] [] t33820 = true := by
  decide +kernel
def t33819 : CertTree := (.branch false t64729 [(1,t64730),(3,t64731),(6,t64732)])
theorem t33819_ok : checkTreeNode 11 72 8 [4,0,1,0,5,6,0,2,7,3] [] [] t33819 = true := by
  dsimp only [t33819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64729_ok,t64730_ok,t64731_ok,t64732_ok]
  decide +kernel
def t33818 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t33818_ok : checkTreeNode 11 72 8 [4,0,1,0,5,6,7,2,0,3] [] [] t33818 = true := by
  decide +kernel
def t33817 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33817_ok : checkTreeNode 11 72 8 [4,0,1,7,5,6,0,2,0,3] [] [] t33817 = true := by
  decide +kernel
def t33816 : CertTree := (.conflictDup 0 2 4 6)
theorem t33816_ok : checkTreeNode 11 72 8 [4,7,1,0,5,6,0,2,0,3] [] [] t33816 = true := by
  decide +kernel
def t33815 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33815_ok : checkTreeNode 11 72 8 [4,0,1,0,5,6,0,2,0,3] [7] [] t33815 = true := by
  decide +kernel
def t33814 : CertTree := (.branch false t64724 [(3,t64725),(5,t64726),(6,t64727),(8,t64728)])
theorem t33814_ok : checkTreeNode 11 72 8 [4,6,1,0,5,0,0,2,0,3] [] [] t33814 = true := by
  dsimp only [t33814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64724_ok,t64725_ok,t64726_ok,t64727_ok,t64728_ok]
  decide +kernel
def t33813 : CertTree := (.conflictDup 0 3 8 10)
theorem t33813_ok : checkTreeNode 11 72 8 [4,5,1,0,0,0,0,2,7,3] [] [] t33813 = true := by
  decide +kernel
def t33812 : CertTree := (.conflictDup 0 2 6 8)
theorem t33812_ok : checkTreeNode 11 72 8 [4,5,1,0,0,0,7,2,0,3] [] [] t33812 = true := by
  decide +kernel
def t33811 : CertTree := (.branch false t64719 [(3,t64720),(4,t64721),(6,t64722),(8,t64723)])
theorem t33811_ok : checkTreeNode 11 72 8 [4,5,1,0,0,7,0,2,0,3] [] [] t33811 = true := by
  dsimp only [t33811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64719_ok,t64720_ok,t64721_ok,t64722_ok,t64723_ok]
  decide +kernel
def t33810 : CertTree := (.branch false t64714 [(3,t64715),(5,t64716),(6,t64717),(8,t64718)])
theorem t33810_ok : checkTreeNode 11 72 8 [4,5,1,0,7,0,0,2,0,3] [] [] t33810 = true := by
  dsimp only [t33810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64714_ok,t64715_ok,t64716_ok,t64717_ok,t64718_ok]
  decide +kernel
def t33809 : CertTree := (.dual 10000 [(1667,p 0x1529282279a2948),(1666,p 0x29292279a2948)] [])
theorem t33809_ok : checkTreeNode 11 72 8 [4,5,1,7,0,0,0,2,0,3] [] [] t33809 = true := by
  decide +kernel
def t33808 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t33808_ok : checkTreeNode 11 72 8 [4,5,1,0,0,0,0,2,0,3] [7] [] t33808 = true := by
  decide +kernel
def t33787 : CertTree := (.branch false t64709 [(1,t64710),(3,t64711),(4,t64712),(6,t64713)])
theorem t33787_ok : checkTreeNode 11 72 8 [3,0,1,0,0,6,0,2,5,4] [] [] t33787 = true := by
  dsimp only [t33787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64709_ok,t64710_ok,t64711_ok,t64712_ok,t64713_ok]
  decide +kernel
def t33786 : CertTree := (.branch false t64704 [(1,t64705),(3,t64706),(5,t64707),(6,t64708)])
theorem t33786_ok : checkTreeNode 11 72 8 [3,0,1,0,6,0,0,2,5,4] [] [] t33786 = true := by
  dsimp only [t33786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64704_ok,t64705_ok,t64706_ok,t64707_ok,t64708_ok]
  decide +kernel
def t33785 : CertTree := (.conflictDup 5 7 7 10)
theorem t33785_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,7,2,6,4] [] [] t33785 = true := by
  decide +kernel
def t33784 : CertTree := (.conflictDup 4 6 7 10)
theorem t33784_ok : checkTreeNode 11 72 8 [3,0,1,0,7,5,0,2,6,4] [] [] t33784 = true := by
  decide +kernel
def t33783 : CertTree := (.conflictDup 2 4 7 9)
theorem t33783_ok : checkTreeNode 11 72 8 [3,0,1,7,0,5,0,2,6,4] [] [] t33783 = true := by
  decide +kernel
def t33782 : CertTree := (.conflictDup 0 2 8 10)
theorem t33782_ok : checkTreeNode 11 72 8 [3,7,1,0,0,5,0,2,6,4] [] [] t33782 = true := by
  decide +kernel
def t33781 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33781_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,0,2,6,4] [7] [] t33781 = true := by
  decide +kernel
def t33780 : CertTree := (.conflictDup 4 6 8 10)
theorem t33780_ok : checkTreeNode 11 72 8 [3,0,1,0,6,5,0,2,7,4] [] [] t33780 = true := by
  decide +kernel
def t33779 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t33779_ok : checkTreeNode 11 72 8 [3,0,1,0,6,5,7,2,0,4] [] [] t33779 = true := by
  decide +kernel
def t33778 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33778_ok : checkTreeNode 11 72 8 [3,0,1,7,6,5,0,2,0,4] [] [] t33778 = true := by
  decide +kernel
def t33777 : CertTree := (.conflictDup 0 3 4 6)
theorem t33777_ok : checkTreeNode 11 72 8 [3,7,1,0,6,5,0,2,0,4] [] [] t33777 = true := by
  decide +kernel
def t33776 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33776_ok : checkTreeNode 11 72 8 [3,0,1,0,6,5,0,2,0,4] [7] [] t33776 = true := by
  decide +kernel
def t33775 : CertTree := (.branch false t64699 [(3,t64700),(4,t64701),(6,t64702),(8,t64703)])
theorem t33775_ok : checkTreeNode 11 72 8 [3,6,1,0,0,5,0,2,0,4] [] [] t33775 = true := by
  dsimp only [t33775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64699_ok,t64700_ok,t64701_ok,t64702_ok,t64703_ok]
  decide +kernel
def t33774 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33774_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,7,2,6,4] [] [] t33774 = true := by
  decide +kernel
def t33773 : CertTree := (.conflictDup 4 6 7 10)
theorem t33773_ok : checkTreeNode 11 72 8 [3,0,1,0,5,7,0,2,6,4] [] [] t33773 = true := by
  decide +kernel
def t33772 : CertTree := (.conflictDup 3 5 7 10)
theorem t33772_ok : checkTreeNode 11 72 8 [3,0,1,7,5,0,0,2,6,4] [] [] t33772 = true := by
  decide +kernel
def t33771 : CertTree := (.conflictDup 0 2 8 10)
theorem t33771_ok : checkTreeNode 11 72 8 [3,7,1,0,5,0,0,2,6,4] [] [] t33771 = true := by
  decide +kernel
def t33770 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t33770_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,0,2,6,4] [7] [] t33770 = true := by
  decide +kernel
def t33769 : CertTree := (.conflictDup 4 6 8 10)
theorem t33769_ok : checkTreeNode 11 72 8 [3,0,1,0,5,6,0,2,7,4] [] [] t33769 = true := by
  decide +kernel
def t33768 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t33768_ok : checkTreeNode 11 72 8 [3,0,1,0,5,6,7,2,0,4] [] [] t33768 = true := by
  decide +kernel
def t33767 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33767_ok : checkTreeNode 11 72 8 [3,0,1,7,5,6,0,2,0,4] [] [] t33767 = true := by
  decide +kernel
def t33766 : CertTree := (.conflictDup 0 3 4 6)
theorem t33766_ok : checkTreeNode 11 72 8 [3,7,1,0,5,6,0,2,0,4] [] [] t33766 = true := by
  decide +kernel
def t33765 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33765_ok : checkTreeNode 11 72 8 [3,0,1,0,5,6,0,2,0,4] [7] [] t33765 = true := by
  decide +kernel
def t33764 : CertTree := (.branch false t64694 [(3,t64695),(5,t64696),(6,t64697),(8,t64698)])
theorem t33764_ok : checkTreeNode 11 72 8 [3,6,1,0,5,0,0,2,0,4] [] [] t33764 = true := by
  dsimp only [t33764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64694_ok,t64695_ok,t64696_ok,t64697_ok,t64698_ok]
  decide +kernel
def t33763 : CertTree := (.conflictDup 0 3 7 9)
theorem t33763_ok : checkTreeNode 11 72 8 [3,5,1,0,0,0,0,2,7,4] [] [] t33763 = true := by
  decide +kernel
def t33762 : CertTree := (.conflictDup 0 3 6 8)
theorem t33762_ok : checkTreeNode 11 72 8 [3,5,1,0,0,0,7,2,0,4] [] [] t33762 = true := by
  decide +kernel
def t33761 : CertTree := (.dual 4 [(1,p 0x54a4a0890730d2c420c2104),(1,p 0x294a)] [])
theorem t33761_ok : checkTreeNode 11 72 8 [3,5,1,0,0,7,0,2,0,4] [] [] t33761 = true := by
  decide +kernel
def t33760 : CertTree := (.advance 0 2 t64693)
theorem t33760_ok : checkTreeNode 11 72 8 [3,5,1,0,7,0,0,2,0,4] [] [] t33760 = true := by
  dsimp only [t33760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64693_ok]
  decide +kernel
def t33759 : CertTree := (.conflictDup 0 2 2 4)
theorem t33759_ok : checkTreeNode 11 72 8 [3,5,1,7,0,0,0,2,0,4] [] [] t33759 = true := by
  decide +kernel
def t33758 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t33758_ok : checkTreeNode 11 72 8 [3,5,1,0,0,0,0,2,0,4] [7] [] t33758 = true := by
  decide +kernel
def t14906 : CertTree := (.conflictDup 6 8 8 10)
theorem t14906_ok : checkTreeNode 11 72 7 [4,0,1,0,0,0,6,2,5,3] [] [] t14906 = true := by
  decide +kernel
def t14905 : CertTree := (.advance 7 9 t33837)
theorem t14905_ok : checkTreeNode 11 72 7 [4,0,1,0,0,6,0,2,5,3] [] [] t14905 = true := by
  dsimp only [t14905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33837_ok]
  decide +kernel
def t14904 : CertTree := (.advance 7 9 t33836)
theorem t14904_ok : checkTreeNode 11 72 7 [4,0,1,0,6,0,0,2,5,3] [] [] t14904 = true := by
  dsimp only [t14904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33836_ok]
  decide +kernel
def t14903 : CertTree := (.conflictDup 2 4 7 9)
theorem t14903_ok : checkTreeNode 11 72 7 [4,0,1,6,0,0,0,2,5,3] [] [] t14903 = true := by
  decide +kernel
def t14902 : CertTree := (.conflictDup 0 2 7 10)
theorem t14902_ok : checkTreeNode 11 72 7 [4,6,1,0,0,0,0,2,5,3] [] [] t14902 = true := by
  decide +kernel
def t14901 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t14901_ok : checkTreeNode 11 72 7 [4,0,1,0,0,0,0,2,5,3] [6] [] t14901 = true := by
  decide +kernel
def t14900 : CertTree := (.branch false t33831 [(1,t33832),(3,t33833),(4,t33834),(6,t33835)])
theorem t14900_ok : checkTreeNode 11 72 7 [4,0,1,0,0,5,0,2,6,3] [] [] t14900 = true := by
  dsimp only [t14900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33831_ok,t33832_ok,t33833_ok,t33834_ok,t33835_ok]
  decide +kernel
def t14899 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14899_ok : checkTreeNode 11 72 7 [4,0,1,0,0,5,6,2,0,3] [] [] t14899 = true := by
  decide +kernel
def t14898 : CertTree := (.branch false t33826 [(1,t33827),(3,t33828),(6,t33829),(8,t33830)])
theorem t14898_ok : checkTreeNode 11 72 7 [4,0,1,0,6,5,0,2,0,3] [] [] t14898 = true := by
  dsimp only [t14898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33826_ok,t33827_ok,t33828_ok,t33829_ok,t33830_ok]
  decide +kernel
def t14897 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t14897_ok : checkTreeNode 11 72 7 [4,0,1,6,0,5,0,2,0,3] [] [] t14897 = true := by
  decide +kernel
def t14896 : CertTree := (.advance 1 3 t33825)
theorem t14896_ok : checkTreeNode 11 72 7 [4,6,1,0,0,5,0,2,0,3] [] [] t14896 = true := by
  dsimp only [t14896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33825_ok]
  decide +kernel
def t14895 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t14895_ok : checkTreeNode 11 72 7 [4,0,1,0,0,5,0,2,0,3] [6] [] t14895 = true := by
  decide +kernel
def t14894 : CertTree := (.branch false t33820 [(1,t33821),(3,t33822),(5,t33823),(6,t33824)])
theorem t14894_ok : checkTreeNode 11 72 7 [4,0,1,0,5,0,0,2,6,3] [] [] t14894 = true := by
  dsimp only [t14894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33820_ok,t33821_ok,t33822_ok,t33823_ok,t33824_ok]
  decide +kernel
def t14893 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14893_ok : checkTreeNode 11 72 7 [4,0,1,0,5,0,6,2,0,3] [] [] t14893 = true := by
  decide +kernel
def t14892 : CertTree := (.branch false t33815 [(1,t33816),(3,t33817),(6,t33818),(8,t33819)])
theorem t14892_ok : checkTreeNode 11 72 7 [4,0,1,0,5,6,0,2,0,3] [] [] t14892 = true := by
  dsimp only [t14892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33815_ok,t33816_ok,t33817_ok,t33818_ok,t33819_ok]
  decide +kernel
def t14891 : CertTree := (.dual 10002 [(313,p 0xa949415548314398818c3162882),(937,p 0xa949415447314318818c3162882),(1875,p 0x4a52)] [])
theorem t14891_ok : checkTreeNode 11 72 7 [4,0,1,6,5,0,0,2,0,3] [] [] t14891 = true := by
  decide +kernel
def t14890 : CertTree := (.advance 1 3 t33814)
theorem t14890_ok : checkTreeNode 11 72 7 [4,6,1,0,5,0,0,2,0,3] [] [] t14890 = true := by
  dsimp only [t14890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33814_ok]
  decide +kernel
def t14889 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t14889_ok : checkTreeNode 11 72 7 [4,0,1,0,5,0,0,2,0,3] [6] [] t14889 = true := by
  decide +kernel
def t14888 : CertTree := (.branch false t33808 [(3,t33809),(4,t33810),(5,t33811),(6,t33812),(8,t33813)])
theorem t14888_ok : checkTreeNode 11 72 7 [4,5,1,0,0,0,0,2,0,3] [] [] t14888 = true := by
  dsimp only [t14888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33808_ok,t33809_ok,t33810_ok,t33811_ok,t33812_ok,t33813_ok]
  decide +kernel
def t14863 : CertTree := (.dual 10001 [(102,p 0x153cb1483122082),(408,p 0x113cb1483122082),(1225,p 0x113cb14830e1882),(102,p 0x112cb14830e1882),(306,p 0xf2cb14830e1882),(102,p 0xf2c910830e1882)] [])
theorem t14863_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,6,2,5,4] [] [] t14863 = true := by
  decide +kernel
def t14862 : CertTree := (.advance 7 9 t33787)
theorem t14862_ok : checkTreeNode 11 72 7 [3,0,1,0,0,6,0,2,5,4] [] [] t14862 = true := by
  dsimp only [t14862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33787_ok]
  decide +kernel
def t14861 : CertTree := (.advance 7 9 t33786)
theorem t14861_ok : checkTreeNode 11 72 7 [3,0,1,0,6,0,0,2,5,4] [] [] t14861 = true := by
  dsimp only [t14861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33786_ok]
  decide +kernel
def t14860 : CertTree := (.conflictDup 2 4 7 9)
theorem t14860_ok : checkTreeNode 11 72 7 [3,0,1,6,0,0,0,2,5,4] [] [] t14860 = true := by
  decide +kernel
def t14859 : CertTree := (.conflictDup 0 2 8 10)
theorem t14859_ok : checkTreeNode 11 72 7 [3,6,1,0,0,0,0,2,5,4] [] [] t14859 = true := by
  decide +kernel
def t14858 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t14858_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,0,2,5,4] [6] [] t14858 = true := by
  decide +kernel
def t14857 : CertTree := (.branch false t33781 [(1,t33782),(3,t33783),(4,t33784),(6,t33785)])
theorem t14857_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,0,2,6,4] [] [] t14857 = true := by
  dsimp only [t14857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33781_ok,t33782_ok,t33783_ok,t33784_ok,t33785_ok]
  decide +kernel
def t14856 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14856_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,6,2,0,4] [] [] t14856 = true := by
  decide +kernel
def t14855 : CertTree := (.branch false t33776 [(1,t33777),(3,t33778),(6,t33779),(8,t33780)])
theorem t14855_ok : checkTreeNode 11 72 7 [3,0,1,0,6,5,0,2,0,4] [] [] t14855 = true := by
  dsimp only [t14855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33776_ok,t33777_ok,t33778_ok,t33779_ok,t33780_ok]
  decide +kernel
def t14854 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t14854_ok : checkTreeNode 11 72 7 [3,0,1,6,0,5,0,2,0,4] [] [] t14854 = true := by
  decide +kernel
def t14853 : CertTree := (.advance 1 3 t33775)
theorem t14853_ok : checkTreeNode 11 72 7 [3,6,1,0,0,5,0,2,0,4] [] [] t14853 = true := by
  dsimp only [t14853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33775_ok]
  decide +kernel
def t14852 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t14852_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,0,2,0,4] [6] [] t14852 = true := by
  decide +kernel
def t14851 : CertTree := (.branch false t33770 [(1,t33771),(3,t33772),(5,t33773),(6,t33774)])
theorem t14851_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,0,2,6,4] [] [] t14851 = true := by
  dsimp only [t14851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33770_ok,t33771_ok,t33772_ok,t33773_ok,t33774_ok]
  decide +kernel
def t14850 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14850_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,6,2,0,4] [] [] t14850 = true := by
  decide +kernel
def t14849 : CertTree := (.branch false t33765 [(1,t33766),(3,t33767),(6,t33768),(8,t33769)])
theorem t14849_ok : checkTreeNode 11 72 7 [3,0,1,0,5,6,0,2,0,4] [] [] t14849 = true := by
  dsimp only [t14849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33765_ok,t33766_ok,t33767_ok,t33768_ok,t33769_ok]
  decide +kernel
def t14848 : CertTree := (.dual 10002 [(313,p 0xa949415548314398818c3162882),(937,p 0xa949415447314318818c3162882),(1875,p 0x4a52)] [])
theorem t14848_ok : checkTreeNode 11 72 7 [3,0,1,6,5,0,0,2,0,4] [] [] t14848 = true := by
  decide +kernel
def t14847 : CertTree := (.advance 1 3 t33764)
theorem t14847_ok : checkTreeNode 11 72 7 [3,6,1,0,5,0,0,2,0,4] [] [] t14847 = true := by
  dsimp only [t14847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33764_ok]
  decide +kernel
def t14846 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t14846_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,0,2,0,4] [6] [] t14846 = true := by
  decide +kernel
def t14845 : CertTree := (.branch false t33758 [(3,t33759),(4,t33760),(5,t33761),(6,t33762),(8,t33763)])
theorem t14845_ok : checkTreeNode 11 72 7 [3,5,1,0,0,0,0,2,0,4] [] [] t14845 = true := by
  dsimp only [t14845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33758_ok,t33759_ok,t33760_ok,t33761_ok,t33762_ok,t33763_ok]
  decide +kernel
def t5040 : CertTree := (.branch false t14901 [(1,t14902),(3,t14903),(4,t14904),(5,t14905),(6,t14906)])
theorem t5040_ok : checkTreeNode 11 72 6 [4,0,1,0,0,0,0,2,5,3] [] [] t5040 = true := by
  dsimp only [t5040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14901_ok,t14902_ok,t14903_ok,t14904_ok,t14905_ok,t14906_ok]
  decide +kernel
def t5039 : CertTree := (.dual 6 [(1,p 0x15292814939144b1483122082)] [])
theorem t5039_ok : checkTreeNode 11 72 6 [4,0,1,0,0,0,5,2,0,3] [] [] t5039 = true := by
  decide +kernel
def t5038 : CertTree := (.branch false t14895 [(1,t14896),(3,t14897),(4,t14898),(6,t14899),(8,t14900)])
theorem t5038_ok : checkTreeNode 11 72 6 [4,0,1,0,0,5,0,2,0,3] [] [] t5038 = true := by
  dsimp only [t5038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14895_ok,t14896_ok,t14897_ok,t14898_ok,t14899_ok,t14900_ok]
  decide +kernel
def t5037 : CertTree := (.branch false t14889 [(1,t14890),(3,t14891),(5,t14892),(6,t14893),(8,t14894)])
theorem t5037_ok : checkTreeNode 11 72 6 [4,0,1,0,5,0,0,2,0,3] [] [] t5037 = true := by
  dsimp only [t5037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14889_ok,t14890_ok,t14891_ok,t14892_ok,t14893_ok,t14894_ok]
  decide +kernel
def t5036 : CertTree := (.dual 6 [(1,p 0x1529282a89a314818a3122082)] [])
theorem t5036_ok : checkTreeNode 11 72 6 [4,0,1,5,0,0,0,2,0,3] [] [] t5036 = true := by
  decide +kernel
def t5035 : CertTree := (.advance 1 3 t14888)
theorem t5035_ok : checkTreeNode 11 72 6 [4,5,1,0,0,0,0,2,0,3] [] [] t5035 = true := by
  dsimp only [t5035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14888_ok]
  decide +kernel
def t5034 : CertTree := (.dual 30 [(1,p 0x2a525055544f1883162882),(2,p 0x2a52505513cd1483122082),(2,p 0xa94940f3cd14840e1882),(1,p 0x14948f34b10840a1082)] [])
theorem t5034_ok : checkTreeNode 11 72 6 [4,0,1,0,0,0,0,2,0,3] [5] [] t5034 = true := by
  decide +kernel
def t5005 : CertTree := (.branch false t14858 [(1,t14859),(3,t14860),(4,t14861),(5,t14862),(6,t14863)])
theorem t5005_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,0,2,5,4] [] [] t5005 = true := by
  dsimp only [t5005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14858_ok,t14859_ok,t14860_ok,t14861_ok,t14862_ok,t14863_ok]
  decide +kernel
def t5004 : CertTree := (.dual 6 [(1,p 0x15292814939144b1483122082)] [])
theorem t5004_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,5,2,0,4] [] [] t5004 = true := by
  decide +kernel
def t5003 : CertTree := (.branch false t14852 [(1,t14853),(3,t14854),(4,t14855),(6,t14856),(8,t14857)])
theorem t5003_ok : checkTreeNode 11 72 6 [3,0,1,0,0,5,0,2,0,4] [] [] t5003 = true := by
  dsimp only [t5003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14852_ok,t14853_ok,t14854_ok,t14855_ok,t14856_ok,t14857_ok]
  decide +kernel
def t5002 : CertTree := (.branch false t14846 [(1,t14847),(3,t14848),(5,t14849),(6,t14850),(8,t14851)])
theorem t5002_ok : checkTreeNode 11 72 6 [3,0,1,0,5,0,0,2,0,4] [] [] t5002 = true := by
  dsimp only [t5002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14846_ok,t14847_ok,t14848_ok,t14849_ok,t14850_ok,t14851_ok]
  decide +kernel
def t5001 : CertTree := (.dual 6 [(1,p 0x1529282a89a314818a3122082)] [])
theorem t5001_ok : checkTreeNode 11 72 6 [3,0,1,5,0,0,0,2,0,4] [] [] t5001 = true := by
  decide +kernel
def t5000 : CertTree := (.advance 1 3 t14845)
theorem t5000_ok : checkTreeNode 11 72 6 [3,5,1,0,0,0,0,2,0,4] [] [] t5000 = true := by
  dsimp only [t5000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14845_ok]
  decide +kernel
def t4999 : CertTree := (.dual 30 [(1,p 0x2a525055544f1883162882),(2,p 0x2a52505513cd1483122082),(2,p 0xa94940f3cd14840e1882),(1,p 0x14948f34b10840a1082)] [])
theorem t4999_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,0,2,0,4] [5] [] t4999 = true := by
  decide +kernel
def t1315 : CertTree := (.dual 9999 [(833,p 0x2a52505533c629031462c9),(417,p 0x2a52504d13462903146249),(208,p 0x2a525044f3452902946249),(209,p 0x29291e318c1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t1315_ok : checkTreeNode 11 72 5 [0,0,1,4,0,0,0,2,0,3] [] [] t1315 = true := by
  decide +kernel
def t1314 : CertTree := (.dual 8 [(1,p 0x2a525045134b1483084107),(1,p 0x2a52504513491083084107),(2,p 0xa5283)] [])
theorem t1314_ok : checkTreeNode 11 72 5 [0,4,1,0,0,0,0,2,0,3] [] [] t1314 = true := by
  decide +kernel
def t1313 : CertTree := (.branch false t5034 [(1,t5035),(3,t5036),(4,t5037),(5,t5038),(6,t5039),(8,t5040)])
theorem t1313_ok : checkTreeNode 11 72 5 [4,0,1,0,0,0,0,2,0,3] [] [] t1313 = true := by
  dsimp only [t1313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5034_ok,t5035_ok,t5036_ok,t5037_ok,t5038_ok,t5039_ok,t5040_ok]
  decide +kernel
def t1312 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa89e31062cb),(2,p 0x54a4a0aa279a2906249),(2,p 0x1529281e79a29081c7),(1,p 0x29291e6962108145),(9,p 0x3)] [])
theorem t1312_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,0,2,0,3] [4] [] t1312 = true := by
  decide +kernel
def t1295 : CertTree := (.branch false t4999 [(1,t5000),(3,t5001),(4,t5002),(5,t5003),(6,t5004),(8,t5005)])
theorem t1295_ok : checkTreeNode 11 72 5 [3,0,1,0,0,0,0,2,0,4] [] [] t1295 = true := by
  dsimp only [t1295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4999_ok,t5000_ok,t5001_ok,t5002_ok,t5003_ok,t5004_ok,t5005_ok]
  decide +kernel
end Pure11L72
