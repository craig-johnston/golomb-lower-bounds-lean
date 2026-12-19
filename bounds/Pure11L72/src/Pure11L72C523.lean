import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229306 : CertTree := (.conflictDup 1 4 6 10)
theorem t229306_ok : checkTreeNode 11 72 17 [1,5,4,16,7,13,8,3,12,2] [] [] t229306 = true := by
  decide +kernel
def t229305 : CertTree := (.dual 1 [] [])
theorem t229305_ok : checkTreeNode 11 72 17 [1,5,4,0,7,13,8,3,12,2] [16] [] t229305 = true := by
  decide +kernel
def t227288 : CertTree := (.branch false t229305 [(3,t229306)])
theorem t227288_ok : checkTreeNode 11 72 16 [1,5,4,0,7,13,8,3,12,2] [] [] t227288 = true := by
  dsimp only [t227288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229305_ok,t229306_ok]
  decide +kernel
def t223507 : CertTree := (.conflictDup 5 7 7 9)
theorem t223507_ok : checkTreeNode 11 72 15 [1,6,4,0,5,8,9,3,14,2] [] [] t223507 = true := by
  decide +kernel
def t223506 : CertTree := (.conflictDup 0 4 4 8)
theorem t223506_ok : checkTreeNode 11 72 15 [1,6,4,14,5,8,9,3,0,2] [] [] t223506 = true := by
  decide +kernel
def t223505 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t223505_ok : checkTreeNode 11 72 15 [1,6,4,0,5,8,9,3,0,2] [14] [] t223505 = true := by
  decide +kernel
def t223504 : CertTree := (.conflictDup 4 6 7 10)
theorem t223504_ok : checkTreeNode 11 72 15 [1,5,4,13,12,7,8,3,14,2] [] [] t223504 = true := by
  decide +kernel
def t223503 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t223503_ok : checkTreeNode 11 72 15 [1,5,4,13,12,7,8,3,0,2] [14] [] t223503 = true := by
  decide +kernel
def t223502 : CertTree := (.conflictDup 2 4 8 10)
theorem t223502_ok : checkTreeNode 11 72 15 [1,5,4,12,13,7,8,3,14,2] [] [] t223502 = true := by
  decide +kernel
def t223501 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t223501_ok : checkTreeNode 11 72 15 [1,5,4,12,13,7,8,3,0,2] [14] [] t223501 = true := by
  decide +kernel
def t223500 : CertTree := (.advance 7 9 t227288)
theorem t223500_ok : checkTreeNode 11 72 15 [1,5,4,0,7,13,8,3,12,2] [] [] t223500 = true := by
  dsimp only [t223500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227288_ok]
  decide +kernel
def t223499 : CertTree := (.conflictDup 2 4 7 10)
theorem t223499_ok : checkTreeNode 11 72 15 [1,5,4,14,7,12,8,3,13,2] [] [] t223499 = true := by
  decide +kernel
def t223498 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t223498_ok : checkTreeNode 11 72 15 [1,5,4,0,7,12,8,3,13,2] [14] [] t223498 = true := by
  decide +kernel
def t214607 : CertTree := (.conflictDup 3 6 6 9)
theorem t214607_ok : checkTreeNode 11 72 14 [1,0,4,10,5,7,13,3,6,2] [] [] t214607 = true := by
  decide +kernel
def t214606 : CertTree := (.conflictDup 0 2 2 4)
theorem t214606_ok : checkTreeNode 11 72 14 [1,13,4,10,5,7,0,3,6,2] [] [] t214606 = true := by
  decide +kernel
def t214605 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t214605_ok : checkTreeNode 11 72 14 [1,0,4,10,5,7,0,3,6,2] [13] [] t214605 = true := by
  decide +kernel
def t214604 : CertTree := (.conflictDup 4 6 8 10)
theorem t214604_ok : checkTreeNode 11 72 14 [1,7,4,0,5,10,6,3,13,2] [] [] t214604 = true := by
  decide +kernel
def t214603 : CertTree := (.conflictDup 1 4 4 8)
theorem t214603_ok : checkTreeNode 11 72 14 [1,7,4,13,5,10,6,3,0,2] [] [] t214603 = true := by
  decide +kernel
def t214602 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t214602_ok : checkTreeNode 11 72 14 [1,7,4,0,5,10,6,3,0,2] [13] [] t214602 = true := by
  decide +kernel
def t214601 : CertTree := (.branch false t223505 [(3,t223506),(8,t223507)])
theorem t214601_ok : checkTreeNode 11 72 14 [1,6,4,0,5,8,9,3,0,2] [] [] t214601 = true := by
  dsimp only [t214601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223505_ok,t223506_ok,t223507_ok]
  decide +kernel
def t214600 : CertTree := (.conflictDup 5 7 8 10)
theorem t214600_ok : checkTreeNode 11 72 14 [1,5,4,0,12,7,8,3,13,2] [] [] t214600 = true := by
  decide +kernel
def t214599 : CertTree := (.branch false t223503 [(8,t223504)])
theorem t214599_ok : checkTreeNode 11 72 14 [1,5,4,13,12,7,8,3,0,2] [] [] t214599 = true := by
  dsimp only [t214599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223503_ok,t223504_ok]
  decide +kernel
def t214598 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t214598_ok : checkTreeNode 11 72 14 [1,5,4,0,12,7,8,3,0,2] [13] [] t214598 = true := by
  decide +kernel
def t214597 : CertTree := (.conflictDup 5 7 8 10)
theorem t214597_ok : checkTreeNode 11 72 14 [1,5,4,12,0,7,8,3,13,2] [] [] t214597 = true := by
  decide +kernel
def t214596 : CertTree := (.branch false t223501 [(8,t223502)])
theorem t214596_ok : checkTreeNode 11 72 14 [1,5,4,12,13,7,8,3,0,2] [] [] t214596 = true := by
  dsimp only [t214596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223501_ok,t223502_ok]
  decide +kernel
def t214595 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t214595_ok : checkTreeNode 11 72 14 [1,5,4,12,0,7,8,3,0,2] [13] [] t214595 = true := by
  decide +kernel
def t214594 : CertTree := (.advance 8 10 t223500)
theorem t214594_ok : checkTreeNode 11 72 14 [1,5,4,0,7,13,8,3,12,2] [] [] t214594 = true := by
  dsimp only [t214594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223500_ok]
  decide +kernel
def t214593 : CertTree := (.conflictDup 2 4 7 10)
theorem t214593_ok : checkTreeNode 11 72 14 [1,5,4,13,7,0,8,3,12,2] [] [] t214593 = true := by
  decide +kernel
def t214592 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t214592_ok : checkTreeNode 11 72 14 [1,5,4,0,7,0,8,3,12,2] [13] [] t214592 = true := by
  decide +kernel
def t214591 : CertTree := (.branch false t223498 [(3,t223499)])
theorem t214591_ok : checkTreeNode 11 72 14 [1,5,4,0,7,12,8,3,13,2] [] [] t214591 = true := by
  dsimp only [t214591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223498_ok,t223499_ok]
  decide +kernel
def t214590 : CertTree := (.conflictDup 0 4 5 8)
theorem t214590_ok : checkTreeNode 11 72 14 [1,5,4,13,7,12,8,3,0,2] [] [] t214590 = true := by
  decide +kernel
def t214589 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t214589_ok : checkTreeNode 11 72 14 [1,5,4,0,7,12,8,3,0,2] [13] [] t214589 = true := by
  decide +kernel
def t214588 : CertTree := (.conflictDup 2 4 7 9)
theorem t214588_ok : checkTreeNode 11 72 14 [1,5,4,12,7,0,8,3,13,2] [] [] t214588 = true := by
  decide +kernel
def t214587 : CertTree := (.conflictDup 1 4 5 7)
theorem t214587_ok : checkTreeNode 11 72 14 [1,5,4,12,7,13,8,3,0,2] [] [] t214587 = true := by
  decide +kernel
def t214586 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t214586_ok : checkTreeNode 11 72 14 [1,5,4,12,7,0,8,3,0,2] [13] [] t214586 = true := by
  decide +kernel
def t214527 : CertTree := (.conflictDup 3 5 6 8)
theorem t214527_ok : checkTreeNode 11 72 14 [1,10,0,9,7,5,3,13,4,2] [] [] t214527 = true := by
  decide +kernel
def t214526 : CertTree := (.conflictDup 0 3 3 7)
theorem t214526_ok : checkTreeNode 11 72 14 [1,10,13,9,7,5,3,0,4,2] [] [] t214526 = true := by
  decide +kernel
def t214525 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t214525_ok : checkTreeNode 11 72 14 [1,10,0,9,7,5,3,0,4,2] [13] [] t214525 = true := by
  decide +kernel
def t214524 : CertTree := (.conflictDup 1 3 7 10)
theorem t214524_ok : checkTreeNode 11 72 14 [1,10,9,0,7,5,3,13,4,2] [] [] t214524 = true := by
  decide +kernel
def t214523 : CertTree := (.conflictDup 0 3 3 5)
theorem t214523_ok : checkTreeNode 11 72 14 [1,10,9,13,7,5,3,0,4,2] [] [] t214523 = true := by
  decide +kernel
def t214522 : CertTree := (.dual 12 [(1,p 0x15290714830a41478e41852082902)] [])
theorem t214522_ok : checkTreeNode 11 72 14 [1,10,9,0,7,5,3,0,4,2] [13] [] t214522 = true := by
  decide +kernel
def t214521 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t214521_ok : checkTreeNode 11 72 14 [1,9,0,11,7,5,3,13,4,2] [] [] t214521 = true := by
  decide +kernel
def t214520 : CertTree := (.conflictDup 0 3 3 6)
theorem t214520_ok : checkTreeNode 11 72 14 [1,9,13,11,7,5,3,0,4,2] [] [] t214520 = true := by
  decide +kernel
def t214519 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t214519_ok : checkTreeNode 11 72 14 [1,9,0,11,7,5,3,0,4,2] [13] [] t214519 = true := by
  decide +kernel
def t214518 : CertTree := (.conflictDup 1 3 6 9)
theorem t214518_ok : checkTreeNode 11 72 14 [1,9,11,0,7,5,3,13,4,2] [] [] t214518 = true := by
  decide +kernel
def t214517 : CertTree := (.conflictDup 1 3 3 5)
theorem t214517_ok : checkTreeNode 11 72 14 [1,9,11,13,7,5,3,0,4,2] [] [] t214517 = true := by
  decide +kernel
def t214516 : CertTree := (.dual 8 [(1,p 0x2a520e25061a2106),(4,p 0x2108)] [])
theorem t214516_ok : checkTreeNode 11 72 14 [1,9,11,0,7,5,3,0,4,2] [13] [] t214516 = true := by
  decide +kernel
def t214515 : CertTree := (.conflictDup 2 4 7 10)
theorem t214515_ok : checkTreeNode 11 72 14 [1,10,12,7,9,5,3,13,4,2] [] [] t214515 = true := by
  decide +kernel
def t214514 : CertTree := (.dual 9 [(1,p 0x54a41c520c)] [])
theorem t214514_ok : checkTreeNode 11 72 14 [1,10,12,7,9,5,3,0,4,2] [13] [] t214514 = true := by
  decide +kernel
def t214513 : CertTree := (.conflictDup 3 5 7 9)
theorem t214513_ok : checkTreeNode 11 72 14 [1,11,9,7,10,5,3,13,4,2] [] [] t214513 = true := by
  decide +kernel
def t214512 : CertTree := (.dual 9 [(1,p 0x54a41c520c)] [])
theorem t214512_ok : checkTreeNode 11 72 14 [1,11,9,7,10,5,3,0,4,2] [13] [] t214512 = true := by
  decide +kernel
def t196395 : CertTree := (.branch false t214605 [(1,t214606),(6,t214607)])
theorem t196395_ok : checkTreeNode 11 72 13 [1,0,4,10,5,7,0,3,6,2] [] [] t196395 = true := by
  dsimp only [t196395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214605_ok,t214606_ok,t214607_ok]
  decide +kernel
def t196394 : CertTree := (.branch false t214602 [(3,t214603),(8,t214604)])
theorem t196394_ok : checkTreeNode 11 72 13 [1,7,4,0,5,10,6,3,0,2] [] [] t196394 = true := by
  dsimp only [t196394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214602_ok,t214603_ok,t214604_ok]
  decide +kernel
def t196393 : CertTree := (.advance 4 6 t214601)
theorem t196393_ok : checkTreeNode 11 72 13 [1,6,4,0,5,8,9,3,0,2] [] [] t196393 = true := by
  dsimp only [t196393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214601_ok]
  decide +kernel
def t196392 : CertTree := (.conflictDup 5 7 7 9)
theorem t196392_ok : checkTreeNode 11 72 13 [1,5,4,0,0,7,8,3,12,2] [] [] t196392 = true := by
  decide +kernel
def t196391 : CertTree := (.branch false t214598 [(3,t214599),(8,t214600)])
theorem t196391_ok : checkTreeNode 11 72 13 [1,5,4,0,12,7,8,3,0,2] [] [] t196391 = true := by
  dsimp only [t196391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214598_ok,t214599_ok,t214600_ok]
  decide +kernel
def t196390 : CertTree := (.branch false t214595 [(4,t214596),(8,t214597)])
theorem t196390_ok : checkTreeNode 11 72 13 [1,5,4,12,0,7,8,3,0,2] [] [] t196390 = true := by
  dsimp only [t196390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214595_ok,t214596_ok,t214597_ok]
  decide +kernel
def t196389 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t196389_ok : checkTreeNode 11 72 13 [1,5,4,0,0,7,8,3,0,2] [12] [] t196389 = true := by
  decide +kernel
def t196388 : CertTree := (.conflictDup 4 6 6 8)
theorem t196388_ok : checkTreeNode 11 72 13 [1,5,4,0,8,7,12,3,11,2] [] [] t196388 = true := by
  decide +kernel
def t196387 : CertTree := (.conflictDup 2 4 7 10)
theorem t196387_ok : checkTreeNode 11 72 13 [1,5,4,12,8,7,0,3,11,2] [] [] t196387 = true := by
  decide +kernel
def t196386 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t196386_ok : checkTreeNode 11 72 13 [1,5,4,0,8,7,0,3,11,2] [12] [] t196386 = true := by
  decide +kernel
def t196385 : CertTree := (.conflictDup 6 8 8 10)
theorem t196385_ok : checkTreeNode 11 72 13 [1,5,4,0,8,7,11,3,12,2] [] [] t196385 = true := by
  decide +kernel
def t196384 : CertTree := (.conflictDup 1 4 5 8)
theorem t196384_ok : checkTreeNode 11 72 13 [1,5,4,12,8,7,11,3,0,2] [] [] t196384 = true := by
  decide +kernel
def t196383 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t196383_ok : checkTreeNode 11 72 13 [1,5,4,0,8,7,11,3,0,2] [12] [] t196383 = true := by
  decide +kernel
def t196382 : CertTree := (.branch false t214592 [(3,t214593),(5,t214594)])
theorem t196382_ok : checkTreeNode 11 72 13 [1,5,4,0,7,0,8,3,12,2] [] [] t196382 = true := by
  dsimp only [t196382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214592_ok,t214593_ok,t214594_ok]
  decide +kernel
def t196381 : CertTree := (.branch false t214589 [(3,t214590),(8,t214591)])
theorem t196381_ok : checkTreeNode 11 72 13 [1,5,4,0,7,12,8,3,0,2] [] [] t196381 = true := by
  dsimp only [t196381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214589_ok,t214590_ok,t214591_ok]
  decide +kernel
def t196380 : CertTree := (.branch false t214586 [(5,t214587),(8,t214588)])
theorem t196380_ok : checkTreeNode 11 72 13 [1,5,4,12,7,0,8,3,0,2] [] [] t196380 = true := by
  dsimp only [t196380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214586_ok,t214587_ok,t214588_ok]
  decide +kernel
def t196379 : CertTree := (.dual 9997 [(247,p 0x54a4a0524e4c831468a41852082902),(185,p 0x54a4a0524e4c831458a41852082902),(617,p 0x54a4a0524e4c831458a41842082102),(247,p 0x54a4a0524e44831458a41842082102),(185,p 0x54a4a0524e44731458a41842082102),(62,p 0x4a52)] [])
theorem t196379_ok : checkTreeNode 11 72 13 [1,5,4,0,7,0,8,3,0,2] [12] [] t196379 = true := by
  decide +kernel
def t196378 : CertTree := (.conflictDup 4 6 6 8)
theorem t196378_ok : checkTreeNode 11 72 13 [1,5,4,0,7,8,12,3,11,2] [] [] t196378 = true := by
  decide +kernel
def t196377 : CertTree := (.conflictDup 2 4 7 10)
theorem t196377_ok : checkTreeNode 11 72 13 [1,5,4,12,7,8,0,3,11,2] [] [] t196377 = true := by
  decide +kernel
def t196376 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t196376_ok : checkTreeNode 11 72 13 [1,5,4,0,7,8,0,3,11,2] [12] [] t196376 = true := by
  decide +kernel
def t196375 : CertTree := (.conflictDup 6 8 8 10)
theorem t196375_ok : checkTreeNode 11 72 13 [1,5,4,0,7,8,11,3,12,2] [] [] t196375 = true := by
  decide +kernel
def t196374 : CertTree := (.conflictDup 0 4 5 8)
theorem t196374_ok : checkTreeNode 11 72 13 [1,5,4,12,7,8,11,3,0,2] [] [] t196374 = true := by
  decide +kernel
def t196373 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t196373_ok : checkTreeNode 11 72 13 [1,5,4,0,7,8,11,3,0,2] [12] [] t196373 = true := by
  decide +kernel
def t196343 : CertTree := (.branch false t214525 [(2,t214526),(7,t214527)])
theorem t196343_ok : checkTreeNode 11 72 13 [1,10,0,9,7,5,3,0,4,2] [] [] t196343 = true := by
  dsimp only [t196343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214525_ok,t214526_ok,t214527_ok]
  decide +kernel
def t196342 : CertTree := (.branch false t214522 [(3,t214523),(7,t214524)])
theorem t196342_ok : checkTreeNode 11 72 13 [1,10,9,0,7,5,3,0,4,2] [] [] t196342 = true := by
  dsimp only [t196342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214522_ok,t214523_ok,t214524_ok]
  decide +kernel
def t196341 : CertTree := (.branch false t214519 [(2,t214520),(7,t214521)])
theorem t196341_ok : checkTreeNode 11 72 13 [1,9,0,11,7,5,3,0,4,2] [] [] t196341 = true := by
  dsimp only [t196341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214519_ok,t214520_ok,t214521_ok]
  decide +kernel
def t196340 : CertTree := (.branch false t214516 [(3,t214517),(7,t214518)])
theorem t196340_ok : checkTreeNode 11 72 13 [1,9,11,0,7,5,3,0,4,2] [] [] t196340 = true := by
  dsimp only [t196340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214516_ok,t214517_ok,t214518_ok]
  decide +kernel
def t196339 : CertTree := (.conflictDup 3 5 7 9)
theorem t196339_ok : checkTreeNode 11 72 13 [1,10,0,7,9,5,3,12,4,2] [] [] t196339 = true := by
  decide +kernel
def t196338 : CertTree := (.branch false t214514 [(7,t214515)])
theorem t196338_ok : checkTreeNode 11 72 13 [1,10,12,7,9,5,3,0,4,2] [] [] t196338 = true := by
  dsimp only [t196338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214514_ok,t214515_ok]
  decide +kernel
def t196337 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t196337_ok : checkTreeNode 11 72 13 [1,10,0,7,9,5,3,0,4,2] [12] [] t196337 = true := by
  decide +kernel
def t196336 : CertTree := (.branch false t214512 [(7,t214513)])
theorem t196336_ok : checkTreeNode 11 72 13 [1,11,9,7,10,5,3,0,4,2] [] [] t196336 = true := by
  dsimp only [t196336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214512_ok,t214513_ok]
  decide +kernel
def t196335 : CertTree := (.conflictDup 2 4 7 9)
theorem t196335_ok : checkTreeNode 11 72 13 [1,10,9,7,0,5,3,12,4,2] [] [] t196335 = true := by
  decide +kernel
def t196334 : CertTree := (.conflictDup 0 3 4 7)
theorem t196334_ok : checkTreeNode 11 72 13 [1,10,9,7,12,5,3,0,4,2] [] [] t196334 = true := by
  decide +kernel
def t196333 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t196333_ok : checkTreeNode 11 72 13 [1,10,9,7,0,5,3,0,4,2] [12] [] t196333 = true := by
  decide +kernel
def t196332 : CertTree := (.conflictDup 4 6 7 10)
theorem t196332_ok : checkTreeNode 11 72 13 [1,9,0,7,12,5,3,11,4,2] [] [] t196332 = true := by
  decide +kernel
def t196331 : CertTree := (.conflictDup 2 4 5 8)
theorem t196331_ok : checkTreeNode 11 72 13 [1,9,12,7,0,5,3,11,4,2] [] [] t196331 = true := by
  decide +kernel
def t196330 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t196330_ok : checkTreeNode 11 72 13 [1,9,0,7,0,5,3,11,4,2] [12] [] t196330 = true := by
  decide +kernel
def t196329 : CertTree := (.conflictDup 3 5 7 10)
theorem t196329_ok : checkTreeNode 11 72 13 [1,9,0,7,11,5,3,12,4,2] [] [] t196329 = true := by
  decide +kernel
def t196328 : CertTree := (.conflictDup 2 4 4 7)
theorem t196328_ok : checkTreeNode 11 72 13 [1,9,12,7,11,5,3,0,4,2] [] [] t196328 = true := by
  decide +kernel
def t196327 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t196327_ok : checkTreeNode 11 72 13 [1,9,0,7,11,5,3,0,4,2] [12] [] t196327 = true := by
  decide +kernel
def t196326 : CertTree := (.conflictDup 2 4 7 10)
theorem t196326_ok : checkTreeNode 11 72 13 [1,9,11,7,0,5,3,12,4,2] [] [] t196326 = true := by
  decide +kernel
def t196325 : CertTree := (.conflictDup 1 3 4 7)
theorem t196325_ok : checkTreeNode 11 72 13 [1,9,11,7,12,5,3,0,4,2] [] [] t196325 = true := by
  decide +kernel
def t196324 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c62902946)] [])
theorem t196324_ok : checkTreeNode 11 72 13 [1,9,11,7,0,5,3,0,4,2] [12] [] t196324 = true := by
  decide +kernel
def t196323 : CertTree := (.conflictDup 0 3 7 10)
theorem t196323_ok : checkTreeNode 11 72 13 [1,10,7,9,0,5,3,12,4,2] [] [] t196323 = true := by
  decide +kernel
def t196322 : CertTree := (.conflictDup 1 3 4 6)
theorem t196322_ok : checkTreeNode 11 72 13 [1,10,7,9,12,5,3,0,4,2] [] [] t196322 = true := by
  decide +kernel
def t196321 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t196321_ok : checkTreeNode 11 72 13 [1,10,7,9,0,5,3,0,4,2] [12] [] t196321 = true := by
  decide +kernel
def t196320 : CertTree := (.conflictDup 2 4 7 10)
theorem t196320_ok : checkTreeNode 11 72 13 [1,9,7,11,0,5,3,12,4,2] [] [] t196320 = true := by
  decide +kernel
def t196319 : CertTree := (.conflictDup 0 3 4 6)
theorem t196319_ok : checkTreeNode 11 72 13 [1,9,7,11,12,5,3,0,4,2] [] [] t196319 = true := by
  decide +kernel
def t196318 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c62902946)] [])
theorem t196318_ok : checkTreeNode 11 72 13 [1,9,7,11,0,5,3,0,4,2] [12] [] t196318 = true := by
  decide +kernel
def t167932 : CertTree := (.advance 4 6 t196395)
theorem t167932_ok : checkTreeNode 11 72 12 [1,0,4,10,5,7,0,3,6,2] [] [] t167932 = true := by
  dsimp only [t167932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196395_ok]
  decide +kernel
def t167931 : CertTree := (.advance 0 3 t196394)
theorem t167931_ok : checkTreeNode 11 72 12 [1,7,4,0,5,10,6,3,0,2] [] [] t167931 = true := by
  dsimp only [t167931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196394_ok]
  decide +kernel
def t167930 : CertTree := (.advance 6 8 t196393)
theorem t167930_ok : checkTreeNode 11 72 12 [1,6,4,0,5,8,9,3,0,2] [] [] t167930 = true := by
  dsimp only [t167930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196393_ok]
  decide +kernel
def t167929 : CertTree := (.branch false t196389 [(3,t196390),(4,t196391),(8,t196392)])
theorem t167929_ok : checkTreeNode 11 72 12 [1,5,4,0,0,7,8,3,0,2] [] [] t167929 = true := by
  dsimp only [t167929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196389_ok,t196390_ok,t196391_ok,t196392_ok]
  decide +kernel
def t167928 : CertTree := (.branch false t196386 [(3,t196387),(6,t196388)])
theorem t167928_ok : checkTreeNode 11 72 12 [1,5,4,0,8,7,0,3,11,2] [] [] t167928 = true := by
  dsimp only [t167928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196386_ok,t196387_ok,t196388_ok]
  decide +kernel
def t167927 : CertTree := (.branch false t196383 [(3,t196384),(8,t196385)])
theorem t167927_ok : checkTreeNode 11 72 12 [1,5,4,0,8,7,11,3,0,2] [] [] t167927 = true := by
  dsimp only [t167927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196383_ok,t196384_ok,t196385_ok]
  decide +kernel
def t167926 : CertTree := (.conflictDup 2 4 4 6)
theorem t167926_ok : checkTreeNode 11 72 12 [1,5,4,11,8,7,0,3,0,2] [] [] t167926 = true := by
  decide +kernel
def t167925 : CertTree := (.dual 9999 [(833,p 0x54a4a0890730739468a41842082102),(1667,p 0xa9294111ce6122106),(833,p 0x14948739c2108)] [])
theorem t167925_ok : checkTreeNode 11 72 12 [1,5,4,0,8,7,0,3,0,2] [11] [] t167925 = true := by
  decide +kernel
def t167924 : CertTree := (.branch false t196379 [(3,t196380),(5,t196381),(8,t196382)])
theorem t167924_ok : checkTreeNode 11 72 12 [1,5,4,0,7,0,8,3,0,2] [] [] t167924 = true := by
  dsimp only [t167924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196379_ok,t196380_ok,t196381_ok,t196382_ok]
  decide +kernel
def t167923 : CertTree := (.branch false t196376 [(3,t196377),(6,t196378)])
theorem t167923_ok : checkTreeNode 11 72 12 [1,5,4,0,7,8,0,3,11,2] [] [] t167923 = true := by
  dsimp only [t167923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196376_ok,t196377_ok,t196378_ok]
  decide +kernel
def t167922 : CertTree := (.branch false t196373 [(3,t196374),(8,t196375)])
theorem t167922_ok : checkTreeNode 11 72 12 [1,5,4,0,7,8,11,3,0,2] [] [] t167922 = true := by
  dsimp only [t167922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196373_ok,t196374_ok,t196375_ok]
  decide +kernel
def t167921 : CertTree := (.conflictDup 2 4 4 6)
theorem t167921_ok : checkTreeNode 11 72 12 [1,5,4,11,7,8,0,3,0,2] [] [] t167921 = true := by
  decide +kernel
def t167920 : CertTree := (.dual 9999 [(833,p 0x54a4a0890730739468a41842082102),(1667,p 0xa9294111ce6122106),(833,p 0x14948739c2108)] [])
theorem t167920_ok : checkTreeNode 11 72 12 [1,5,4,0,7,8,0,3,0,2] [11] [] t167920 = true := by
  decide +kernel
def t167834 : CertTree := (.conflictDup 4 7 7 9)
theorem t167834_ok : checkTreeNode 11 72 12 [1,0,10,9,7,5,3,11,4,2] [] [] t167834 = true := by
  decide +kernel
def t167833 : CertTree := (.conflictDup 0 2 4 6)
theorem t167833_ok : checkTreeNode 11 72 12 [1,11,10,9,7,5,3,0,4,2] [] [] t167833 = true := by
  decide +kernel
def t167832 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t167832_ok : checkTreeNode 11 72 12 [1,0,10,9,7,5,3,0,4,2] [11] [] t167832 = true := by
  decide +kernel
def t167831 : CertTree := (.advance 4 6 t196343)
theorem t167831_ok : checkTreeNode 11 72 12 [1,10,0,9,7,5,3,0,4,2] [] [] t167831 = true := by
  dsimp only [t167831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196343_ok]
  decide +kernel
def t167830 : CertTree := (.conflictDup 3 5 7 10)
theorem t167830_ok : checkTreeNode 11 72 12 [1,0,9,10,7,5,3,11,4,2] [] [] t167830 = true := by
  decide +kernel
def t167829 : CertTree := (.conflictDup 0 2 4 6)
theorem t167829_ok : checkTreeNode 11 72 12 [1,11,9,10,7,5,3,0,4,2] [] [] t167829 = true := by
  decide +kernel
def t167828 : CertTree := (.dual 10000 [(833,p 0x54a41c520c29050e1882),(3334,p 0xa1082)] [])
theorem t167828_ok : checkTreeNode 11 72 12 [1,0,9,10,7,5,3,0,4,2] [11] [] t167828 = true := by
  decide +kernel
def t167827 : CertTree := (.advance 4 6 t196342)
theorem t167827_ok : checkTreeNode 11 72 12 [1,10,9,0,7,5,3,0,4,2] [] [] t167827 = true := by
  dsimp only [t167827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196342_ok]
  decide +kernel
def t167826 : CertTree := (.conflictDup 4 7 7 9)
theorem t167826_ok : checkTreeNode 11 72 12 [1,9,0,0,7,5,3,11,4,2] [] [] t167826 = true := by
  decide +kernel
def t167825 : CertTree := (.advance 4 6 t196341)
theorem t167825_ok : checkTreeNode 11 72 12 [1,9,0,11,7,5,3,0,4,2] [] [] t167825 = true := by
  dsimp only [t167825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196341_ok]
  decide +kernel
def t167824 : CertTree := (.advance 4 6 t196340)
theorem t167824_ok : checkTreeNode 11 72 12 [1,9,11,0,7,5,3,0,4,2] [] [] t167824 = true := by
  dsimp only [t167824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196340_ok]
  decide +kernel
def t167823 : CertTree := (.dual 10003 [(1429,p 0x15290710830b24318818c2),(4285,p 0x1218c6)] [])
theorem t167823_ok : checkTreeNode 11 72 12 [1,9,0,0,7,5,3,0,4,2] [11] [] t167823 = true := by
  decide +kernel
def t167822 : CertTree := (.branch false t196337 [(2,t196338),(7,t196339)])
theorem t167822_ok : checkTreeNode 11 72 12 [1,10,0,7,9,5,3,0,4,2] [] [] t167822 = true := by
  dsimp only [t167822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196337_ok,t196338_ok,t196339_ok]
  decide +kernel
def t167821 : CertTree := (.conflictDup 3 5 7 10)
theorem t167821_ok : checkTreeNode 11 72 12 [1,0,9,7,10,5,3,11,4,2] [] [] t167821 = true := by
  decide +kernel
def t167820 : CertTree := (.advance 0 2 t196336)
theorem t167820_ok : checkTreeNode 11 72 12 [1,11,9,7,10,5,3,0,4,2] [] [] t167820 = true := by
  dsimp only [t167820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196336_ok]
  decide +kernel
def t167819 : CertTree := (.dual 9998 [(833,p 0x54a41c520c2905162882),(1667,p 0xa1082)] [])
theorem t167819_ok : checkTreeNode 11 72 12 [1,0,9,7,10,5,3,0,4,2] [11] [] t167819 = true := by
  decide +kernel
def t167818 : CertTree := (.branch false t196333 [(4,t196334),(7,t196335)])
theorem t167818_ok : checkTreeNode 11 72 12 [1,10,9,7,0,5,3,0,4,2] [] [] t167818 = true := by
  dsimp only [t167818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196333_ok,t196334_ok,t196335_ok]
  decide +kernel
def t167817 : CertTree := (.branch false t196330 [(2,t196331),(4,t196332)])
theorem t167817_ok : checkTreeNode 11 72 12 [1,9,0,7,0,5,3,11,4,2] [] [] t167817 = true := by
  dsimp only [t167817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196330_ok,t196331_ok,t196332_ok]
  decide +kernel
def t167816 : CertTree := (.branch false t196327 [(2,t196328),(7,t196329)])
theorem t167816_ok : checkTreeNode 11 72 12 [1,9,0,7,11,5,3,0,4,2] [] [] t167816 = true := by
  dsimp only [t167816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196327_ok,t196328_ok,t196329_ok]
  decide +kernel
def t167815 : CertTree := (.branch false t196324 [(4,t196325),(7,t196326)])
theorem t167815_ok : checkTreeNode 11 72 12 [1,9,11,7,0,5,3,0,4,2] [] [] t167815 = true := by
  dsimp only [t167815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196324_ok,t196325_ok,t196326_ok]
  decide +kernel
def t167814 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t167814_ok : checkTreeNode 11 72 12 [1,9,0,7,0,5,3,0,4,2] [11] [] t167814 = true := by
  decide +kernel
def t167813 : CertTree := (.conflictDup 4 6 7 9)
theorem t167813_ok : checkTreeNode 11 72 12 [1,0,7,9,10,5,3,11,4,2] [] [] t167813 = true := by
  decide +kernel
def t167812 : CertTree := (.conflictDup 1 3 4 7)
theorem t167812_ok : checkTreeNode 11 72 12 [1,11,7,9,10,5,3,0,4,2] [] [] t167812 = true := by
  decide +kernel
def t167811 : CertTree := (.dual 9998 [(833,p 0x54a41c520c2905162882),(1667,p 0xa1082)] [])
theorem t167811_ok : checkTreeNode 11 72 12 [1,0,7,9,10,5,3,0,4,2] [11] [] t167811 = true := by
  decide +kernel
def t167810 : CertTree := (.branch false t196321 [(4,t196322),(7,t196323)])
theorem t167810_ok : checkTreeNode 11 72 12 [1,10,7,9,0,5,3,0,4,2] [] [] t167810 = true := by
  dsimp only [t167810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196321_ok,t196322_ok,t196323_ok]
  decide +kernel
def t167809 : CertTree := (.conflictDup 0 3 7 10)
theorem t167809_ok : checkTreeNode 11 72 12 [1,9,7,0,0,5,3,11,4,2] [] [] t167809 = true := by
  decide +kernel
def t167808 : CertTree := (.conflictDup 1 3 4 6)
theorem t167808_ok : checkTreeNode 11 72 12 [1,9,7,0,11,5,3,0,4,2] [] [] t167808 = true := by
  decide +kernel
def t167807 : CertTree := (.branch false t196318 [(4,t196319),(7,t196320)])
theorem t167807_ok : checkTreeNode 11 72 12 [1,9,7,11,0,5,3,0,4,2] [] [] t167807 = true := by
  dsimp only [t167807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196318_ok,t196319_ok,t196320_ok]
  decide +kernel
def t167806 : CertTree := (.dual 9 [(1,p 0x2a520e29061e68841842082102),(3,p 0x162108)] [])
theorem t167806_ok : checkTreeNode 11 72 12 [1,9,7,0,0,5,3,0,4,2] [11] [] t167806 = true := by
  decide +kernel
def t131363 : CertTree := (.dual 4 [(1,p 0xd10830e1882)] [])
theorem t131363_ok : checkTreeNode 11 72 11 [1,0,4,0,5,7,10,3,6,2] [] [] t131363 = true := by
  decide +kernel
def t131362 : CertTree := (.advance 7 10 t167932)
theorem t131362_ok : checkTreeNode 11 72 11 [1,0,4,10,5,7,0,3,6,2] [] [] t131362 = true := by
  dsimp only [t131362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167932_ok]
  decide +kernel
def t131361 : CertTree := (.conflictDup 0 2 7 10)
theorem t131361_ok : checkTreeNode 11 72 11 [1,10,4,0,5,7,0,3,6,2] [] [] t131361 = true := by
  decide +kernel
def t131360 : CertTree := (.dual 10002 [(417,p 0xa92730d1883122082),(625,p 0xa90730b14830e1882),(833,p 0x12738b14830e1882),(417,p 0x10738910830e1882)] [])
theorem t131360_ok : checkTreeNode 11 72 11 [1,0,4,0,5,7,0,3,6,2] [10] [] t131360 = true := by
  decide +kernel
def t131359 : CertTree := (.conflictDup 0 3 8 10)
theorem t131359_ok : checkTreeNode 11 72 11 [1,7,4,0,5,0,6,3,10,2] [] [] t131359 = true := by
  decide +kernel
def t131358 : CertTree := (.advance 1 3 t167931)
theorem t131358_ok : checkTreeNode 11 72 11 [1,7,4,0,5,10,6,3,0,2] [] [] t131358 = true := by
  dsimp only [t131358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167931_ok]
  decide +kernel
def t131357 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t131357_ok : checkTreeNode 11 72 11 [1,7,4,10,5,0,6,3,0,2] [] [] t131357 = true := by
  decide +kernel
def t131356 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t131356_ok : checkTreeNode 11 72 11 [1,7,4,0,5,0,6,3,0,2] [10] [] t131356 = true := by
  decide +kernel
def t131355 : CertTree := (.advance 0 3 t167930)
theorem t131355_ok : checkTreeNode 11 72 11 [1,6,4,0,5,8,9,3,0,2] [] [] t131355 = true := by
  dsimp only [t131355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167930_ok]
  decide +kernel
def t131354 : CertTree := (.advance 6 8 t167929)
theorem t131354_ok : checkTreeNode 11 72 11 [1,5,4,0,0,7,8,3,0,2] [] [] t131354 = true := by
  dsimp only [t131354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167929_ok]
  decide +kernel
def t131353 : CertTree := (.branch false t167925 [(3,t167926),(6,t167927),(8,t167928)])
theorem t131353_ok : checkTreeNode 11 72 11 [1,5,4,0,8,7,0,3,0,2] [] [] t131353 = true := by
  dsimp only [t131353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167925_ok,t167926_ok,t167927_ok,t167928_ok]
  decide +kernel
def t131352 : CertTree := (.advance 6 8 t167924)
theorem t131352_ok : checkTreeNode 11 72 11 [1,5,4,0,7,0,8,3,0,2] [] [] t131352 = true := by
  dsimp only [t131352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167924_ok]
  decide +kernel
def t131351 : CertTree := (.branch false t167920 [(3,t167921),(6,t167922),(8,t167923)])
theorem t131351_ok : checkTreeNode 11 72 11 [1,5,4,0,7,8,0,3,0,2] [] [] t131351 = true := by
  dsimp only [t131351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167920_ok,t167921_ok,t167922_ok,t167923_ok]
  decide +kernel
def t131221 : CertTree := (.conflictDup 3 5 7 10)
theorem t131221_ok : checkTreeNode 11 72 11 [1,0,0,9,7,5,3,10,4,2] [] [] t131221 = true := by
  decide +kernel
def t131220 : CertTree := (.branch false t167832 [(1,t167833),(7,t167834)])
theorem t131220_ok : checkTreeNode 11 72 11 [1,0,10,9,7,5,3,0,4,2] [] [] t131220 = true := by
  dsimp only [t131220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167832_ok,t167833_ok,t167834_ok]
  decide +kernel
def t131219 : CertTree := (.advance 0 2 t167831)
theorem t131219_ok : checkTreeNode 11 72 11 [1,10,0,9,7,5,3,0,4,2] [] [] t131219 = true := by
  dsimp only [t131219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167831_ok]
  decide +kernel
def t131218 : CertTree := (.dual 10 [(1,p 0x1529071483084146962882)] [])
theorem t131218_ok : checkTreeNode 11 72 11 [1,0,0,9,7,5,3,0,4,2] [10] [] t131218 = true := by
  decide +kernel
def t131217 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t131217_ok : checkTreeNode 11 72 11 [1,0,9,0,7,5,3,10,4,2] [] [] t131217 = true := by
  decide +kernel
def t131216 : CertTree := (.branch false t167828 [(1,t167829),(7,t167830)])
theorem t131216_ok : checkTreeNode 11 72 11 [1,0,9,10,7,5,3,0,4,2] [] [] t131216 = true := by
  dsimp only [t131216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167828_ok,t167829_ok,t167830_ok]
  decide +kernel
def t131215 : CertTree := (.advance 0 2 t167827)
theorem t131215_ok : checkTreeNode 11 72 11 [1,10,9,0,7,5,3,0,4,2] [] [] t131215 = true := by
  dsimp only [t131215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167827_ok]
  decide +kernel
def t131214 : CertTree := (.dual 10 [(1,p 0x2a520e290610828f1483122082),(2,p 0x10840a1082)] [])
theorem t131214_ok : checkTreeNode 11 72 11 [1,0,9,0,7,5,3,0,4,2] [10] [] t131214 = true := by
  decide +kernel
def t131213 : CertTree := (.branch false t167823 [(2,t167824),(3,t167825),(7,t167826)])
theorem t131213_ok : checkTreeNode 11 72 11 [1,9,0,0,7,5,3,0,4,2] [] [] t131213 = true := by
  dsimp only [t131213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167823_ok,t167824_ok,t167825_ok,t167826_ok]
  decide +kernel
def t131212 : CertTree := (.conflictDup 3 5 7 10)
theorem t131212_ok : checkTreeNode 11 72 11 [1,0,0,7,9,5,3,10,4,2] [] [] t131212 = true := by
  decide +kernel
def t131211 : CertTree := (.conflictDup 2 4 4 7)
theorem t131211_ok : checkTreeNode 11 72 11 [1,0,10,7,9,5,3,0,4,2] [] [] t131211 = true := by
  decide +kernel
def t131210 : CertTree := (.advance 0 2 t167822)
theorem t131210_ok : checkTreeNode 11 72 11 [1,10,0,7,9,5,3,0,4,2] [] [] t131210 = true := by
  dsimp only [t131210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167822_ok]
  decide +kernel
def t131209 : CertTree := (.dual 10 [(1,p 0x1529071483084146962882)] [])
theorem t131209_ok : checkTreeNode 11 72 11 [1,0,0,7,9,5,3,0,4,2] [10] [] t131209 = true := by
  decide +kernel
def t131208 : CertTree := (.conflictDup 2 4 7 10)
theorem t131208_ok : checkTreeNode 11 72 11 [1,0,9,7,0,5,3,10,4,2] [] [] t131208 = true := by
  decide +kernel
def t131207 : CertTree := (.branch false t167819 [(1,t167820),(7,t167821)])
theorem t131207_ok : checkTreeNode 11 72 11 [1,0,9,7,10,5,3,0,4,2] [] [] t131207 = true := by
  dsimp only [t131207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167819_ok,t167820_ok,t167821_ok]
  decide +kernel
def t131206 : CertTree := (.advance 0 2 t167818)
theorem t131206_ok : checkTreeNode 11 72 11 [1,10,9,7,0,5,3,0,4,2] [] [] t131206 = true := by
  dsimp only [t131206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167818_ok]
  decide +kernel
def t131205 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t131205_ok : checkTreeNode 11 72 11 [1,0,9,7,0,5,3,0,4,2] [10] [] t131205 = true := by
  decide +kernel
def t131204 : CertTree := (.branch false t167814 [(2,t167815),(4,t167816),(7,t167817)])
theorem t131204_ok : checkTreeNode 11 72 11 [1,9,0,7,0,5,3,0,4,2] [] [] t131204 = true := by
  dsimp only [t131204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167814_ok,t167815_ok,t167816_ok,t167817_ok]
  decide +kernel
def t131203 : CertTree := (.conflictDup 4 6 7 9)
theorem t131203_ok : checkTreeNode 11 72 11 [1,0,7,0,9,5,3,10,4,2] [] [] t131203 = true := by
  decide +kernel
def t131202 : CertTree := (.conflictDup 2 4 4 7)
theorem t131202_ok : checkTreeNode 11 72 11 [1,0,7,10,9,5,3,0,4,2] [] [] t131202 = true := by
  decide +kernel
def t131201 : CertTree := (.conflictDup 1 3 4 7)
theorem t131201_ok : checkTreeNode 11 72 11 [1,10,7,0,9,5,3,0,4,2] [] [] t131201 = true := by
  decide +kernel
def t131200 : CertTree := (.dual 10 [(1,p 0x2a520e290610828f1483122082),(2,p 0x10840a1082)] [])
theorem t131200_ok : checkTreeNode 11 72 11 [1,0,7,0,9,5,3,0,4,2] [10] [] t131200 = true := by
  decide +kernel
def t131199 : CertTree := (.conflictDup 2 4 7 10)
theorem t131199_ok : checkTreeNode 11 72 11 [1,0,7,9,0,5,3,10,4,2] [] [] t131199 = true := by
  decide +kernel
def t131198 : CertTree := (.branch false t167811 [(1,t167812),(7,t167813)])
theorem t131198_ok : checkTreeNode 11 72 11 [1,0,7,9,10,5,3,0,4,2] [] [] t131198 = true := by
  dsimp only [t131198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167811_ok,t167812_ok,t167813_ok]
  decide +kernel
def t131197 : CertTree := (.advance 0 2 t167810)
theorem t131197_ok : checkTreeNode 11 72 11 [1,10,7,9,0,5,3,0,4,2] [] [] t131197 = true := by
  dsimp only [t131197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167810_ok]
  decide +kernel
def t131196 : CertTree := (.dual 10001 [(159,p 0x2a520e29061e39481ca31e3882),(952,p 0x2a520e29061e394818a3122082),(1111,p 0xa1082)] [])
theorem t131196_ok : checkTreeNode 11 72 11 [1,0,7,9,0,5,3,0,4,2] [10] [] t131196 = true := by
  decide +kernel
def t131195 : CertTree := (.branch false t167806 [(3,t167807),(4,t167808),(7,t167809)])
theorem t131195_ok : checkTreeNode 11 72 11 [1,9,7,0,0,5,3,0,4,2] [] [] t131195 = true := by
  dsimp only [t131195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167806_ok,t167807_ok,t167808_ok,t167809_ok]
  decide +kernel
def t91667 : CertTree := (.branch false t131360 [(1,t131361),(3,t131362),(6,t131363)])
theorem t91667_ok : checkTreeNode 11 72 10 [1,0,4,0,5,7,0,3,6,2] [] [] t91667 = true := by
  dsimp only [t91667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131360_ok,t131361_ok,t131362_ok,t131363_ok]
  decide +kernel
def t91666 : CertTree := (.branch false t131356 [(3,t131357),(5,t131358),(8,t131359)])
theorem t91666_ok : checkTreeNode 11 72 10 [1,7,4,0,5,0,6,3,0,2] [] [] t91666 = true := by
  dsimp only [t91666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131356_ok,t131357_ok,t131358_ok,t131359_ok]
  decide +kernel
def t91665 : CertTree := (.conflictDup 0 3 8 10)
theorem t91665_ok : checkTreeNode 11 72 10 [1,6,4,0,5,8,0,3,9,2] [] [] t91665 = true := by
  decide +kernel
def t91664 : CertTree := (.advance 1 3 t131355)
theorem t91664_ok : checkTreeNode 11 72 10 [1,6,4,0,5,8,9,3,0,2] [] [] t91664 = true := by
  dsimp only [t91664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131355_ok]
  decide +kernel
def t91663 : CertTree := (.conflictDup 2 4 4 6)
theorem t91663_ok : checkTreeNode 11 72 10 [1,6,4,9,5,8,0,3,0,2] [] [] t91663 = true := by
  decide +kernel
def t91662 : CertTree := (.dual 9998 [(789,p 0x54a4a0a90730839468a41852082902),(264,p 0xa9494111ce6162106),(789,p 0x2a52504473982908),(263,p 0xa94940839c2908)] [])
theorem t91662_ok : checkTreeNode 11 72 10 [1,6,4,0,5,8,0,3,0,2] [9] [] t91662 = true := by
  decide +kernel
def t91661 : CertTree := (.advance 0 3 t131354)
theorem t91661_ok : checkTreeNode 11 72 10 [1,5,4,0,0,7,8,3,0,2] [] [] t91661 = true := by
  dsimp only [t91661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131354_ok]
  decide +kernel
def t91660 : CertTree := (.advance 0 3 t131353)
theorem t91660_ok : checkTreeNode 11 72 10 [1,5,4,0,8,7,0,3,0,2] [] [] t91660 = true := by
  dsimp only [t91660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131353_ok]
  decide +kernel
def t91659 : CertTree := (.advance 0 3 t131352)
theorem t91659_ok : checkTreeNode 11 72 10 [1,5,4,0,7,0,8,3,0,2] [] [] t91659 = true := by
  dsimp only [t91659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131352_ok]
  decide +kernel
def t91658 : CertTree := (.advance 0 3 t131351)
theorem t91658_ok : checkTreeNode 11 72 10 [1,5,4,0,7,8,0,3,0,2] [] [] t91658 = true := by
  dsimp only [t91658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131351_ok]
  decide +kernel
def t91494 : CertTree := (.conflictDup 4 7 7 10)
theorem t91494_ok : checkTreeNode 11 72 10 [1,0,0,0,7,5,3,9,4,2] [] [] t91494 = true := by
  decide +kernel
def t91493 : CertTree := (.branch false t131218 [(1,t131219),(2,t131220),(7,t131221)])
theorem t91493_ok : checkTreeNode 11 72 10 [1,0,0,9,7,5,3,0,4,2] [] [] t91493 = true := by
  dsimp only [t91493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131218_ok,t131219_ok,t131220_ok,t131221_ok]
  decide +kernel
def t91492 : CertTree := (.branch false t131214 [(1,t131215),(3,t131216),(7,t131217)])
theorem t91492_ok : checkTreeNode 11 72 10 [1,0,9,0,7,5,3,0,4,2] [] [] t91492 = true := by
  dsimp only [t91492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131214_ok,t131215_ok,t131216_ok,t131217_ok]
  decide +kernel
def t91491 : CertTree := (.advance 0 2 t131213)
theorem t91491_ok : checkTreeNode 11 72 10 [1,9,0,0,7,5,3,0,4,2] [] [] t91491 = true := by
  dsimp only [t91491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131213_ok]
  decide +kernel
def t91490 : CertTree := (.dual 10005 [(556,p 0x54a41c520c29051e6922082),(3333,p 0x21081238a1082)] [])
theorem t91490_ok : checkTreeNode 11 72 10 [1,0,0,0,7,5,3,0,4,2] [9] [] t91490 = true := by
  decide +kernel
def t91489 : CertTree := (.dual 13 [(1,p 0x4472905922082),(1,p 0x3c62904922082)] [])
theorem t91489_ok : checkTreeNode 11 72 10 [1,0,0,7,0,5,3,9,4,2] [] [] t91489 = true := by
  decide +kernel
def t91488 : CertTree := (.branch false t131209 [(1,t131210),(2,t131211),(7,t131212)])
theorem t91488_ok : checkTreeNode 11 72 10 [1,0,0,7,9,5,3,0,4,2] [] [] t91488 = true := by
  dsimp only [t91488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131209_ok,t131210_ok,t131211_ok,t131212_ok]
  decide +kernel
def t91487 : CertTree := (.branch false t131205 [(1,t131206),(4,t131207),(7,t131208)])
theorem t91487_ok : checkTreeNode 11 72 10 [1,0,9,7,0,5,3,0,4,2] [] [] t91487 = true := by
  dsimp only [t91487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131205_ok,t131206_ok,t131207_ok,t131208_ok]
  decide +kernel
def t91486 : CertTree := (.advance 0 2 t131204)
theorem t91486_ok : checkTreeNode 11 72 10 [1,9,0,7,0,5,3,0,4,2] [] [] t91486 = true := by
  dsimp only [t91486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131204_ok]
  decide +kernel
def t91485 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t91485_ok : checkTreeNode 11 72 10 [1,0,0,7,0,5,3,0,4,2] [9] [] t91485 = true := by
  decide +kernel
def t91484 : CertTree := (.dual 8 [(1,p 0x44b10830e1882),(1,p 0x3c910830e1882)] [])
theorem t91484_ok : checkTreeNode 11 72 10 [1,0,7,0,0,5,3,9,4,2] [] [] t91484 = true := by
  decide +kernel
def t91483 : CertTree := (.branch false t131200 [(1,t131201),(3,t131202),(7,t131203)])
theorem t91483_ok : checkTreeNode 11 72 10 [1,0,7,0,9,5,3,0,4,2] [] [] t91483 = true := by
  dsimp only [t91483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131200_ok,t131201_ok,t131202_ok,t131203_ok]
  decide +kernel
def t91482 : CertTree := (.branch false t131196 [(1,t131197),(4,t131198),(7,t131199)])
theorem t91482_ok : checkTreeNode 11 72 10 [1,0,7,9,0,5,3,0,4,2] [] [] t91482 = true := by
  dsimp only [t91482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131196_ok,t131197_ok,t131198_ok,t131199_ok]
  decide +kernel
def t91481 : CertTree := (.advance 0 2 t131195)
theorem t91481_ok : checkTreeNode 11 72 10 [1,9,7,0,0,5,3,0,4,2] [] [] t91481 = true := by
  dsimp only [t91481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131195_ok]
  decide +kernel
def t91480 : CertTree := (.dual 10 [(1,p 0x54a41c520c44f1883122082),(1,p 0xb10840a1082)] [])
theorem t91480_ok : checkTreeNode 11 72 10 [1,0,7,0,0,5,3,0,4,2] [9] [] t91480 = true := by
  decide +kernel
def t55402 : CertTree := (.advance 7 9 t91667)
theorem t55402_ok : checkTreeNode 11 72 9 [1,0,4,0,5,7,0,3,6,2] [] [] t55402 = true := by
  dsimp only [t55402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91667_ok]
  decide +kernel
def t55401 : CertTree := (.conflictDup 5 7 7 10)
theorem t55401_ok : checkTreeNode 11 72 9 [1,0,4,0,5,7,6,3,8,2] [] [] t55401 = true := by
  decide +kernel
def t55400 : CertTree := (.conflictDup 3 5 5 7)
theorem t55400_ok : checkTreeNode 11 72 9 [1,0,4,8,5,7,6,3,0,2] [] [] t55400 = true := by
  decide +kernel
def t55399 : CertTree := (.conflictDup 0 2 6 8)
theorem t55399_ok : checkTreeNode 11 72 9 [1,8,4,0,5,7,6,3,0,2] [] [] t55399 = true := by
  decide +kernel
def t55398 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t55398_ok : checkTreeNode 11 72 9 [1,0,4,0,5,7,6,3,0,2] [8] [] t55398 = true := by
  decide +kernel
def t55397 : CertTree := (.conflictDup 2 4 7 9)
theorem t55397_ok : checkTreeNode 11 72 9 [1,0,4,7,5,0,6,3,8,2] [] [] t55397 = true := by
  decide +kernel
def t55396 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t55396_ok : checkTreeNode 11 72 9 [1,0,4,7,5,8,6,3,0,2] [] [] t55396 = true := by
  decide +kernel
def t55395 : CertTree := (.conflictDup 0 2 6 8)
theorem t55395_ok : checkTreeNode 11 72 9 [1,8,4,7,5,0,6,3,0,2] [] [] t55395 = true := by
  decide +kernel
def t55394 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t55394_ok : checkTreeNode 11 72 9 [1,0,4,7,5,0,6,3,0,2] [8] [] t55394 = true := by
  decide +kernel
def t55393 : CertTree := (.advance 6 8 t91666)
theorem t55393_ok : checkTreeNode 11 72 9 [1,7,4,0,5,0,6,3,0,2] [] [] t55393 = true := by
  dsimp only [t55393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91666_ok]
  decide +kernel
def t55392 : CertTree := (.conflictDup 4 6 6 8)
theorem t55392_ok : checkTreeNode 11 72 9 [1,0,4,0,5,6,8,3,7,2] [] [] t55392 = true := by
  decide +kernel
def t55391 : CertTree := (.conflictDup 2 4 7 10)
theorem t55391_ok : checkTreeNode 11 72 9 [1,0,4,8,5,6,0,3,7,2] [] [] t55391 = true := by
  decide +kernel
def t55390 : CertTree := (.conflictDup 0 2 8 10)
theorem t55390_ok : checkTreeNode 11 72 9 [1,8,4,0,5,6,0,3,7,2] [] [] t55390 = true := by
  decide +kernel
def t55389 : CertTree := (.dual 20 [(2,p 0x151ce60e728d14830e1882),(2,p 0x88e730b14830e1882),(1,p 0x1e39cc14840e1882)] [])
theorem t55389_ok : checkTreeNode 11 72 9 [1,0,4,0,5,6,0,3,7,2] [8] [] t55389 = true := by
  decide +kernel
def t55388 : CertTree := (.conflictDup 6 8 8 10)
theorem t55388_ok : checkTreeNode 11 72 9 [1,0,4,0,5,6,7,3,8,2] [] [] t55388 = true := by
  decide +kernel
def t55387 : CertTree := (.conflictDup 3 5 5 7)
theorem t55387_ok : checkTreeNode 11 72 9 [1,0,4,8,5,6,7,3,0,2] [] [] t55387 = true := by
  decide +kernel
def t55386 : CertTree := (.conflictDup 0 3 5 7)
theorem t55386_ok : checkTreeNode 11 72 9 [1,8,4,0,5,6,7,3,0,2] [] [] t55386 = true := by
  decide +kernel
def t55385 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t55385_ok : checkTreeNode 11 72 9 [1,0,4,0,5,6,7,3,0,2] [8] [] t55385 = true := by
  decide +kernel
def t55384 : CertTree := (.conflictDup 2 4 8 10)
theorem t55384_ok : checkTreeNode 11 72 9 [1,0,4,6,5,7,0,3,8,2] [] [] t55384 = true := by
  decide +kernel
def t55383 : CertTree := (.conflictDup 3 5 6 8)
theorem t55383_ok : checkTreeNode 11 72 9 [1,0,4,6,5,7,8,3,0,2] [] [] t55383 = true := by
  decide +kernel
def t55382 : CertTree := (.conflictDup 1 3 4 6)
theorem t55382_ok : checkTreeNode 11 72 9 [1,8,4,6,5,7,0,3,0,2] [] [] t55382 = true := by
  decide +kernel
def t55381 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t55381_ok : checkTreeNode 11 72 9 [1,0,4,6,5,7,0,3,0,2] [8] [] t55381 = true := by
  decide +kernel
def t55380 : CertTree := (.conflictDup 1 3 8 10)
theorem t55380_ok : checkTreeNode 11 72 9 [1,6,4,0,5,0,0,3,8,2] [] [] t55380 = true := by
  decide +kernel
def t55379 : CertTree := (.conflictDup 0 3 6 8)
theorem t55379_ok : checkTreeNode 11 72 9 [1,6,4,0,5,0,8,3,0,2] [] [] t55379 = true := by
  decide +kernel
def t55378 : CertTree := (.branch false t91662 [(3,t91663),(6,t91664),(8,t91665)])
theorem t55378_ok : checkTreeNode 11 72 9 [1,6,4,0,5,8,0,3,0,2] [] [] t55378 = true := by
  dsimp only [t55378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91662_ok,t91663_ok,t91664_ok,t91665_ok]
  decide +kernel
def t55377 : CertTree := (.dual 10001 [(1667,p 0xa9494114463143188),(833,p 0x54a4a089a318a)] [])
theorem t55377_ok : checkTreeNode 11 72 9 [1,6,4,8,5,0,0,3,0,2] [] [] t55377 = true := by
  decide +kernel
def t55376 : CertTree := (.dual 10000 [(806,p 0xa94941544831468c41852082902),(323,p 0x2a525044f18c5162106),(645,p 0xa9494113c63142108),(323,p 0xa9494113463142108)] [])
theorem t55376_ok : checkTreeNode 11 72 9 [1,6,4,0,5,0,0,3,0,2] [8] [] t55376 = true := by
  decide +kernel
def t55375 : CertTree := (.conflictDup 6 8 8 10)
theorem t55375_ok : checkTreeNode 11 72 9 [1,0,4,5,0,6,7,3,8,2] [] [] t55375 = true := by
  decide +kernel
def t55374 : CertTree := (.conflictDup 3 5 5 7)
theorem t55374_ok : checkTreeNode 11 72 9 [1,0,4,5,8,6,7,3,0,2] [] [] t55374 = true := by
  decide +kernel
def t55373 : CertTree := (.conflictDup 0 3 5 7)
theorem t55373_ok : checkTreeNode 11 72 9 [1,8,4,5,0,6,7,3,0,2] [] [] t55373 = true := by
  decide +kernel
def t55372 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t55372_ok : checkTreeNode 11 72 9 [1,0,4,5,0,6,7,3,0,2] [8] [] t55372 = true := by
  decide +kernel
def t55371 : CertTree := (.conflictDup 4 6 7 10)
theorem t55371_ok : checkTreeNode 11 72 9 [1,0,4,5,7,6,0,3,8,2] [] [] t55371 = true := by
  decide +kernel
def t55370 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t55370_ok : checkTreeNode 11 72 9 [1,0,4,5,7,6,8,3,0,2] [] [] t55370 = true := by
  decide +kernel
def t55369 : CertTree := (.conflictDup 0 3 4 6)
theorem t55369_ok : checkTreeNode 11 72 9 [1,8,4,5,7,6,0,3,0,2] [] [] t55369 = true := by
  decide +kernel
def t55368 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t55368_ok : checkTreeNode 11 72 9 [1,0,4,5,7,6,0,3,0,2] [8] [] t55368 = true := by
  decide +kernel
def t55367 : CertTree := (.conflictDup 6 8 8 10)
theorem t55367_ok : checkTreeNode 11 72 9 [1,0,4,5,6,0,7,3,8,2] [] [] t55367 = true := by
  decide +kernel
def t55366 : CertTree := (.conflictDup 2 5 5 7)
theorem t55366_ok : checkTreeNode 11 72 9 [1,0,4,5,6,8,7,3,0,2] [] [] t55366 = true := by
  decide +kernel
def t55365 : CertTree := (.conflictDup 0 2 2 4)
theorem t55365_ok : checkTreeNode 11 72 9 [1,8,4,5,6,0,7,3,0,2] [] [] t55365 = true := by
  decide +kernel
def t55364 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t55364_ok : checkTreeNode 11 72 9 [1,0,4,5,6,0,7,3,0,2] [8] [] t55364 = true := by
  decide +kernel
def t55363 : CertTree := (.conflictDup 4 6 7 10)
theorem t55363_ok : checkTreeNode 11 72 9 [1,0,4,5,6,7,0,3,8,2] [] [] t55363 = true := by
  decide +kernel
def t55362 : CertTree := (.conflictDup 3 5 6 8)
theorem t55362_ok : checkTreeNode 11 72 9 [1,0,4,5,6,7,8,3,0,2] [] [] t55362 = true := by
  decide +kernel
def t55361 : CertTree := (.conflictDup 0 3 4 6)
theorem t55361_ok : checkTreeNode 11 72 9 [1,8,4,5,6,7,0,3,0,2] [] [] t55361 = true := by
  decide +kernel
def t55360 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t55360_ok : checkTreeNode 11 72 9 [1,0,4,5,6,7,0,3,0,2] [8] [] t55360 = true := by
  decide +kernel
def t55359 : CertTree := (.conflictDup 0 3 8 10)
theorem t55359_ok : checkTreeNode 11 72 9 [1,5,4,0,0,7,0,3,8,2] [] [] t55359 = true := by
  decide +kernel
def t55358 : CertTree := (.advance 1 3 t91661)
theorem t55358_ok : checkTreeNode 11 72 9 [1,5,4,0,0,7,8,3,0,2] [] [] t55358 = true := by
  dsimp only [t55358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91661_ok]
  decide +kernel
def t55357 : CertTree := (.advance 1 3 t91660)
theorem t55357_ok : checkTreeNode 11 72 9 [1,5,4,0,8,7,0,3,0,2] [] [] t55357 = true := by
  dsimp only [t55357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91660_ok]
  decide +kernel
def t55356 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t55356_ok : checkTreeNode 11 72 9 [1,5,4,8,0,7,0,3,0,2] [] [] t55356 = true := by
  decide +kernel
def t55355 : CertTree := (.dual 16 [(2,p 0xa94941120e61e68841842082102),(1,p 0x2a52504483986922106),(1,p 0x14948f1ce61a2108),(1,p 0x29291a2108)] [])
theorem t55355_ok : checkTreeNode 11 72 9 [1,5,4,0,0,7,0,3,0,2] [8] [] t55355 = true := by
  decide +kernel
def t55354 : CertTree := (.conflictDup 0 3 8 10)
theorem t55354_ok : checkTreeNode 11 72 9 [1,5,4,0,7,0,0,3,8,2] [] [] t55354 = true := by
  decide +kernel
def t55353 : CertTree := (.advance 1 3 t91659)
theorem t55353_ok : checkTreeNode 11 72 9 [1,5,4,0,7,0,8,3,0,2] [] [] t55353 = true := by
  dsimp only [t55353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91659_ok]
  decide +kernel
def t55352 : CertTree := (.advance 1 3 t91658)
theorem t55352_ok : checkTreeNode 11 72 9 [1,5,4,0,7,8,0,3,0,2] [] [] t55352 = true := by
  dsimp only [t55352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91658_ok]
  decide +kernel
def t55351 : CertTree := (.dual 10001 [(1667,p 0xa9494114463143188),(833,p 0x54a4a089a318a)] [])
theorem t55351_ok : checkTreeNode 11 72 9 [1,5,4,8,7,0,0,3,0,2] [] [] t55351 = true := by
  decide +kernel
def t55350 : CertTree := (.dual 10000 [(806,p 0xa94941544831468c41852082902),(323,p 0x2a525044f18c5162106),(645,p 0xa9494113c63142108),(323,p 0xa9494113463142108)] [])
theorem t55350_ok : checkTreeNode 11 72 9 [1,5,4,0,7,0,0,3,0,2] [8] [] t55350 = true := by
  decide +kernel
def t55239 : CertTree := (.branch false t91490 [(1,t91491),(2,t91492),(3,t91493),(7,t91494)])
theorem t55239_ok : checkTreeNode 11 72 9 [1,0,0,0,7,5,3,0,4,2] [] [] t55239 = true := by
  dsimp only [t55239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91490_ok,t91491_ok,t91492_ok,t91493_ok,t91494_ok]
  decide +kernel
def t55238 : CertTree := (.branch false t91485 [(1,t91486),(2,t91487),(4,t91488),(7,t91489)])
theorem t55238_ok : checkTreeNode 11 72 9 [1,0,0,7,0,5,3,0,4,2] [] [] t55238 = true := by
  dsimp only [t55238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91485_ok,t91486_ok,t91487_ok,t91488_ok,t91489_ok]
  decide +kernel
def t55237 : CertTree := (.branch false t91480 [(1,t91481),(3,t91482),(4,t91483),(7,t91484)])
theorem t55237_ok : checkTreeNode 11 72 9 [1,0,7,0,0,5,3,0,4,2] [] [] t55237 = true := by
  dsimp only [t55237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91480_ok,t91481_ok,t91482_ok,t91483_ok,t91484_ok]
  decide +kernel
def t28548 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t28548_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,7,3,6,2] [] [] t28548 = true := by
  decide +kernel
def t28547 : CertTree := (.advance 8 10 t55402)
theorem t28547_ok : checkTreeNode 11 72 8 [1,0,4,0,5,7,0,3,6,2] [] [] t28547 = true := by
  dsimp only [t28547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55402_ok]
  decide +kernel
def t28546 : CertTree := (.conflictDup 2 4 7 10)
theorem t28546_ok : checkTreeNode 11 72 8 [1,0,4,7,5,0,0,3,6,2] [] [] t28546 = true := by
  decide +kernel
def t28545 : CertTree := (.conflictDup 0 2 8 10)
theorem t28545_ok : checkTreeNode 11 72 8 [1,7,4,0,5,0,0,3,6,2] [] [] t28545 = true := by
  decide +kernel
def t28544 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t28544_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,0,3,6,2] [7] [] t28544 = true := by
  decide +kernel
def t28543 : CertTree := (.conflictDup 6 8 8 10)
theorem t28543_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,6,3,7,2] [] [] t28543 = true := by
  decide +kernel
def t28542 : CertTree := (.branch false t55398 [(1,t55399),(3,t55400),(8,t55401)])
theorem t28542_ok : checkTreeNode 11 72 8 [1,0,4,0,5,7,6,3,0,2] [] [] t28542 = true := by
  dsimp only [t28542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55398_ok,t55399_ok,t55400_ok,t55401_ok]
  decide +kernel
def t28541 : CertTree := (.branch false t55394 [(1,t55395),(5,t55396),(8,t55397)])
theorem t28541_ok : checkTreeNode 11 72 8 [1,0,4,7,5,0,6,3,0,2] [] [] t28541 = true := by
  dsimp only [t28541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55394_ok,t55395_ok,t55396_ok,t55397_ok]
  decide +kernel
def t28540 : CertTree := (.advance 0 2 t55393)
theorem t28540_ok : checkTreeNode 11 72 8 [1,7,4,0,5,0,6,3,0,2] [] [] t28540 = true := by
  dsimp only [t28540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55393_ok]
  decide +kernel
def t28539 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t28539_ok : checkTreeNode 11 72 8 [1,0,4,0,5,0,6,3,0,2] [7] [] t28539 = true := by
  decide +kernel
def t28538 : CertTree := (.branch false t55389 [(1,t55390),(3,t55391),(6,t55392)])
theorem t28538_ok : checkTreeNode 11 72 8 [1,0,4,0,5,6,0,3,7,2] [] [] t28538 = true := by
  dsimp only [t28538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55389_ok,t55390_ok,t55391_ok,t55392_ok]
  decide +kernel
def t28537 : CertTree := (.branch false t55385 [(1,t55386),(3,t55387),(8,t55388)])
theorem t28537_ok : checkTreeNode 11 72 8 [1,0,4,0,5,6,7,3,0,2] [] [] t28537 = true := by
  dsimp only [t28537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55385_ok,t55386_ok,t55387_ok,t55388_ok]
  decide +kernel
def t28536 : CertTree := (.conflictDup 2 4 4 6)
theorem t28536_ok : checkTreeNode 11 72 8 [1,0,4,7,5,6,0,3,0,2] [] [] t28536 = true := by
  decide +kernel
def t28535 : CertTree := (.conflictDup 1 3 4 6)
theorem t28535_ok : checkTreeNode 11 72 8 [1,7,4,0,5,6,0,3,0,2] [] [] t28535 = true := by
  decide +kernel
def t28534 : CertTree := (.dual 16 [(2,p 0xa94941520e60e728d1483122082),(1,p 0x1529281e39cc14840e1882)] [])
theorem t28534_ok : checkTreeNode 11 72 8 [1,0,4,0,5,6,0,3,0,2] [7] [] t28534 = true := by
  decide +kernel
def t28533 : CertTree := (.conflictDup 2 4 7 9)
theorem t28533_ok : checkTreeNode 11 72 8 [1,0,4,6,5,0,0,3,7,2] [] [] t28533 = true := by
  decide +kernel
def t28532 : CertTree := (.conflictDup 2 4 6 8)
theorem t28532_ok : checkTreeNode 11 72 8 [1,0,4,6,5,0,7,3,0,2] [] [] t28532 = true := by
  decide +kernel
def t28531 : CertTree := (.branch false t55381 [(1,t55382),(6,t55383),(8,t55384)])
theorem t28531_ok : checkTreeNode 11 72 8 [1,0,4,6,5,7,0,3,0,2] [] [] t28531 = true := by
  dsimp only [t28531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55381_ok,t55382_ok,t55383_ok,t55384_ok]
  decide +kernel
def t28530 : CertTree := (.conflictDup 1 3 3 5)
theorem t28530_ok : checkTreeNode 11 72 8 [1,7,4,6,5,0,0,3,0,2] [] [] t28530 = true := by
  decide +kernel
def t28529 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t28529_ok : checkTreeNode 11 72 8 [1,0,4,6,5,0,0,3,0,2] [7] [] t28529 = true := by
  decide +kernel
def t28528 : CertTree := (.branch false t55376 [(3,t55377),(5,t55378),(6,t55379),(8,t55380)])
theorem t28528_ok : checkTreeNode 11 72 8 [1,6,4,0,5,0,0,3,0,2] [] [] t28528 = true := by
  dsimp only [t28528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55376_ok,t55377_ok,t55378_ok,t55379_ok,t55380_ok]
  decide +kernel
def t28527 : CertTree := (.conflictDup 2 4 8 10)
theorem t28527_ok : checkTreeNode 11 72 8 [1,0,4,5,0,6,0,3,7,2] [] [] t28527 = true := by
  decide +kernel
def t28526 : CertTree := (.branch false t55372 [(1,t55373),(4,t55374),(8,t55375)])
theorem t28526_ok : checkTreeNode 11 72 8 [1,0,4,5,0,6,7,3,0,2] [] [] t28526 = true := by
  dsimp only [t28526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55372_ok,t55373_ok,t55374_ok,t55375_ok]
  decide +kernel
def t28525 : CertTree := (.branch false t55368 [(1,t55369),(6,t55370),(8,t55371)])
theorem t28525_ok : checkTreeNode 11 72 8 [1,0,4,5,7,6,0,3,0,2] [] [] t28525 = true := by
  dsimp only [t28525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55368_ok,t55369_ok,t55370_ok,t55371_ok]
  decide +kernel
def t28524 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc3462902946),(833,p 0xa9494111ce6162948)] [])
theorem t28524_ok : checkTreeNode 11 72 8 [1,7,4,5,0,6,0,3,0,2] [] [] t28524 = true := by
  decide +kernel
def t28523 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t28523_ok : checkTreeNode 11 72 8 [1,0,4,5,0,6,0,3,0,2] [7] [] t28523 = true := by
  decide +kernel
def t28522 : CertTree := (.conflictDup 2 4 8 10)
theorem t28522_ok : checkTreeNode 11 72 8 [1,0,4,5,6,0,0,3,7,2] [] [] t28522 = true := by
  decide +kernel
def t28521 : CertTree := (.branch false t55364 [(1,t55365),(5,t55366),(8,t55367)])
theorem t28521_ok : checkTreeNode 11 72 8 [1,0,4,5,6,0,7,3,0,2] [] [] t28521 = true := by
  dsimp only [t28521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55364_ok,t55365_ok,t55366_ok,t55367_ok]
  decide +kernel
def t28520 : CertTree := (.branch false t55360 [(1,t55361),(6,t55362),(8,t55363)])
theorem t28520_ok : checkTreeNode 11 72 8 [1,0,4,5,6,7,0,3,0,2] [] [] t28520 = true := by
  dsimp only [t28520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55360_ok,t55361_ok,t55362_ok,t55363_ok]
  decide +kernel
def t28519 : CertTree := (.conflictDup 1 3 3 5)
theorem t28519_ok : checkTreeNode 11 72 8 [1,7,4,5,6,0,0,3,0,2] [] [] t28519 = true := by
  decide +kernel
def t28518 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t28518_ok : checkTreeNode 11 72 8 [1,0,4,5,6,0,0,3,0,2] [7] [] t28518 = true := by
  decide +kernel
def t28517 : CertTree := (.conflictDup 1 3 8 10)
theorem t28517_ok : checkTreeNode 11 72 8 [1,5,4,0,0,0,0,3,7,2] [] [] t28517 = true := by
  decide +kernel
def t28516 : CertTree := (.conflictDup 0 3 6 8)
theorem t28516_ok : checkTreeNode 11 72 8 [1,5,4,0,0,0,7,3,0,2] [] [] t28516 = true := by
  decide +kernel
def t28515 : CertTree := (.branch false t55355 [(3,t55356),(4,t55357),(6,t55358),(8,t55359)])
theorem t28515_ok : checkTreeNode 11 72 8 [1,5,4,0,0,7,0,3,0,2] [] [] t28515 = true := by
  dsimp only [t28515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55355_ok,t55356_ok,t55357_ok,t55358_ok,t55359_ok]
  decide +kernel
def t28514 : CertTree := (.branch false t55350 [(3,t55351),(5,t55352),(6,t55353),(8,t55354)])
theorem t28514_ok : checkTreeNode 11 72 8 [1,5,4,0,7,0,0,3,0,2] [] [] t28514 = true := by
  dsimp only [t28514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55350_ok,t55351_ok,t55352_ok,t55353_ok,t55354_ok]
  decide +kernel
def t28513 : CertTree := (.dual 4 [(1,p 0x2a52504513452902946)] [])
theorem t28513_ok : checkTreeNode 11 72 8 [1,5,4,7,0,0,0,3,0,2] [] [] t28513 = true := by
  decide +kernel
def t28512 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t28512_ok : checkTreeNode 11 72 8 [1,5,4,0,0,0,0,3,0,2] [7] [] t28512 = true := by
  decide +kernel
def t28481 : CertTree := (.dual 30 [(1,p 0x89e6962882),(2,p 0x79a5922082),(2,p 0x69638e1882),(1,p 0xb10840a1082)] [])
theorem t28481_ok : checkTreeNode 11 72 8 [1,0,0,0,0,5,3,7,4,2] [] [] t28481 = true := by
  decide +kernel
def t28480 : CertTree := (.advance 5 7 t55239)
theorem t28480_ok : checkTreeNode 11 72 8 [1,0,0,0,7,5,3,0,4,2] [] [] t28480 = true := by
  dsimp only [t28480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55239_ok]
  decide +kernel
def t28479 : CertTree := (.advance 5 7 t55238)
theorem t28479_ok : checkTreeNode 11 72 8 [1,0,0,7,0,5,3,0,4,2] [] [] t28479 = true := by
  dsimp only [t28479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55238_ok]
  decide +kernel
def t28478 : CertTree := (.advance 5 7 t55237)
theorem t28478_ok : checkTreeNode 11 72 8 [1,0,7,0,0,5,3,0,4,2] [] [] t28478 = true := by
  dsimp only [t28478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55237_ok]
  decide +kernel
def t28477 : CertTree := (.conflictDup 0 2 5 7)
theorem t28477_ok : checkTreeNode 11 72 8 [1,7,0,0,0,5,3,0,4,2] [] [] t28477 = true := by
  decide +kernel
def t28476 : CertTree := (.dual 8 [(1,p 0xa94838841879a5922082),(1,p 0x842069238a1082)] [])
theorem t28476_ok : checkTreeNode 11 72 8 [1,0,0,0,0,5,3,0,4,2] [7] [] t28476 = true := by
  decide +kernel
def t11905 : CertTree := (.branch false t28544 [(1,t28545),(3,t28546),(5,t28547),(6,t28548)])
theorem t11905_ok : checkTreeNode 11 72 7 [1,0,4,0,5,0,0,3,6,2] [] [] t11905 = true := by
  dsimp only [t11905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28544_ok,t28545_ok,t28546_ok,t28547_ok,t28548_ok]
  decide +kernel
def t11904 : CertTree := (.branch false t28539 [(1,t28540),(3,t28541),(5,t28542),(8,t28543)])
theorem t11904_ok : checkTreeNode 11 72 7 [1,0,4,0,5,0,6,3,0,2] [] [] t11904 = true := by
  dsimp only [t11904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28539_ok,t28540_ok,t28541_ok,t28542_ok,t28543_ok]
  decide +kernel
def t11903 : CertTree := (.branch false t28534 [(1,t28535),(3,t28536),(6,t28537),(8,t28538)])
theorem t11903_ok : checkTreeNode 11 72 7 [1,0,4,0,5,6,0,3,0,2] [] [] t11903 = true := by
  dsimp only [t11903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28534_ok,t28535_ok,t28536_ok,t28537_ok,t28538_ok]
  decide +kernel
def t11902 : CertTree := (.branch false t28529 [(1,t28530),(5,t28531),(6,t28532),(8,t28533)])
theorem t11902_ok : checkTreeNode 11 72 7 [1,0,4,6,5,0,0,3,0,2] [] [] t11902 = true := by
  dsimp only [t11902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28529_ok,t28530_ok,t28531_ok,t28532_ok,t28533_ok]
  decide +kernel
def t11901 : CertTree := (.advance 0 2 t28528)
theorem t11901_ok : checkTreeNode 11 72 7 [1,6,4,0,5,0,0,3,0,2] [] [] t11901 = true := by
  dsimp only [t11901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28528_ok]
  decide +kernel
def t11900 : CertTree := (.dual 16 [(2,p 0x1529282a88e628d1483122082),(1,p 0x54a4a079e318a14840e1882)] [])
theorem t11900_ok : checkTreeNode 11 72 7 [1,0,4,0,5,0,0,3,0,2] [6] [] t11900 = true := by
  decide +kernel
def t11899 : CertTree := (.conflictDup 2 4 7 9)
theorem t11899_ok : checkTreeNode 11 72 7 [1,0,4,5,0,0,0,3,6,2] [] [] t11899 = true := by
  decide +kernel
def t11898 : CertTree := (.conflictDup 2 4 6 8)
theorem t11898_ok : checkTreeNode 11 72 7 [1,0,4,5,0,0,6,3,0,2] [] [] t11898 = true := by
  decide +kernel
def t11897 : CertTree := (.branch false t28523 [(1,t28524),(4,t28525),(6,t28526),(8,t28527)])
theorem t11897_ok : checkTreeNode 11 72 7 [1,0,4,5,0,6,0,3,0,2] [] [] t11897 = true := by
  dsimp only [t11897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28523_ok,t28524_ok,t28525_ok,t28526_ok,t28527_ok]
  decide +kernel
def t11896 : CertTree := (.branch false t28518 [(1,t28519),(5,t28520),(6,t28521),(8,t28522)])
theorem t11896_ok : checkTreeNode 11 72 7 [1,0,4,5,6,0,0,3,0,2] [] [] t11896 = true := by
  dsimp only [t11896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28518_ok,t28519_ok,t28520_ok,t28521_ok,t28522_ok]
  decide +kernel
def t11895 : CertTree := (.dual 4 [(1,p 0x2a52504513452902946)] [])
theorem t11895_ok : checkTreeNode 11 72 7 [1,6,4,5,0,0,0,3,0,2] [] [] t11895 = true := by
  decide +kernel
def t11894 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a3162882),(2,p 0x1529282a89e314814a3122082),(2,p 0xa94940f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t11894_ok : checkTreeNode 11 72 7 [1,0,4,5,0,0,0,3,0,2] [6] [] t11894 = true := by
  decide +kernel
def t11893 : CertTree := (.branch false t28512 [(3,t28513),(4,t28514),(5,t28515),(6,t28516),(8,t28517)])
theorem t11893_ok : checkTreeNode 11 72 7 [1,5,4,0,0,0,0,3,0,2] [] [] t11893 = true := by
  dsimp only [t11893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28512_ok,t28513_ok,t28514_ok,t28515_ok,t28516_ok,t28517_ok]
  decide +kernel
def t11885 : CertTree := (.branch false t28476 [(1,t28477),(2,t28478),(3,t28479),(4,t28480),(7,t28481)])
theorem t11885_ok : checkTreeNode 11 72 7 [1,0,0,0,0,5,3,0,4,2] [] [] t11885 = true := by
  dsimp only [t11885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28476_ok,t28477_ok,t28478_ok,t28479_ok,t28480_ok,t28481_ok]
  decide +kernel
def t3757 : CertTree := (.branch false t11900 [(1,t11901),(3,t11902),(5,t11903),(6,t11904),(8,t11905)])
theorem t3757_ok : checkTreeNode 11 72 6 [1,0,4,0,5,0,0,3,0,2] [] [] t3757 = true := by
  dsimp only [t3757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11900_ok,t11901_ok,t11902_ok,t11903_ok,t11904_ok,t11905_ok]
  decide +kernel
def t3756 : CertTree := (.branch false t11894 [(1,t11895),(4,t11896),(5,t11897),(6,t11898),(8,t11899)])
theorem t3756_ok : checkTreeNode 11 72 6 [1,0,4,5,0,0,0,3,0,2] [] [] t3756 = true := by
  dsimp only [t3756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11894_ok,t11895_ok,t11896_ok,t11897_ok,t11898_ok,t11899_ok]
  decide +kernel
def t3755 : CertTree := (.advance 0 2 t11893)
theorem t3755_ok : checkTreeNode 11 72 6 [1,5,4,0,0,0,0,3,0,2] [] [] t3755 = true := by
  dsimp only [t3755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11893_ok]
  decide +kernel
def t3754 : CertTree := (.dual 30 [(1,p 0x2a525055544f1883162882),(2,p 0x2a52505513cd1483122082),(2,p 0xa94940f3cd14840e1882),(1,p 0x14948f34b10840a1082)] [])
theorem t3754_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,0,3,0,2] [5] [] t3754 = true := by
  decide +kernel
def t3752 : CertTree := (.dual 40 [(1,p 0x2a79648e1882),(4,p 0x1e69648e1882),(1,p 0x1e69648a1082),(4,p 0x1e59648a1082),(5,p 0x1e59638a1082)] [])
theorem t3752_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,3,5,4,2] [] [] t3752 = true := by
  decide +kernel
def t3751 : CertTree := (.advance 8 10 t11885)
theorem t3751_ok : checkTreeNode 11 72 6 [1,0,0,0,0,5,3,0,4,2] [] [] t3751 = true := by
  dsimp only [t3751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11885_ok]
  decide +kernel
end Pure11L72
