import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228907 : CertTree := (.conflictDup 1 4 7 10)
theorem t228907_ok : checkTreeNode 11 72 17 [1,4,9,11,12,3,7,16,2,6] [] [] t228907 = true := by
  decide +kernel
def t228906 : CertTree := (.dual 1 [] [])
theorem t228906_ok : checkTreeNode 11 72 17 [1,4,9,11,12,3,7,0,2,6] [16] [] t228906 = true := by
  decide +kernel
def t228905 : CertTree := (.conflictDup 1 4 7 10)
theorem t228905_ok : checkTreeNode 11 72 17 [1,4,9,11,7,3,12,16,2,6] [] [] t228905 = true := by
  decide +kernel
def t228904 : CertTree := (.dual 1 [] [])
theorem t228904_ok : checkTreeNode 11 72 17 [1,4,9,11,7,3,12,0,2,6] [16] [] t228904 = true := by
  decide +kernel
def t226589 : CertTree := (.conflictDup 3 6 7 10)
theorem t226589_ok : checkTreeNode 11 72 16 [1,4,13,11,9,3,7,15,2,6] [14] [] t226589 = true := by
  decide +kernel
def t226588 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226588_ok : checkTreeNode 11 72 16 [1,4,13,11,9,3,7,0,2,6] [15,14] [] t226588 = true := by
  decide +kernel
def t226587 : CertTree := (.branch false t228906 [(7,t228907)])
theorem t226587_ok : checkTreeNode 11 72 16 [1,4,9,11,12,3,7,0,2,6] [] [] t226587 = true := by
  dsimp only [t226587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228906_ok,t228907_ok]
  decide +kernel
def t226586 : CertTree := (.branch false t228904 [(7,t228905)])
theorem t226586_ok : checkTreeNode 11 72 16 [1,4,9,11,7,3,12,0,2,6] [] [] t226586 = true := by
  dsimp only [t226586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228904_ok,t228905_ok]
  decide +kernel
def t222074 : CertTree := (.conflictDup 2 4 6 9)
theorem t222074_ok : checkTreeNode 11 72 15 [1,4,12,11,10,3,14,7,2,6] [] [] t222074 = true := by
  decide +kernel
def t222073 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t222073_ok : checkTreeNode 11 72 15 [1,4,12,11,10,3,0,7,2,6] [14] [] t222073 = true := by
  decide +kernel
def t222072 : CertTree := (.conflictDup 0 4 6 10)
theorem t222072_ok : checkTreeNode 11 72 15 [1,4,13,11,9,3,7,14,2,6] [] [] t222072 = true := by
  decide +kernel
def t222071 : CertTree := (.branch false t226588 [(7,t226589)])
theorem t222071_ok : checkTreeNode 11 72 15 [1,4,13,11,9,3,7,0,2,6] [14] [] t222071 = true := by
  dsimp only [t222071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226588_ok,t226589_ok]
  decide +kernel
def t222070 : CertTree := (.conflictDup 3 5 7 10)
theorem t222070_ok : checkTreeNode 11 72 15 [1,4,11,13,9,3,7,14,2,6] [] [] t222070 = true := by
  decide +kernel
def t222069 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t222069_ok : checkTreeNode 11 72 15 [1,4,11,13,9,3,7,0,2,6] [14] [] t222069 = true := by
  decide +kernel
def t222068 : CertTree := (.advance 4 6 t226587)
theorem t222068_ok : checkTreeNode 11 72 15 [1,4,9,11,12,3,7,0,2,6] [] [] t222068 = true := by
  dsimp only [t222068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226587_ok]
  decide +kernel
def t222067 : CertTree := (.conflictDup 0 3 7 9)
theorem t222067_ok : checkTreeNode 11 72 15 [1,4,11,13,7,3,9,14,2,6] [] [] t222067 = true := by
  decide +kernel
def t222066 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t222066_ok : checkTreeNode 11 72 15 [1,4,11,13,7,3,9,0,2,6] [14] [] t222066 = true := by
  decide +kernel
def t222065 : CertTree := (.advance 5 7 t226586)
theorem t222065_ok : checkTreeNode 11 72 15 [1,4,9,11,7,3,12,0,2,6] [] [] t222065 = true := by
  dsimp only [t222065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226586_ok]
  decide +kernel
def t222064 : CertTree := (.conflictDup 2 4 5 8)
theorem t222064_ok : checkTreeNode 11 72 15 [1,4,12,11,10,3,14,6,2,7] [] [] t222064 = true := by
  decide +kernel
def t222063 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t222063_ok : checkTreeNode 11 72 15 [1,4,12,11,10,3,0,6,2,7] [14] [] t222063 = true := by
  decide +kernel
def t211500 : CertTree := (.branch false t222073 [(6,t222074)])
theorem t211500_ok : checkTreeNode 11 72 14 [1,4,12,11,10,3,0,7,2,6] [] [] t211500 = true := by
  dsimp only [t211500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222073_ok,t222074_ok]
  decide +kernel
def t211499 : CertTree := (.conflictDup 2 4 6 9)
theorem t211499_ok : checkTreeNode 11 72 14 [1,4,12,10,11,3,13,7,2,6] [] [] t211499 = true := by
  decide +kernel
def t211498 : CertTree := (.dual 5 [(1,p 0x2641cc)] [])
theorem t211498_ok : checkTreeNode 11 72 14 [1,4,12,10,11,3,0,7,2,6] [13] [] t211498 = true := by
  decide +kernel
def t211497 : CertTree := (.conflictDup 3 5 6 8)
theorem t211497_ok : checkTreeNode 11 72 14 [1,4,0,11,9,3,7,13,2,6] [] [] t211497 = true := by
  decide +kernel
def t211496 : CertTree := (.branch false t222071 [(7,t222072)])
theorem t211496_ok : checkTreeNode 11 72 14 [1,4,13,11,9,3,7,0,2,6] [] [] t211496 = true := by
  dsimp only [t211496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222071_ok,t222072_ok]
  decide +kernel
def t211495 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t211495_ok : checkTreeNode 11 72 14 [1,4,0,11,9,3,7,0,2,6] [13] [] t211495 = true := by
  decide +kernel
def t211494 : CertTree := (.conflictDup 1 3 7 9)
theorem t211494_ok : checkTreeNode 11 72 14 [1,4,11,0,9,3,7,13,2,6] [] [] t211494 = true := by
  decide +kernel
def t211493 : CertTree := (.branch false t222069 [(7,t222070)])
theorem t211493_ok : checkTreeNode 11 72 14 [1,4,11,13,9,3,7,0,2,6] [] [] t211493 = true := by
  dsimp only [t211493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222069_ok,t222070_ok]
  decide +kernel
def t211492 : CertTree := (.dual 8 [(1,p 0x2a520e25061a2106),(4,p 0x2108)] [])
theorem t211492_ok : checkTreeNode 11 72 14 [1,4,11,0,9,3,7,0,2,6] [13] [] t211492 = true := by
  decide +kernel
def t211491 : CertTree := (.advance 0 3 t222068)
theorem t211491_ok : checkTreeNode 11 72 14 [1,4,9,11,12,3,7,0,2,6] [] [] t211491 = true := by
  dsimp only [t211491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222068_ok]
  decide +kernel
def t211490 : CertTree := (.conflictDup 3 6 6 9)
theorem t211490_ok : checkTreeNode 11 72 14 [1,4,0,13,7,3,12,9,2,6] [] [] t211490 = true := by
  decide +kernel
def t211489 : CertTree := (.conflictDup 1 3 7 10)
theorem t211489_ok : checkTreeNode 11 72 14 [1,4,13,0,7,3,12,9,2,6] [] [] t211489 = true := by
  decide +kernel
def t211488 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t211488_ok : checkTreeNode 11 72 14 [1,4,0,0,7,3,12,9,2,6] [13] [] t211488 = true := by
  decide +kernel
def t211487 : CertTree := (.conflictDup 3 6 6 8)
theorem t211487_ok : checkTreeNode 11 72 14 [1,4,0,12,7,3,13,9,2,6] [] [] t211487 = true := by
  decide +kernel
def t211486 : CertTree := (.conflictDup 1 3 7 10)
theorem t211486_ok : checkTreeNode 11 72 14 [1,4,13,12,7,3,0,9,2,6] [] [] t211486 = true := by
  decide +kernel
def t211485 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t211485_ok : checkTreeNode 11 72 14 [1,4,0,12,7,3,0,9,2,6] [13] [] t211485 = true := by
  decide +kernel
def t211484 : CertTree := (.conflictDup 3 6 7 10)
theorem t211484_ok : checkTreeNode 11 72 14 [1,4,0,11,7,3,9,13,2,6] [] [] t211484 = true := by
  decide +kernel
def t211483 : CertTree := (.conflictDup 0 3 3 5)
theorem t211483_ok : checkTreeNode 11 72 14 [1,4,13,11,7,3,9,0,2,6] [] [] t211483 = true := by
  decide +kernel
def t211482 : CertTree := (.dual 2 [(1,p 0x942018c6)] [])
theorem t211482_ok : checkTreeNode 11 72 14 [1,4,0,11,7,3,9,0,2,6] [13] [] t211482 = true := by
  decide +kernel
def t211481 : CertTree := (.conflictDup 1 3 7 9)
theorem t211481_ok : checkTreeNode 11 72 14 [1,4,11,0,7,3,9,13,2,6] [] [] t211481 = true := by
  decide +kernel
def t211480 : CertTree := (.branch false t222066 [(7,t222067)])
theorem t211480_ok : checkTreeNode 11 72 14 [1,4,11,13,7,3,9,0,2,6] [] [] t211480 = true := by
  dsimp only [t211480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222066_ok,t222067_ok]
  decide +kernel
def t211479 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t211479_ok : checkTreeNode 11 72 14 [1,4,11,0,7,3,9,0,2,6] [13] [] t211479 = true := by
  decide +kernel
def t211478 : CertTree := (.advance 0 3 t222065)
theorem t211478_ok : checkTreeNode 11 72 14 [1,4,9,11,7,3,12,0,2,6] [] [] t211478 = true := by
  dsimp only [t211478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222065_ok]
  decide +kernel
def t211477 : CertTree := (.branch false t222063 [(6,t222064)])
theorem t211477_ok : checkTreeNode 11 72 14 [1,4,12,11,10,3,0,6,2,7] [] [] t211477 = true := by
  dsimp only [t211477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222063_ok,t222064_ok]
  decide +kernel
def t211476 : CertTree := (.conflictDup 3 5 6 9)
theorem t211476_ok : checkTreeNode 11 72 14 [1,4,12,10,11,3,13,6,2,7] [] [] t211476 = true := by
  decide +kernel
def t211475 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t211475_ok : checkTreeNode 11 72 14 [1,4,12,10,11,3,0,6,2,7] [13] [] t211475 = true := by
  decide +kernel
def t211474 : CertTree := (.conflictDup 3 5 6 8)
theorem t211474_ok : checkTreeNode 11 72 14 [1,4,0,12,7,3,13,6,2,9] [] [] t211474 = true := by
  decide +kernel
def t211473 : CertTree := (.conflictDup 1 3 7 10)
theorem t211473_ok : checkTreeNode 11 72 14 [1,4,13,12,7,3,0,6,2,9] [] [] t211473 = true := by
  decide +kernel
def t211472 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t211472_ok : checkTreeNode 11 72 14 [1,4,0,12,7,3,0,6,2,9] [13] [] t211472 = true := by
  decide +kernel
def t211471 : CertTree := (.conflictDup 1 4 7 10)
theorem t211471_ok : checkTreeNode 11 72 14 [1,4,12,7,11,3,6,13,2,8] [] [] t211471 = true := by
  decide +kernel
def t211470 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t211470_ok : checkTreeNode 11 72 14 [1,4,12,7,11,3,6,0,2,8] [13] [] t211470 = true := by
  decide +kernel
def t190735 : CertTree := (.conflictDup 4 6 7 10)
theorem t190735_ok : checkTreeNode 11 72 13 [1,4,0,11,12,3,10,7,2,6] [] [] t190735 = true := by
  decide +kernel
def t190734 : CertTree := (.conflictDup 0 3 6 8)
theorem t190734_ok : checkTreeNode 11 72 13 [1,4,12,11,0,3,10,7,2,6] [] [] t190734 = true := by
  decide +kernel
def t190733 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190733_ok : checkTreeNode 11 72 13 [1,4,0,11,0,3,10,7,2,6] [12] [] t190733 = true := by
  decide +kernel
def t190732 : CertTree := (.conflictDup 5 7 7 10)
theorem t190732_ok : checkTreeNode 11 72 13 [1,4,0,11,10,3,12,7,2,6] [] [] t190732 = true := by
  decide +kernel
def t190731 : CertTree := (.advance 4 6 t211500)
theorem t190731_ok : checkTreeNode 11 72 13 [1,4,12,11,10,3,0,7,2,6] [] [] t190731 = true := by
  dsimp only [t190731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211500_ok]
  decide +kernel
def t190730 : CertTree := (.dual 9 [(1,p 0x4c939839ca24418820c2),(1,p 0x1e39cc1c318818c2)] [])
theorem t190730_ok : checkTreeNode 11 72 13 [1,4,0,11,10,3,0,7,2,6] [12] [] t190730 = true := by
  decide +kernel
def t190729 : CertTree := (.conflictDup 4 6 7 10)
theorem t190729_ok : checkTreeNode 11 72 13 [1,4,0,10,12,3,11,7,2,6] [] [] t190729 = true := by
  decide +kernel
def t190728 : CertTree := (.conflictDup 1 4 6 10)
theorem t190728_ok : checkTreeNode 11 72 13 [1,4,12,10,0,3,11,7,2,6] [] [] t190728 = true := by
  decide +kernel
def t190727 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190727_ok : checkTreeNode 11 72 13 [1,4,0,10,0,3,11,7,2,6] [12] [] t190727 = true := by
  decide +kernel
def t190726 : CertTree := (.conflictDup 5 7 7 10)
theorem t190726_ok : checkTreeNode 11 72 13 [1,4,0,10,11,3,12,7,2,6] [] [] t190726 = true := by
  decide +kernel
def t190725 : CertTree := (.branch false t211498 [(6,t211499)])
theorem t190725_ok : checkTreeNode 11 72 13 [1,4,12,10,11,3,0,7,2,6] [] [] t190725 = true := by
  dsimp only [t190725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211498_ok,t211499_ok]
  decide +kernel
def t190724 : CertTree := (.dual 9 [(1,p 0x4c939839ca24418820c2),(1,p 0x1e39cc1c318818c2)] [])
theorem t190724_ok : checkTreeNode 11 72 13 [1,4,0,10,11,3,0,7,2,6] [12] [] t190724 = true := by
  decide +kernel
def t190723 : CertTree := (.branch false t211495 [(2,t211496),(7,t211497)])
theorem t190723_ok : checkTreeNode 11 72 13 [1,4,0,11,9,3,7,0,2,6] [] [] t190723 = true := by
  dsimp only [t190723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211495_ok,t211496_ok,t211497_ok]
  decide +kernel
def t190722 : CertTree := (.branch false t211492 [(3,t211493),(7,t211494)])
theorem t190722_ok : checkTreeNode 11 72 13 [1,4,11,0,9,3,7,0,2,6] [] [] t190722 = true := by
  dsimp only [t190722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211492_ok,t211493_ok,t211494_ok]
  decide +kernel
def t190721 : CertTree := (.conflictDup 3 5 5 8)
theorem t190721_ok : checkTreeNode 11 72 13 [1,4,0,9,12,3,7,11,2,6] [] [] t190721 = true := by
  decide +kernel
def t190720 : CertTree := (.conflictDup 0 4 6 10)
theorem t190720_ok : checkTreeNode 11 72 13 [1,4,12,9,0,3,7,11,2,6] [] [] t190720 = true := by
  decide +kernel
def t190719 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190719_ok : checkTreeNode 11 72 13 [1,4,0,9,0,3,7,11,2,6] [12] [] t190719 = true := by
  decide +kernel
def t190718 : CertTree := (.conflictDup 3 5 7 10)
theorem t190718_ok : checkTreeNode 11 72 13 [1,4,0,9,11,3,7,12,2,6] [] [] t190718 = true := by
  decide +kernel
def t190717 : CertTree := (.conflictDup 2 4 4 7)
theorem t190717_ok : checkTreeNode 11 72 13 [1,4,12,9,11,3,7,0,2,6] [] [] t190717 = true := by
  decide +kernel
def t190716 : CertTree := (.dual 9 [(1,p 0x54a41c520c24418820c2)] [])
theorem t190716_ok : checkTreeNode 11 72 13 [1,4,0,9,11,3,7,0,2,6] [12] [] t190716 = true := by
  decide +kernel
def t190715 : CertTree := (.conflictDup 2 4 7 10)
theorem t190715_ok : checkTreeNode 11 72 13 [1,4,11,9,0,3,7,12,2,6] [] [] t190715 = true := by
  decide +kernel
def t190714 : CertTree := (.conflictDup 1 3 4 6)
theorem t190714_ok : checkTreeNode 11 72 13 [1,4,11,9,12,3,7,0,2,6] [] [] t190714 = true := by
  decide +kernel
def t190713 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t190713_ok : checkTreeNode 11 72 13 [1,4,11,9,0,3,7,0,2,6] [12] [] t190713 = true := by
  decide +kernel
def t190712 : CertTree := (.conflictDup 2 4 7 10)
theorem t190712_ok : checkTreeNode 11 72 13 [1,4,9,11,0,3,7,12,2,6] [] [] t190712 = true := by
  decide +kernel
def t190711 : CertTree := (.advance 1 3 t211491)
theorem t190711_ok : checkTreeNode 11 72 13 [1,4,9,11,12,3,7,0,2,6] [] [] t190711 = true := by
  dsimp only [t190711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211491_ok]
  decide +kernel
def t190710 : CertTree := (.dual 2 [(1,p 0x9420294a)] [])
theorem t190710_ok : checkTreeNode 11 72 13 [1,4,9,11,0,3,7,0,2,6] [12] [] t190710 = true := by
  decide +kernel
def t190709 : CertTree := (.branch false t211488 [(2,t211489),(3,t211490)])
theorem t190709_ok : checkTreeNode 11 72 13 [1,4,0,0,7,3,12,9,2,6] [] [] t190709 = true := by
  dsimp only [t190709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211488_ok,t211489_ok,t211490_ok]
  decide +kernel
def t190708 : CertTree := (.branch false t211485 [(2,t211486),(6,t211487)])
theorem t190708_ok : checkTreeNode 11 72 13 [1,4,0,12,7,3,0,9,2,6] [] [] t190708 = true := by
  dsimp only [t190708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211485_ok,t211486_ok,t211487_ok]
  decide +kernel
def t190707 : CertTree := (.conflictDup 0 3 7 10)
theorem t190707_ok : checkTreeNode 11 72 13 [1,4,12,0,7,3,0,9,2,6] [] [] t190707 = true := by
  decide +kernel
def t190706 : CertTree := (.dual 10005 [(556,p 0x1528e614728f34618830c2),(555,p 0xf1ce60e728d1c318818c2),(556,p 0x78e730b1c318818c2)] [])
theorem t190706_ok : checkTreeNode 11 72 13 [1,4,0,0,7,3,0,9,2,6] [12] [] t190706 = true := by
  decide +kernel
def t190705 : CertTree := (.branch false t211482 [(2,t211483),(7,t211484)])
theorem t190705_ok : checkTreeNode 11 72 13 [1,4,0,11,7,3,9,0,2,6] [] [] t190705 = true := by
  dsimp only [t190705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211482_ok,t211483_ok,t211484_ok]
  decide +kernel
def t190704 : CertTree := (.branch false t211479 [(3,t211480),(7,t211481)])
theorem t190704_ok : checkTreeNode 11 72 13 [1,4,11,0,7,3,9,0,2,6] [] [] t190704 = true := by
  dsimp only [t190704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211479_ok,t211480_ok,t211481_ok]
  decide +kernel
def t190703 : CertTree := (.conflictDup 5 7 7 9)
theorem t190703_ok : checkTreeNode 11 72 13 [1,4,0,9,7,3,11,12,2,6] [] [] t190703 = true := by
  decide +kernel
def t190702 : CertTree := (.conflictDup 2 4 4 7)
theorem t190702_ok : checkTreeNode 11 72 13 [1,4,12,9,7,3,11,0,2,6] [] [] t190702 = true := by
  decide +kernel
def t190701 : CertTree := (.dual 9999 [(3333,p 0x52101c318818c2)] [])
theorem t190701_ok : checkTreeNode 11 72 13 [1,4,0,9,7,3,11,0,2,6] [12] [] t190701 = true := by
  decide +kernel
def t190700 : CertTree := (.conflictDup 2 4 7 10)
theorem t190700_ok : checkTreeNode 11 72 13 [1,4,9,11,7,3,0,12,2,6] [] [] t190700 = true := by
  decide +kernel
def t190699 : CertTree := (.advance 1 3 t211478)
theorem t190699_ok : checkTreeNode 11 72 13 [1,4,9,11,7,3,12,0,2,6] [] [] t190699 = true := by
  dsimp only [t190699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211478_ok]
  decide +kernel
def t190698 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t190698_ok : checkTreeNode 11 72 13 [1,4,9,11,7,3,0,0,2,6] [12] [] t190698 = true := by
  decide +kernel
def t190697 : CertTree := (.conflictDup 3 5 6 8)
theorem t190697_ok : checkTreeNode 11 72 13 [1,4,0,7,12,3,10,9,2,6] [] [] t190697 = true := by
  decide +kernel
def t190696 : CertTree := (.conflictDup 0 3 7 10)
theorem t190696_ok : checkTreeNode 11 72 13 [1,4,12,7,0,3,10,9,2,6] [] [] t190696 = true := by
  decide +kernel
def t190695 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190695_ok : checkTreeNode 11 72 13 [1,4,0,7,0,3,10,9,2,6] [12] [] t190695 = true := by
  decide +kernel
def t190694 : CertTree := (.conflictDup 5 7 7 10)
theorem t190694_ok : checkTreeNode 11 72 13 [1,4,0,11,10,3,12,6,2,7] [] [] t190694 = true := by
  decide +kernel
def t190693 : CertTree := (.advance 4 6 t211477)
theorem t190693_ok : checkTreeNode 11 72 13 [1,4,12,11,10,3,0,6,2,7] [] [] t190693 = true := by
  dsimp only [t190693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211477_ok]
  decide +kernel
def t190692 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t190692_ok : checkTreeNode 11 72 13 [1,4,0,11,10,3,0,6,2,7] [12] [] t190692 = true := by
  decide +kernel
def t190691 : CertTree := (.conflictDup 4 6 7 10)
theorem t190691_ok : checkTreeNode 11 72 13 [1,4,0,10,12,3,11,6,2,7] [] [] t190691 = true := by
  decide +kernel
def t190690 : CertTree := (.conflictDup 1 4 6 10)
theorem t190690_ok : checkTreeNode 11 72 13 [1,4,12,10,0,3,11,6,2,7] [] [] t190690 = true := by
  decide +kernel
def t190689 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190689_ok : checkTreeNode 11 72 13 [1,4,0,10,0,3,11,6,2,7] [12] [] t190689 = true := by
  decide +kernel
def t190688 : CertTree := (.conflictDup 5 7 7 10)
theorem t190688_ok : checkTreeNode 11 72 13 [1,4,0,10,11,3,12,6,2,7] [] [] t190688 = true := by
  decide +kernel
def t190687 : CertTree := (.branch false t211475 [(6,t211476)])
theorem t190687_ok : checkTreeNode 11 72 13 [1,4,12,10,11,3,0,6,2,7] [] [] t190687 = true := by
  dsimp only [t190687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211475_ok,t211476_ok]
  decide +kernel
def t190686 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t190686_ok : checkTreeNode 11 72 13 [1,4,0,10,11,3,0,6,2,7] [12] [] t190686 = true := by
  decide +kernel
def t190685 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t190685_ok : checkTreeNode 11 72 13 [1,4,0,0,7,3,12,6,2,9] [] [] t190685 = true := by
  decide +kernel
def t190684 : CertTree := (.branch false t211472 [(2,t211473),(6,t211474)])
theorem t190684_ok : checkTreeNode 11 72 13 [1,4,0,12,7,3,0,6,2,9] [] [] t190684 = true := by
  dsimp only [t190684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211472_ok,t211473_ok,t211474_ok]
  decide +kernel
def t190683 : CertTree := (.conflictDup 0 3 7 10)
theorem t190683_ok : checkTreeNode 11 72 13 [1,4,12,0,7,3,0,6,2,9] [] [] t190683 = true := by
  decide +kernel
def t190682 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t190682_ok : checkTreeNode 11 72 13 [1,4,0,0,7,3,0,6,2,9] [12] [] t190682 = true := by
  decide +kernel
def t190681 : CertTree := (.conflictDup 4 6 7 9)
theorem t190681_ok : checkTreeNode 11 72 13 [1,4,0,7,11,3,6,12,2,8] [] [] t190681 = true := by
  decide +kernel
def t190680 : CertTree := (.branch false t211470 [(7,t211471)])
theorem t190680_ok : checkTreeNode 11 72 13 [1,4,12,7,11,3,6,0,2,8] [] [] t190680 = true := by
  dsimp only [t190680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211470_ok,t211471_ok]
  decide +kernel
def t190679 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190679_ok : checkTreeNode 11 72 13 [1,4,0,7,11,3,6,0,2,8] [12] [] t190679 = true := by
  decide +kernel
def t190678 : CertTree := (.conflictDup 1 4 7 10)
theorem t190678_ok : checkTreeNode 11 72 13 [1,4,11,7,0,3,6,12,2,8] [] [] t190678 = true := by
  decide +kernel
def t190677 : CertTree := (.conflictDup 1 3 4 6)
theorem t190677_ok : checkTreeNode 11 72 13 [1,4,11,7,12,3,6,0,2,8] [] [] t190677 = true := by
  decide +kernel
def t190676 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t190676_ok : checkTreeNode 11 72 13 [1,4,11,7,0,3,6,0,2,8] [12] [] t190676 = true := by
  decide +kernel
def t161052 : CertTree := (.dual 10001 [(1429,p 0xb24318818c2),(4285,p 0x1218c6)] [])
theorem t161052_ok : checkTreeNode 11 72 12 [1,4,0,0,11,3,10,7,2,6] [] [] t161052 = true := by
  decide +kernel
def t161051 : CertTree := (.branch false t190733 [(2,t190734),(4,t190735)])
theorem t161051_ok : checkTreeNode 11 72 12 [1,4,0,11,0,3,10,7,2,6] [] [] t161051 = true := by
  dsimp only [t161051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190733_ok,t190734_ok,t190735_ok]
  decide +kernel
def t161050 : CertTree := (.conflictDup 1 3 7 10)
theorem t161050_ok : checkTreeNode 11 72 12 [1,4,11,0,0,3,10,7,2,6] [] [] t161050 = true := by
  decide +kernel
def t161049 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t161049_ok : checkTreeNode 11 72 12 [1,4,0,0,0,3,10,7,2,6] [11] [] t161049 = true := by
  decide +kernel
def t161048 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t161048_ok : checkTreeNode 11 72 12 [1,4,0,0,10,3,11,7,2,6] [] [] t161048 = true := by
  decide +kernel
def t161047 : CertTree := (.branch false t190730 [(2,t190731),(6,t190732)])
theorem t161047_ok : checkTreeNode 11 72 12 [1,4,0,11,10,3,0,7,2,6] [] [] t161047 = true := by
  dsimp only [t161047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190730_ok,t190731_ok,t190732_ok]
  decide +kernel
def t161046 : CertTree := (.conflictDup 1 3 7 10)
theorem t161046_ok : checkTreeNode 11 72 12 [1,4,11,0,10,3,0,7,2,6] [] [] t161046 = true := by
  decide +kernel
def t161045 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2)] [])
theorem t161045_ok : checkTreeNode 11 72 12 [1,4,0,0,10,3,0,7,2,6] [11] [] t161045 = true := by
  decide +kernel
def t161044 : CertTree := (.branch false t190727 [(2,t190728),(4,t190729)])
theorem t161044_ok : checkTreeNode 11 72 12 [1,4,0,10,0,3,11,7,2,6] [] [] t161044 = true := by
  dsimp only [t161044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190727_ok,t190728_ok,t190729_ok]
  decide +kernel
def t161043 : CertTree := (.branch false t190724 [(2,t190725),(6,t190726)])
theorem t161043_ok : checkTreeNode 11 72 12 [1,4,0,10,11,3,0,7,2,6] [] [] t161043 = true := by
  dsimp only [t161043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190724_ok,t190725_ok,t190726_ok]
  decide +kernel
def t161042 : CertTree := (.conflictDup 1 3 7 10)
theorem t161042_ok : checkTreeNode 11 72 12 [1,4,11,10,0,3,0,7,2,6] [] [] t161042 = true := by
  decide +kernel
def t161041 : CertTree := (.dual 8 [(1,p 0x1320e61a314824318818c2),(1,p 0x111ce61a314824318818c2)] [])
theorem t161041_ok : checkTreeNode 11 72 12 [1,4,0,10,0,3,0,7,2,6] [11] [] t161041 = true := by
  decide +kernel
def t161040 : CertTree := (.conflictDup 4 7 7 10)
theorem t161040_ok : checkTreeNode 11 72 12 [1,4,0,0,9,3,7,11,2,6] [] [] t161040 = true := by
  decide +kernel
def t161039 : CertTree := (.advance 4 6 t190723)
theorem t161039_ok : checkTreeNode 11 72 12 [1,4,0,11,9,3,7,0,2,6] [] [] t161039 = true := by
  dsimp only [t161039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190723_ok]
  decide +kernel
def t161038 : CertTree := (.advance 4 6 t190722)
theorem t161038_ok : checkTreeNode 11 72 12 [1,4,11,0,9,3,7,0,2,6] [] [] t161038 = true := by
  dsimp only [t161038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190722_ok]
  decide +kernel
def t161037 : CertTree := (.dual 10003 [(1429,p 0x15290710830b24318818c2),(4285,p 0x1218c6)] [])
theorem t161037_ok : checkTreeNode 11 72 12 [1,4,0,0,9,3,7,0,2,6] [11] [] t161037 = true := by
  decide +kernel
def t161036 : CertTree := (.branch false t190719 [(2,t190720),(4,t190721)])
theorem t161036_ok : checkTreeNode 11 72 12 [1,4,0,9,0,3,7,11,2,6] [] [] t161036 = true := by
  dsimp only [t161036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190719_ok,t190720_ok,t190721_ok]
  decide +kernel
def t161035 : CertTree := (.branch false t190716 [(2,t190717),(7,t190718)])
theorem t161035_ok : checkTreeNode 11 72 12 [1,4,0,9,11,3,7,0,2,6] [] [] t161035 = true := by
  dsimp only [t161035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190716_ok,t190717_ok,t190718_ok]
  decide +kernel
def t161034 : CertTree := (.branch false t190713 [(4,t190714),(7,t190715)])
theorem t161034_ok : checkTreeNode 11 72 12 [1,4,11,9,0,3,7,0,2,6] [] [] t161034 = true := by
  dsimp only [t161034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190713_ok,t190714_ok,t190715_ok]
  decide +kernel
def t161033 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e394824418820c2),(1428,p 0x529418c6)] [])
theorem t161033_ok : checkTreeNode 11 72 12 [1,4,0,9,0,3,7,0,2,6] [11] [] t161033 = true := by
  decide +kernel
def t161032 : CertTree := (.conflictDup 1 3 7 9)
theorem t161032_ok : checkTreeNode 11 72 12 [1,4,9,0,0,3,7,11,2,6] [] [] t161032 = true := by
  decide +kernel
def t161031 : CertTree := (.conflictDup 0 3 4 6)
theorem t161031_ok : checkTreeNode 11 72 12 [1,4,9,0,11,3,7,0,2,6] [] [] t161031 = true := by
  decide +kernel
def t161030 : CertTree := (.branch false t190710 [(4,t190711),(7,t190712)])
theorem t161030_ok : checkTreeNode 11 72 12 [1,4,9,11,0,3,7,0,2,6] [] [] t161030 = true := by
  dsimp only [t161030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190710_ok,t190711_ok,t190712_ok]
  decide +kernel
def t161029 : CertTree := (.dual 2 [(1,p 0x9420314a)] [])
theorem t161029_ok : checkTreeNode 11 72 12 [1,4,9,0,0,3,7,0,2,6] [11] [] t161029 = true := by
  decide +kernel
def t161028 : CertTree := (.branch false t190706 [(2,t190707),(3,t190708),(6,t190709)])
theorem t161028_ok : checkTreeNode 11 72 12 [1,4,0,0,7,3,0,9,2,6] [] [] t161028 = true := by
  dsimp only [t161028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190706_ok,t190707_ok,t190708_ok,t190709_ok]
  decide +kernel
def t161027 : CertTree := (.conflictDup 4 7 7 10)
theorem t161027_ok : checkTreeNode 11 72 12 [1,4,0,0,7,3,9,11,2,6] [] [] t161027 = true := by
  decide +kernel
def t161026 : CertTree := (.advance 5 7 t190705)
theorem t161026_ok : checkTreeNode 11 72 12 [1,4,0,11,7,3,9,0,2,6] [] [] t161026 = true := by
  dsimp only [t161026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190705_ok]
  decide +kernel
def t161025 : CertTree := (.advance 5 7 t190704)
theorem t161025_ok : checkTreeNode 11 72 12 [1,4,11,0,7,3,9,0,2,6] [] [] t161025 = true := by
  dsimp only [t161025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190704_ok]
  decide +kernel
def t161024 : CertTree := (.dual 9997 [(571,p 0x2a520e290614828f34618830c2),(858,p 0x14840d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t161024_ok : checkTreeNode 11 72 12 [1,4,0,0,7,3,9,0,2,6] [11] [] t161024 = true := by
  decide +kernel
def t161023 : CertTree := (.conflictDup 3 6 7 10)
theorem t161023_ok : checkTreeNode 11 72 12 [1,4,0,9,7,3,0,11,2,6] [] [] t161023 = true := by
  decide +kernel
def t161022 : CertTree := (.branch false t190701 [(2,t190702),(7,t190703)])
theorem t161022_ok : checkTreeNode 11 72 12 [1,4,0,9,7,3,11,0,2,6] [] [] t161022 = true := by
  dsimp only [t161022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190701_ok,t190702_ok,t190703_ok]
  decide +kernel
def t161021 : CertTree := (.conflictDup 0 3 3 5)
theorem t161021_ok : checkTreeNode 11 72 12 [1,4,11,9,7,3,0,0,2,6] [] [] t161021 = true := by
  decide +kernel
def t161020 : CertTree := (.dual 9997 [(571,p 0x2aa94730a39439c834618830c2),(858,p 0x153c739839ca1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t161020_ok : checkTreeNode 11 72 12 [1,4,0,9,7,3,0,0,2,6] [11] [] t161020 = true := by
  decide +kernel
def t161019 : CertTree := (.conflictDup 1 3 7 9)
theorem t161019_ok : checkTreeNode 11 72 12 [1,4,9,0,7,3,0,11,2,6] [] [] t161019 = true := by
  decide +kernel
def t161018 : CertTree := (.conflictDup 0 3 5 7)
theorem t161018_ok : checkTreeNode 11 72 12 [1,4,9,0,7,3,11,0,2,6] [] [] t161018 = true := by
  decide +kernel
def t161017 : CertTree := (.branch false t190698 [(6,t190699),(7,t190700)])
theorem t161017_ok : checkTreeNode 11 72 12 [1,4,9,11,7,3,0,0,2,6] [] [] t161017 = true := by
  dsimp only [t161017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190698_ok,t190699_ok,t190700_ok]
  decide +kernel
def t161016 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t161016_ok : checkTreeNode 11 72 12 [1,4,9,0,7,3,0,0,2,6] [11] [] t161016 = true := by
  decide +kernel
def t161015 : CertTree := (.branch false t190695 [(2,t190696),(4,t190697)])
theorem t161015_ok : checkTreeNode 11 72 12 [1,4,0,7,0,3,10,9,2,6] [] [] t161015 = true := by
  dsimp only [t161015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190695_ok,t190696_ok,t190697_ok]
  decide +kernel
def t161014 : CertTree := (.conflictDup 4 6 7 9)
theorem t161014_ok : checkTreeNode 11 72 12 [1,4,0,7,10,3,9,11,2,6] [] [] t161014 = true := by
  decide +kernel
def t161013 : CertTree := (.conflictDup 1 4 4 7)
theorem t161013_ok : checkTreeNode 11 72 12 [1,4,11,7,10,3,9,0,2,6] [] [] t161013 = true := by
  decide +kernel
def t161012 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c34418820c2)] [])
theorem t161012_ok : checkTreeNode 11 72 12 [1,4,0,7,10,3,9,0,2,6] [11] [] t161012 = true := by
  decide +kernel
def t161011 : CertTree := (.conflictDup 0 4 6 9)
theorem t161011_ok : checkTreeNode 11 72 12 [1,4,10,7,0,3,9,11,2,6] [] [] t161011 = true := by
  decide +kernel
def t161010 : CertTree := (.conflictDup 1 3 4 6)
theorem t161010_ok : checkTreeNode 11 72 12 [1,4,10,7,11,3,9,0,2,6] [] [] t161010 = true := by
  decide +kernel
def t161009 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t161009_ok : checkTreeNode 11 72 12 [1,4,10,7,0,3,9,0,2,6] [11] [] t161009 = true := by
  decide +kernel
def t161008 : CertTree := (.conflictDup 3 6 7 10)
theorem t161008_ok : checkTreeNode 11 72 12 [1,4,0,7,9,3,10,11,2,6] [] [] t161008 = true := by
  decide +kernel
def t161007 : CertTree := (.conflictDup 1 4 4 7)
theorem t161007_ok : checkTreeNode 11 72 12 [1,4,11,7,9,3,10,0,2,6] [] [] t161007 = true := by
  decide +kernel
def t161006 : CertTree := (.dual 4 [(1,p 0x4a101c318818c2),(1,p 0x942018c6)] [])
theorem t161006_ok : checkTreeNode 11 72 12 [1,4,0,7,9,3,10,0,2,6] [11] [] t161006 = true := by
  decide +kernel
def t161005 : CertTree := (.conflictDup 3 6 7 10)
theorem t161005_ok : checkTreeNode 11 72 12 [1,4,10,7,9,3,0,11,2,6] [] [] t161005 = true := by
  decide +kernel
def t161004 : CertTree := (.conflictDup 1 3 5 7)
theorem t161004_ok : checkTreeNode 11 72 12 [1,4,10,7,9,3,11,0,2,6] [] [] t161004 = true := by
  decide +kernel
def t161003 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t161003_ok : checkTreeNode 11 72 12 [1,4,10,7,9,3,0,0,2,6] [11] [] t161003 = true := by
  decide +kernel
def t161002 : CertTree := (.conflictDup 0 4 6 8)
theorem t161002_ok : checkTreeNode 11 72 12 [1,4,9,7,0,3,11,10,2,6] [] [] t161002 = true := by
  decide +kernel
def t161001 : CertTree := (.conflictDup 3 5 7 10)
theorem t161001_ok : checkTreeNode 11 72 12 [1,4,9,7,11,3,0,10,2,6] [] [] t161001 = true := by
  decide +kernel
def t161000 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t161000_ok : checkTreeNode 11 72 12 [1,4,9,7,0,3,0,10,2,6] [11] [] t161000 = true := by
  decide +kernel
def t160999 : CertTree := (.dual 10001 [(1429,p 0xb24318818c2),(4285,p 0x1218c6)] [])
theorem t160999_ok : checkTreeNode 11 72 12 [1,4,0,0,10,3,11,6,2,7] [] [] t160999 = true := by
  decide +kernel
def t160998 : CertTree := (.branch false t190692 [(2,t190693),(6,t190694)])
theorem t160998_ok : checkTreeNode 11 72 12 [1,4,0,11,10,3,0,6,2,7] [] [] t160998 = true := by
  dsimp only [t160998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190692_ok,t190693_ok,t190694_ok]
  decide +kernel
def t160997 : CertTree := (.conflictDup 1 3 7 10)
theorem t160997_ok : checkTreeNode 11 72 12 [1,4,11,0,10,3,0,6,2,7] [] [] t160997 = true := by
  decide +kernel
def t160996 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t160996_ok : checkTreeNode 11 72 12 [1,4,0,0,10,3,0,6,2,7] [11] [] t160996 = true := by
  decide +kernel
def t160995 : CertTree := (.branch false t190689 [(2,t190690),(4,t190691)])
theorem t160995_ok : checkTreeNode 11 72 12 [1,4,0,10,0,3,11,6,2,7] [] [] t160995 = true := by
  dsimp only [t160995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190689_ok,t190690_ok,t190691_ok]
  decide +kernel
def t160994 : CertTree := (.branch false t190686 [(2,t190687),(6,t190688)])
theorem t160994_ok : checkTreeNode 11 72 12 [1,4,0,10,11,3,0,6,2,7] [] [] t160994 = true := by
  dsimp only [t160994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190686_ok,t190687_ok,t190688_ok]
  decide +kernel
def t160993 : CertTree := (.conflictDup 1 3 7 10)
theorem t160993_ok : checkTreeNode 11 72 12 [1,4,11,10,0,3,0,6,2,7] [] [] t160993 = true := by
  decide +kernel
def t160992 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t160992_ok : checkTreeNode 11 72 12 [1,4,0,10,0,3,0,6,2,7] [11] [] t160992 = true := by
  decide +kernel
def t160991 : CertTree := (.branch false t190682 [(2,t190683),(3,t190684),(6,t190685)])
theorem t160991_ok : checkTreeNode 11 72 12 [1,4,0,0,7,3,0,6,2,9] [] [] t160991 = true := by
  dsimp only [t160991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190682_ok,t190683_ok,t190684_ok,t190685_ok]
  decide +kernel
def t160990 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t160990_ok : checkTreeNode 11 72 12 [1,4,0,7,0,3,6,11,2,8] [] [] t160990 = true := by
  decide +kernel
def t160989 : CertTree := (.branch false t190679 [(2,t190680),(7,t190681)])
theorem t160989_ok : checkTreeNode 11 72 12 [1,4,0,7,11,3,6,0,2,8] [] [] t160989 = true := by
  dsimp only [t160989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190679_ok,t190680_ok,t190681_ok]
  decide +kernel
def t160988 : CertTree := (.branch false t190676 [(4,t190677),(7,t190678)])
theorem t160988_ok : checkTreeNode 11 72 12 [1,4,11,7,0,3,6,0,2,8] [] [] t160988 = true := by
  dsimp only [t160988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190676_ok,t190677_ok,t190678_ok]
  decide +kernel
def t160987 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t160987_ok : checkTreeNode 11 72 12 [1,4,0,7,0,3,6,0,2,8] [11] [] t160987 = true := by
  decide +kernel
def t124700 : CertTree := (.branch false t161049 [(2,t161050),(3,t161051),(4,t161052)])
theorem t124700_ok : checkTreeNode 11 72 11 [1,4,0,0,0,3,10,7,2,6] [] [] t124700 = true := by
  dsimp only [t124700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161049_ok,t161050_ok,t161051_ok,t161052_ok]
  decide +kernel
def t124699 : CertTree := (.branch false t161045 [(2,t161046),(3,t161047),(6,t161048)])
theorem t124699_ok : checkTreeNode 11 72 11 [1,4,0,0,10,3,0,7,2,6] [] [] t124699 = true := by
  dsimp only [t124699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161045_ok,t161046_ok,t161047_ok,t161048_ok]
  decide +kernel
def t124698 : CertTree := (.branch false t161041 [(2,t161042),(4,t161043),(6,t161044)])
theorem t124698_ok : checkTreeNode 11 72 11 [1,4,0,10,0,3,0,7,2,6] [] [] t124698 = true := by
  dsimp only [t124698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161041_ok,t161042_ok,t161043_ok,t161044_ok]
  decide +kernel
def t124697 : CertTree := (.conflictDup 0 3 7 10)
theorem t124697_ok : checkTreeNode 11 72 11 [1,4,10,0,0,3,0,7,2,6] [] [] t124697 = true := by
  decide +kernel
def t124696 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t124696_ok : checkTreeNode 11 72 11 [1,4,0,0,0,3,0,7,2,6] [10] [] t124696 = true := by
  decide +kernel
def t124695 : CertTree := (.branch false t161037 [(2,t161038),(3,t161039),(7,t161040)])
theorem t124695_ok : checkTreeNode 11 72 11 [1,4,0,0,9,3,7,0,2,6] [] [] t124695 = true := by
  dsimp only [t124695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161037_ok,t161038_ok,t161039_ok,t161040_ok]
  decide +kernel
def t124694 : CertTree := (.branch false t161033 [(2,t161034),(4,t161035),(7,t161036)])
theorem t124694_ok : checkTreeNode 11 72 11 [1,4,0,9,0,3,7,0,2,6] [] [] t124694 = true := by
  dsimp only [t124694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161033_ok,t161034_ok,t161035_ok,t161036_ok]
  decide +kernel
def t124693 : CertTree := (.branch false t161029 [(3,t161030),(4,t161031),(7,t161032)])
theorem t124693_ok : checkTreeNode 11 72 11 [1,4,9,0,0,3,7,0,2,6] [] [] t124693 = true := by
  dsimp only [t124693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161029_ok,t161030_ok,t161031_ok,t161032_ok]
  decide +kernel
def t124692 : CertTree := (.advance 7 9 t161028)
theorem t124692_ok : checkTreeNode 11 72 11 [1,4,0,0,7,3,0,9,2,6] [] [] t124692 = true := by
  dsimp only [t124692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161028_ok]
  decide +kernel
def t124691 : CertTree := (.branch false t161024 [(2,t161025),(3,t161026),(7,t161027)])
theorem t124691_ok : checkTreeNode 11 72 11 [1,4,0,0,7,3,9,0,2,6] [] [] t124691 = true := by
  dsimp only [t124691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161024_ok,t161025_ok,t161026_ok,t161027_ok]
  decide +kernel
def t124690 : CertTree := (.branch false t161020 [(2,t161021),(6,t161022),(7,t161023)])
theorem t124690_ok : checkTreeNode 11 72 11 [1,4,0,9,7,3,0,0,2,6] [] [] t124690 = true := by
  dsimp only [t124690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161020_ok,t161021_ok,t161022_ok,t161023_ok]
  decide +kernel
def t124689 : CertTree := (.branch false t161016 [(3,t161017),(6,t161018),(7,t161019)])
theorem t124689_ok : checkTreeNode 11 72 11 [1,4,9,0,7,3,0,0,2,6] [] [] t124689 = true := by
  dsimp only [t124689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161016_ok,t161017_ok,t161018_ok,t161019_ok]
  decide +kernel
def t124688 : CertTree := (.advance 7 9 t161015)
theorem t124688_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,10,9,2,6] [] [] t124688 = true := by
  dsimp only [t124688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161015_ok]
  decide +kernel
def t124687 : CertTree := (.conflictDup 3 5 7 10)
theorem t124687_ok : checkTreeNode 11 72 11 [1,4,0,7,10,3,0,9,2,6] [] [] t124687 = true := by
  decide +kernel
def t124686 : CertTree := (.conflictDup 2 4 7 10)
theorem t124686_ok : checkTreeNode 11 72 11 [1,4,10,7,0,3,0,9,2,6] [] [] t124686 = true := by
  decide +kernel
def t124685 : CertTree := (.dual 10 [(1,p 0x1520e61e31482c418820c2),(1,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t124685_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,0,9,2,6] [10] [] t124685 = true := by
  decide +kernel
def t124684 : CertTree := (.conflictDup 5 7 7 9)
theorem t124684_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,9,10,2,6] [] [] t124684 = true := by
  decide +kernel
def t124683 : CertTree := (.branch false t161012 [(2,t161013),(7,t161014)])
theorem t124683_ok : checkTreeNode 11 72 11 [1,4,0,7,10,3,9,0,2,6] [] [] t124683 = true := by
  dsimp only [t124683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161012_ok,t161013_ok,t161014_ok]
  decide +kernel
def t124682 : CertTree := (.branch false t161009 [(4,t161010),(7,t161011)])
theorem t124682_ok : checkTreeNode 11 72 11 [1,4,10,7,0,3,9,0,2,6] [] [] t124682 = true := by
  dsimp only [t124682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161009_ok,t161010_ok,t161011_ok]
  decide +kernel
def t124681 : CertTree := (.dual 9 [(1,p 0x2a520e25061e314824418820c2),(1,p 0x10840629418c6),(2,p 0x529418c6)] [])
theorem t124681_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,9,0,2,6] [10] [] t124681 = true := by
  decide +kernel
def t124680 : CertTree := (.conflictDup 4 6 7 9)
theorem t124680_ok : checkTreeNode 11 72 11 [1,4,0,7,9,3,0,10,2,6] [] [] t124680 = true := by
  decide +kernel
def t124679 : CertTree := (.branch false t161006 [(2,t161007),(7,t161008)])
theorem t124679_ok : checkTreeNode 11 72 11 [1,4,0,7,9,3,10,0,2,6] [] [] t124679 = true := by
  dsimp only [t124679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161006_ok,t161007_ok,t161008_ok]
  decide +kernel
def t124678 : CertTree := (.branch false t161003 [(6,t161004),(7,t161005)])
theorem t124678_ok : checkTreeNode 11 72 11 [1,4,10,7,9,3,0,0,2,6] [] [] t124678 = true := by
  dsimp only [t124678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161003_ok,t161004_ok,t161005_ok]
  decide +kernel
def t124677 : CertTree := (.dual 3 [(1,p 0xa9e39cc1c318818c2)] [])
theorem t124677_ok : checkTreeNode 11 72 11 [1,4,0,7,9,3,0,0,2,6] [10] [] t124677 = true := by
  decide +kernel
def t124676 : CertTree := (.branch false t161000 [(4,t161001),(6,t161002)])
theorem t124676_ok : checkTreeNode 11 72 11 [1,4,9,7,0,3,0,10,2,6] [] [] t124676 = true := by
  dsimp only [t124676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161000_ok,t161001_ok,t161002_ok]
  decide +kernel
def t124675 : CertTree := (.conflictDup 1 3 5 7)
theorem t124675_ok : checkTreeNode 11 72 11 [1,4,9,7,0,3,10,0,2,6] [] [] t124675 = true := by
  decide +kernel
def t124674 : CertTree := (.conflictDup 1 3 4 6)
theorem t124674_ok : checkTreeNode 11 72 11 [1,4,9,7,10,3,0,0,2,6] [] [] t124674 = true := by
  decide +kernel
def t124673 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t124673_ok : checkTreeNode 11 72 11 [1,4,9,7,0,3,0,0,2,6] [10] [] t124673 = true := by
  decide +kernel
def t124672 : CertTree := (.dual 4 [(1,p 0x3cb24318818c2)] [])
theorem t124672_ok : checkTreeNode 11 72 11 [1,4,0,0,0,3,10,6,2,7] [] [] t124672 = true := by
  decide +kernel
def t124671 : CertTree := (.branch false t160996 [(2,t160997),(3,t160998),(6,t160999)])
theorem t124671_ok : checkTreeNode 11 72 11 [1,4,0,0,10,3,0,6,2,7] [] [] t124671 = true := by
  dsimp only [t124671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160996_ok,t160997_ok,t160998_ok,t160999_ok]
  decide +kernel
def t124670 : CertTree := (.branch false t160992 [(2,t160993),(4,t160994),(6,t160995)])
theorem t124670_ok : checkTreeNode 11 72 11 [1,4,0,10,0,3,0,6,2,7] [] [] t124670 = true := by
  dsimp only [t124670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160992_ok,t160993_ok,t160994_ok,t160995_ok]
  decide +kernel
def t124669 : CertTree := (.conflictDup 0 3 7 10)
theorem t124669_ok : checkTreeNode 11 72 11 [1,4,10,0,0,3,0,6,2,7] [] [] t124669 = true := by
  decide +kernel
def t124668 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t124668_ok : checkTreeNode 11 72 11 [1,4,0,0,0,3,0,6,2,7] [10] [] t124668 = true := by
  decide +kernel
def t124667 : CertTree := (.advance 8 10 t160991)
theorem t124667_ok : checkTreeNode 11 72 11 [1,4,0,0,7,3,0,6,2,9] [] [] t124667 = true := by
  dsimp only [t124667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160991_ok]
  decide +kernel
def t124666 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x529418c6),(1429,p 0x294a)] [])
theorem t124666_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,10,6,2,9] [] [] t124666 = true := by
  decide +kernel
def t124665 : CertTree := (.conflictDup 3 5 7 10)
theorem t124665_ok : checkTreeNode 11 72 11 [1,4,0,7,10,3,0,6,2,9] [] [] t124665 = true := by
  decide +kernel
def t124664 : CertTree := (.conflictDup 2 4 7 10)
theorem t124664_ok : checkTreeNode 11 72 11 [1,4,10,7,0,3,0,6,2,9] [] [] t124664 = true := by
  decide +kernel
def t124663 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t124663_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,0,6,2,9] [10] [] t124663 = true := by
  decide +kernel
def t124662 : CertTree := (.conflictDup 4 6 8 10)
theorem t124662_ok : checkTreeNode 11 72 11 [1,4,0,7,9,3,0,6,2,10] [] [] t124662 = true := by
  decide +kernel
def t124661 : CertTree := (.conflictDup 3 5 6 8)
theorem t124661_ok : checkTreeNode 11 72 11 [1,4,0,7,9,3,10,6,2,0] [] [] t124661 = true := by
  decide +kernel
def t124660 : CertTree := (.dual 4 [(1,p 0x2a529229482639cc)] [])
theorem t124660_ok : checkTreeNode 11 72 11 [1,4,10,7,9,3,0,6,2,0] [] [] t124660 = true := by
  decide +kernel
def t124659 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t124659_ok : checkTreeNode 11 72 11 [1,4,0,7,9,3,0,6,2,0] [10] [] t124659 = true := by
  decide +kernel
def t124658 : CertTree := (.branch false t160987 [(2,t160988),(4,t160989),(7,t160990)])
theorem t124658_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,6,0,2,8] [] [] t124658 = true := by
  dsimp only [t124658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160987_ok,t160988_ok,t160989_ok,t160990_ok]
  decide +kernel
def t85785 : CertTree := (.branch false t124696 [(2,t124697),(3,t124698),(4,t124699),(6,t124700)])
theorem t85785_ok : checkTreeNode 11 72 10 [1,4,0,0,0,3,0,7,2,6] [] [] t85785 = true := by
  dsimp only [t85785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124696_ok,t124697_ok,t124698_ok,t124699_ok,t124700_ok]
  decide +kernel
def t85784 : CertTree := (.dual 5 [(1,p 0x3c924318818c2),(1,p 0x59218c6),(1,p 0x162108),(1,p 0x2108)] [])
theorem t85784_ok : checkTreeNode 11 72 10 [1,4,0,0,0,3,7,9,2,6] [] [] t85784 = true := by
  decide +kernel
def t85783 : CertTree := (.advance 5 7 t124695)
theorem t85783_ok : checkTreeNode 11 72 10 [1,4,0,0,9,3,7,0,2,6] [] [] t85783 = true := by
  dsimp only [t85783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124695_ok]
  decide +kernel
def t85782 : CertTree := (.advance 5 7 t124694)
theorem t85782_ok : checkTreeNode 11 72 10 [1,4,0,9,0,3,7,0,2,6] [] [] t85782 = true := by
  dsimp only [t85782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124694_ok]
  decide +kernel
def t85781 : CertTree := (.advance 5 7 t124693)
theorem t85781_ok : checkTreeNode 11 72 10 [1,4,9,0,0,3,7,0,2,6] [] [] t85781 = true := by
  dsimp only [t85781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124693_ok]
  decide +kernel
def t85780 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd24418820c2),(1,p 0x4a103491c318818c2),(1,p 0x59218c6),(2,p 0x162108)] [])
theorem t85780_ok : checkTreeNode 11 72 10 [1,4,0,0,0,3,7,0,2,6] [9] [] t85780 = true := by
  decide +kernel
def t85779 : CertTree := (.advance 4 6 t124692)
theorem t85779_ok : checkTreeNode 11 72 10 [1,4,0,0,7,3,0,9,2,6] [] [] t85779 = true := by
  dsimp only [t85779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124692_ok]
  decide +kernel
def t85778 : CertTree := (.advance 4 6 t124691)
theorem t85778_ok : checkTreeNode 11 72 10 [1,4,0,0,7,3,9,0,2,6] [] [] t85778 = true := by
  dsimp only [t85778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124691_ok]
  decide +kernel
def t85777 : CertTree := (.advance 4 6 t124690)
theorem t85777_ok : checkTreeNode 11 72 10 [1,4,0,9,7,3,0,0,2,6] [] [] t85777 = true := by
  dsimp only [t85777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124690_ok]
  decide +kernel
def t85776 : CertTree := (.advance 4 6 t124689)
theorem t85776_ok : checkTreeNode 11 72 10 [1,4,9,0,7,3,0,0,2,6] [] [] t85776 = true := by
  dsimp only [t85776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124689_ok]
  decide +kernel
def t85775 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t85775_ok : checkTreeNode 11 72 10 [1,4,0,0,7,3,0,0,2,6] [9] [] t85775 = true := by
  decide +kernel
def t85774 : CertTree := (.branch false t124685 [(2,t124686),(4,t124687),(6,t124688)])
theorem t85774_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,0,9,2,6] [] [] t85774 = true := by
  dsimp only [t85774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124685_ok,t124686_ok,t124687_ok,t124688_ok]
  decide +kernel
def t85773 : CertTree := (.branch false t124681 [(2,t124682),(4,t124683),(7,t124684)])
theorem t85773_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,9,0,2,6] [] [] t85773 = true := by
  dsimp only [t85773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124681_ok,t124682_ok,t124683_ok,t124684_ok]
  decide +kernel
def t85772 : CertTree := (.branch false t124677 [(2,t124678),(6,t124679),(7,t124680)])
theorem t85772_ok : checkTreeNode 11 72 10 [1,4,0,7,9,3,0,0,2,6] [] [] t85772 = true := by
  dsimp only [t85772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124677_ok,t124678_ok,t124679_ok,t124680_ok]
  decide +kernel
def t85771 : CertTree := (.branch false t124673 [(4,t124674),(6,t124675),(7,t124676)])
theorem t85771_ok : checkTreeNode 11 72 10 [1,4,9,7,0,3,0,0,2,6] [] [] t85771 = true := by
  dsimp only [t85771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124673_ok,t124674_ok,t124675_ok,t124676_ok]
  decide +kernel
def t85770 : CertTree := (.dual 11 [(1,p 0x55524e61e39482c418820c2),(1,p 0x54f1ce61a314824318818c2)] [])
theorem t85770_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,0,0,2,6] [9] [] t85770 = true := by
  decide +kernel
def t85769 : CertTree := (.branch false t124668 [(2,t124669),(3,t124670),(4,t124671),(6,t124672)])
theorem t85769_ok : checkTreeNode 11 72 10 [1,4,0,0,0,3,0,6,2,7] [] [] t85769 = true := by
  dsimp only [t85769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124668_ok,t124669_ok,t124670_ok,t124671_ok,t124672_ok]
  decide +kernel
def t85768 : CertTree := (.advance 4 6 t124667)
theorem t85768_ok : checkTreeNode 11 72 10 [1,4,0,0,7,3,0,6,2,9] [] [] t85768 = true := by
  dsimp only [t85768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124667_ok]
  decide +kernel
def t85767 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t85767_ok : checkTreeNode 11 72 10 [1,4,0,0,7,3,9,6,2,0] [] [] t85767 = true := by
  decide +kernel
def t85766 : CertTree := (.dual 9999 [(769,p 0xa94a48a520a94730939441c834618830c2),(769,p 0xa52818c6),(5385,p 0x5294)] [])
theorem t85766_ok : checkTreeNode 11 72 10 [1,4,0,9,7,3,0,6,2,0] [] [] t85766 = true := by
  decide +kernel
def t85765 : CertTree := (.dual 9999 [(286,p 0xa94a48a520992730839468c41842082102),(285,p 0xa94a48a520992730739468c41842082102),(286,p 0xa94a48a520992730739468841842082102),(3714,p 0xa94a48739c2108)] [])
theorem t85765_ok : checkTreeNode 11 72 10 [1,4,9,0,7,3,0,6,2,0] [] [] t85765 = true := by
  decide +kernel
def t85764 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t85764_ok : checkTreeNode 11 72 10 [1,4,0,0,7,3,0,6,2,0] [9] [] t85764 = true := by
  decide +kernel
def t85763 : CertTree := (.branch false t124663 [(2,t124664),(4,t124665),(6,t124666)])
theorem t85763_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,0,6,2,9] [] [] t85763 = true := by
  dsimp only [t85763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124663_ok,t124664_ok,t124665_ok,t124666_ok]
  decide +kernel
def t85762 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t85762_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,9,6,2,0] [] [] t85762 = true := by
  decide +kernel
def t85761 : CertTree := (.branch false t124659 [(2,t124660),(6,t124661),(9,t124662)])
theorem t85761_ok : checkTreeNode 11 72 10 [1,4,0,7,9,3,0,6,2,0] [] [] t85761 = true := by
  dsimp only [t85761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124659_ok,t124660_ok,t124661_ok,t124662_ok]
  decide +kernel
def t85760 : CertTree := (.dual 10 [(1,p 0x15294914a41324e61a3148),(2,p 0x15294914a40f1ce61a2948)] [])
theorem t85760_ok : checkTreeNode 11 72 10 [1,4,9,7,0,3,0,6,2,0] [] [] t85760 = true := by
  decide +kernel
def t85759 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t85759_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,0,6,2,0] [9] [] t85759 = true := by
  decide +kernel
def t85758 : CertTree := (.advance 8 10 t124658)
theorem t85758_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,6,0,2,8] [] [] t85758 = true := by
  dsimp only [t85758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124658_ok]
  decide +kernel
def t51442 : CertTree := (.advance 7 9 t85785)
theorem t51442_ok : checkTreeNode 11 72 9 [1,4,0,0,0,3,0,7,2,6] [] [] t51442 = true := by
  dsimp only [t51442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85785_ok]
  decide +kernel
def t51441 : CertTree := (.branch false t85780 [(2,t85781),(3,t85782),(4,t85783),(7,t85784)])
theorem t51441_ok : checkTreeNode 11 72 9 [1,4,0,0,0,3,7,0,2,6] [] [] t51441 = true := by
  dsimp only [t51441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85780_ok,t85781_ok,t85782_ok,t85783_ok,t85784_ok]
  decide +kernel
def t51440 : CertTree := (.branch false t85775 [(2,t85776),(3,t85777),(6,t85778),(7,t85779)])
theorem t51440_ok : checkTreeNode 11 72 9 [1,4,0,0,7,3,0,0,2,6] [] [] t51440 = true := by
  dsimp only [t51440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85775_ok,t85776_ok,t85777_ok,t85778_ok,t85779_ok]
  decide +kernel
def t51439 : CertTree := (.branch false t85770 [(2,t85771),(4,t85772),(6,t85773),(7,t85774)])
theorem t51439_ok : checkTreeNode 11 72 9 [1,4,0,7,0,3,0,0,2,6] [] [] t51439 = true := by
  dsimp only [t51439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85770_ok,t85771_ok,t85772_ok,t85773_ok,t85774_ok]
  decide +kernel
def t51438 : CertTree := (.advance 8 10 t85769)
theorem t51438_ok : checkTreeNode 11 72 9 [1,4,0,0,0,3,0,6,2,7] [] [] t51438 = true := by
  dsimp only [t51438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85769_ok]
  decide +kernel
def t51437 : CertTree := (.branch false t85764 [(2,t85765),(3,t85766),(6,t85767),(9,t85768)])
theorem t51437_ok : checkTreeNode 11 72 9 [1,4,0,0,7,3,0,6,2,0] [] [] t51437 = true := by
  dsimp only [t51437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85764_ok,t85765_ok,t85766_ok,t85767_ok,t85768_ok]
  decide +kernel
def t51436 : CertTree := (.branch false t85759 [(2,t85760),(4,t85761),(6,t85762),(9,t85763)])
theorem t51436_ok : checkTreeNode 11 72 9 [1,4,0,7,0,3,0,6,2,0] [] [] t51436 = true := by
  dsimp only [t51436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85759_ok,t85760_ok,t85761_ok,t85762_ok,t85763_ok]
  decide +kernel
def t51435 : CertTree := (.conflictDup 4 6 8 10)
theorem t51435_ok : checkTreeNode 11 72 9 [1,4,0,0,7,3,6,0,2,8] [] [] t51435 = true := by
  decide +kernel
def t51434 : CertTree := (.conflictDup 4 6 7 9)
theorem t51434_ok : checkTreeNode 11 72 9 [1,4,0,0,7,3,6,8,2,0] [] [] t51434 = true := by
  decide +kernel
def t51433 : CertTree := (.dual 9999 [(769,p 0xa94a49529071483094144a083c618830c2),(3077,p 0x2a5292)] [])
theorem t51433_ok : checkTreeNode 11 72 9 [1,4,0,8,7,3,6,0,2,0] [] [] t51433 = true := by
  decide +kernel
def t51432 : CertTree := (.dual 2 [(1,p 0xa94a4894202908)] [])
theorem t51432_ok : checkTreeNode 11 72 9 [1,4,8,0,7,3,6,0,2,0] [] [] t51432 = true := by
  decide +kernel
def t51431 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t51431_ok : checkTreeNode 11 72 9 [1,4,0,0,7,3,6,0,2,0] [8] [] t51431 = true := by
  decide +kernel
def t51430 : CertTree := (.advance 5 7 t85758)
theorem t51430_ok : checkTreeNode 11 72 9 [1,4,0,7,0,3,6,0,2,8] [] [] t51430 = true := by
  dsimp only [t51430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85758_ok]
  decide +kernel
def t51429 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t51429_ok : checkTreeNode 11 72 9 [1,4,0,7,0,3,6,8,2,0] [] [] t51429 = true := by
  decide +kernel
def t51428 : CertTree := (.dual 9999 [(769,p 0xa94a49529071483094144a083c618830c2),(3077,p 0x2a5292)] [])
theorem t51428_ok : checkTreeNode 11 72 9 [1,4,0,7,8,3,6,0,2,0] [] [] t51428 = true := by
  decide +kernel
def t51427 : CertTree := (.dual 5 [(1,p 0x152949264a0e21061e3148),(3,p 0x5294)] [])
theorem t51427_ok : checkTreeNode 11 72 9 [1,4,8,7,0,3,6,0,2,0] [] [] t51427 = true := by
  decide +kernel
def t51426 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t51426_ok : checkTreeNode 11 72 9 [1,4,0,7,0,3,6,0,2,0] [8] [] t51426 = true := by
  decide +kernel
def t26382 : CertTree := (.advance 8 10 t51442)
theorem t26382_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,0,7,2,6] [] [] t26382 = true := by
  dsimp only [t26382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51442_ok]
  decide +kernel
def t26381 : CertTree := (.advance 8 10 t51441)
theorem t26381_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,7,0,2,6] [] [] t26381 = true := by
  dsimp only [t26381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51441_ok]
  decide +kernel
def t26380 : CertTree := (.advance 8 10 t51440)
theorem t26380_ok : checkTreeNode 11 72 8 [1,4,0,0,7,3,0,0,2,6] [] [] t26380 = true := by
  dsimp only [t26380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51440_ok]
  decide +kernel
def t26379 : CertTree := (.advance 8 10 t51439)
theorem t26379_ok : checkTreeNode 11 72 8 [1,4,0,7,0,3,0,0,2,6] [] [] t26379 = true := by
  dsimp only [t26379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51439_ok]
  decide +kernel
def t26378 : CertTree := (.dual 2 [(1,p 0x133c73986922106)] [])
theorem t26378_ok : checkTreeNode 11 72 8 [1,4,7,0,0,3,0,0,2,6] [] [] t26378 = true := by
  decide +kernel
def t26377 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t26377_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,0,0,2,6] [7] [] t26377 = true := by
  decide +kernel
def t26376 : CertTree := (.advance 7 9 t51438)
theorem t26376_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,0,6,2,7] [] [] t26376 = true := by
  dsimp only [t26376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51438_ok]
  decide +kernel
def t26375 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t26375_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,7,6,2,0] [] [] t26375 = true := by
  decide +kernel
def t26374 : CertTree := (.advance 7 9 t51437)
theorem t26374_ok : checkTreeNode 11 72 8 [1,4,0,0,7,3,0,6,2,0] [] [] t26374 = true := by
  dsimp only [t26374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51437_ok]
  decide +kernel
def t26373 : CertTree := (.advance 7 9 t51436)
theorem t26373_ok : checkTreeNode 11 72 8 [1,4,0,7,0,3,0,6,2,0] [] [] t26373 = true := by
  dsimp only [t26373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51436_ok]
  decide +kernel
def t26372 : CertTree := (.dual 8 [(1,p 0x15294914a41324e61a68841842082102),(2,p 0x2a52921ce71a2108),(1,p 0x5294)] [])
theorem t26372_ok : checkTreeNode 11 72 8 [1,4,7,0,0,3,0,6,2,0] [] [] t26372 = true := by
  decide +kernel
def t26371 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t26371_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,0,6,2,0] [7] [] t26371 = true := by
  decide +kernel
def t26370 : CertTree := (.conflictDup 5 7 8 10)
theorem t26370_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,6,0,2,7] [] [] t26370 = true := by
  decide +kernel
def t26369 : CertTree := (.conflictDup 5 7 7 9)
theorem t26369_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,6,7,2,0] [] [] t26369 = true := by
  decide +kernel
def t26368 : CertTree := (.branch false t51431 [(2,t51432),(3,t51433),(7,t51434),(9,t51435)])
theorem t26368_ok : checkTreeNode 11 72 8 [1,4,0,0,7,3,6,0,2,0] [] [] t26368 = true := by
  dsimp only [t26368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51431_ok,t51432_ok,t51433_ok,t51434_ok,t51435_ok]
  decide +kernel
def t26367 : CertTree := (.branch false t51426 [(2,t51427),(4,t51428),(7,t51429),(9,t51430)])
theorem t26367_ok : checkTreeNode 11 72 8 [1,4,0,7,0,3,6,0,2,0] [] [] t26367 = true := by
  dsimp only [t26367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51426_ok,t51427_ok,t51428_ok,t51429_ok,t51430_ok]
  decide +kernel
def t26366 : CertTree := (.dual 9 [(1,p 0x1529492a4a0e25061e68841842082102),(1,p 0x2a529225081a2108),(2,p 0x152949162108)] [])
theorem t26366_ok : checkTreeNode 11 72 8 [1,4,7,0,0,3,6,0,2,0] [] [] t26366 = true := by
  decide +kernel
def t26365 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t26365_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,6,0,2,0] [7] [] t26365 = true := by
  decide +kernel
def t10893 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f34518828c2),(2,p 0x54a524a9483913cd2c418820c2),(2,p 0x15294914840f34b1c318818c2),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t10893_ok : checkTreeNode 11 72 7 [1,4,0,0,0,0,3,0,2,0] [6] [] t10893 = true := by
  decide +kernel
def t10808 : CertTree := (.branch false t26377 [(2,t26378),(3,t26379),(4,t26380),(6,t26381),(7,t26382)])
theorem t10808_ok : checkTreeNode 11 72 7 [1,4,0,0,0,3,0,0,2,6] [] [] t10808 = true := by
  dsimp only [t10808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26377_ok,t26378_ok,t26379_ok,t26380_ok,t26381_ok,t26382_ok]
  decide +kernel
def t10807 : CertTree := (.branch false t26371 [(2,t26372),(3,t26373),(4,t26374),(6,t26375),(9,t26376)])
theorem t10807_ok : checkTreeNode 11 72 7 [1,4,0,0,0,3,0,6,2,0] [] [] t10807 = true := by
  dsimp only [t10807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26371_ok,t26372_ok,t26373_ok,t26374_ok,t26375_ok,t26376_ok]
  decide +kernel
def t10806 : CertTree := (.branch false t26365 [(2,t26366),(3,t26367),(4,t26368),(7,t26369),(9,t26370)])
theorem t10806_ok : checkTreeNode 11 72 7 [1,4,0,0,0,3,6,0,2,0] [] [] t10806 = true := by
  dsimp only [t10806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26365_ok,t26366_ok,t26367_ok,t26368_ok,t26369_ok,t26370_ok]
  decide +kernel
end Pure11L72
