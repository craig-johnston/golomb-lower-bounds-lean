import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t180451 : CertTree := (.conflictDup 4 7 7 9)
theorem t180451_ok : checkTreeNode 12 85 13 [2,1,0,10,8,6,5,12,7,9,4] [] [] t180451 = true := by
  decide +kernel
def t180450 : CertTree := (.conflictDup 1 3 9 11)
theorem t180450_ok : checkTreeNode 12 85 13 [2,1,12,10,8,6,5,0,7,9,4] [] [] t180450 = true := by
  decide +kernel
def t180449 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180449_ok : checkTreeNode 12 85 13 [2,1,0,10,8,6,5,0,7,9,4] [12] [] t180449 = true := by
  decide +kernel
def t148910 : CertTree := (.branch false t180449 [(2,t180450),(7,t180451)])
theorem t148910_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,5,0,7,9,4] [] [] t148910 = true := by
  dsimp only [t148910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180449_ok,t180450_ok,t180451_ok]
  decide +kernel
def t109530 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t109530_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,5,6,10,9,4] [] [] t109530 = true := by
  decide +kernel
def t109529 : CertTree := (.conflictDup 3 5 5 8)
theorem t109529_ok : checkTreeNode 12 85 11 [2,1,0,8,10,7,5,6,0,9,4] [] [] t109529 = true := by
  decide +kernel
def t109528 : CertTree := (.conflictDup 0 3 9 11)
theorem t109528_ok : checkTreeNode 12 85 11 [2,1,10,8,0,7,5,6,0,9,4] [] [] t109528 = true := by
  decide +kernel
def t109527 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109527_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,5,6,0,9,4] [10] [] t109527 = true := by
  decide +kernel
def t109526 : CertTree := (.conflictDup 4 6 7 9)
theorem t109526_ok : checkTreeNode 12 85 11 [2,1,0,0,7,9,5,6,10,8,4] [] [] t109526 = true := by
  decide +kernel
def t109525 : CertTree := (.dual 9997 [(109,p 0xb96940b49c524c34518828c2),(656,p 0xb96940b49c4a4c34518828c2),(109,p 0xb96940b49c4a4c2c418820c2),(55,p 0x5cb4a04a4e2c418820c2),(109,p 0x5cb4a04a4e24418820c2),(164,p 0x1c318818c2)] [])
theorem t109525_ok : checkTreeNode 12 85 11 [2,1,0,10,7,9,5,6,0,8,4] [] [] t109525 = true := by
  decide +kernel
def t109524 : CertTree := (.conflictDup 1 3 6 8)
theorem t109524_ok : checkTreeNode 12 85 11 [2,1,10,0,7,9,5,6,0,8,4] [] [] t109524 = true := by
  decide +kernel
def t109523 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t109523_ok : checkTreeNode 12 85 11 [2,1,0,0,7,9,5,6,0,8,4] [10] [] t109523 = true := by
  decide +kernel
def t109522 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t109522_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,5,6,10,8,4] [] [] t109522 = true := by
  decide +kernel
def t109521 : CertTree := (.dual 9997 [(109,p 0xb96940b49c524c34518828c2),(656,p 0xb96940b49c4a4c34518828c2),(109,p 0xb96940b49c4a4c2c418820c2),(55,p 0x5cb4a04a4e2c418820c2),(109,p 0x5cb4a04a4e24418820c2),(164,p 0x1c318818c2)] [])
theorem t109521_ok : checkTreeNode 12 85 11 [2,1,0,7,10,9,5,6,0,8,4] [] [] t109521 = true := by
  decide +kernel
def t109520 : CertTree := (.conflictDup 1 3 6 8)
theorem t109520_ok : checkTreeNode 12 85 11 [2,1,10,7,0,9,5,6,0,8,4] [] [] t109520 = true := by
  decide +kernel
def t109519 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109519_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,5,6,0,8,4] [10] [] t109519 = true := by
  decide +kernel
def t109518 : CertTree := (.conflictDup 6 8 8 10)
theorem t109518_ok : checkTreeNode 12 85 11 [2,1,0,9,0,6,5,10,7,8,4] [] [] t109518 = true := by
  decide +kernel
def t109517 : CertTree := (.conflictDup 3 5 8 11)
theorem t109517_ok : checkTreeNode 12 85 11 [2,1,0,9,10,6,5,0,7,8,4] [] [] t109517 = true := by
  decide +kernel
def t109516 : CertTree := (.conflictDup 2 4 8 11)
theorem t109516_ok : checkTreeNode 12 85 11 [2,1,10,9,0,6,5,0,7,8,4] [] [] t109516 = true := by
  decide +kernel
def t109515 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109515_ok : checkTreeNode 12 85 11 [2,1,0,9,0,6,5,0,7,8,4] [10] [] t109515 = true := by
  decide +kernel
def t109514 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t109514_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,5,10,7,9,4] [] [] t109514 = true := by
  decide +kernel
def t109513 : CertTree := (.advance 5 7 t148910)
theorem t109513_ok : checkTreeNode 12 85 11 [2,1,0,10,8,6,5,0,7,9,4] [] [] t109513 = true := by
  dsimp only [t109513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148910_ok]
  decide +kernel
def t109512 : CertTree := (.conflictDup 0 3 9 11)
theorem t109512_ok : checkTreeNode 12 85 11 [2,1,10,0,8,6,5,0,7,9,4] [] [] t109512 = true := by
  decide +kernel
def t109511 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t109511_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,5,0,7,9,4] [10] [] t109511 = true := by
  decide +kernel
def t109510 : CertTree := (.dual 10000 [(667,p 0x22394824418820c2),(666,p 0x1e314824418820c2),(667,p 0x1a29481c318818c2)] [])
theorem t109510_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,5,10,7,9,4] [] [] t109510 = true := by
  decide +kernel
def t109509 : CertTree := (.conflictDup 4 6 8 10)
theorem t109509_ok : checkTreeNode 12 85 11 [2,1,0,8,10,6,5,0,7,9,4] [] [] t109509 = true := by
  decide +kernel
def t109508 : CertTree := (.conflictDup 0 3 9 11)
theorem t109508_ok : checkTreeNode 12 85 11 [2,1,10,8,0,6,5,0,7,9,4] [] [] t109508 = true := by
  decide +kernel
def t109507 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109507_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,5,0,7,9,4] [10] [] t109507 = true := by
  decide +kernel
def t109506 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t109506_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,5,7,10,9,4] [] [] t109506 = true := by
  decide +kernel
def t109505 : CertTree := (.conflictDup 3 5 5 8)
theorem t109505_ok : checkTreeNode 12 85 11 [2,1,0,8,10,6,5,7,0,9,4] [] [] t109505 = true := by
  decide +kernel
def t109504 : CertTree := (.conflictDup 0 3 9 11)
theorem t109504_ok : checkTreeNode 12 85 11 [2,1,10,8,0,6,5,7,0,9,4] [] [] t109504 = true := by
  decide +kernel
def t109503 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109503_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,5,7,0,9,4] [10] [] t109503 = true := by
  decide +kernel
def t109502 : CertTree := (.conflictDup 5 8 8 11)
theorem t109502_ok : checkTreeNode 12 85 11 [2,1,0,0,7,6,5,10,9,8,4] [] [] t109502 = true := by
  decide +kernel
def t109501 : CertTree := (.conflictDup 3 5 8 10)
theorem t109501_ok : checkTreeNode 12 85 11 [2,1,0,10,7,6,5,0,9,8,4] [] [] t109501 = true := by
  decide +kernel
def t109500 : CertTree := (.conflictDup 1 3 5 7)
theorem t109500_ok : checkTreeNode 12 85 11 [2,1,10,0,7,6,5,0,9,8,4] [] [] t109500 = true := by
  decide +kernel
def t109499 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t109499_ok : checkTreeNode 12 85 11 [2,1,0,0,7,6,5,0,9,8,4] [10] [] t109499 = true := by
  decide +kernel
def t109498 : CertTree := (.conflictDup 5 8 8 11)
theorem t109498_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,5,10,9,8,4] [] [] t109498 = true := by
  decide +kernel
def t109497 : CertTree := (.conflictDup 4 7 8 11)
theorem t109497_ok : checkTreeNode 12 85 11 [2,1,0,7,10,6,5,0,9,8,4] [] [] t109497 = true := by
  decide +kernel
def t109496 : CertTree := (.conflictDup 2 4 8 10)
theorem t109496_ok : checkTreeNode 12 85 11 [2,1,10,7,0,6,5,0,9,8,4] [] [] t109496 = true := by
  decide +kernel
def t109495 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109495_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,5,0,9,8,4] [10] [] t109495 = true := by
  decide +kernel
def t109494 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t109494_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,5,9,10,8,4] [] [] t109494 = true := by
  decide +kernel
def t109493 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t109493_ok : checkTreeNode 12 85 11 [2,1,0,7,10,6,5,9,0,8,4] [] [] t109493 = true := by
  decide +kernel
def t109492 : CertTree := (.conflictDup 0 4 5 8)
theorem t109492_ok : checkTreeNode 12 85 11 [2,1,10,7,0,6,5,9,0,8,4] [] [] t109492 = true := by
  decide +kernel
def t109491 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t109491_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,5,9,0,8,4] [10] [] t109491 = true := by
  decide +kernel
def t109490 : CertTree := (.conflictDup 3 6 8 11)
theorem t109490_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,5,0,10,8,4] [] [] t109490 = true := by
  decide +kernel
def t109489 : CertTree := (.conflictDup 4 6 6 8)
theorem t109489_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,5,10,0,8,4] [] [] t109489 = true := by
  decide +kernel
def t109488 : CertTree := (.conflictDup 1 3 5 7)
theorem t109488_ok : checkTreeNode 12 85 11 [2,1,10,7,9,6,5,0,0,8,4] [] [] t109488 = true := by
  decide +kernel
def t109487 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t109487_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,5,0,0,8,4] [10] [] t109487 = true := by
  decide +kernel
def t109486 : CertTree := (.conflictDup 5 8 8 11)
theorem t109486_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,5,10,8,9,4] [] [] t109486 = true := by
  decide +kernel
def t109485 : CertTree := (.conflictDup 4 7 8 11)
theorem t109485_ok : checkTreeNode 12 85 11 [2,1,0,7,10,6,5,0,8,9,4] [] [] t109485 = true := by
  decide +kernel
def t109484 : CertTree := (.conflictDup 0 3 9 11)
theorem t109484_ok : checkTreeNode 12 85 11 [2,1,10,7,0,6,5,0,8,9,4] [] [] t109484 = true := by
  decide +kernel
def t109483 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t109483_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,5,0,8,9,4] [10] [] t109483 = true := by
  decide +kernel
def t71724 : CertTree := (.branch false t109527 [(2,t109528),(4,t109529),(8,t109530)])
theorem t71724_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,5,6,0,9,4] [] [] t71724 = true := by
  dsimp only [t71724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109527_ok,t109528_ok,t109529_ok,t109530_ok]
  decide +kernel
def t71723 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t71723_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,5,6,9,0,4] [] [] t71723 = true := by
  decide +kernel
def t71722 : CertTree := (.dual 9999 [(147,p 0x5d72d2816938a4984a4a34518828c2),(441,p 0x5d72d2816938a4984a4a2c518828c2),(147,p 0x2eb96940b49c4a4c2c518828c2),(736,p 0xba64a501c318818c2),(1029,p 0xb52818c6)] [])
theorem t71722_ok : checkTreeNode 12 85 10 [2,1,0,8,9,7,5,6,0,0,4] [] [] t71722 = true := by
  decide +kernel
def t71721 : CertTree := (.conflictDup 1 4 5 8)
theorem t71721_ok : checkTreeNode 12 85 10 [2,1,9,8,0,7,5,6,0,0,4] [] [] t71721 = true := by
  decide +kernel
def t71720 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t71720_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,5,6,0,0,4] [9] [] t71720 = true := by
  decide +kernel
def t71719 : CertTree := (.dual 9999 [(333,p 0x990628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x88e628b1c318818c2)] [])
theorem t71719_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,5,6,9,8,4] [] [] t71719 = true := by
  decide +kernel
def t71718 : CertTree := (.branch false t109523 [(2,t109524),(3,t109525),(8,t109526)])
theorem t71718_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,5,6,0,8,4] [] [] t71718 = true := by
  dsimp only [t71718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109523_ok,t109524_ok,t109525_ok,t109526_ok]
  decide +kernel
def t71717 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t71717_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,5,6,0,8,4] [] [] t71717 = true := by
  decide +kernel
def t71716 : CertTree := (.conflictDup 0 3 9 11)
theorem t71716_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,5,6,0,8,4] [] [] t71716 = true := by
  decide +kernel
def t71715 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t71715_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,5,6,0,8,4] [9] [] t71715 = true := by
  decide +kernel
def t71714 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t71714_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,5,6,9,8,4] [] [] t71714 = true := by
  decide +kernel
def t71713 : CertTree := (.branch false t109519 [(2,t109520),(4,t109521),(8,t109522)])
theorem t71713_ok : checkTreeNode 12 85 10 [2,1,0,7,0,9,5,6,0,8,4] [] [] t71713 = true := by
  dsimp only [t71713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109519_ok,t109520_ok,t109521_ok,t109522_ok]
  decide +kernel
def t71712 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t71712_ok : checkTreeNode 12 85 10 [2,1,0,7,9,0,5,6,0,8,4] [] [] t71712 = true := by
  decide +kernel
def t71711 : CertTree := (.conflictDup 0 3 9 11)
theorem t71711_ok : checkTreeNode 12 85 10 [2,1,9,7,0,0,5,6,0,8,4] [] [] t71711 = true := by
  decide +kernel
def t71710 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t71710_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,5,6,0,8,4] [9] [] t71710 = true := by
  decide +kernel
def t71709 : CertTree := (.conflictDup 5 7 9 11)
theorem t71709_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,5,6,0,9,4] [] [] t71709 = true := by
  decide +kernel
def t71708 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t71708_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,5,6,9,0,4] [] [] t71708 = true := by
  decide +kernel
def t71707 : CertTree := (.dual 9998 [(714,p 0x2eb96940b49c4a4c2c518828c2),(238,p 0x2eb96940b49c4a4c2c418820c2),(238,p 0xba64a5024318818c2),(953,p 0xb52818c6)] [])
theorem t71707_ok : checkTreeNode 12 85 10 [2,1,0,7,9,8,5,6,0,0,4] [] [] t71707 = true := by
  decide +kernel
def t71706 : CertTree := (.conflictDup 0 4 5 8)
theorem t71706_ok : checkTreeNode 12 85 10 [2,1,9,7,0,8,5,6,0,0,4] [] [] t71706 = true := by
  decide +kernel
def t71705 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t71705_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,5,6,0,0,4] [9] [] t71705 = true := by
  decide +kernel
def t71704 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t71704_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,5,9,7,8,4] [] [] t71704 = true := by
  decide +kernel
def t71703 : CertTree := (.conflictDup 4 6 8 10)
theorem t71703_ok : checkTreeNode 12 85 10 [2,1,0,0,9,6,5,0,7,8,4] [] [] t71703 = true := by
  decide +kernel
def t71702 : CertTree := (.branch false t109515 [(2,t109516),(4,t109517),(7,t109518)])
theorem t71702_ok : checkTreeNode 12 85 10 [2,1,0,9,0,6,5,0,7,8,4] [] [] t71702 = true := by
  dsimp only [t71702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109515_ok,t109516_ok,t109517_ok,t109518_ok]
  decide +kernel
def t71701 : CertTree := (.conflictDup 0 3 9 11)
theorem t71701_ok : checkTreeNode 12 85 10 [2,1,9,0,0,6,5,0,7,8,4] [] [] t71701 = true := by
  decide +kernel
def t71700 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t71700_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,5,0,7,8,4] [9] [] t71700 = true := by
  decide +kernel
def t71699 : CertTree := (.branch false t109511 [(2,t109512),(3,t109513),(7,t109514)])
theorem t71699_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,5,0,7,9,4] [] [] t71699 = true := by
  dsimp only [t71699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109511_ok,t109512_ok,t109513_ok,t109514_ok]
  decide +kernel
def t71698 : CertTree := (.conflictDup 4 6 6 8)
theorem t71698_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,5,9,7,0,4] [] [] t71698 = true := by
  decide +kernel
def t71697 : CertTree := (.dual 10005 [(222,p 0xb96a4972d0716830a4144a083c718838c2),(445,p 0xb96a4972d0714830941442083c718838c2)] [])
theorem t71697_ok : checkTreeNode 12 85 10 [2,1,0,9,8,6,5,0,7,0,4] [] [] t71697 = true := by
  decide +kernel
def t71696 : CertTree := (.dual 10000 [(526,p 0xb96a497290712830941478c41862083102),(1053,p 0x2e5a924c841c2908),(1053,p 0x16a5084202108)] [])
theorem t71696_ok : checkTreeNode 12 85 10 [2,1,9,0,8,6,5,0,7,0,4] [] [] t71696 = true := by
  decide +kernel
def t71695 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t71695_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,5,0,7,0,4] [9] [] t71695 = true := by
  decide +kernel
def t71694 : CertTree := (.branch false t109507 [(2,t109508),(4,t109509),(7,t109510)])
theorem t71694_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,5,0,7,9,4] [] [] t71694 = true := by
  dsimp only [t71694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109507_ok,t109508_ok,t109509_ok,t109510_ok]
  decide +kernel
def t71693 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71693_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,5,9,7,0,4] [] [] t71693 = true := by
  decide +kernel
def t71692 : CertTree := (.dual 10005 [(222,p 0xb96a4972d0716830a4144a083c718838c2),(445,p 0xb96a4972d0714830941442083c718838c2)] [])
theorem t71692_ok : checkTreeNode 12 85 10 [2,1,0,8,9,6,5,0,7,0,4] [] [] t71692 = true := by
  decide +kernel
def t71691 : CertTree := (.dual 9998 [(333,p 0x2e5a925c941c4a0c3c72903146),(667,p 0x172d49264a0e21061a3148),(667,p 0xb96a49321071a3148),(666,p 0xb96a49321071a2948)] [])
theorem t71691_ok : checkTreeNode 12 85 10 [2,1,9,8,0,6,5,0,7,0,4] [] [] t71691 = true := by
  decide +kernel
def t71690 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t71690_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,5,0,7,0,4] [9] [] t71690 = true := by
  decide +kernel
def t71689 : CertTree := (.branch false t109503 [(2,t109504),(4,t109505),(8,t109506)])
theorem t71689_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,5,7,0,9,4] [] [] t71689 = true := by
  dsimp only [t71689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109503_ok,t109504_ok,t109505_ok,t109506_ok]
  decide +kernel
def t71688 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71688_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,5,7,9,0,4] [] [] t71688 = true := by
  decide +kernel
def t71687 : CertTree := (.dual 9999 [(147,p 0x5d72d2816938a4984a4a34518828c2),(441,p 0x5d72d2816938a4984a4a2c518828c2),(147,p 0x2eb96940b49c4a4c2c518828c2),(736,p 0xba64a501c318818c2),(1029,p 0xb52818c6)] [])
theorem t71687_ok : checkTreeNode 12 85 10 [2,1,0,8,9,6,5,7,0,0,4] [] [] t71687 = true := by
  decide +kernel
def t71686 : CertTree := (.conflictDup 0 3 6 8)
theorem t71686_ok : checkTreeNode 12 85 10 [2,1,9,8,0,6,5,7,0,0,4] [] [] t71686 = true := by
  decide +kernel
def t71685 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t71685_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,5,7,0,0,4] [9] [] t71685 = true := by
  decide +kernel
def t71684 : CertTree := (.branch false t109499 [(2,t109500),(3,t109501),(7,t109502)])
theorem t71684_ok : checkTreeNode 12 85 10 [2,1,0,0,7,6,5,0,9,8,4] [] [] t71684 = true := by
  dsimp only [t71684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109499_ok,t109500_ok,t109501_ok,t109502_ok]
  decide +kernel
def t71683 : CertTree := (.dual 33 [(2,p 0x5cb4a05a4e2d2612929134618830c2),(2,p 0xa92940b1c318818c2),(1,p 0x1294891c318818c2)] [])
theorem t71683_ok : checkTreeNode 12 85 10 [2,1,0,0,7,6,5,9,0,8,4] [] [] t71683 = true := by
  decide +kernel
def t71682 : CertTree := (.dual 15 [(1,p 0x5d72d0716830941442083c718838c2)] [])
theorem t71682_ok : checkTreeNode 12 85 10 [2,1,0,9,7,6,5,0,0,8,4] [] [] t71682 = true := by
  decide +kernel
def t71681 : CertTree := (.conflictDup 0 3 9 11)
theorem t71681_ok : checkTreeNode 12 85 10 [2,1,9,0,7,6,5,0,0,8,4] [] [] t71681 = true := by
  decide +kernel
def t71680 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t71680_ok : checkTreeNode 12 85 10 [2,1,0,0,7,6,5,0,0,8,4] [9] [] t71680 = true := by
  decide +kernel
def t71679 : CertTree := (.conflictDup 4 6 9 11)
theorem t71679_ok : checkTreeNode 12 85 10 [2,1,0,0,7,6,5,0,8,9,4] [] [] t71679 = true := by
  decide +kernel
def t71678 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t71678_ok : checkTreeNode 12 85 10 [2,1,0,0,7,6,5,9,8,0,4] [] [] t71678 = true := by
  decide +kernel
def t71677 : CertTree := (.dual 14 [(1,p 0xb96a4972d0714830941442083c718830c2)] [])
theorem t71677_ok : checkTreeNode 12 85 10 [2,1,0,9,7,6,5,0,8,0,4] [] [] t71677 = true := by
  decide +kernel
def t71676 : CertTree := (.dual 10000 [(526,p 0xb96a497290712830941478c41862083102),(1053,p 0x2e5a924c841c2908),(1053,p 0x16a5084202108)] [])
theorem t71676_ok : checkTreeNode 12 85 10 [2,1,9,0,7,6,5,0,8,0,4] [] [] t71676 = true := by
  decide +kernel
def t71675 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t71675_ok : checkTreeNode 12 85 10 [2,1,0,0,7,6,5,0,8,0,4] [9] [] t71675 = true := by
  decide +kernel
def t71674 : CertTree := (.branch false t109495 [(2,t109496),(4,t109497),(7,t109498)])
theorem t71674_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,5,0,9,8,4] [] [] t71674 = true := by
  dsimp only [t71674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109495_ok,t109496_ok,t109497_ok,t109498_ok]
  decide +kernel
def t71673 : CertTree := (.branch false t109491 [(2,t109492),(4,t109493),(8,t109494)])
theorem t71673_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,5,9,0,8,4] [] [] t71673 = true := by
  dsimp only [t71673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109491_ok,t109492_ok,t109493_ok,t109494_ok]
  decide +kernel
def t71672 : CertTree := (.branch false t109487 [(2,t109488),(7,t109489),(8,t109490)])
theorem t71672_ok : checkTreeNode 12 85 10 [2,1,0,7,9,6,5,0,0,8,4] [] [] t71672 = true := by
  dsimp only [t71672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109487_ok,t109488_ok,t109489_ok,t109490_ok]
  decide +kernel
def t71671 : CertTree := (.conflictDup 0 3 9 11)
theorem t71671_ok : checkTreeNode 12 85 10 [2,1,9,7,0,6,5,0,0,8,4] [] [] t71671 = true := by
  decide +kernel
def t71670 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t71670_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,5,0,0,8,4] [9] [] t71670 = true := by
  decide +kernel
def t71669 : CertTree := (.branch false t109483 [(2,t109484),(4,t109485),(7,t109486)])
theorem t71669_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,5,0,8,9,4] [] [] t71669 = true := by
  dsimp only [t71669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109483_ok,t109484_ok,t109485_ok,t109486_ok]
  decide +kernel
def t71668 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71668_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,5,9,8,0,4] [] [] t71668 = true := by
  decide +kernel
def t71667 : CertTree := (.dual 14 [(1,p 0xb96a4972d0714830941442083c718830c2)] [])
theorem t71667_ok : checkTreeNode 12 85 10 [2,1,0,7,9,6,5,0,8,0,4] [] [] t71667 = true := by
  decide +kernel
def t71666 : CertTree := (.dual 9998 [(333,p 0x2e5a925c941c4a0c3c72903146),(667,p 0x172d49264a0e21061a3148),(667,p 0xb96a49321071a3148),(666,p 0xb96a49321071a2948)] [])
theorem t71666_ok : checkTreeNode 12 85 10 [2,1,9,7,0,6,5,0,8,0,4] [] [] t71666 = true := by
  decide +kernel
def t71665 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t71665_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,5,0,8,0,4] [9] [] t71665 = true := by
  decide +kernel
def t71664 : CertTree := (.conflictDup 6 8 9 11)
theorem t71664_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,5,8,0,9,4] [] [] t71664 = true := by
  decide +kernel
def t71663 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t71663_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,5,8,9,0,4] [] [] t71663 = true := by
  decide +kernel
def t71662 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t71662_ok : checkTreeNode 12 85 10 [2,1,0,7,9,6,5,8,0,0,4] [] [] t71662 = true := by
  decide +kernel
def t71661 : CertTree := (.conflictDup 0 4 5 8)
theorem t71661_ok : checkTreeNode 12 85 10 [2,1,9,7,0,6,5,8,0,0,4] [] [] t71661 = true := by
  decide +kernel
def t71660 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t71660_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,5,8,0,0,4] [9] [] t71660 = true := by
  decide +kernel
def t38505 : CertTree := (.conflictDup 5 7 9 11)
theorem t38505_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,5,6,0,8,4] [] [] t38505 = true := by
  decide +kernel
def t38504 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t38504_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,5,6,8,0,4] [] [] t38504 = true := by
  decide +kernel
def t38503 : CertTree := (.dual 10006 [(185,p 0x175cb4a05a4e2d2614929134618830c2),(371,p 0x175cb4a05a4e252612929134618830c2),(1111,p 0x2ea92940b1c318818c2)] [])
theorem t38503_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,5,6,0,0,4] [] [] t38503 = true := by
  decide +kernel
def t38502 : CertTree := (.branch false t71720 [(2,t71721),(4,t71722),(8,t71723),(9,t71724)])
theorem t38502_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,5,6,0,0,4] [] [] t38502 = true := by
  dsimp only [t38502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71720_ok,t71721_ok,t71722_ok,t71723_ok,t71724_ok]
  decide +kernel
def t38501 : CertTree := (.conflictDup 0 3 6 8)
theorem t38501_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,5,6,0,0,4] [] [] t38501 = true := by
  decide +kernel
def t38500 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t38500_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,5,6,0,0,4] [8] [] t38500 = true := by
  decide +kernel
def t38499 : CertTree := (.branch false t71715 [(2,t71716),(3,t71717),(5,t71718),(8,t71719)])
theorem t38499_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,5,6,0,8,4] [] [] t38499 = true := by
  dsimp only [t38499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71715_ok,t71716_ok,t71717_ok,t71718_ok,t71719_ok]
  decide +kernel
def t38498 : CertTree := (.dual 5001 [(64,p 0x172d4916a40b51ca9262912c518828c2),(449,p 0x172d4916a40b51c990628d2c518828c2),(128,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t38498_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,5,6,8,0,4] [] [] t38498 = true := by
  decide +kernel
def t38497 : CertTree := (.dual 10006 [(185,p 0x175cb4a05a4e2d2614929134618830c2),(371,p 0x175cb4a05a4e252612929134618830c2),(1111,p 0x2ea92940b1c318818c2)] [])
theorem t38497_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,5,6,0,0,4] [] [] t38497 = true := by
  decide +kernel
def t38496 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t38496_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,5,6,0,0,4] [] [] t38496 = true := by
  decide +kernel
def t38495 : CertTree := (.conflictDup 0 3 6 8)
theorem t38495_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,5,6,0,0,4] [] [] t38495 = true := by
  decide +kernel
def t38494 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t38494_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,5,6,0,0,4] [8] [] t38494 = true := by
  decide +kernel
def t38493 : CertTree := (.branch false t71710 [(2,t71711),(4,t71712),(5,t71713),(8,t71714)])
theorem t38493_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,5,6,0,8,4] [] [] t38493 = true := by
  dsimp only [t38493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71710_ok,t71711_ok,t71712_ok,t71713_ok,t71714_ok]
  decide +kernel
def t38492 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c99e39482c518828c2)] [])
theorem t38492_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,5,6,8,0,4] [] [] t38492 = true := by
  decide +kernel
def t38491 : CertTree := (.branch false t71705 [(2,t71706),(4,t71707),(8,t71708),(9,t71709)])
theorem t38491_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,5,6,0,0,4] [] [] t38491 = true := by
  dsimp only [t38491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71705_ok,t71706_ok,t71707_ok,t71708_ok,t71709_ok]
  decide +kernel
def t38490 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t38490_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,5,6,0,0,4] [] [] t38490 = true := by
  decide +kernel
def t38489 : CertTree := (.conflictDup 0 3 6 8)
theorem t38489_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,5,6,0,0,4] [] [] t38489 = true := by
  decide +kernel
def t38488 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t38488_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,5,6,0,0,4] [8] [] t38488 = true := by
  decide +kernel
def t38487 : CertTree := (.branch false t71700 [(2,t71701),(3,t71702),(4,t71703),(7,t71704)])
theorem t38487_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,5,0,7,8,4] [] [] t38487 = true := by
  dsimp only [t38487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71700_ok,t71701_ok,t71702_ok,t71703_ok,t71704_ok]
  decide +kernel
def t38486 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t38486_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,5,8,7,0,4] [] [] t38486 = true := by
  decide +kernel
def t38485 : CertTree := (.branch false t71695 [(2,t71696),(3,t71697),(7,t71698),(9,t71699)])
theorem t38485_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,5,0,7,0,4] [] [] t38485 = true := by
  dsimp only [t38485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71695_ok,t71696_ok,t71697_ok,t71698_ok,t71699_ok]
  decide +kernel
def t38484 : CertTree := (.branch false t71690 [(2,t71691),(4,t71692),(7,t71693),(9,t71694)])
theorem t38484_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,5,0,7,0,4] [] [] t38484 = true := by
  dsimp only [t38484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71690_ok,t71691_ok,t71692_ok,t71693_ok,t71694_ok]
  decide +kernel
def t38483 : CertTree := (.conflictDup 0 3 5 7)
theorem t38483_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,5,0,7,0,4] [] [] t38483 = true := by
  decide +kernel
def t38482 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t38482_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,5,0,7,0,4] [8] [] t38482 = true := by
  decide +kernel
def t38481 : CertTree := (.conflictDup 6 8 9 11)
theorem t38481_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,5,7,0,8,4] [] [] t38481 = true := by
  decide +kernel
def t38480 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t38480_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,5,7,8,0,4] [] [] t38480 = true := by
  decide +kernel
def t38479 : CertTree := (.dual 10006 [(185,p 0x175cb4a05a4e2d2614929134618830c2),(371,p 0x175cb4a05a4e252612929134618830c2),(1111,p 0x2ea92940b1c318818c2)] [])
theorem t38479_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,5,7,0,0,4] [] [] t38479 = true := by
  decide +kernel
def t38478 : CertTree := (.branch false t71685 [(2,t71686),(4,t71687),(8,t71688),(9,t71689)])
theorem t38478_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,5,7,0,0,4] [] [] t38478 = true := by
  dsimp only [t38478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71685_ok,t71686_ok,t71687_ok,t71688_ok,t71689_ok]
  decide +kernel
def t38477 : CertTree := (.conflictDup 0 3 5 7)
theorem t38477_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,5,7,0,0,4] [] [] t38477 = true := by
  decide +kernel
def t38476 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t38476_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,5,7,0,0,4] [8] [] t38476 = true := by
  decide +kernel
def t38475 : CertTree := (.branch false t71680 [(2,t71681),(3,t71682),(7,t71683),(8,t71684)])
theorem t38475_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,5,0,0,8,4] [] [] t38475 = true := by
  dsimp only [t38475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71680_ok,t71681_ok,t71682_ok,t71683_ok,t71684_ok]
  decide +kernel
def t38474 : CertTree := (.branch false t71675 [(2,t71676),(3,t71677),(7,t71678),(9,t71679)])
theorem t38474_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,5,0,8,0,4] [] [] t38474 = true := by
  dsimp only [t38474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71675_ok,t71676_ok,t71677_ok,t71678_ok,t71679_ok]
  decide +kernel
def t38473 : CertTree := (.conflictDup 4 6 6 8)
theorem t38473_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,5,8,0,0,4] [] [] t38473 = true := by
  decide +kernel
def t38472 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t38472_ok : checkTreeNode 12 85 9 [2,1,0,8,7,6,5,0,0,0,4] [] [] t38472 = true := by
  decide +kernel
def t38471 : CertTree := (.conflictDup 0 3 5 7)
theorem t38471_ok : checkTreeNode 12 85 9 [2,1,8,0,7,6,5,0,0,0,4] [] [] t38471 = true := by
  decide +kernel
def t38470 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t38470_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,5,0,0,0,4] [8] [] t38470 = true := by
  decide +kernel
def t38469 : CertTree := (.branch false t71670 [(2,t71671),(4,t71672),(7,t71673),(8,t71674)])
theorem t38469_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,5,0,0,8,4] [] [] t38469 = true := by
  dsimp only [t38469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71670_ok,t71671_ok,t71672_ok,t71673_ok,t71674_ok]
  decide +kernel
def t38468 : CertTree := (.branch false t71665 [(2,t71666),(4,t71667),(7,t71668),(9,t71669)])
theorem t38468_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,5,0,8,0,4] [] [] t38468 = true := by
  dsimp only [t38468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71665_ok,t71666_ok,t71667_ok,t71668_ok,t71669_ok]
  decide +kernel
def t38467 : CertTree := (.branch false t71660 [(2,t71661),(4,t71662),(8,t71663),(9,t71664)])
theorem t38467_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,5,8,0,0,4] [] [] t38467 = true := by
  dsimp only [t38467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71660_ok,t71661_ok,t71662_ok,t71663_ok,t71664_ok]
  decide +kernel
def t38466 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t38466_ok : checkTreeNode 12 85 9 [2,1,0,7,8,6,5,0,0,0,4] [] [] t38466 = true := by
  decide +kernel
def t38465 : CertTree := (.conflictDup 0 3 5 7)
theorem t38465_ok : checkTreeNode 12 85 9 [2,1,8,7,0,6,5,0,0,0,4] [] [] t38465 = true := by
  decide +kernel
def t38464 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t38464_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,5,0,0,0,4] [8] [] t38464 = true := by
  decide +kernel
def t19196 : CertTree := (.conflictDup 6 8 9 11)
theorem t19196_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,5,6,0,7,4] [] [] t19196 = true := by
  decide +kernel
def t19195 : CertTree := (.dual 73 [(3,p 0x2e5a922d4816a3954cf2c518828c2),(1,p 0x2e5a922d4816a3933cd2c518828c2),(3,p 0x2e5a922d4816a3933cd2c518820c2),(1,p 0x172d4916a4113cd24418820c2),(2,p 0xb96a48f34b1c318818c2)] [])
theorem t19195_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,5,6,7,0,4] [] [] t19195 = true := by
  decide +kernel
def t19194 : CertTree := (.branch false t38500 [(2,t38501),(3,t38502),(4,t38503),(8,t38504),(9,t38505)])
theorem t19194_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,5,6,0,0,4] [] [] t19194 = true := by
  dsimp only [t19194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38500_ok,t38501_ok,t38502_ok,t38503_ok,t38504_ok,t38505_ok]
  decide +kernel
def t19193 : CertTree := (.branch false t38494 [(2,t38495),(3,t38496),(5,t38497),(8,t38498),(9,t38499)])
theorem t19193_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,5,6,0,0,4] [] [] t19193 = true := by
  dsimp only [t19193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38494_ok,t38495_ok,t38496_ok,t38497_ok,t38498_ok,t38499_ok]
  decide +kernel
def t19192 : CertTree := (.branch false t38488 [(2,t38489),(4,t38490),(5,t38491),(8,t38492),(9,t38493)])
theorem t19192_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,5,6,0,0,4] [] [] t19192 = true := by
  dsimp only [t19192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38488_ok,t38489_ok,t38490_ok,t38491_ok,t38492_ok,t38493_ok]
  decide +kernel
def t19191 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c9a278a41852082902),(834,p 0x5c94a47962108),(833,p 0x5c94a46962108)] [])
theorem t19191_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,5,6,0,0,4] [] [] t19191 = true := by
  decide +kernel
def t19190 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f34518828c2),(1,p 0x5d72d281293913cd2c418820c2),(2,p 0x2eb9694113cd24418820c2),(3,p 0xb96948f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t19190_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,5,6,0,0,4] [7] [] t19190 = true := by
  decide +kernel
def t19189 : CertTree := (.conflictDup 5 7 9 11)
theorem t19189_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,5,0,0,7,4] [] [] t19189 = true := by
  decide +kernel
def t19188 : CertTree := (.branch false t38482 [(2,t38483),(3,t38484),(4,t38485),(7,t38486),(9,t38487)])
theorem t19188_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,5,0,7,0,4] [] [] t19188 = true := by
  dsimp only [t19188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38482_ok,t38483_ok,t38484_ok,t38485_ok,t38486_ok,t38487_ok]
  decide +kernel
def t19187 : CertTree := (.branch false t38476 [(2,t38477),(3,t38478),(4,t38479),(8,t38480),(9,t38481)])
theorem t19187_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,5,7,0,0,4] [] [] t19187 = true := by
  dsimp only [t19187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38476_ok,t38477_ok,t38478_ok,t38479_ok,t38480_ok,t38481_ok]
  decide +kernel
def t19186 : CertTree := (.branch false t38470 [(2,t38471),(3,t38472),(7,t38473),(8,t38474),(9,t38475)])
theorem t19186_ok : checkTreeNode 12 85 8 [2,1,0,0,7,6,5,0,0,0,4] [] [] t19186 = true := by
  dsimp only [t19186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38470_ok,t38471_ok,t38472_ok,t38473_ok,t38474_ok,t38475_ok]
  decide +kernel
def t19185 : CertTree := (.branch false t38464 [(2,t38465),(4,t38466),(7,t38467),(8,t38468),(9,t38469)])
theorem t19185_ok : checkTreeNode 12 85 8 [2,1,0,7,0,6,5,0,0,0,4] [] [] t19185 = true := by
  dsimp only [t19185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38464_ok,t38465_ok,t38466_ok,t38467_ok,t38468_ok,t38469_ok]
  decide +kernel
def t19184 : CertTree := (.dual 10001 [(1667,p 0x2eba64a0e21061e58841842082102),(1666,p 0x5d32108162108)] [])
theorem t19184_ok : checkTreeNode 12 85 8 [2,1,7,0,0,6,5,0,0,0,4] [] [] t19184 = true := by
  decide +kernel
def t19183 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t19183_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,5,0,0,0,4] [7] [] t19183 = true := by
  decide +kernel
def t8873 : CertTree := (.branch false t19190 [(2,t19191),(3,t19192),(4,t19193),(5,t19194),(8,t19195),(9,t19196)])
theorem t8873_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,5,6,0,0,4] [] [] t8873 = true := by
  dsimp only [t8873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19190_ok,t19191_ok,t19192_ok,t19193_ok,t19194_ok,t19195_ok,t19196_ok]
  decide +kernel
def t8872 : CertTree := (.branch false t19183 [(2,t19184),(3,t19185),(4,t19186),(7,t19187),(8,t19188),(9,t19189)])
theorem t8872_ok : checkTreeNode 12 85 7 [2,1,0,0,0,6,5,0,0,0,4] [] [] t8872 = true := by
  dsimp only [t8872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19183_ok,t19184_ok,t19185_ok,t19186_ok,t19187_ok,t19188_ok,t19189_ok]
  decide +kernel
end Pure12L85
