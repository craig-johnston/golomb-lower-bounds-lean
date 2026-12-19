import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227463 : CertTree := (.conflictDup 1 3 7 10)
theorem t227463_ok : checkTreeNode 11 72 16 [1,8,12,11,7,6,4,15,3,2] [14] [] t227463 = true := by
  decide +kernel
def t227462 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227462_ok : checkTreeNode 11 72 16 [1,8,12,11,7,6,4,0,3,2] [15,14] [] t227462 = true := by
  decide +kernel
def t223863 : CertTree := (.conflictDup 4 7 7 9)
theorem t223863_ok : checkTreeNode 11 72 15 [1,8,12,11,7,6,4,14,3,2] [] [] t223863 = true := by
  decide +kernel
def t223862 : CertTree := (.branch false t227462 [(7,t227463)])
theorem t223862_ok : checkTreeNode 11 72 15 [1,8,12,11,7,6,4,0,3,2] [14] [] t223862 = true := by
  dsimp only [t223862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227462_ok,t227463_ok]
  decide +kernel
def t223861 : CertTree := (.conflictDup 2 4 7 10)
theorem t223861_ok : checkTreeNode 11 72 15 [1,8,7,12,11,6,4,14,3,2] [13] [] t223861 = true := by
  decide +kernel
def t223860 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223860_ok : checkTreeNode 11 72 15 [1,8,7,12,11,6,4,0,3,2] [14,13] [] t223860 = true := by
  decide +kernel
def t223859 : CertTree := (.conflictDup 4 6 7 9)
theorem t223859_ok : checkTreeNode 11 72 15 [1,8,7,13,11,6,4,14,3,2] [12] [] t223859 = true := by
  decide +kernel
def t223858 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223858_ok : checkTreeNode 11 72 15 [1,8,7,13,11,6,4,0,3,2] [14,12] [] t223858 = true := by
  decide +kernel
def t223857 : CertTree := (.conflictDup 4 6 7 10)
theorem t223857_ok : checkTreeNode 11 72 15 [1,8,7,11,13,6,4,14,3,2] [12] [] t223857 = true := by
  decide +kernel
def t223856 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223856_ok : checkTreeNode 11 72 15 [1,8,7,11,13,6,4,0,3,2] [14,12] [] t223856 = true := by
  decide +kernel
def t223855 : CertTree := (.conflictDup 0 3 7 9)
theorem t223855_ok : checkTreeNode 11 72 15 [1,7,9,11,12,6,4,14,3,2] [13] [] t223855 = true := by
  decide +kernel
def t223854 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223854_ok : checkTreeNode 11 72 15 [1,7,9,11,12,6,4,0,3,2] [14,13] [] t223854 = true := by
  decide +kernel
def t223853 : CertTree := (.conflictDup 4 6 7 10)
theorem t223853_ok : checkTreeNode 11 72 15 [1,7,9,11,13,6,4,14,3,2] [12] [] t223853 = true := by
  decide +kernel
def t223852 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223852_ok : checkTreeNode 11 72 15 [1,7,9,11,13,6,4,0,3,2] [14,12] [] t223852 = true := by
  decide +kernel
def t215312 : CertTree := (.branch false t223862 [(7,t223863)])
theorem t215312_ok : checkTreeNode 11 72 14 [1,8,12,11,7,6,4,0,3,2] [] [] t215312 = true := by
  dsimp only [t215312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223862_ok,t223863_ok]
  decide +kernel
def t215311 : CertTree := (.conflictDup 0 3 7 9)
theorem t215311_ok : checkTreeNode 11 72 14 [1,8,7,12,11,6,4,13,3,2] [] [] t215311 = true := by
  decide +kernel
def t215310 : CertTree := (.branch false t223860 [(7,t223861)])
theorem t215310_ok : checkTreeNode 11 72 14 [1,8,7,12,11,6,4,0,3,2] [13] [] t215310 = true := by
  dsimp only [t215310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223860_ok,t223861_ok]
  decide +kernel
def t215309 : CertTree := (.conflictDup 0 3 7 9)
theorem t215309_ok : checkTreeNode 11 72 14 [1,8,7,0,11,6,4,13,3,2] [12] [] t215309 = true := by
  decide +kernel
def t215308 : CertTree := (.branch false t223858 [(7,t223859)])
theorem t215308_ok : checkTreeNode 11 72 14 [1,8,7,13,11,6,4,0,3,2] [12] [] t215308 = true := by
  dsimp only [t215308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223858_ok,t223859_ok]
  decide +kernel
def t215307 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t215307_ok : checkTreeNode 11 72 14 [1,8,7,0,11,6,4,0,3,2] [13,12] [] t215307 = true := by
  decide +kernel
def t215306 : CertTree := (.conflictDup 2 4 7 10)
theorem t215306_ok : checkTreeNode 11 72 14 [1,8,7,11,0,6,4,13,3,2] [12] [] t215306 = true := by
  decide +kernel
def t215305 : CertTree := (.branch false t223856 [(7,t223857)])
theorem t215305_ok : checkTreeNode 11 72 14 [1,8,7,11,13,6,4,0,3,2] [12] [] t215305 = true := by
  dsimp only [t215305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223856_ok,t223857_ok]
  decide +kernel
def t215304 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215304_ok : checkTreeNode 11 72 14 [1,8,7,11,0,6,4,0,3,2] [13,12] [] t215304 = true := by
  decide +kernel
def t215303 : CertTree := (.conflictDup 3 5 6 9)
theorem t215303_ok : checkTreeNode 11 72 14 [1,7,0,11,9,6,4,13,3,2] [12] [] t215303 = true := by
  decide +kernel
def t215302 : CertTree := (.conflictDup 1 3 3 5)
theorem t215302_ok : checkTreeNode 11 72 14 [1,7,13,11,9,6,4,0,3,2] [12] [] t215302 = true := by
  decide +kernel
def t215301 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215301_ok : checkTreeNode 11 72 14 [1,7,0,11,9,6,4,0,3,2] [13,12] [] t215301 = true := by
  decide +kernel
def t215300 : CertTree := (.conflictDup 3 5 6 9)
theorem t215300_ok : checkTreeNode 11 72 14 [1,7,0,9,11,6,4,13,3,2] [12] [] t215300 = true := by
  decide +kernel
def t215299 : CertTree := (.conflictDup 0 3 4 7)
theorem t215299_ok : checkTreeNode 11 72 14 [1,7,13,9,11,6,4,0,3,2] [12] [] t215299 = true := by
  decide +kernel
def t215298 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215298_ok : checkTreeNode 11 72 14 [1,7,0,9,11,6,4,0,3,2] [13,12] [] t215298 = true := by
  decide +kernel
def t215297 : CertTree := (.conflictDup 1 3 7 10)
theorem t215297_ok : checkTreeNode 11 72 14 [1,7,11,9,0,6,4,13,3,2] [12] [] t215297 = true := by
  decide +kernel
def t215296 : CertTree := (.conflictDup 0 3 4 6)
theorem t215296_ok : checkTreeNode 11 72 14 [1,7,11,9,13,6,4,0,3,2] [12] [] t215296 = true := by
  decide +kernel
def t215295 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215295_ok : checkTreeNode 11 72 14 [1,7,11,9,0,6,4,0,3,2] [13,12] [] t215295 = true := by
  decide +kernel
def t215294 : CertTree := (.conflictDup 4 6 7 10)
theorem t215294_ok : checkTreeNode 11 72 14 [1,7,9,11,12,6,4,13,3,2] [] [] t215294 = true := by
  decide +kernel
def t215293 : CertTree := (.branch false t223854 [(7,t223855)])
theorem t215293_ok : checkTreeNode 11 72 14 [1,7,9,11,12,6,4,0,3,2] [13] [] t215293 = true := by
  dsimp only [t215293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223854_ok,t223855_ok]
  decide +kernel
def t215292 : CertTree := (.conflictDup 1 3 7 9)
theorem t215292_ok : checkTreeNode 11 72 14 [1,7,9,11,0,6,4,13,3,2] [12] [] t215292 = true := by
  decide +kernel
def t215291 : CertTree := (.branch false t223852 [(7,t223853)])
theorem t215291_ok : checkTreeNode 11 72 14 [1,7,9,11,13,6,4,0,3,2] [12] [] t215291 = true := by
  dsimp only [t215291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223852_ok,t223853_ok]
  decide +kernel
def t215290 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215290_ok : checkTreeNode 11 72 14 [1,7,9,11,0,6,4,0,3,2] [13,12] [] t215290 = true := by
  decide +kernel
def t197725 : CertTree := (.conflictDup 3 5 6 10)
theorem t197725_ok : checkTreeNode 11 72 13 [1,0,6,11,10,8,12,4,3,2] [] [] t197725 = true := by
  decide +kernel
def t197724 : CertTree := (.conflictDup 1 3 4 6)
theorem t197724_ok : checkTreeNode 11 72 13 [1,12,6,11,10,8,0,4,3,2] [] [] t197724 = true := by
  decide +kernel
def t197723 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t197723_ok : checkTreeNode 11 72 13 [1,0,6,11,10,8,0,4,3,2] [12] [] t197723 = true := by
  decide +kernel
def t197722 : CertTree := (.conflictDup 4 6 6 10)
theorem t197722_ok : checkTreeNode 11 72 13 [1,0,6,10,12,8,11,4,3,2] [] [] t197722 = true := by
  decide +kernel
def t197721 : CertTree := (.conflictDup 1 3 6 9)
theorem t197721_ok : checkTreeNode 11 72 13 [1,12,6,10,0,8,11,4,3,2] [] [] t197721 = true := by
  decide +kernel
def t197720 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t197720_ok : checkTreeNode 11 72 13 [1,0,6,10,0,8,11,4,3,2] [12] [] t197720 = true := by
  decide +kernel
def t197719 : CertTree := (.conflictDup 3 5 6 10)
theorem t197719_ok : checkTreeNode 11 72 13 [1,0,6,10,11,8,12,4,3,2] [] [] t197719 = true := by
  decide +kernel
def t197718 : CertTree := (.conflictDup 0 3 4 6)
theorem t197718_ok : checkTreeNode 11 72 13 [1,12,6,10,11,8,0,4,3,2] [] [] t197718 = true := by
  decide +kernel
def t197717 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t197717_ok : checkTreeNode 11 72 13 [1,0,6,10,11,8,0,4,3,2] [12] [] t197717 = true := by
  decide +kernel
def t197716 : CertTree := (.conflictDup 3 5 6 9)
theorem t197716_ok : checkTreeNode 11 72 13 [1,0,6,11,8,10,12,4,3,2] [] [] t197716 = true := by
  decide +kernel
def t197715 : CertTree := (.conflictDup 1 3 4 6)
theorem t197715_ok : checkTreeNode 11 72 13 [1,12,6,11,8,10,0,4,3,2] [] [] t197715 = true := by
  decide +kernel
def t197714 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t197714_ok : checkTreeNode 11 72 13 [1,0,6,11,8,10,0,4,3,2] [12] [] t197714 = true := by
  decide +kernel
def t197713 : CertTree := (.conflictDup 4 6 6 9)
theorem t197713_ok : checkTreeNode 11 72 13 [1,0,6,10,8,11,12,4,3,2] [] [] t197713 = true := by
  decide +kernel
def t197712 : CertTree := (.conflictDup 0 3 4 6)
theorem t197712_ok : checkTreeNode 11 72 13 [1,12,6,10,8,11,0,4,3,2] [] [] t197712 = true := by
  decide +kernel
def t197711 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t197711_ok : checkTreeNode 11 72 13 [1,0,6,10,8,11,0,4,3,2] [12] [] t197711 = true := by
  decide +kernel
def t197710 : CertTree := (.conflictDup 3 5 6 10)
theorem t197710_ok : checkTreeNode 11 72 13 [1,0,6,8,12,10,11,4,3,2] [] [] t197710 = true := by
  decide +kernel
def t197709 : CertTree := (.conflictDup 1 3 6 9)
theorem t197709_ok : checkTreeNode 11 72 13 [1,12,6,8,0,10,11,4,3,2] [] [] t197709 = true := by
  decide +kernel
def t197708 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t197708_ok : checkTreeNode 11 72 13 [1,0,6,8,0,10,11,4,3,2] [12] [] t197708 = true := by
  decide +kernel
def t197707 : CertTree := (.conflictDup 4 6 6 10)
theorem t197707_ok : checkTreeNode 11 72 13 [1,0,6,8,11,10,12,4,3,2] [] [] t197707 = true := by
  decide +kernel
def t197706 : CertTree := (.conflictDup 0 3 3 5)
theorem t197706_ok : checkTreeNode 11 72 13 [1,12,6,8,11,10,0,4,3,2] [] [] t197706 = true := by
  decide +kernel
def t197705 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t197705_ok : checkTreeNode 11 72 13 [1,0,6,8,11,10,0,4,3,2] [12] [] t197705 = true := by
  decide +kernel
def t197704 : CertTree := (.conflictDup 4 6 6 10)
theorem t197704_ok : checkTreeNode 11 72 13 [1,0,6,8,10,11,12,4,3,2] [] [] t197704 = true := by
  decide +kernel
def t197703 : CertTree := (.conflictDup 1 3 3 5)
theorem t197703_ok : checkTreeNode 11 72 13 [1,12,6,8,10,11,0,4,3,2] [] [] t197703 = true := by
  decide +kernel
def t197702 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t197702_ok : checkTreeNode 11 72 13 [1,0,6,8,10,11,0,4,3,2] [12] [] t197702 = true := by
  decide +kernel
def t197701 : CertTree := (.conflictDup 4 7 7 10)
theorem t197701_ok : checkTreeNode 11 72 13 [1,8,0,11,7,6,4,12,3,2] [] [] t197701 = true := by
  decide +kernel
def t197700 : CertTree := (.advance 4 6 t215312)
theorem t197700_ok : checkTreeNode 11 72 13 [1,8,12,11,7,6,4,0,3,2] [] [] t197700 = true := by
  dsimp only [t197700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215312_ok]
  decide +kernel
def t197699 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t197699_ok : checkTreeNode 11 72 13 [1,8,0,11,7,6,4,0,3,2] [12] [] t197699 = true := by
  decide +kernel
def t197698 : CertTree := (.conflictDup 4 7 7 10)
theorem t197698_ok : checkTreeNode 11 72 13 [1,8,11,0,7,6,4,12,3,2] [] [] t197698 = true := by
  decide +kernel
def t197697 : CertTree := (.conflictDup 1 3 3 5)
theorem t197697_ok : checkTreeNode 11 72 13 [1,8,11,12,7,6,4,0,3,2] [] [] t197697 = true := by
  decide +kernel
def t197696 : CertTree := (.dual 8 [(1,p 0x2a520e25061a2106),(4,p 0x2108)] [])
theorem t197696_ok : checkTreeNode 11 72 13 [1,8,11,0,7,6,4,0,3,2] [12] [] t197696 = true := by
  decide +kernel
def t197695 : CertTree := (.conflictDup 4 6 6 9)
theorem t197695_ok : checkTreeNode 11 72 13 [1,8,0,7,12,6,4,11,3,2] [] [] t197695 = true := by
  decide +kernel
def t197694 : CertTree := (.conflictDup 1 3 6 10)
theorem t197694_ok : checkTreeNode 11 72 13 [1,8,12,7,0,6,4,11,3,2] [] [] t197694 = true := by
  decide +kernel
def t197693 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t197693_ok : checkTreeNode 11 72 13 [1,8,0,7,0,6,4,11,3,2] [12] [] t197693 = true := by
  decide +kernel
def t197692 : CertTree := (.conflictDup 4 6 7 10)
theorem t197692_ok : checkTreeNode 11 72 13 [1,8,0,7,11,6,4,12,3,2] [] [] t197692 = true := by
  decide +kernel
def t197691 : CertTree := (.conflictDup 0 3 4 7)
theorem t197691_ok : checkTreeNode 11 72 13 [1,8,12,7,11,6,4,0,3,2] [] [] t197691 = true := by
  decide +kernel
def t197690 : CertTree := (.dual 9 [(1,p 0x54a41c520c2c418820c2)] [])
theorem t197690_ok : checkTreeNode 11 72 13 [1,8,0,7,11,6,4,0,3,2] [12] [] t197690 = true := by
  decide +kernel
def t197689 : CertTree := (.conflictDup 1 3 6 9)
theorem t197689_ok : checkTreeNode 11 72 13 [1,8,11,7,0,6,4,12,3,2] [] [] t197689 = true := by
  decide +kernel
def t197688 : CertTree := (.conflictDup 2 4 4 6)
theorem t197688_ok : checkTreeNode 11 72 13 [1,8,11,7,12,6,4,0,3,2] [] [] t197688 = true := by
  decide +kernel
def t197687 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t197687_ok : checkTreeNode 11 72 13 [1,8,11,7,0,6,4,0,3,2] [12] [] t197687 = true := by
  decide +kernel
def t197686 : CertTree := (.conflictDup 4 6 7 10)
theorem t197686_ok : checkTreeNode 11 72 13 [1,8,7,0,11,6,4,12,3,2] [] [] t197686 = true := by
  decide +kernel
def t197685 : CertTree := (.branch false t215310 [(7,t215311)])
theorem t197685_ok : checkTreeNode 11 72 13 [1,8,7,12,11,6,4,0,3,2] [] [] t197685 = true := by
  dsimp only [t197685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215310_ok,t215311_ok]
  decide +kernel
def t197684 : CertTree := (.branch false t215307 [(3,t215308),(7,t215309)])
theorem t197684_ok : checkTreeNode 11 72 13 [1,8,7,0,11,6,4,0,3,2] [12] [] t197684 = true := by
  dsimp only [t197684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215307_ok,t215308_ok,t215309_ok]
  decide +kernel
def t197683 : CertTree := (.conflictDup 1 3 7 9)
theorem t197683_ok : checkTreeNode 11 72 13 [1,8,7,11,0,6,4,12,3,2] [] [] t197683 = true := by
  decide +kernel
def t197682 : CertTree := (.conflictDup 2 4 4 6)
theorem t197682_ok : checkTreeNode 11 72 13 [1,8,7,11,12,6,4,0,3,2] [] [] t197682 = true := by
  decide +kernel
def t197681 : CertTree := (.branch false t215304 [(4,t215305),(7,t215306)])
theorem t197681_ok : checkTreeNode 11 72 13 [1,8,7,11,0,6,4,0,3,2] [12] [] t197681 = true := by
  dsimp only [t197681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215304_ok,t215305_ok,t215306_ok]
  decide +kernel
def t197680 : CertTree := (.conflictDup 4 6 7 9)
theorem t197680_ok : checkTreeNode 11 72 13 [1,7,0,11,9,6,4,12,3,2] [] [] t197680 = true := by
  decide +kernel
def t197679 : CertTree := (.conflictDup 1 3 4 7)
theorem t197679_ok : checkTreeNode 11 72 13 [1,7,12,11,9,6,4,0,3,2] [] [] t197679 = true := by
  decide +kernel
def t197678 : CertTree := (.branch false t215301 [(2,t215302),(7,t215303)])
theorem t197678_ok : checkTreeNode 11 72 13 [1,7,0,11,9,6,4,0,3,2] [12] [] t197678 = true := by
  dsimp only [t197678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215301_ok,t215302_ok,t215303_ok]
  decide +kernel
def t197677 : CertTree := (.conflictDup 4 6 6 9)
theorem t197677_ok : checkTreeNode 11 72 13 [1,7,0,9,12,6,4,11,3,2] [] [] t197677 = true := by
  decide +kernel
def t197676 : CertTree := (.conflictDup 0 3 6 10)
theorem t197676_ok : checkTreeNode 11 72 13 [1,7,12,9,0,6,4,11,3,2] [] [] t197676 = true := by
  decide +kernel
def t197675 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t197675_ok : checkTreeNode 11 72 13 [1,7,0,9,0,6,4,11,3,2] [12] [] t197675 = true := by
  decide +kernel
def t197674 : CertTree := (.conflictDup 4 6 7 10)
theorem t197674_ok : checkTreeNode 11 72 13 [1,7,0,9,11,6,4,12,3,2] [] [] t197674 = true := by
  decide +kernel
def t197673 : CertTree := (.conflictDup 2 4 4 7)
theorem t197673_ok : checkTreeNode 11 72 13 [1,7,12,9,11,6,4,0,3,2] [] [] t197673 = true := by
  decide +kernel
def t197672 : CertTree := (.branch false t215298 [(2,t215299),(7,t215300)])
theorem t197672_ok : checkTreeNode 11 72 13 [1,7,0,9,11,6,4,0,3,2] [12] [] t197672 = true := by
  dsimp only [t197672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215298_ok,t215299_ok,t215300_ok]
  decide +kernel
def t197671 : CertTree := (.conflictDup 0 3 6 9)
theorem t197671_ok : checkTreeNode 11 72 13 [1,7,11,9,0,6,4,12,3,2] [] [] t197671 = true := by
  decide +kernel
def t197670 : CertTree := (.conflictDup 1 3 4 6)
theorem t197670_ok : checkTreeNode 11 72 13 [1,7,11,9,12,6,4,0,3,2] [] [] t197670 = true := by
  decide +kernel
def t197669 : CertTree := (.branch false t215295 [(4,t215296),(7,t215297)])
theorem t197669_ok : checkTreeNode 11 72 13 [1,7,11,9,0,6,4,0,3,2] [12] [] t197669 = true := by
  dsimp only [t197669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215295_ok,t215296_ok,t215297_ok]
  decide +kernel
def t197668 : CertTree := (.conflictDup 0 3 7 10)
theorem t197668_ok : checkTreeNode 11 72 13 [1,7,9,11,0,6,4,12,3,2] [] [] t197668 = true := by
  decide +kernel
def t197667 : CertTree := (.branch false t215293 [(7,t215294)])
theorem t197667_ok : checkTreeNode 11 72 13 [1,7,9,11,12,6,4,0,3,2] [] [] t197667 = true := by
  dsimp only [t197667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215293_ok,t215294_ok]
  decide +kernel
def t197666 : CertTree := (.branch false t215290 [(4,t215291),(7,t215292)])
theorem t197666_ok : checkTreeNode 11 72 13 [1,7,9,11,0,6,4,0,3,2] [12] [] t197666 = true := by
  dsimp only [t197666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215290_ok,t215291_ok,t215292_ok]
  decide +kernel
def t169501 : CertTree := (.conflictDup 4 6 6 9)
theorem t169501_ok : checkTreeNode 11 72 12 [1,0,6,0,10,8,11,4,3,2] [] [] t169501 = true := by
  decide +kernel
def t169500 : CertTree := (.branch false t197723 [(1,t197724),(6,t197725)])
theorem t169500_ok : checkTreeNode 11 72 12 [1,0,6,11,10,8,0,4,3,2] [] [] t169500 = true := by
  dsimp only [t169500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197723_ok,t197724_ok,t197725_ok]
  decide +kernel
def t169499 : CertTree := (.conflictDup 0 3 4 6)
theorem t169499_ok : checkTreeNode 11 72 12 [1,11,6,0,10,8,0,4,3,2] [] [] t169499 = true := by
  decide +kernel
def t169498 : CertTree := (.dual 16 [(1,p 0x1528e612728d1883122082),(5,p 0x39ce10840a1082)] [])
theorem t169498_ok : checkTreeNode 11 72 12 [1,0,6,0,10,8,0,4,3,2] [11] [] t169498 = true := by
  decide +kernel
def t169497 : CertTree := (.branch false t197720 [(1,t197721),(4,t197722)])
theorem t169497_ok : checkTreeNode 11 72 12 [1,0,6,10,0,8,11,4,3,2] [] [] t169497 = true := by
  dsimp only [t169497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197720_ok,t197721_ok,t197722_ok]
  decide +kernel
def t169496 : CertTree := (.branch false t197717 [(1,t197718),(6,t197719)])
theorem t169496_ok : checkTreeNode 11 72 12 [1,0,6,10,11,8,0,4,3,2] [] [] t169496 = true := by
  dsimp only [t169496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197717_ok,t197718_ok,t197719_ok]
  decide +kernel
def t169495 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t169495_ok : checkTreeNode 11 72 12 [1,11,6,10,0,8,0,4,3,2] [] [] t169495 = true := by
  decide +kernel
def t169494 : CertTree := (.dual 10002 [(417,p 0x1524e61a314818a3122082),(625,p 0x1520e61a294814a30e1882),(833,p 0x24e71a294814a30e1882),(417,p 0x41ce18a50e1882),(833,p 0x294a)] [])
theorem t169494_ok : checkTreeNode 11 72 12 [1,0,6,10,0,8,0,4,3,2] [11] [] t169494 = true := by
  decide +kernel
def t169493 : CertTree := (.conflictDup 4 6 6 10)
theorem t169493_ok : checkTreeNode 11 72 12 [1,0,6,0,8,11,10,4,3,2] [] [] t169493 = true := by
  decide +kernel
def t169492 : CertTree := (.conflictDup 3 5 6 10)
theorem t169492_ok : checkTreeNode 11 72 12 [1,0,6,11,8,0,10,4,3,2] [] [] t169492 = true := by
  decide +kernel
def t169491 : CertTree := (.conflictDup 1 3 6 9)
theorem t169491_ok : checkTreeNode 11 72 12 [1,11,6,0,8,0,10,4,3,2] [] [] t169491 = true := by
  decide +kernel
def t169490 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t169490_ok : checkTreeNode 11 72 12 [1,0,6,0,8,0,10,4,3,2] [11] [] t169490 = true := by
  decide +kernel
def t169489 : CertTree := (.conflictDup 4 6 6 9)
theorem t169489_ok : checkTreeNode 11 72 12 [1,0,6,0,8,10,11,4,3,2] [] [] t169489 = true := by
  decide +kernel
def t169488 : CertTree := (.branch false t197714 [(1,t197715),(6,t197716)])
theorem t169488_ok : checkTreeNode 11 72 12 [1,0,6,11,8,10,0,4,3,2] [] [] t169488 = true := by
  dsimp only [t169488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197714_ok,t197715_ok,t197716_ok]
  decide +kernel
def t169487 : CertTree := (.conflictDup 0 3 4 6)
theorem t169487_ok : checkTreeNode 11 72 12 [1,11,6,0,8,10,0,4,3,2] [] [] t169487 = true := by
  decide +kernel
def t169486 : CertTree := (.dual 16 [(1,p 0x1528e612728d1883122082),(5,p 0x39ce10840a1082)] [])
theorem t169486_ok : checkTreeNode 11 72 12 [1,0,6,0,8,10,0,4,3,2] [11] [] t169486 = true := by
  decide +kernel
def t169485 : CertTree := (.conflictDup 3 5 6 9)
theorem t169485_ok : checkTreeNode 11 72 12 [1,0,6,10,8,0,11,4,3,2] [] [] t169485 = true := by
  decide +kernel
def t169484 : CertTree := (.branch false t197711 [(1,t197712),(6,t197713)])
theorem t169484_ok : checkTreeNode 11 72 12 [1,0,6,10,8,11,0,4,3,2] [] [] t169484 = true := by
  dsimp only [t169484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197711_ok,t197712_ok,t197713_ok]
  decide +kernel
def t169483 : CertTree := (.conflictDup 0 3 3 5)
theorem t169483_ok : checkTreeNode 11 72 12 [1,11,6,10,8,0,0,4,3,2] [] [] t169483 = true := by
  decide +kernel
def t169482 : CertTree := (.dual 10002 [(417,p 0x154c6314318818c3122082),(625,p 0x55118c50e1882),(833,p 0x4cd18c50e1882),(417,p 0x44d18c50e1882),(2083,p 0x318c)] [])
theorem t169482_ok : checkTreeNode 11 72 12 [1,0,6,10,8,0,0,4,3,2] [11] [] t169482 = true := by
  decide +kernel
def t169481 : CertTree := (.branch false t197708 [(1,t197709),(4,t197710)])
theorem t169481_ok : checkTreeNode 11 72 12 [1,0,6,8,0,10,11,4,3,2] [] [] t169481 = true := by
  dsimp only [t169481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197708_ok,t197709_ok,t197710_ok]
  decide +kernel
def t169480 : CertTree := (.branch false t197705 [(1,t197706),(6,t197707)])
theorem t169480_ok : checkTreeNode 11 72 12 [1,0,6,8,11,10,0,4,3,2] [] [] t169480 = true := by
  dsimp only [t169480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197705_ok,t197706_ok,t197707_ok]
  decide +kernel
def t169479 : CertTree := (.dual 2 [(1,p 0x839c294a),(1,p 0x294a)] [])
theorem t169479_ok : checkTreeNode 11 72 12 [1,11,6,8,0,10,0,4,3,2] [] [] t169479 = true := by
  decide +kernel
def t169478 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t169478_ok : checkTreeNode 11 72 12 [1,0,6,8,0,10,0,4,3,2] [11] [] t169478 = true := by
  decide +kernel
def t169477 : CertTree := (.conflictDup 3 5 6 9)
theorem t169477_ok : checkTreeNode 11 72 12 [1,0,6,8,10,0,11,4,3,2] [] [] t169477 = true := by
  decide +kernel
def t169476 : CertTree := (.branch false t197702 [(1,t197703),(6,t197704)])
theorem t169476_ok : checkTreeNode 11 72 12 [1,0,6,8,10,11,0,4,3,2] [] [] t169476 = true := by
  dsimp only [t169476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197702_ok,t197703_ok,t197704_ok]
  decide +kernel
def t169475 : CertTree := (.conflictDup 0 3 3 5)
theorem t169475_ok : checkTreeNode 11 72 12 [1,11,6,8,10,0,0,4,3,2] [] [] t169475 = true := by
  decide +kernel
def t169474 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t169474_ok : checkTreeNode 11 72 12 [1,0,6,8,10,0,0,4,3,2] [11] [] t169474 = true := by
  decide +kernel
def t169473 : CertTree := (.dual 10 [(2,p 0xd1c318818c2),(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t169473_ok : checkTreeNode 11 72 12 [1,8,0,0,7,6,4,11,3,2] [] [] t169473 = true := by
  decide +kernel
def t169472 : CertTree := (.branch false t197699 [(2,t197700),(7,t197701)])
theorem t169472_ok : checkTreeNode 11 72 12 [1,8,0,11,7,6,4,0,3,2] [] [] t169472 = true := by
  dsimp only [t169472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197699_ok,t197700_ok,t197701_ok]
  decide +kernel
def t169471 : CertTree := (.branch false t197696 [(3,t197697),(7,t197698)])
theorem t169471_ok : checkTreeNode 11 72 12 [1,8,11,0,7,6,4,0,3,2] [] [] t169471 = true := by
  dsimp only [t169471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197696_ok,t197697_ok,t197698_ok]
  decide +kernel
def t169470 : CertTree := (.dual 10003 [(1429,p 0x15290710830b24318818c2),(4285,p 0x1218c6)] [])
theorem t169470_ok : checkTreeNode 11 72 12 [1,8,0,0,7,6,4,0,3,2] [11] [] t169470 = true := by
  decide +kernel
def t169469 : CertTree := (.conflictDup 2 4 7 10)
theorem t169469_ok : checkTreeNode 11 72 12 [1,0,9,7,8,6,4,11,3,2] [] [] t169469 = true := by
  decide +kernel
def t169468 : CertTree := (.conflictDup 0 3 3 6)
theorem t169468_ok : checkTreeNode 11 72 12 [1,11,9,7,8,6,4,0,3,2] [] [] t169468 = true := by
  decide +kernel
def t169467 : CertTree := (.dual 9998 [(833,p 0x54a41c520c2905162882),(1667,p 0xa1082)] [])
theorem t169467_ok : checkTreeNode 11 72 12 [1,0,9,7,8,6,4,0,3,2] [11] [] t169467 = true := by
  decide +kernel
def t169466 : CertTree := (.branch false t197693 [(2,t197694),(4,t197695)])
theorem t169466_ok : checkTreeNode 11 72 12 [1,8,0,7,0,6,4,11,3,2] [] [] t169466 = true := by
  dsimp only [t169466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197693_ok,t197694_ok,t197695_ok]
  decide +kernel
def t169465 : CertTree := (.branch false t197690 [(2,t197691),(7,t197692)])
theorem t169465_ok : checkTreeNode 11 72 12 [1,8,0,7,11,6,4,0,3,2] [] [] t169465 = true := by
  dsimp only [t169465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197690_ok,t197691_ok,t197692_ok]
  decide +kernel
def t169464 : CertTree := (.branch false t197687 [(4,t197688),(7,t197689)])
theorem t169464_ok : checkTreeNode 11 72 12 [1,8,11,7,0,6,4,0,3,2] [] [] t169464 = true := by
  dsimp only [t169464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197687_ok,t197688_ok,t197689_ok]
  decide +kernel
def t169463 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394824418820c2),(3,p 0x529418c6)] [])
theorem t169463_ok : checkTreeNode 11 72 12 [1,8,0,7,0,6,4,0,3,2] [11] [] t169463 = true := by
  decide +kernel
def t169462 : CertTree := (.conflictDup 2 4 7 10)
theorem t169462_ok : checkTreeNode 11 72 12 [1,0,7,9,8,6,4,11,3,2] [] [] t169462 = true := by
  decide +kernel
def t169461 : CertTree := (.conflictDup 1 3 4 7)
theorem t169461_ok : checkTreeNode 11 72 12 [1,11,7,9,8,6,4,0,3,2] [] [] t169461 = true := by
  decide +kernel
def t169460 : CertTree := (.dual 9998 [(833,p 0x54a41c520c2905162882),(1667,p 0xa1082)] [])
theorem t169460_ok : checkTreeNode 11 72 12 [1,0,7,9,8,6,4,0,3,2] [11] [] t169460 = true := by
  decide +kernel
def t169459 : CertTree := (.conflictDup 0 3 7 10)
theorem t169459_ok : checkTreeNode 11 72 12 [1,8,7,0,0,6,4,11,3,2] [] [] t169459 = true := by
  decide +kernel
def t169458 : CertTree := (.branch false t197684 [(3,t197685),(7,t197686)])
theorem t169458_ok : checkTreeNode 11 72 12 [1,8,7,0,11,6,4,0,3,2] [] [] t169458 = true := by
  dsimp only [t169458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197684_ok,t197685_ok,t197686_ok]
  decide +kernel
def t169457 : CertTree := (.branch false t197681 [(4,t197682),(7,t197683)])
theorem t169457_ok : checkTreeNode 11 72 12 [1,8,7,11,0,6,4,0,3,2] [] [] t169457 = true := by
  dsimp only [t169457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197681_ok,t197682_ok,t197683_ok]
  decide +kernel
def t169456 : CertTree := (.dual 16 [(1,p 0x2a520e29061e58841842082102),(1,p 0xa9483884187962106),(8,p 0x162108)] [])
theorem t169456_ok : checkTreeNode 11 72 12 [1,8,7,0,0,6,4,0,3,2] [11] [] t169456 = true := by
  decide +kernel
def t169455 : CertTree := (.conflictDup 4 6 6 8)
theorem t169455_ok : checkTreeNode 11 72 12 [1,7,0,0,9,6,4,11,3,2] [] [] t169455 = true := by
  decide +kernel
def t169454 : CertTree := (.branch false t197678 [(2,t197679),(7,t197680)])
theorem t169454_ok : checkTreeNode 11 72 12 [1,7,0,11,9,6,4,0,3,2] [] [] t169454 = true := by
  dsimp only [t169454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197678_ok,t197679_ok,t197680_ok]
  decide +kernel
def t169453 : CertTree := (.conflictDup 0 3 4 7)
theorem t169453_ok : checkTreeNode 11 72 12 [1,7,11,0,9,6,4,0,3,2] [] [] t169453 = true := by
  decide +kernel
def t169452 : CertTree := (.dual 10003 [(1429,p 0x15290710830b24318818c2),(4285,p 0x1218c6)] [])
theorem t169452_ok : checkTreeNode 11 72 12 [1,7,0,0,9,6,4,0,3,2] [11] [] t169452 = true := by
  decide +kernel
def t169451 : CertTree := (.branch false t197675 [(2,t197676),(4,t197677)])
theorem t169451_ok : checkTreeNode 11 72 12 [1,7,0,9,0,6,4,11,3,2] [] [] t169451 = true := by
  dsimp only [t169451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197675_ok,t197676_ok,t197677_ok]
  decide +kernel
def t169450 : CertTree := (.branch false t197672 [(2,t197673),(7,t197674)])
theorem t169450_ok : checkTreeNode 11 72 12 [1,7,0,9,11,6,4,0,3,2] [] [] t169450 = true := by
  dsimp only [t169450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197672_ok,t197673_ok,t197674_ok]
  decide +kernel
def t169449 : CertTree := (.branch false t197669 [(4,t197670),(7,t197671)])
theorem t169449_ok : checkTreeNode 11 72 12 [1,7,11,9,0,6,4,0,3,2] [] [] t169449 = true := by
  dsimp only [t169449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197669_ok,t197670_ok,t197671_ok]
  decide +kernel
def t169448 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394824418820c2),(3,p 0x529418c6)] [])
theorem t169448_ok : checkTreeNode 11 72 12 [1,7,0,9,0,6,4,0,3,2] [11] [] t169448 = true := by
  decide +kernel
def t169447 : CertTree := (.conflictDup 1 3 7 10)
theorem t169447_ok : checkTreeNode 11 72 12 [1,7,9,0,0,6,4,11,3,2] [] [] t169447 = true := by
  decide +kernel
def t169446 : CertTree := (.conflictDup 0 3 4 6)
theorem t169446_ok : checkTreeNode 11 72 12 [1,7,9,0,11,6,4,0,3,2] [] [] t169446 = true := by
  decide +kernel
def t169445 : CertTree := (.branch false t197666 [(4,t197667),(7,t197668)])
theorem t169445_ok : checkTreeNode 11 72 12 [1,7,9,11,0,6,4,0,3,2] [] [] t169445 = true := by
  dsimp only [t169445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197666_ok,t197667_ok,t197668_ok]
  decide +kernel
def t169444 : CertTree := (.dual 9 [(1,p 0x2a520e29061e68841842082102),(3,p 0x162108)] [])
theorem t169444_ok : checkTreeNode 11 72 12 [1,7,9,0,0,6,4,0,3,2] [11] [] t169444 = true := by
  decide +kernel
def t132706 : CertTree := (.dual 4 [(1,p 0x34b10830e1882),(1,p 0x162108)] [])
theorem t132706_ok : checkTreeNode 11 72 11 [1,0,6,0,0,8,10,4,3,2] [] [] t132706 = true := by
  decide +kernel
def t132705 : CertTree := (.branch false t169498 [(1,t169499),(3,t169500),(6,t169501)])
theorem t132705_ok : checkTreeNode 11 72 11 [1,0,6,0,10,8,0,4,3,2] [] [] t132705 = true := by
  dsimp only [t132705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169498_ok,t169499_ok,t169500_ok,t169501_ok]
  decide +kernel
def t132704 : CertTree := (.branch false t169494 [(1,t169495),(4,t169496),(6,t169497)])
theorem t132704_ok : checkTreeNode 11 72 11 [1,0,6,10,0,8,0,4,3,2] [] [] t132704 = true := by
  dsimp only [t132704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169494_ok,t169495_ok,t169496_ok,t169497_ok]
  decide +kernel
def t132703 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t132703_ok : checkTreeNode 11 72 11 [1,10,6,0,0,8,0,4,3,2] [] [] t132703 = true := by
  decide +kernel
def t132702 : CertTree := (.dual 10002 [(417,p 0x2a49cc34d1883122082),(625,p 0x2a41cc34b14830e1882),(833,p 0x49ce34b14830e1882),(417,p 0x41ce34910830e1882),(833,p 0x294a)] [])
theorem t132702_ok : checkTreeNode 11 72 11 [1,0,6,0,0,8,0,4,3,2] [10] [] t132702 = true := by
  decide +kernel
def t132701 : CertTree := (.branch false t169490 [(1,t169491),(3,t169492),(5,t169493)])
theorem t132701_ok : checkTreeNode 11 72 11 [1,0,6,0,8,0,10,4,3,2] [] [] t132701 = true := by
  dsimp only [t132701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169490_ok,t169491_ok,t169492_ok,t169493_ok]
  decide +kernel
def t132700 : CertTree := (.branch false t169486 [(1,t169487),(3,t169488),(6,t169489)])
theorem t132700_ok : checkTreeNode 11 72 11 [1,0,6,0,8,10,0,4,3,2] [] [] t132700 = true := by
  dsimp only [t132700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169486_ok,t169487_ok,t169488_ok,t169489_ok]
  decide +kernel
def t132699 : CertTree := (.branch false t169482 [(1,t169483),(5,t169484),(6,t169485)])
theorem t132699_ok : checkTreeNode 11 72 11 [1,0,6,10,8,0,0,4,3,2] [] [] t132699 = true := by
  dsimp only [t132699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169482_ok,t169483_ok,t169484_ok,t169485_ok]
  decide +kernel
def t132698 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t132698_ok : checkTreeNode 11 72 11 [1,10,6,0,8,0,0,4,3,2] [] [] t132698 = true := by
  decide +kernel
def t132697 : CertTree := (.dual 10002 [(417,p 0x2a98c628d1883122082),(625,p 0x2a88c628b14830e1882),(833,p 0x2668c628b14830e1882),(417,p 0x2268c628910830e1882),(2083,p 0x318c)] [])
theorem t132697_ok : checkTreeNode 11 72 11 [1,0,6,0,8,0,0,4,3,2] [10] [] t132697 = true := by
  decide +kernel
def t132696 : CertTree := (.conflictDup 2 4 6 8)
theorem t132696_ok : checkTreeNode 11 72 11 [1,0,6,8,0,0,10,4,3,2] [] [] t132696 = true := by
  decide +kernel
def t132695 : CertTree := (.branch false t169478 [(1,t169479),(4,t169480),(6,t169481)])
theorem t132695_ok : checkTreeNode 11 72 11 [1,0,6,8,0,10,0,4,3,2] [] [] t132695 = true := by
  dsimp only [t132695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169478_ok,t169479_ok,t169480_ok,t169481_ok]
  decide +kernel
def t132694 : CertTree := (.branch false t169474 [(1,t169475),(5,t169476),(6,t169477)])
theorem t132694_ok : checkTreeNode 11 72 11 [1,0,6,8,10,0,0,4,3,2] [] [] t132694 = true := by
  dsimp only [t132694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169474_ok,t169475_ok,t169476_ok,t169477_ok]
  decide +kernel
def t132693 : CertTree := (.dual 1 [(1,p 0x79a294a)] [])
theorem t132693_ok : checkTreeNode 11 72 11 [1,10,6,8,0,0,0,4,3,2] [] [] t132693 = true := by
  decide +kernel
def t132692 : CertTree := (.dual 2 [(1,p 0x1118c60a1082)] [])
theorem t132692_ok : checkTreeNode 11 72 11 [1,0,6,8,0,0,0,4,3,2] [10] [] t132692 = true := by
  decide +kernel
def t132691 : CertTree := (.branch false t169470 [(2,t169471),(3,t169472),(7,t169473)])
theorem t132691_ok : checkTreeNode 11 72 11 [1,8,0,0,7,6,4,0,3,2] [] [] t132691 = true := by
  dsimp only [t132691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169470_ok,t169471_ok,t169472_ok,t169473_ok]
  decide +kernel
def t132690 : CertTree := (.branch false t169467 [(1,t169468),(7,t169469)])
theorem t132690_ok : checkTreeNode 11 72 11 [1,0,9,7,8,6,4,0,3,2] [] [] t132690 = true := by
  dsimp only [t132690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169467_ok,t169468_ok,t169469_ok]
  decide +kernel
def t132689 : CertTree := (.branch false t169463 [(2,t169464),(4,t169465),(7,t169466)])
theorem t132689_ok : checkTreeNode 11 72 11 [1,8,0,7,0,6,4,0,3,2] [] [] t132689 = true := by
  dsimp only [t132689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169463_ok,t169464_ok,t169465_ok,t169466_ok]
  decide +kernel
def t132688 : CertTree := (.branch false t169460 [(1,t169461),(7,t169462)])
theorem t132688_ok : checkTreeNode 11 72 11 [1,0,7,9,8,6,4,0,3,2] [] [] t132688 = true := by
  dsimp only [t132688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169460_ok,t169461_ok,t169462_ok]
  decide +kernel
def t132687 : CertTree := (.branch false t169456 [(3,t169457),(4,t169458),(7,t169459)])
theorem t132687_ok : checkTreeNode 11 72 11 [1,8,7,0,0,6,4,0,3,2] [] [] t132687 = true := by
  dsimp only [t132687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169456_ok,t169457_ok,t169458_ok,t169459_ok]
  decide +kernel
def t132686 : CertTree := (.branch false t169452 [(2,t169453),(3,t169454),(7,t169455)])
theorem t132686_ok : checkTreeNode 11 72 11 [1,7,0,0,9,6,4,0,3,2] [] [] t132686 = true := by
  dsimp only [t132686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169452_ok,t169453_ok,t169454_ok,t169455_ok]
  decide +kernel
def t132685 : CertTree := (.branch false t169448 [(2,t169449),(4,t169450),(7,t169451)])
theorem t132685_ok : checkTreeNode 11 72 11 [1,7,0,9,0,6,4,0,3,2] [] [] t132685 = true := by
  dsimp only [t132685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169448_ok,t169449_ok,t169450_ok,t169451_ok]
  decide +kernel
def t132684 : CertTree := (.branch false t169444 [(3,t169445),(4,t169446),(7,t169447)])
theorem t132684_ok : checkTreeNode 11 72 11 [1,7,9,0,0,6,4,0,3,2] [] [] t132684 = true := by
  dsimp only [t132684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169444_ok,t169445_ok,t169446_ok,t169447_ok]
  decide +kernel
def t92957 : CertTree := (.branch false t132702 [(1,t132703),(3,t132704),(4,t132705),(6,t132706)])
theorem t92957_ok : checkTreeNode 11 72 10 [1,0,6,0,0,8,0,4,3,2] [] [] t92957 = true := by
  dsimp only [t92957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132702_ok,t132703_ok,t132704_ok,t132705_ok,t132706_ok]
  decide +kernel
def t92956 : CertTree := (.branch false t132697 [(1,t132698),(3,t132699),(5,t132700),(6,t132701)])
theorem t92956_ok : checkTreeNode 11 72 10 [1,0,6,0,8,0,0,4,3,2] [] [] t92956 = true := by
  dsimp only [t92956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132697_ok,t132698_ok,t132699_ok,t132700_ok,t132701_ok]
  decide +kernel
def t92955 : CertTree := (.branch false t132692 [(1,t132693),(4,t132694),(5,t132695),(6,t132696)])
theorem t92955_ok : checkTreeNode 11 72 10 [1,0,6,8,0,0,0,4,3,2] [] [] t92955 = true := by
  dsimp only [t92955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132692_ok,t132693_ok,t132694_ok,t132695_ok,t132696_ok]
  decide +kernel
def t92954 : CertTree := (.conflictDup 4 6 6 8)
theorem t92954_ok : checkTreeNode 11 72 10 [1,0,0,8,7,6,4,9,3,2] [] [] t92954 = true := by
  decide +kernel
def t92953 : CertTree := (.conflictDup 2 4 4 7)
theorem t92953_ok : checkTreeNode 11 72 10 [1,0,9,8,7,6,4,0,3,2] [] [] t92953 = true := by
  decide +kernel
def t92952 : CertTree := (.conflictDup 0 2 5 7)
theorem t92952_ok : checkTreeNode 11 72 10 [1,9,0,8,7,6,4,0,3,2] [] [] t92952 = true := by
  decide +kernel
def t92951 : CertTree := (.dual 10005 [(556,p 0x15290714830a4146922082),(3333,p 0x842038a1082)] [])
theorem t92951_ok : checkTreeNode 11 72 10 [1,0,0,8,7,6,4,0,3,2] [9] [] t92951 = true := by
  decide +kernel
def t92950 : CertTree := (.conflictDup 4 6 6 8)
theorem t92950_ok : checkTreeNode 11 72 10 [1,0,8,0,7,6,4,9,3,2] [] [] t92950 = true := by
  decide +kernel
def t92949 : CertTree := (.conflictDup 2 4 4 7)
theorem t92949_ok : checkTreeNode 11 72 10 [1,0,8,9,7,6,4,0,3,2] [] [] t92949 = true := by
  decide +kernel
def t92948 : CertTree := (.conflictDup 0 2 5 7)
theorem t92948_ok : checkTreeNode 11 72 10 [1,9,8,0,7,6,4,0,3,2] [] [] t92948 = true := by
  decide +kernel
def t92947 : CertTree := (.dual 9998 [(833,p 0x15290714830f1883122082),(2500,p 0x421010840a1082)] [])
theorem t92947_ok : checkTreeNode 11 72 10 [1,0,8,0,7,6,4,0,3,2] [9] [] t92947 = true := by
  decide +kernel
def t92946 : CertTree := (.advance 5 7 t132691)
theorem t92946_ok : checkTreeNode 11 72 10 [1,8,0,0,7,6,4,0,3,2] [] [] t92946 = true := by
  dsimp only [t92946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132691_ok]
  decide +kernel
def t92945 : CertTree := (.conflictDup 4 6 7 10)
theorem t92945_ok : checkTreeNode 11 72 10 [1,0,0,7,8,6,4,9,3,2] [] [] t92945 = true := by
  decide +kernel
def t92944 : CertTree := (.advance 5 7 t132690)
theorem t92944_ok : checkTreeNode 11 72 10 [1,0,9,7,8,6,4,0,3,2] [] [] t92944 = true := by
  dsimp only [t92944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132690_ok]
  decide +kernel
def t92943 : CertTree := (.conflictDup 0 2 5 7)
theorem t92943_ok : checkTreeNode 11 72 10 [1,9,0,7,8,6,4,0,3,2] [] [] t92943 = true := by
  decide +kernel
def t92942 : CertTree := (.dual 9999 [(667,p 0xa9483894185962082),(666,p 0xa9483884185922082),(1334,p 0x1084)] [])
theorem t92942_ok : checkTreeNode 11 72 10 [1,0,0,7,8,6,4,0,3,2] [9] [] t92942 = true := by
  decide +kernel
def t92941 : CertTree := (.dual 10002 [(714,p 0x1e314818a3122082),(715,p 0x1e314814a3122082),(714,p 0x14a50a1082)] [])
theorem t92941_ok : checkTreeNode 11 72 10 [1,0,8,7,0,6,4,9,3,2] [] [] t92941 = true := by
  decide +kernel
def t92940 : CertTree := (.conflictDup 2 4 4 6)
theorem t92940_ok : checkTreeNode 11 72 10 [1,0,8,7,9,6,4,0,3,2] [] [] t92940 = true := by
  decide +kernel
def t92939 : CertTree := (.conflictDup 0 2 5 7)
theorem t92939_ok : checkTreeNode 11 72 10 [1,9,8,7,0,6,4,0,3,2] [] [] t92939 = true := by
  decide +kernel
def t92938 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394818a3122082),(1,p 0x14a50a1082)] [])
theorem t92938_ok : checkTreeNode 11 72 10 [1,0,8,7,0,6,4,0,3,2] [9] [] t92938 = true := by
  decide +kernel
def t92937 : CertTree := (.advance 5 7 t132689)
theorem t92937_ok : checkTreeNode 11 72 10 [1,8,0,7,0,6,4,0,3,2] [] [] t92937 = true := by
  dsimp only [t92937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132689_ok]
  decide +kernel
def t92936 : CertTree := (.conflictDup 4 6 7 10)
theorem t92936_ok : checkTreeNode 11 72 10 [1,0,7,0,8,6,4,9,3,2] [] [] t92936 = true := by
  decide +kernel
def t92935 : CertTree := (.advance 5 7 t132688)
theorem t92935_ok : checkTreeNode 11 72 10 [1,0,7,9,8,6,4,0,3,2] [] [] t92935 = true := by
  dsimp only [t92935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132688_ok]
  decide +kernel
def t92934 : CertTree := (.conflictDup 0 2 5 7)
theorem t92934_ok : checkTreeNode 11 72 10 [1,9,7,0,8,6,4,0,3,2] [] [] t92934 = true := by
  decide +kernel
def t92933 : CertTree := (.dual 9998 [(952,p 0x15290714830f1483122082),(238,p 0xa94838b10830e1882),(1667,p 0x10840a1082)] [])
theorem t92933_ok : checkTreeNode 11 72 10 [1,0,7,0,8,6,4,0,3,2] [9] [] t92933 = true := by
  decide +kernel
def t92932 : CertTree := (.dual 10002 [(714,p 0x1e314818a3122082),(715,p 0x1e314814a3122082),(714,p 0x14a50a1082)] [])
theorem t92932_ok : checkTreeNode 11 72 10 [1,0,7,8,0,6,4,9,3,2] [] [] t92932 = true := by
  decide +kernel
def t92931 : CertTree := (.conflictDup 2 4 4 6)
theorem t92931_ok : checkTreeNode 11 72 10 [1,0,7,8,9,6,4,0,3,2] [] [] t92931 = true := by
  decide +kernel
def t92930 : CertTree := (.conflictDup 0 2 5 7)
theorem t92930_ok : checkTreeNode 11 72 10 [1,9,7,8,0,6,4,0,3,2] [] [] t92930 = true := by
  decide +kernel
def t92929 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394818a3122082),(1,p 0x14a50a1082)] [])
theorem t92929_ok : checkTreeNode 11 72 10 [1,0,7,8,0,6,4,0,3,2] [9] [] t92929 = true := by
  decide +kernel
def t92928 : CertTree := (.advance 5 7 t132687)
theorem t92928_ok : checkTreeNode 11 72 10 [1,8,7,0,0,6,4,0,3,2] [] [] t92928 = true := by
  dsimp only [t92928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132687_ok]
  decide +kernel
def t92927 : CertTree := (.dual 9 [(2,p 0x34b1c318818c2),(1,p 0x3491c318818c2),(1,p 0x162108)] [])
theorem t92927_ok : checkTreeNode 11 72 10 [1,7,0,0,0,6,4,9,3,2] [] [] t92927 = true := by
  decide +kernel
def t92926 : CertTree := (.advance 5 7 t132686)
theorem t92926_ok : checkTreeNode 11 72 10 [1,7,0,0,9,6,4,0,3,2] [] [] t92926 = true := by
  dsimp only [t92926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132686_ok]
  decide +kernel
def t92925 : CertTree := (.advance 5 7 t132685)
theorem t92925_ok : checkTreeNode 11 72 10 [1,7,0,9,0,6,4,0,3,2] [] [] t92925 = true := by
  dsimp only [t92925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132685_ok]
  decide +kernel
def t92924 : CertTree := (.advance 5 7 t132684)
theorem t92924_ok : checkTreeNode 11 72 10 [1,7,9,0,0,6,4,0,3,2] [] [] t92924 = true := by
  dsimp only [t92924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132684_ok]
  decide +kernel
def t92923 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t92923_ok : checkTreeNode 11 72 10 [1,7,0,0,0,6,4,0,3,2] [9] [] t92923 = true := by
  decide +kernel
def t56186 : CertTree := (.dual 2 [(1,p 0x34b10840a1082),(1,p 0x6962108)] [])
theorem t56186_ok : checkTreeNode 11 72 9 [1,0,6,0,0,0,8,4,3,2] [] [] t56186 = true := by
  decide +kernel
def t56185 : CertTree := (.advance 7 10 t92957)
theorem t56185_ok : checkTreeNode 11 72 9 [1,0,6,0,0,8,0,4,3,2] [] [] t56185 = true := by
  dsimp only [t56185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92957_ok]
  decide +kernel
def t56184 : CertTree := (.advance 7 10 t92956)
theorem t56184_ok : checkTreeNode 11 72 9 [1,0,6,0,8,0,0,4,3,2] [] [] t56184 = true := by
  dsimp only [t56184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92956_ok]
  decide +kernel
def t56183 : CertTree := (.advance 7 10 t92955)
theorem t56183_ok : checkTreeNode 11 72 9 [1,0,6,8,0,0,0,4,3,2] [] [] t56183 = true := by
  dsimp only [t56183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92955_ok]
  decide +kernel
def t56182 : CertTree := (.conflictDup 0 2 7 10)
theorem t56182_ok : checkTreeNode 11 72 9 [1,8,6,0,0,0,0,4,3,2] [] [] t56182 = true := by
  decide +kernel
def t56181 : CertTree := (.dual 10002 [(417,p 0x55334d1883122082),(625,p 0x55134b14830e1882),(833,p 0x4cd34b14830e1882),(417,p 0x44d34910830e1882),(833,p 0x1a294a),(1250,p 0x318c)] [])
theorem t56181_ok : checkTreeNode 11 72 9 [1,0,6,0,0,0,0,4,3,2] [8] [] t56181 = true := by
  decide +kernel
def t56180 : CertTree := (.conflictDup 4 6 7 10)
theorem t56180_ok : checkTreeNode 11 72 9 [1,0,0,0,7,6,4,8,3,2] [] [] t56180 = true := by
  decide +kernel
def t56179 : CertTree := (.branch false t92951 [(1,t92952),(2,t92953),(7,t92954)])
theorem t56179_ok : checkTreeNode 11 72 9 [1,0,0,8,7,6,4,0,3,2] [] [] t56179 = true := by
  dsimp only [t56179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92951_ok,t92952_ok,t92953_ok,t92954_ok]
  decide +kernel
def t56178 : CertTree := (.branch false t92947 [(1,t92948),(3,t92949),(7,t92950)])
theorem t56178_ok : checkTreeNode 11 72 9 [1,0,8,0,7,6,4,0,3,2] [] [] t56178 = true := by
  dsimp only [t56178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92947_ok,t92948_ok,t92949_ok,t92950_ok]
  decide +kernel
def t56177 : CertTree := (.advance 0 2 t92946)
theorem t56177_ok : checkTreeNode 11 72 9 [1,8,0,0,7,6,4,0,3,2] [] [] t56177 = true := by
  dsimp only [t56177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92946_ok]
  decide +kernel
def t56176 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e6922082),(2500,p 0x1238a1082)] [])
theorem t56176_ok : checkTreeNode 11 72 9 [1,0,0,0,7,6,4,0,3,2] [8] [] t56176 = true := by
  decide +kernel
def t56175 : CertTree := (.dual 16 [(1,p 0x3c72904922082),(1,p 0x3c62904922082),(1,p 0x3c629048e1882)] [])
theorem t56175_ok : checkTreeNode 11 72 9 [1,0,0,7,0,6,4,8,3,2] [] [] t56175 = true := by
  decide +kernel
def t56174 : CertTree := (.branch false t92942 [(1,t92943),(2,t92944),(7,t92945)])
theorem t56174_ok : checkTreeNode 11 72 9 [1,0,0,7,8,6,4,0,3,2] [] [] t56174 = true := by
  dsimp only [t56174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92942_ok,t92943_ok,t92944_ok,t92945_ok]
  decide +kernel
def t56173 : CertTree := (.branch false t92938 [(1,t92939),(4,t92940),(7,t92941)])
theorem t56173_ok : checkTreeNode 11 72 9 [1,0,8,7,0,6,4,0,3,2] [] [] t56173 = true := by
  dsimp only [t56173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92938_ok,t92939_ok,t92940_ok,t92941_ok]
  decide +kernel
def t56172 : CertTree := (.advance 0 2 t92937)
theorem t56172_ok : checkTreeNode 11 72 9 [1,8,0,7,0,6,4,0,3,2] [] [] t56172 = true := by
  dsimp only [t56172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92937_ok]
  decide +kernel
def t56171 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72906922082),(1,p 0x529438a1082)] [])
theorem t56171_ok : checkTreeNode 11 72 9 [1,0,0,7,0,6,4,0,3,2] [8] [] t56171 = true := by
  decide +kernel
def t56170 : CertTree := (.dual 5001 [(379,p 0x3cf1883122082),(227,p 0x3cb10830e1882),(909,p 0xb10840a1082)] [])
theorem t56170_ok : checkTreeNode 11 72 9 [1,0,7,0,0,6,4,8,3,2] [] [] t56170 = true := by
  decide +kernel
def t56169 : CertTree := (.branch false t92933 [(1,t92934),(3,t92935),(7,t92936)])
theorem t56169_ok : checkTreeNode 11 72 9 [1,0,7,0,8,6,4,0,3,2] [] [] t56169 = true := by
  dsimp only [t56169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92933_ok,t92934_ok,t92935_ok,t92936_ok]
  decide +kernel
def t56168 : CertTree := (.branch false t92929 [(1,t92930),(4,t92931),(7,t92932)])
theorem t56168_ok : checkTreeNode 11 72 9 [1,0,7,8,0,6,4,0,3,2] [] [] t56168 = true := by
  dsimp only [t56168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92929_ok,t92930_ok,t92931_ok,t92932_ok]
  decide +kernel
def t56167 : CertTree := (.advance 0 2 t92928)
theorem t56167_ok : checkTreeNode 11 72 9 [1,8,7,0,0,6,4,0,3,2] [] [] t56167 = true := by
  dsimp only [t56167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92928_ok]
  decide +kernel
def t56166 : CertTree := (.dual 5001 [(379,p 0x54a41c520c3cf1883122082),(227,p 0x54a41c420c3cb10830e1882),(909,p 0xb10840a1082)] [])
theorem t56166_ok : checkTreeNode 11 72 9 [1,0,7,0,0,6,4,0,3,2] [8] [] t56166 = true := by
  decide +kernel
def t56165 : CertTree := (.branch false t92923 [(2,t92924),(3,t92925),(4,t92926),(7,t92927)])
theorem t56165_ok : checkTreeNode 11 72 9 [1,7,0,0,0,6,4,0,3,2] [] [] t56165 = true := by
  dsimp only [t56165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92923_ok,t92924_ok,t92925_ok,t92926_ok,t92927_ok]
  decide +kernel
def t28964 : CertTree := (.branch false t56181 [(1,t56182),(3,t56183),(4,t56184),(5,t56185),(6,t56186)])
theorem t28964_ok : checkTreeNode 11 72 8 [1,0,6,0,0,0,0,4,3,2] [] [] t28964 = true := by
  dsimp only [t28964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56181_ok,t56182_ok,t56183_ok,t56184_ok,t56185_ok,t56186_ok]
  decide +kernel
def t28963 : CertTree := (.conflictDup 5 7 7 9)
theorem t28963_ok : checkTreeNode 11 72 8 [1,0,0,0,0,6,4,7,3,2] [] [] t28963 = true := by
  decide +kernel
def t28962 : CertTree := (.branch false t56176 [(1,t56177),(2,t56178),(3,t56179),(7,t56180)])
theorem t28962_ok : checkTreeNode 11 72 8 [1,0,0,0,7,6,4,0,3,2] [] [] t28962 = true := by
  dsimp only [t28962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56176_ok,t56177_ok,t56178_ok,t56179_ok,t56180_ok]
  decide +kernel
def t28961 : CertTree := (.branch false t56171 [(1,t56172),(2,t56173),(4,t56174),(7,t56175)])
theorem t28961_ok : checkTreeNode 11 72 8 [1,0,0,7,0,6,4,0,3,2] [] [] t28961 = true := by
  dsimp only [t28961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56171_ok,t56172_ok,t56173_ok,t56174_ok,t56175_ok]
  decide +kernel
def t28960 : CertTree := (.branch false t56166 [(1,t56167),(3,t56168),(4,t56169),(7,t56170)])
theorem t28960_ok : checkTreeNode 11 72 8 [1,0,7,0,0,6,4,0,3,2] [] [] t28960 = true := by
  dsimp only [t28960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56166_ok,t56167_ok,t56168_ok,t56169_ok,t56170_ok]
  decide +kernel
def t28959 : CertTree := (.advance 0 2 t56165)
theorem t28959_ok : checkTreeNode 11 72 8 [1,7,0,0,0,6,4,0,3,2] [] [] t28959 = true := by
  dsimp only [t28959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56165_ok]
  decide +kernel
def t28958 : CertTree := (.dual 10001 [(806,p 0xa94838a41879e6922082),(162,p 0xa94838841879648e1882),(645,p 0x842069238a1082),(968,p 0x842059238a1082),(645,p 0x59238a1082)] [])
theorem t28958_ok : checkTreeNode 11 72 8 [1,0,0,0,0,6,4,0,3,2] [7] [] t28958 = true := by
  decide +kernel
def t12083 : CertTree := (.advance 7 9 t28964)
theorem t12083_ok : checkTreeNode 11 72 7 [1,0,6,0,0,0,0,4,3,2] [] [] t12083 = true := by
  dsimp only [t12083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28964_ok]
  decide +kernel
def t12082 : CertTree := (.conflictDup 0 2 7 9)
theorem t12082_ok : checkTreeNode 11 72 7 [1,6,0,0,0,0,0,4,3,2] [] [] t12082 = true := by
  decide +kernel
def t12081 : CertTree := (.dual 8 [(1,p 0xaa279a5922082),(1,p 0x79a69238a1082)] [])
theorem t12081_ok : checkTreeNode 11 72 7 [1,0,0,0,0,0,0,4,3,2] [6] [] t12081 = true := by
  decide +kernel
def t12080 : CertTree := (.dual 10000 [(833,p 0x2279658e1882),(834,p 0x1e69648e1882),(833,p 0x1e59648a1082),(833,p 0x1e59638a1082)] [])
theorem t12080_ok : checkTreeNode 11 72 7 [1,0,0,0,0,0,4,6,3,2] [] [] t12080 = true := by
  decide +kernel
def t12079 : CertTree := (.branch false t28958 [(1,t28959),(2,t28960),(3,t28961),(4,t28962),(7,t28963)])
theorem t12079_ok : checkTreeNode 11 72 7 [1,0,0,0,0,6,4,0,3,2] [] [] t12079 = true := by
  dsimp only [t12079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28958_ok,t28959_ok,t28960_ok,t28961_ok,t28962_ok,t28963_ok]
  decide +kernel
end Pure11L72
