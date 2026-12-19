import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t223458 : CertTree := (.conflictDup 3 6 7 10)
theorem t223458_ok : checkTreeNode 11 72 15 [1,9,0,5,7,8,3,14,4,2] [13] [] t223458 = true := by
  decide +kernel
def t223457 : CertTree := (.conflictDup 1 3 3 7)
theorem t223457_ok : checkTreeNode 11 72 15 [1,9,14,5,7,8,3,0,4,2] [13] [] t223457 = true := by
  decide +kernel
def t223456 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t223456_ok : checkTreeNode 11 72 15 [1,9,0,5,7,8,3,0,4,2] [14,13] [] t223456 = true := by
  decide +kernel
def t223455 : CertTree := (.conflictDup 1 4 6 9)
theorem t223455_ok : checkTreeNode 11 72 15 [1,9,7,5,0,8,3,14,4,2] [13] [] t223455 = true := by
  decide +kernel
def t223454 : CertTree := (.conflictDup 0 4 4 6)
theorem t223454_ok : checkTreeNode 11 72 15 [1,9,7,5,14,8,3,0,4,2] [13] [] t223454 = true := by
  decide +kernel
def t223453 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t223453_ok : checkTreeNode 11 72 15 [1,9,7,5,0,8,3,0,4,2] [14,13] [] t223453 = true := by
  decide +kernel
def t223452 : CertTree := (.conflictDup 1 3 7 10)
theorem t223452_ok : checkTreeNode 11 72 15 [1,7,13,5,10,9,3,14,4,2] [11] [] t223452 = true := by
  decide +kernel
def t223451 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223451_ok : checkTreeNode 11 72 15 [1,7,13,5,10,9,3,0,4,2] [14,11] [] t223451 = true := by
  decide +kernel
def t214485 : CertTree := (.conflictDup 3 6 6 9)
theorem t214485_ok : checkTreeNode 11 72 14 [1,9,0,5,7,8,3,13,4,2] [] [] t214485 = true := by
  decide +kernel
def t214484 : CertTree := (.conflictDup 2 4 4 7)
theorem t214484_ok : checkTreeNode 11 72 14 [1,9,13,5,7,8,3,0,4,2] [] [] t214484 = true := by
  decide +kernel
def t214483 : CertTree := (.branch false t223456 [(2,t223457),(7,t223458)])
theorem t214483_ok : checkTreeNode 11 72 14 [1,9,0,5,7,8,3,0,4,2] [13] [] t214483 = true := by
  dsimp only [t214483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223456_ok,t223457_ok,t223458_ok]
  decide +kernel
def t214482 : CertTree := (.conflictDup 0 3 7 9)
theorem t214482_ok : checkTreeNode 11 72 14 [1,9,7,5,0,8,3,13,4,2] [] [] t214482 = true := by
  decide +kernel
def t214481 : CertTree := (.conflictDup 1 4 4 6)
theorem t214481_ok : checkTreeNode 11 72 14 [1,9,7,5,13,8,3,0,4,2] [] [] t214481 = true := by
  decide +kernel
def t214480 : CertTree := (.branch false t223453 [(4,t223454),(7,t223455)])
theorem t214480_ok : checkTreeNode 11 72 14 [1,9,7,5,0,8,3,0,4,2] [13] [] t214480 = true := by
  dsimp only [t214480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223453_ok,t223454_ok,t223455_ok]
  decide +kernel
def t214479 : CertTree := (.conflictDup 4 6 7 10)
theorem t214479_ok : checkTreeNode 11 72 14 [1,7,0,5,10,9,3,13,4,2] [11] [] t214479 = true := by
  decide +kernel
def t214478 : CertTree := (.branch false t223451 [(7,t223452)])
theorem t214478_ok : checkTreeNode 11 72 14 [1,7,13,5,10,9,3,0,4,2] [11] [] t214478 = true := by
  dsimp only [t214478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223451_ok,t223452_ok]
  decide +kernel
def t214477 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214477_ok : checkTreeNode 11 72 14 [1,7,0,5,10,9,3,0,4,2] [13,11] [] t214477 = true := by
  decide +kernel
def t214476 : CertTree := (.conflictDup 1 3 7 9)
theorem t214476_ok : checkTreeNode 11 72 14 [1,7,10,5,0,9,3,13,4,2] [11] [] t214476 = true := by
  decide +kernel
def t214475 : CertTree := (.conflictDup 1 4 4 6)
theorem t214475_ok : checkTreeNode 11 72 14 [1,7,10,5,13,9,3,0,4,2] [11] [] t214475 = true := by
  decide +kernel
def t214474 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t214474_ok : checkTreeNode 11 72 14 [1,7,10,5,0,9,3,0,4,2] [13,11] [] t214474 = true := by
  decide +kernel
def t196277 : CertTree := (.conflictDup 3 5 7 10)
theorem t196277_ok : checkTreeNode 11 72 13 [1,8,0,5,12,7,3,11,4,2] [] [] t196277 = true := by
  decide +kernel
def t196276 : CertTree := (.conflictDup 2 4 7 10)
theorem t196276_ok : checkTreeNode 11 72 13 [1,8,12,5,0,7,3,11,4,2] [] [] t196276 = true := by
  decide +kernel
def t196275 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t196275_ok : checkTreeNode 11 72 13 [1,8,0,5,0,7,3,11,4,2] [12] [] t196275 = true := by
  decide +kernel
def t196274 : CertTree := (.conflictDup 4 6 7 10)
theorem t196274_ok : checkTreeNode 11 72 13 [1,8,0,5,11,7,3,12,4,2] [] [] t196274 = true := by
  decide +kernel
def t196273 : CertTree := (.conflictDup 0 3 4 7)
theorem t196273_ok : checkTreeNode 11 72 13 [1,8,12,5,11,7,3,0,4,2] [] [] t196273 = true := by
  decide +kernel
def t196272 : CertTree := (.dual 9 [(1,p 0x54a41c520c2c418820c2)] [])
theorem t196272_ok : checkTreeNode 11 72 13 [1,8,0,5,11,7,3,0,4,2] [12] [] t196272 = true := by
  decide +kernel
def t196271 : CertTree := (.conflictDup 2 4 7 9)
theorem t196271_ok : checkTreeNode 11 72 13 [1,8,11,5,0,7,3,12,4,2] [] [] t196271 = true := by
  decide +kernel
def t196270 : CertTree := (.conflictDup 1 3 4 6)
theorem t196270_ok : checkTreeNode 11 72 13 [1,8,11,5,12,7,3,0,4,2] [] [] t196270 = true := by
  decide +kernel
def t196269 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t196269_ok : checkTreeNode 11 72 13 [1,8,11,5,0,7,3,0,4,2] [12] [] t196269 = true := by
  decide +kernel
def t196268 : CertTree := (.branch false t214483 [(2,t214484),(7,t214485)])
theorem t196268_ok : checkTreeNode 11 72 13 [1,9,0,5,7,8,3,0,4,2] [] [] t196268 = true := by
  dsimp only [t196268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214483_ok,t214484_ok,t214485_ok]
  decide +kernel
def t196267 : CertTree := (.branch false t214480 [(4,t214481),(7,t214482)])
theorem t196267_ok : checkTreeNode 11 72 13 [1,9,7,5,0,8,3,0,4,2] [] [] t196267 = true := by
  dsimp only [t196267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214480_ok,t214481_ok,t214482_ok]
  decide +kernel
def t196266 : CertTree := (.branch false t214477 [(2,t214478),(7,t214479)])
theorem t196266_ok : checkTreeNode 11 72 13 [1,7,0,5,10,9,3,0,4,2] [11] [] t196266 = true := by
  dsimp only [t196266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214477_ok,t214478_ok,t214479_ok]
  decide +kernel
def t196265 : CertTree := (.branch false t214474 [(4,t214475),(7,t214476)])
theorem t196265_ok : checkTreeNode 11 72 13 [1,7,10,5,0,9,3,0,4,2] [11] [] t196265 = true := by
  dsimp only [t196265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214474_ok,t214475_ok,t214476_ok]
  decide +kernel
def t196264 : CertTree := (.conflictDup 4 6 6 9)
theorem t196264_ok : checkTreeNode 11 72 13 [1,7,0,5,9,10,3,12,4,2] [11] [] t196264 = true := by
  decide +kernel
def t196263 : CertTree := (.conflictDup 1 3 4 6)
theorem t196263_ok : checkTreeNode 11 72 13 [1,7,12,5,9,10,3,0,4,2] [11] [] t196263 = true := by
  decide +kernel
def t196262 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196262_ok : checkTreeNode 11 72 13 [1,7,0,5,9,10,3,0,4,2] [12,11] [] t196262 = true := by
  decide +kernel
def t196261 : CertTree := (.conflictDup 1 3 7 9)
theorem t196261_ok : checkTreeNode 11 72 13 [1,7,9,5,0,10,3,12,4,2] [11] [] t196261 = true := by
  decide +kernel
def t196260 : CertTree := (.conflictDup 0 4 4 6)
theorem t196260_ok : checkTreeNode 11 72 13 [1,7,9,5,12,10,3,0,4,2] [11] [] t196260 = true := by
  decide +kernel
def t196259 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t196259_ok : checkTreeNode 11 72 13 [1,7,9,5,0,10,3,0,4,2] [12,11] [] t196259 = true := by
  decide +kernel
def t167728 : CertTree := (.conflictDup 4 6 7 9)
theorem t167728_ok : checkTreeNode 11 72 12 [1,0,9,5,8,7,3,11,4,2] [] [] t167728 = true := by
  decide +kernel
def t167727 : CertTree := (.conflictDup 1 3 3 6)
theorem t167727_ok : checkTreeNode 11 72 12 [1,11,9,5,8,7,3,0,4,2] [] [] t167727 = true := by
  decide +kernel
def t167726 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t167726_ok : checkTreeNode 11 72 12 [1,0,9,5,8,7,3,0,4,2] [11] [] t167726 = true := by
  decide +kernel
def t167725 : CertTree := (.conflictDup 3 5 6 8)
theorem t167725_ok : checkTreeNode 11 72 12 [1,0,8,5,9,7,3,11,4,2] [] [] t167725 = true := by
  decide +kernel
def t167724 : CertTree := (.conflictDup 1 3 4 7)
theorem t167724_ok : checkTreeNode 11 72 12 [1,11,8,5,9,7,3,0,4,2] [] [] t167724 = true := by
  decide +kernel
def t167723 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t167723_ok : checkTreeNode 11 72 12 [1,0,8,5,9,7,3,0,4,2] [11] [] t167723 = true := by
  decide +kernel
def t167722 : CertTree := (.branch false t196275 [(2,t196276),(4,t196277)])
theorem t167722_ok : checkTreeNode 11 72 12 [1,8,0,5,0,7,3,11,4,2] [] [] t167722 = true := by
  dsimp only [t167722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196275_ok,t196276_ok,t196277_ok]
  decide +kernel
def t167721 : CertTree := (.branch false t196272 [(2,t196273),(7,t196274)])
theorem t167721_ok : checkTreeNode 11 72 12 [1,8,0,5,11,7,3,0,4,2] [] [] t167721 = true := by
  dsimp only [t167721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196272_ok,t196273_ok,t196274_ok]
  decide +kernel
def t167720 : CertTree := (.branch false t196269 [(4,t196270),(7,t196271)])
theorem t167720_ok : checkTreeNode 11 72 12 [1,8,11,5,0,7,3,0,4,2] [] [] t167720 = true := by
  dsimp only [t167720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196269_ok,t196270_ok,t196271_ok]
  decide +kernel
def t167719 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394824418820c2),(3,p 0x529418c6)] [])
theorem t167719_ok : checkTreeNode 11 72 12 [1,8,0,5,0,7,3,0,4,2] [11] [] t167719 = true := by
  decide +kernel
def t167718 : CertTree := (.advance 3 5 t196268)
theorem t167718_ok : checkTreeNode 11 72 12 [1,9,0,5,7,8,3,0,4,2] [] [] t167718 = true := by
  dsimp only [t167718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196268_ok]
  decide +kernel
def t167717 : CertTree := (.conflictDup 1 3 7 10)
theorem t167717_ok : checkTreeNode 11 72 12 [1,9,8,5,7,0,3,11,4,2] [] [] t167717 = true := by
  decide +kernel
def t167716 : CertTree := (.conflictDup 0 3 4 6)
theorem t167716_ok : checkTreeNode 11 72 12 [1,9,8,5,7,11,3,0,4,2] [] [] t167716 = true := by
  decide +kernel
def t167715 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167715_ok : checkTreeNode 11 72 12 [1,9,8,5,7,0,3,0,4,2] [11] [] t167715 = true := by
  decide +kernel
def t167714 : CertTree := (.conflictDup 5 7 7 9)
theorem t167714_ok : checkTreeNode 11 72 12 [1,8,0,5,7,11,3,10,4,2] [] [] t167714 = true := by
  decide +kernel
def t167713 : CertTree := (.conflictDup 2 4 7 10)
theorem t167713_ok : checkTreeNode 11 72 12 [1,8,11,5,7,0,3,10,4,2] [] [] t167713 = true := by
  decide +kernel
def t167712 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t167712_ok : checkTreeNode 11 72 12 [1,8,0,5,7,0,3,10,4,2] [11] [] t167712 = true := by
  decide +kernel
def t167711 : CertTree := (.conflictDup 4 6 7 10)
theorem t167711_ok : checkTreeNode 11 72 12 [1,8,0,5,7,10,3,11,4,2] [] [] t167711 = true := by
  decide +kernel
def t167710 : CertTree := (.conflictDup 0 3 4 7)
theorem t167710_ok : checkTreeNode 11 72 12 [1,8,11,5,7,10,3,0,4,2] [] [] t167710 = true := by
  decide +kernel
def t167709 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t167709_ok : checkTreeNode 11 72 12 [1,8,0,5,7,10,3,0,4,2] [11] [] t167709 = true := by
  decide +kernel
def t167708 : CertTree := (.conflictDup 2 4 7 9)
theorem t167708_ok : checkTreeNode 11 72 12 [1,8,10,5,7,0,3,11,4,2] [] [] t167708 = true := by
  decide +kernel
def t167707 : CertTree := (.conflictDup 1 3 4 6)
theorem t167707_ok : checkTreeNode 11 72 12 [1,8,10,5,7,11,3,0,4,2] [] [] t167707 = true := by
  decide +kernel
def t167706 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167706_ok : checkTreeNode 11 72 12 [1,8,10,5,7,0,3,0,4,2] [11] [] t167706 = true := by
  decide +kernel
def t167705 : CertTree := (.advance 2 4 t196267)
theorem t167705_ok : checkTreeNode 11 72 12 [1,9,7,5,0,8,3,0,4,2] [] [] t167705 = true := by
  dsimp only [t167705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196267_ok]
  decide +kernel
def t167704 : CertTree := (.conflictDup 0 3 7 10)
theorem t167704_ok : checkTreeNode 11 72 12 [1,9,7,5,8,0,3,11,4,2] [] [] t167704 = true := by
  decide +kernel
def t167703 : CertTree := (.conflictDup 0 4 4 7)
theorem t167703_ok : checkTreeNode 11 72 12 [1,9,7,5,8,11,3,0,4,2] [] [] t167703 = true := by
  decide +kernel
def t167702 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167702_ok : checkTreeNode 11 72 12 [1,9,7,5,8,0,3,0,4,2] [11] [] t167702 = true := by
  decide +kernel
def t167701 : CertTree := (.conflictDup 1 3 7 9)
theorem t167701_ok : checkTreeNode 11 72 12 [1,8,7,5,0,10,3,11,4,2] [] [] t167701 = true := by
  decide +kernel
def t167700 : CertTree := (.conflictDup 0 4 4 6)
theorem t167700_ok : checkTreeNode 11 72 12 [1,8,7,5,11,10,3,0,4,2] [] [] t167700 = true := by
  decide +kernel
def t167699 : CertTree := (.dual 7 [(1,p 0x54a41c420c3c72902946)] [])
theorem t167699_ok : checkTreeNode 11 72 12 [1,8,7,5,0,10,3,0,4,2] [11] [] t167699 = true := by
  decide +kernel
def t167698 : CertTree := (.conflictDup 3 5 7 10)
theorem t167698_ok : checkTreeNode 11 72 12 [1,7,0,5,11,9,3,10,4,2] [] [] t167698 = true := by
  decide +kernel
def t167697 : CertTree := (.conflictDup 2 4 7 10)
theorem t167697_ok : checkTreeNode 11 72 12 [1,7,11,5,0,9,3,10,4,2] [] [] t167697 = true := by
  decide +kernel
def t167696 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t167696_ok : checkTreeNode 11 72 12 [1,7,0,5,0,9,3,10,4,2] [11] [] t167696 = true := by
  decide +kernel
def t167695 : CertTree := (.conflictDup 3 5 7 9)
theorem t167695_ok : checkTreeNode 11 72 12 [1,7,0,5,10,9,3,11,4,2] [] [] t167695 = true := by
  decide +kernel
def t167694 : CertTree := (.conflictDup 0 3 4 6)
theorem t167694_ok : checkTreeNode 11 72 12 [1,7,11,5,10,9,3,0,4,2] [] [] t167694 = true := by
  decide +kernel
def t167693 : CertTree := (.advance 5 7 t196266)
theorem t167693_ok : checkTreeNode 11 72 12 [1,7,0,5,10,9,3,0,4,2] [11] [] t167693 = true := by
  dsimp only [t167693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196266_ok]
  decide +kernel
def t167692 : CertTree := (.conflictDup 1 3 7 10)
theorem t167692_ok : checkTreeNode 11 72 12 [1,7,10,5,0,9,3,11,4,2] [] [] t167692 = true := by
  decide +kernel
def t167691 : CertTree := (.conflictDup 0 4 4 7)
theorem t167691_ok : checkTreeNode 11 72 12 [1,7,10,5,11,9,3,0,4,2] [] [] t167691 = true := by
  decide +kernel
def t167690 : CertTree := (.advance 5 7 t196265)
theorem t167690_ok : checkTreeNode 11 72 12 [1,7,10,5,0,9,3,0,4,2] [11] [] t167690 = true := by
  dsimp only [t167690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196265_ok]
  decide +kernel
def t167689 : CertTree := (.conflictDup 3 5 6 8)
theorem t167689_ok : checkTreeNode 11 72 12 [1,7,0,5,9,10,3,11,4,2] [] [] t167689 = true := by
  decide +kernel
def t167688 : CertTree := (.conflictDup 0 3 4 6)
theorem t167688_ok : checkTreeNode 11 72 12 [1,7,11,5,9,10,3,0,4,2] [] [] t167688 = true := by
  decide +kernel
def t167687 : CertTree := (.branch false t196262 [(2,t196263),(7,t196264)])
theorem t167687_ok : checkTreeNode 11 72 12 [1,7,0,5,9,10,3,0,4,2] [11] [] t167687 = true := by
  dsimp only [t167687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196262_ok,t196263_ok,t196264_ok]
  decide +kernel
def t167686 : CertTree := (.conflictDup 1 3 7 10)
theorem t167686_ok : checkTreeNode 11 72 12 [1,7,10,5,9,0,3,11,4,2] [] [] t167686 = true := by
  decide +kernel
def t167685 : CertTree := (.conflictDup 3 5 5 7)
theorem t167685_ok : checkTreeNode 11 72 12 [1,7,10,5,9,11,3,0,4,2] [] [] t167685 = true := by
  decide +kernel
def t167684 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167684_ok : checkTreeNode 11 72 12 [1,7,10,5,9,0,3,0,4,2] [11] [] t167684 = true := by
  decide +kernel
def t167683 : CertTree := (.conflictDup 0 3 7 10)
theorem t167683_ok : checkTreeNode 11 72 12 [1,7,9,5,0,10,3,11,4,2] [] [] t167683 = true := by
  decide +kernel
def t167682 : CertTree := (.conflictDup 1 4 4 6)
theorem t167682_ok : checkTreeNode 11 72 12 [1,7,9,5,11,10,3,0,4,2] [] [] t167682 = true := by
  decide +kernel
def t167681 : CertTree := (.branch false t196259 [(4,t196260),(7,t196261)])
theorem t167681_ok : checkTreeNode 11 72 12 [1,7,9,5,0,10,3,0,4,2] [11] [] t167681 = true := by
  dsimp only [t167681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196259_ok,t196260_ok,t196261_ok]
  decide +kernel
def t167680 : CertTree := (.conflictDup 0 3 7 10)
theorem t167680_ok : checkTreeNode 11 72 12 [1,7,9,5,10,0,3,11,4,2] [] [] t167680 = true := by
  decide +kernel
def t167679 : CertTree := (.conflictDup 2 4 5 7)
theorem t167679_ok : checkTreeNode 11 72 12 [1,7,9,5,10,11,3,0,4,2] [] [] t167679 = true := by
  decide +kernel
def t167678 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167678_ok : checkTreeNode 11 72 12 [1,7,9,5,10,0,3,0,4,2] [11] [] t167678 = true := by
  decide +kernel
def t131151 : CertTree := (.branch false t167726 [(1,t167727),(7,t167728)])
theorem t131151_ok : checkTreeNode 11 72 11 [1,0,9,5,8,7,3,0,4,2] [] [] t131151 = true := by
  dsimp only [t131151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167726_ok,t167727_ok,t167728_ok]
  decide +kernel
def t131150 : CertTree := (.branch false t167723 [(1,t167724),(7,t167725)])
theorem t131150_ok : checkTreeNode 11 72 11 [1,0,8,5,9,7,3,0,4,2] [] [] t131150 = true := by
  dsimp only [t131150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167723_ok,t167724_ok,t167725_ok]
  decide +kernel
def t131149 : CertTree := (.branch false t167719 [(2,t167720),(4,t167721),(7,t167722)])
theorem t131149_ok : checkTreeNode 11 72 11 [1,8,0,5,0,7,3,0,4,2] [] [] t131149 = true := by
  dsimp only [t131149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167719_ok,t167720_ok,t167721_ok,t167722_ok]
  decide +kernel
def t131148 : CertTree := (.conflictDup 2 4 7 9)
theorem t131148_ok : checkTreeNode 11 72 11 [1,0,9,5,7,8,3,10,4,2] [] [] t131148 = true := by
  decide +kernel
def t131147 : CertTree := (.conflictDup 0 2 5 7)
theorem t131147_ok : checkTreeNode 11 72 11 [1,10,9,5,7,8,3,0,4,2] [] [] t131147 = true := by
  decide +kernel
def t131146 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t131146_ok : checkTreeNode 11 72 11 [1,0,9,5,7,8,3,0,4,2] [10] [] t131146 = true := by
  decide +kernel
def t131145 : CertTree := (.advance 5 7 t167718)
theorem t131145_ok : checkTreeNode 11 72 11 [1,9,0,5,7,8,3,0,4,2] [] [] t131145 = true := by
  dsimp only [t131145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167718_ok]
  decide +kernel
def t131144 : CertTree := (.branch false t167715 [(5,t167716),(7,t167717)])
theorem t131144_ok : checkTreeNode 11 72 11 [1,9,8,5,7,0,3,0,4,2] [] [] t131144 = true := by
  dsimp only [t131144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167715_ok,t167716_ok,t167717_ok]
  decide +kernel
def t131143 : CertTree := (.branch false t167712 [(2,t167713),(5,t167714)])
theorem t131143_ok : checkTreeNode 11 72 11 [1,8,0,5,7,0,3,10,4,2] [] [] t131143 = true := by
  dsimp only [t131143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167712_ok,t167713_ok,t167714_ok]
  decide +kernel
def t131142 : CertTree := (.branch false t167709 [(2,t167710),(7,t167711)])
theorem t131142_ok : checkTreeNode 11 72 11 [1,8,0,5,7,10,3,0,4,2] [] [] t131142 = true := by
  dsimp only [t131142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167709_ok,t167710_ok,t167711_ok]
  decide +kernel
def t131141 : CertTree := (.branch false t167706 [(5,t167707),(7,t167708)])
theorem t131141_ok : checkTreeNode 11 72 11 [1,8,10,5,7,0,3,0,4,2] [] [] t131141 = true := by
  dsimp only [t131141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167706_ok,t167707_ok,t167708_ok]
  decide +kernel
def t131140 : CertTree := (.dual 10003 [(714,p 0x2a520e4c731439882c418820c2),(715,p 0x2a520e3c731439882c418820c2)] [])
theorem t131140_ok : checkTreeNode 11 72 11 [1,8,0,5,7,0,3,0,4,2] [10] [] t131140 = true := by
  decide +kernel
def t131139 : CertTree := (.conflictDup 3 5 7 9)
theorem t131139_ok : checkTreeNode 11 72 11 [1,0,7,5,9,8,3,10,4,2] [] [] t131139 = true := by
  decide +kernel
def t131138 : CertTree := (.conflictDup 0 2 5 7)
theorem t131138_ok : checkTreeNode 11 72 11 [1,10,7,5,9,8,3,0,4,2] [] [] t131138 = true := by
  decide +kernel
def t131137 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t131137_ok : checkTreeNode 11 72 11 [1,0,7,5,9,8,3,0,4,2] [10] [] t131137 = true := by
  decide +kernel
def t131136 : CertTree := (.advance 5 7 t167705)
theorem t131136_ok : checkTreeNode 11 72 11 [1,9,7,5,0,8,3,0,4,2] [] [] t131136 = true := by
  dsimp only [t131136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167705_ok]
  decide +kernel
def t131135 : CertTree := (.branch false t167702 [(5,t167703),(7,t167704)])
theorem t131135_ok : checkTreeNode 11 72 11 [1,9,7,5,8,0,3,0,4,2] [] [] t131135 = true := by
  dsimp only [t131135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167702_ok,t167703_ok,t167704_ok]
  decide +kernel
def t131134 : CertTree := (.conflictDup 0 3 7 10)
theorem t131134_ok : checkTreeNode 11 72 11 [1,8,7,5,0,0,3,10,4,2] [] [] t131134 = true := by
  decide +kernel
def t131133 : CertTree := (.branch false t167699 [(4,t167700),(7,t167701)])
theorem t131133_ok : checkTreeNode 11 72 11 [1,8,7,5,0,10,3,0,4,2] [] [] t131133 = true := by
  dsimp only [t131133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167699_ok,t167700_ok,t167701_ok]
  decide +kernel
def t131132 : CertTree := (.conflictDup 1 3 3 5)
theorem t131132_ok : checkTreeNode 11 72 11 [1,8,7,5,10,0,3,0,4,2] [] [] t131132 = true := by
  decide +kernel
def t131131 : CertTree := (.dual 10003 [(1429,p 0xa9483913c62902946),(1428,p 0x1a294a)] [])
theorem t131131_ok : checkTreeNode 11 72 11 [1,8,7,5,0,0,3,0,4,2] [10] [] t131131 = true := by
  decide +kernel
def t131130 : CertTree := (.conflictDup 5 7 7 9)
theorem t131130_ok : checkTreeNode 11 72 11 [1,7,0,5,0,10,3,9,4,2] [] [] t131130 = true := by
  decide +kernel
def t131129 : CertTree := (.conflictDup 3 5 7 10)
theorem t131129_ok : checkTreeNode 11 72 11 [1,7,0,5,10,0,3,9,4,2] [] [] t131129 = true := by
  decide +kernel
def t131128 : CertTree := (.conflictDup 2 4 7 10)
theorem t131128_ok : checkTreeNode 11 72 11 [1,7,10,5,0,0,3,9,4,2] [] [] t131128 = true := by
  decide +kernel
def t131127 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t131127_ok : checkTreeNode 11 72 11 [1,7,0,5,0,0,3,9,4,2] [10] [] t131127 = true := by
  decide +kernel
def t131126 : CertTree := (.branch false t167696 [(2,t167697),(4,t167698)])
theorem t131126_ok : checkTreeNode 11 72 11 [1,7,0,5,0,9,3,10,4,2] [] [] t131126 = true := by
  dsimp only [t131126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167696_ok,t167697_ok,t167698_ok]
  decide +kernel
def t131125 : CertTree := (.branch false t167693 [(2,t167694),(7,t167695)])
theorem t131125_ok : checkTreeNode 11 72 11 [1,7,0,5,10,9,3,0,4,2] [] [] t131125 = true := by
  dsimp only [t131125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167693_ok,t167694_ok,t167695_ok]
  decide +kernel
def t131124 : CertTree := (.branch false t167690 [(4,t167691),(7,t167692)])
theorem t131124_ok : checkTreeNode 11 72 11 [1,7,10,5,0,9,3,0,4,2] [] [] t131124 = true := by
  dsimp only [t131124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167690_ok,t167691_ok,t167692_ok]
  decide +kernel
def t131123 : CertTree := (.dual 8 [(1,p 0x2a520e25061e39482c418820c2),(1,p 0x529418c6)] [])
theorem t131123_ok : checkTreeNode 11 72 11 [1,7,0,5,0,9,3,0,4,2] [10] [] t131123 = true := by
  decide +kernel
def t131122 : CertTree := (.conflictDup 3 5 7 9)
theorem t131122_ok : checkTreeNode 11 72 11 [1,7,0,5,9,0,3,10,4,2] [] [] t131122 = true := by
  decide +kernel
def t131121 : CertTree := (.branch false t167687 [(2,t167688),(7,t167689)])
theorem t131121_ok : checkTreeNode 11 72 11 [1,7,0,5,9,10,3,0,4,2] [] [] t131121 = true := by
  dsimp only [t131121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167687_ok,t167688_ok,t167689_ok]
  decide +kernel
def t131120 : CertTree := (.branch false t167684 [(5,t167685),(7,t167686)])
theorem t131120_ok : checkTreeNode 11 72 11 [1,7,10,5,9,0,3,0,4,2] [] [] t131120 = true := by
  dsimp only [t131120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167684_ok,t167685_ok,t167686_ok]
  decide +kernel
def t131119 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t131119_ok : checkTreeNode 11 72 11 [1,7,0,5,9,0,3,0,4,2] [10] [] t131119 = true := by
  decide +kernel
def t131118 : CertTree := (.conflictDup 1 3 7 10)
theorem t131118_ok : checkTreeNode 11 72 11 [1,7,9,5,0,0,3,10,4,2] [] [] t131118 = true := by
  decide +kernel
def t131117 : CertTree := (.branch false t167681 [(4,t167682),(7,t167683)])
theorem t131117_ok : checkTreeNode 11 72 11 [1,7,9,5,0,10,3,0,4,2] [] [] t131117 = true := by
  dsimp only [t131117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167681_ok,t167682_ok,t167683_ok]
  decide +kernel
def t131116 : CertTree := (.branch false t167678 [(5,t167679),(7,t167680)])
theorem t131116_ok : checkTreeNode 11 72 11 [1,7,9,5,10,0,3,0,4,2] [] [] t131116 = true := by
  dsimp only [t131116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167678_ok,t167679_ok,t167680_ok]
  decide +kernel
def t131115 : CertTree := (.dual 10003 [(1429,p 0xa9483913c62902946),(1428,p 0x1a294a)] [])
theorem t131115_ok : checkTreeNode 11 72 11 [1,7,9,5,0,0,3,0,4,2] [10] [] t131115 = true := by
  decide +kernel
def t91438 : CertTree := (.conflictDup 4 6 7 10)
theorem t91438_ok : checkTreeNode 11 72 10 [1,0,0,5,8,7,3,9,4,2] [] [] t91438 = true := by
  decide +kernel
def t91437 : CertTree := (.advance 5 7 t131151)
theorem t91437_ok : checkTreeNode 11 72 10 [1,0,9,5,8,7,3,0,4,2] [] [] t91437 = true := by
  dsimp only [t91437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131151_ok]
  decide +kernel
def t91436 : CertTree := (.conflictDup 0 2 5 7)
theorem t91436_ok : checkTreeNode 11 72 10 [1,9,0,5,8,7,3,0,4,2] [] [] t91436 = true := by
  decide +kernel
def t91435 : CertTree := (.dual 10002 [(833,p 0x54a41c5922082),(834,p 0x54a41c58e1882),(833,p 0xa1082)] [])
theorem t91435_ok : checkTreeNode 11 72 10 [1,0,0,5,8,7,3,0,4,2] [9] [] t91435 = true := by
  decide +kernel
def t91434 : CertTree := (.conflictDup 2 4 7 9)
theorem t91434_ok : checkTreeNode 11 72 10 [1,0,8,5,0,7,3,9,4,2] [] [] t91434 = true := by
  decide +kernel
def t91433 : CertTree := (.advance 5 7 t131150)
theorem t91433_ok : checkTreeNode 11 72 10 [1,0,8,5,9,7,3,0,4,2] [] [] t91433 = true := by
  dsimp only [t91433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131150_ok]
  decide +kernel
def t91432 : CertTree := (.conflictDup 0 2 5 7)
theorem t91432_ok : checkTreeNode 11 72 10 [1,9,8,5,0,7,3,0,4,2] [] [] t91432 = true := by
  decide +kernel
def t91431 : CertTree := (.dual 10 [(1,p 0x2a520e290622394818a3122082),(1,p 0x14a50a1082)] [])
theorem t91431_ok : checkTreeNode 11 72 10 [1,0,8,5,0,7,3,0,4,2] [9] [] t91431 = true := by
  decide +kernel
def t91430 : CertTree := (.advance 5 7 t131149)
theorem t91430_ok : checkTreeNode 11 72 10 [1,8,0,5,0,7,3,0,4,2] [] [] t91430 = true := by
  dsimp only [t91430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131149_ok]
  decide +kernel
def t91429 : CertTree := (.conflictDup 4 6 7 10)
theorem t91429_ok : checkTreeNode 11 72 10 [1,0,0,5,7,8,3,9,4,2] [] [] t91429 = true := by
  decide +kernel
def t91428 : CertTree := (.branch false t131146 [(1,t131147),(7,t131148)])
theorem t91428_ok : checkTreeNode 11 72 10 [1,0,9,5,7,8,3,0,4,2] [] [] t91428 = true := by
  dsimp only [t91428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131146_ok,t131147_ok,t131148_ok]
  decide +kernel
def t91427 : CertTree := (.advance 0 2 t131145)
theorem t91427_ok : checkTreeNode 11 72 10 [1,9,0,5,7,8,3,0,4,2] [] [] t91427 = true := by
  dsimp only [t91427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131145_ok]
  decide +kernel
def t91426 : CertTree := (.dual 10002 [(833,p 0x54a41c5922082),(834,p 0x54a41c58e1882),(833,p 0xa1082)] [])
theorem t91426_ok : checkTreeNode 11 72 10 [1,0,0,5,7,8,3,0,4,2] [9] [] t91426 = true := by
  decide +kernel
def t91425 : CertTree := (.conflictDup 2 4 7 9)
theorem t91425_ok : checkTreeNode 11 72 10 [1,0,8,5,7,0,3,9,4,2] [] [] t91425 = true := by
  decide +kernel
def t91424 : CertTree := (.conflictDup 3 5 5 7)
theorem t91424_ok : checkTreeNode 11 72 10 [1,0,8,5,7,9,3,0,4,2] [] [] t91424 = true := by
  decide +kernel
def t91423 : CertTree := (.advance 0 2 t131144)
theorem t91423_ok : checkTreeNode 11 72 10 [1,9,8,5,7,0,3,0,4,2] [] [] t91423 = true := by
  dsimp only [t91423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131144_ok]
  decide +kernel
def t91422 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t91422_ok : checkTreeNode 11 72 10 [1,0,8,5,7,0,3,0,4,2] [9] [] t91422 = true := by
  decide +kernel
def t91421 : CertTree := (.branch false t131140 [(2,t131141),(5,t131142),(7,t131143)])
theorem t91421_ok : checkTreeNode 11 72 10 [1,8,0,5,7,0,3,0,4,2] [] [] t91421 = true := by
  dsimp only [t91421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131140_ok,t131141_ok,t131142_ok,t131143_ok]
  decide +kernel
def t91420 : CertTree := (.conflictDup 2 4 6 8)
theorem t91420_ok : checkTreeNode 11 72 10 [1,0,7,5,0,8,3,9,4,2] [] [] t91420 = true := by
  decide +kernel
def t91419 : CertTree := (.branch false t131137 [(1,t131138),(7,t131139)])
theorem t91419_ok : checkTreeNode 11 72 10 [1,0,7,5,9,8,3,0,4,2] [] [] t91419 = true := by
  dsimp only [t91419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131137_ok,t131138_ok,t131139_ok]
  decide +kernel
def t91418 : CertTree := (.advance 0 2 t131136)
theorem t91418_ok : checkTreeNode 11 72 10 [1,9,7,5,0,8,3,0,4,2] [] [] t91418 = true := by
  dsimp only [t91418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131136_ok]
  decide +kernel
def t91417 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t91417_ok : checkTreeNode 11 72 10 [1,0,7,5,0,8,3,0,4,2] [9] [] t91417 = true := by
  decide +kernel
def t91416 : CertTree := (.conflictDup 3 5 7 9)
theorem t91416_ok : checkTreeNode 11 72 10 [1,0,7,5,8,0,3,9,4,2] [] [] t91416 = true := by
  decide +kernel
def t91415 : CertTree := (.conflictDup 2 4 5 7)
theorem t91415_ok : checkTreeNode 11 72 10 [1,0,7,5,8,9,3,0,4,2] [] [] t91415 = true := by
  decide +kernel
def t91414 : CertTree := (.advance 0 2 t131135)
theorem t91414_ok : checkTreeNode 11 72 10 [1,9,7,5,8,0,3,0,4,2] [] [] t91414 = true := by
  dsimp only [t91414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131135_ok]
  decide +kernel
def t91413 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t91413_ok : checkTreeNode 11 72 10 [1,0,7,5,8,0,3,0,4,2] [9] [] t91413 = true := by
  decide +kernel
def t91412 : CertTree := (.branch false t131131 [(4,t131132),(5,t131133),(7,t131134)])
theorem t91412_ok : checkTreeNode 11 72 10 [1,8,7,5,0,0,3,0,4,2] [] [] t91412 = true := by
  dsimp only [t91412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131131_ok,t131132_ok,t131133_ok,t131134_ok]
  decide +kernel
def t91411 : CertTree := (.branch false t131127 [(2,t131128),(4,t131129),(5,t131130)])
theorem t91411_ok : checkTreeNode 11 72 10 [1,7,0,5,0,0,3,9,4,2] [] [] t91411 = true := by
  dsimp only [t91411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131127_ok,t131128_ok,t131129_ok,t131130_ok]
  decide +kernel
def t91410 : CertTree := (.branch false t131123 [(2,t131124),(4,t131125),(7,t131126)])
theorem t91410_ok : checkTreeNode 11 72 10 [1,7,0,5,0,9,3,0,4,2] [] [] t91410 = true := by
  dsimp only [t91410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131123_ok,t131124_ok,t131125_ok,t131126_ok]
  decide +kernel
def t91409 : CertTree := (.branch false t131119 [(2,t131120),(5,t131121),(7,t131122)])
theorem t91409_ok : checkTreeNode 11 72 10 [1,7,0,5,9,0,3,0,4,2] [] [] t91409 = true := by
  dsimp only [t91409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131119_ok,t131120_ok,t131121_ok,t131122_ok]
  decide +kernel
def t91408 : CertTree := (.branch false t131115 [(4,t131116),(5,t131117),(7,t131118)])
theorem t91408_ok : checkTreeNode 11 72 10 [1,7,9,5,0,0,3,0,4,2] [] [] t91408 = true := by
  dsimp only [t91408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131115_ok,t131116_ok,t131117_ok,t131118_ok]
  decide +kernel
def t91407 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t91407_ok : checkTreeNode 11 72 10 [1,7,0,5,0,0,3,0,4,2] [9] [] t91407 = true := by
  decide +kernel
def t55215 : CertTree := (.dual 16 [(1,p 0x3c72904922082),(1,p 0x3c62904922082),(1,p 0x3c629048e1882)] [])
theorem t55215_ok : checkTreeNode 11 72 9 [1,0,0,5,0,7,3,8,4,2] [] [] t55215 = true := by
  decide +kernel
def t55214 : CertTree := (.branch false t91435 [(1,t91436),(2,t91437),(7,t91438)])
theorem t55214_ok : checkTreeNode 11 72 9 [1,0,0,5,8,7,3,0,4,2] [] [] t55214 = true := by
  dsimp only [t55214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91435_ok,t91436_ok,t91437_ok,t91438_ok]
  decide +kernel
def t55213 : CertTree := (.branch false t91431 [(1,t91432),(4,t91433),(7,t91434)])
theorem t55213_ok : checkTreeNode 11 72 9 [1,0,8,5,0,7,3,0,4,2] [] [] t55213 = true := by
  dsimp only [t55213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91431_ok,t91432_ok,t91433_ok,t91434_ok]
  decide +kernel
def t55212 : CertTree := (.advance 0 2 t91430)
theorem t55212_ok : checkTreeNode 11 72 9 [1,8,0,5,0,7,3,0,4,2] [] [] t55212 = true := by
  dsimp only [t55212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91430_ok]
  decide +kernel
def t55211 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t55211_ok : checkTreeNode 11 72 9 [1,0,0,5,0,7,3,0,4,2] [8] [] t55211 = true := by
  decide +kernel
def t55210 : CertTree := (.conflictDup 3 5 7 9)
theorem t55210_ok : checkTreeNode 11 72 9 [1,0,0,5,7,0,3,8,4,2] [] [] t55210 = true := by
  decide +kernel
def t55209 : CertTree := (.branch false t91426 [(1,t91427),(2,t91428),(7,t91429)])
theorem t55209_ok : checkTreeNode 11 72 9 [1,0,0,5,7,8,3,0,4,2] [] [] t55209 = true := by
  dsimp only [t55209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91426_ok,t91427_ok,t91428_ok,t91429_ok]
  decide +kernel
def t55208 : CertTree := (.branch false t91422 [(1,t91423),(5,t91424),(7,t91425)])
theorem t55208_ok : checkTreeNode 11 72 9 [1,0,8,5,7,0,3,0,4,2] [] [] t55208 = true := by
  dsimp only [t55208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91422_ok,t91423_ok,t91424_ok,t91425_ok]
  decide +kernel
def t55207 : CertTree := (.advance 0 2 t91421)
theorem t55207_ok : checkTreeNode 11 72 9 [1,8,0,5,7,0,3,0,4,2] [] [] t55207 = true := by
  dsimp only [t55207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91421_ok]
  decide +kernel
def t55206 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t55206_ok : checkTreeNode 11 72 9 [1,0,0,5,7,0,3,0,4,2] [8] [] t55206 = true := by
  decide +kernel
def t55205 : CertTree := (.conflictDup 2 4 7 9)
theorem t55205_ok : checkTreeNode 11 72 9 [1,0,7,5,0,0,3,8,4,2] [] [] t55205 = true := by
  decide +kernel
def t55204 : CertTree := (.branch false t91417 [(1,t91418),(4,t91419),(7,t91420)])
theorem t55204_ok : checkTreeNode 11 72 9 [1,0,7,5,0,8,3,0,4,2] [] [] t55204 = true := by
  dsimp only [t55204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91417_ok,t91418_ok,t91419_ok,t91420_ok]
  decide +kernel
def t55203 : CertTree := (.branch false t91413 [(1,t91414),(5,t91415),(7,t91416)])
theorem t55203_ok : checkTreeNode 11 72 9 [1,0,7,5,8,0,3,0,4,2] [] [] t55203 = true := by
  dsimp only [t55203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91413_ok,t91414_ok,t91415_ok,t91416_ok]
  decide +kernel
def t55202 : CertTree := (.advance 0 2 t91412)
theorem t55202_ok : checkTreeNode 11 72 9 [1,8,7,5,0,0,3,0,4,2] [] [] t55202 = true := by
  dsimp only [t55202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91412_ok]
  decide +kernel
def t55201 : CertTree := (.dual 9999 [(667,p 0x54a41c99e394814a3162082),(666,p 0x54a41c89e394814a3122082),(1334,p 0x1084)] [])
theorem t55201_ok : checkTreeNode 11 72 9 [1,0,7,5,0,0,3,0,4,2] [8] [] t55201 = true := by
  decide +kernel
def t55200 : CertTree := (.branch false t91407 [(2,t91408),(4,t91409),(5,t91410),(7,t91411)])
theorem t55200_ok : checkTreeNode 11 72 9 [1,7,0,5,0,0,3,0,4,2] [] [] t55200 = true := by
  dsimp only [t55200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91407_ok,t91408_ok,t91409_ok,t91410_ok,t91411_ok]
  decide +kernel
def t28469 : CertTree := (.dual 10000 [(833,p 0x1134629048a1082),(1667,p 0xf2c529048a1082),(833,p 0xd2c529048a1082),(1667,p 0x34529448a1082)] [])
theorem t28469_ok : checkTreeNode 11 72 8 [1,0,0,5,0,0,3,7,4,2] [] [] t28469 = true := by
  decide +kernel
def t28468 : CertTree := (.branch false t55211 [(1,t55212),(2,t55213),(4,t55214),(7,t55215)])
theorem t28468_ok : checkTreeNode 11 72 8 [1,0,0,5,0,7,3,0,4,2] [] [] t28468 = true := by
  dsimp only [t28468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55211_ok,t55212_ok,t55213_ok,t55214_ok,t55215_ok]
  decide +kernel
def t28467 : CertTree := (.branch false t55206 [(1,t55207),(2,t55208),(5,t55209),(7,t55210)])
theorem t28467_ok : checkTreeNode 11 72 8 [1,0,0,5,7,0,3,0,4,2] [] [] t28467 = true := by
  dsimp only [t28467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55206_ok,t55207_ok,t55208_ok,t55209_ok,t55210_ok]
  decide +kernel
def t28466 : CertTree := (.branch false t55201 [(1,t55202),(4,t55203),(5,t55204),(7,t55205)])
theorem t28466_ok : checkTreeNode 11 72 8 [1,0,7,5,0,0,3,0,4,2] [] [] t28466 = true := by
  dsimp only [t28466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55201_ok,t55202_ok,t55203_ok,t55204_ok,t55205_ok]
  decide +kernel
def t28465 : CertTree := (.advance 0 2 t55200)
theorem t28465_ok : checkTreeNode 11 72 8 [1,7,0,5,0,0,3,0,4,2] [] [] t28465 = true := by
  dsimp only [t28465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55200_ok]
  decide +kernel
def t28464 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t28464_ok : checkTreeNode 11 72 8 [1,0,0,5,0,0,3,0,4,2] [7] [] t28464 = true := by
  decide +kernel
def t11883 : CertTree := (.branch false t28464 [(1,t28465),(2,t28466),(4,t28467),(5,t28468),(7,t28469)])
theorem t11883_ok : checkTreeNode 11 72 7 [1,0,0,5,0,0,3,0,4,2] [] [] t11883 = true := by
  dsimp only [t11883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28464_ok,t28465_ok,t28466_ok,t28467_ok,t28468_ok,t28469_ok]
  decide +kernel
def t3749 : CertTree := (.advance 8 10 t11883)
theorem t3749_ok : checkTreeNode 11 72 6 [1,0,0,5,0,0,3,0,4,2] [] [] t3749 = true := by
  dsimp only [t3749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11883_ok]
  decide +kernel
end Pure11L72
