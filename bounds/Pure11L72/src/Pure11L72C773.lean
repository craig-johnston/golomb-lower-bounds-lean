import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229327 : CertTree := (.conflictDup 1 4 7 10)
theorem t229327_ok : checkTreeNode 11 72 17 [1,7,4,10,13,6,9,16,3,2] [] [] t229327 = true := by
  decide +kernel
def t229326 : CertTree := (.dual 1 [] [])
theorem t229326_ok : checkTreeNode 11 72 17 [1,7,4,10,13,6,9,0,3,2] [16] [] t229326 = true := by
  decide +kernel
def t227324 : CertTree := (.branch false t229326 [(7,t229327)])
theorem t227324_ok : checkTreeNode 11 72 16 [1,7,4,10,13,6,9,0,3,2] [] [] t227324 = true := by
  dsimp only [t227324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229326_ok,t229327_ok]
  decide +kernel
def t227323 : CertTree := (.conflictDup 3 5 6 8)
theorem t227323_ok : checkTreeNode 11 72 16 [1,7,4,9,15,6,10,14,3,2] [] [] t227323 = true := by
  decide +kernel
def t227322 : CertTree := (.dual 1 [] [])
theorem t227322_ok : checkTreeNode 11 72 16 [1,7,4,9,0,6,10,14,3,2] [15] [] t227322 = true := by
  decide +kernel
def t227321 : CertTree := (.conflictDup 3 5 7 10)
theorem t227321_ok : checkTreeNode 11 72 16 [1,8,4,14,6,10,7,15,3,2] [11] [] t227321 = true := by
  decide +kernel
def t227320 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227320_ok : checkTreeNode 11 72 16 [1,8,4,14,6,10,7,0,3,2] [15,11] [] t227320 = true := by
  decide +kernel
def t227319 : CertTree := (.conflictDup 2 5 7 10)
theorem t227319_ok : checkTreeNode 11 72 16 [1,8,4,10,6,11,7,15,3,2] [] [] t227319 = true := by
  decide +kernel
def t227318 : CertTree := (.dual 6 [(1,p 0x2a520e)] [])
theorem t227318_ok : checkTreeNode 11 72 16 [1,8,4,10,6,11,7,0,3,2] [15] [] t227318 = true := by
  decide +kernel
def t223633 : CertTree := (.conflictDup 1 4 7 10)
theorem t223633_ok : checkTreeNode 11 72 15 [1,8,4,7,0,6,10,14,3,2] [] [] t223633 = true := by
  decide +kernel
def t223632 : CertTree := (.conflictDup 0 4 4 6)
theorem t223632_ok : checkTreeNode 11 72 15 [1,8,4,7,14,6,10,0,3,2] [] [] t223632 = true := by
  decide +kernel
def t223631 : CertTree := (.dual 2 [(1,p 0x9420294a)] [])
theorem t223631_ok : checkTreeNode 11 72 15 [1,8,4,7,0,6,10,0,3,2] [14] [] t223631 = true := by
  decide +kernel
def t223630 : CertTree := (.advance 5 7 t227324)
theorem t223630_ok : checkTreeNode 11 72 15 [1,7,4,10,13,6,9,0,3,2] [] [] t223630 = true := by
  dsimp only [t223630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227324_ok]
  decide +kernel
def t223629 : CertTree := (.branch false t227322 [(4,t227323)])
theorem t223629_ok : checkTreeNode 11 72 15 [1,7,4,9,0,6,10,14,3,2] [] [] t223629 = true := by
  dsimp only [t223629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227322_ok,t227323_ok]
  decide +kernel
def t223628 : CertTree := (.conflictDup 1 4 4 6)
theorem t223628_ok : checkTreeNode 11 72 15 [1,7,4,9,14,6,10,0,3,2] [] [] t223628 = true := by
  decide +kernel
def t223627 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t223627_ok : checkTreeNode 11 72 15 [1,7,4,9,0,6,10,0,3,2] [14] [] t223627 = true := by
  decide +kernel
def t223626 : CertTree := (.conflictDup 3 5 7 10)
theorem t223626_ok : checkTreeNode 11 72 15 [1,7,4,9,10,6,0,14,3,2] [] [] t223626 = true := by
  decide +kernel
def t223625 : CertTree := (.conflictDup 1 4 5 7)
theorem t223625_ok : checkTreeNode 11 72 15 [1,7,4,9,10,6,14,0,3,2] [] [] t223625 = true := by
  decide +kernel
def t223624 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t223624_ok : checkTreeNode 11 72 15 [1,7,4,9,10,6,0,0,3,2] [14] [] t223624 = true := by
  decide +kernel
def t223623 : CertTree := (.conflictDup 5 7 7 9)
theorem t223623_ok : checkTreeNode 11 72 15 [1,8,4,0,6,10,7,14,3,2] [11] [] t223623 = true := by
  decide +kernel
def t223622 : CertTree := (.branch false t227320 [(7,t227321)])
theorem t223622_ok : checkTreeNode 11 72 15 [1,8,4,14,6,10,7,0,3,2] [11] [] t223622 = true := by
  dsimp only [t223622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227320_ok,t227321_ok]
  decide +kernel
def t223621 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t223621_ok : checkTreeNode 11 72 15 [1,8,4,0,6,10,7,0,3,2] [14,11] [] t223621 = true := by
  decide +kernel
def t223620 : CertTree := (.branch false t227318 [(7,t227319)])
theorem t223620_ok : checkTreeNode 11 72 15 [1,8,4,10,6,11,7,0,3,2] [] [] t223620 = true := by
  dsimp only [t223620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227318_ok,t227319_ok]
  decide +kernel
def t223619 : CertTree := (.conflictDup 4 6 7 9)
theorem t223619_ok : checkTreeNode 11 72 15 [1,8,4,0,6,11,7,14,3,2] [10] [] t223619 = true := by
  decide +kernel
def t223618 : CertTree := (.conflictDup 2 4 5 7)
theorem t223618_ok : checkTreeNode 11 72 15 [1,8,4,14,6,11,7,0,3,2] [10] [] t223618 = true := by
  decide +kernel
def t223617 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t223617_ok : checkTreeNode 11 72 15 [1,8,4,0,6,11,7,0,3,2] [14,10] [] t223617 = true := by
  decide +kernel
def t223616 : CertTree := (.conflictDup 5 7 7 10)
theorem t223616_ok : checkTreeNode 11 72 15 [1,7,4,0,6,10,9,14,3,2] [13] [] t223616 = true := by
  decide +kernel
def t223615 : CertTree := (.conflictDup 1 4 4 7)
theorem t223615_ok : checkTreeNode 11 72 15 [1,7,4,14,6,10,9,0,3,2] [13] [] t223615 = true := by
  decide +kernel
def t223614 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t223614_ok : checkTreeNode 11 72 15 [1,7,4,0,6,10,9,0,3,2] [14,13] [] t223614 = true := by
  decide +kernel
def t223613 : CertTree := (.conflictDup 2 4 7 10)
theorem t223613_ok : checkTreeNode 11 72 15 [1,7,4,14,6,9,10,13,3,2] [] [] t223613 = true := by
  decide +kernel
def t223612 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t223612_ok : checkTreeNode 11 72 15 [1,7,4,0,6,9,10,13,3,2] [14] [] t223612 = true := by
  decide +kernel
def t214776 : CertTree := (.branch false t223631 [(4,t223632),(7,t223633)])
theorem t214776_ok : checkTreeNode 11 72 14 [1,8,4,7,0,6,10,0,3,2] [] [] t214776 = true := by
  dsimp only [t214776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223631_ok,t223632_ok,t223633_ok]
  decide +kernel
def t214775 : CertTree := (.conflictDup 4 6 7 9)
theorem t214775_ok : checkTreeNode 11 72 14 [1,7,4,0,10,6,9,13,3,2] [] [] t214775 = true := by
  decide +kernel
def t214774 : CertTree := (.conflictDup 0 4 4 7)
theorem t214774_ok : checkTreeNode 11 72 14 [1,7,4,13,10,6,9,0,3,2] [] [] t214774 = true := by
  decide +kernel
def t214773 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t214773_ok : checkTreeNode 11 72 14 [1,7,4,0,10,6,9,0,3,2] [13] [] t214773 = true := by
  decide +kernel
def t214772 : CertTree := (.conflictDup 0 4 6 8)
theorem t214772_ok : checkTreeNode 11 72 14 [1,7,4,10,0,6,9,13,3,2] [] [] t214772 = true := by
  decide +kernel
def t214771 : CertTree := (.advance 2 4 t223630)
theorem t214771_ok : checkTreeNode 11 72 14 [1,7,4,10,13,6,9,0,3,2] [] [] t214771 = true := by
  dsimp only [t214771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223630_ok]
  decide +kernel
def t214770 : CertTree := (.dual 1 [(1,p 0x294a)] [])
theorem t214770_ok : checkTreeNode 11 72 14 [1,7,4,10,0,6,9,0,3,2] [13] [] t214770 = true := by
  decide +kernel
def t214769 : CertTree := (.conflictDup 5 7 7 9)
theorem t214769_ok : checkTreeNode 11 72 14 [1,7,4,0,9,6,10,13,3,2] [] [] t214769 = true := by
  decide +kernel
def t214768 : CertTree := (.conflictDup 0 4 4 7)
theorem t214768_ok : checkTreeNode 11 72 14 [1,7,4,13,9,6,10,0,3,2] [] [] t214768 = true := by
  decide +kernel
def t214767 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t214767_ok : checkTreeNode 11 72 14 [1,7,4,0,9,6,10,0,3,2] [13] [] t214767 = true := by
  decide +kernel
def t214766 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t214766_ok : checkTreeNode 11 72 14 [1,7,4,10,9,6,0,13,3,2] [] [] t214766 = true := by
  decide +kernel
def t214765 : CertTree := (.conflictDup 3 5 5 7)
theorem t214765_ok : checkTreeNode 11 72 14 [1,7,4,10,9,6,13,0,3,2] [] [] t214765 = true := by
  decide +kernel
def t214764 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t214764_ok : checkTreeNode 11 72 14 [1,7,4,10,9,6,0,0,3,2] [13] [] t214764 = true := by
  decide +kernel
def t214763 : CertTree := (.branch false t223627 [(4,t223628),(7,t223629)])
theorem t214763_ok : checkTreeNode 11 72 14 [1,7,4,9,0,6,10,0,3,2] [] [] t214763 = true := by
  dsimp only [t214763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223627_ok,t223628_ok,t223629_ok]
  decide +kernel
def t214762 : CertTree := (.branch false t223624 [(6,t223625),(7,t223626)])
theorem t214762_ok : checkTreeNode 11 72 14 [1,7,4,9,10,6,0,0,3,2] [] [] t214762 = true := by
  dsimp only [t214762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223624_ok,t223625_ok,t223626_ok]
  decide +kernel
def t214761 : CertTree := (.branch false t223621 [(3,t223622),(7,t223623)])
theorem t214761_ok : checkTreeNode 11 72 14 [1,8,4,0,6,10,7,0,3,2] [11] [] t214761 = true := by
  dsimp only [t214761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223621_ok,t223622_ok,t223623_ok]
  decide +kernel
def t214760 : CertTree := (.advance 2 4 t223620)
theorem t214760_ok : checkTreeNode 11 72 14 [1,8,4,10,6,11,7,0,3,2] [] [] t214760 = true := by
  dsimp only [t214760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223620_ok]
  decide +kernel
def t214759 : CertTree := (.branch false t223617 [(3,t223618),(7,t223619)])
theorem t214759_ok : checkTreeNode 11 72 14 [1,8,4,0,6,11,7,0,3,2] [10] [] t214759 = true := by
  dsimp only [t214759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223617_ok,t223618_ok,t223619_ok]
  decide +kernel
def t214758 : CertTree := (.conflictDup 4 6 7 9)
theorem t214758_ok : checkTreeNode 11 72 14 [1,7,4,0,6,10,9,13,3,2] [] [] t214758 = true := by
  decide +kernel
def t214757 : CertTree := (.conflictDup 3 5 5 7)
theorem t214757_ok : checkTreeNode 11 72 14 [1,7,4,13,6,10,9,0,3,2] [] [] t214757 = true := by
  decide +kernel
def t214756 : CertTree := (.branch false t223614 [(3,t223615),(7,t223616)])
theorem t214756_ok : checkTreeNode 11 72 14 [1,7,4,0,6,10,9,0,3,2] [13] [] t214756 = true := by
  dsimp only [t214756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223614_ok,t223615_ok,t223616_ok]
  decide +kernel
def t214755 : CertTree := (.conflictDup 3 5 7 9)
theorem t214755_ok : checkTreeNode 11 72 14 [1,7,4,10,6,0,9,13,3,2] [] [] t214755 = true := by
  decide +kernel
def t214754 : CertTree := (.conflictDup 0 4 5 7)
theorem t214754_ok : checkTreeNode 11 72 14 [1,7,4,10,6,13,9,0,3,2] [] [] t214754 = true := by
  decide +kernel
def t214753 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t214753_ok : checkTreeNode 11 72 14 [1,7,4,10,6,0,9,0,3,2] [13] [] t214753 = true := by
  decide +kernel
def t214752 : CertTree := (.branch false t223612 [(3,t223613)])
theorem t214752_ok : checkTreeNode 11 72 14 [1,7,4,0,6,9,10,13,3,2] [] [] t214752 = true := by
  dsimp only [t214752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223612_ok,t223613_ok]
  decide +kernel
def t214751 : CertTree := (.conflictDup 3 5 5 7)
theorem t214751_ok : checkTreeNode 11 72 14 [1,7,4,13,6,9,10,0,3,2] [] [] t214751 = true := by
  decide +kernel
def t214750 : CertTree := (.dual 3 [(1,p 0x2908162106)] [])
theorem t214750_ok : checkTreeNode 11 72 14 [1,7,4,0,6,9,10,0,3,2] [13] [] t214750 = true := by
  decide +kernel
def t196670 : CertTree := (.advance 0 3 t214776)
theorem t196670_ok : checkTreeNode 11 72 13 [1,8,4,7,0,6,10,0,3,2] [] [] t196670 = true := by
  dsimp only [t196670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214776_ok]
  decide +kernel
def t196669 : CertTree := (.branch false t214773 [(3,t214774),(7,t214775)])
theorem t196669_ok : checkTreeNode 11 72 13 [1,7,4,0,10,6,9,0,3,2] [] [] t196669 = true := by
  dsimp only [t196669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214773_ok,t214774_ok,t214775_ok]
  decide +kernel
def t196668 : CertTree := (.branch false t214770 [(4,t214771),(7,t214772)])
theorem t196668_ok : checkTreeNode 11 72 13 [1,7,4,10,0,6,9,0,3,2] [] [] t196668 = true := by
  dsimp only [t196668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214770_ok,t214771_ok,t214772_ok]
  decide +kernel
def t196667 : CertTree := (.branch false t214767 [(3,t214768),(7,t214769)])
theorem t196667_ok : checkTreeNode 11 72 13 [1,7,4,0,9,6,10,0,3,2] [] [] t196667 = true := by
  dsimp only [t196667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214767_ok,t214768_ok,t214769_ok]
  decide +kernel
def t196666 : CertTree := (.branch false t214764 [(6,t214765),(7,t214766)])
theorem t196666_ok : checkTreeNode 11 72 13 [1,7,4,10,9,6,0,0,3,2] [] [] t196666 = true := by
  dsimp only [t196666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214764_ok,t214765_ok,t214766_ok]
  decide +kernel
def t196665 : CertTree := (.advance 2 4 t214763)
theorem t196665_ok : checkTreeNode 11 72 13 [1,7,4,9,0,6,10,0,3,2] [] [] t196665 = true := by
  dsimp only [t196665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214763_ok]
  decide +kernel
def t196664 : CertTree := (.advance 2 4 t214762)
theorem t196664_ok : checkTreeNode 11 72 13 [1,7,4,9,10,6,0,0,3,2] [] [] t196664 = true := by
  dsimp only [t196664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214762_ok]
  decide +kernel
def t196663 : CertTree := (.advance 0 3 t214761)
theorem t196663_ok : checkTreeNode 11 72 13 [1,8,4,0,6,10,7,0,3,2] [11] [] t196663 = true := by
  dsimp only [t196663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214761_ok]
  decide +kernel
def t196662 : CertTree := (.advance 0 3 t214760)
theorem t196662_ok : checkTreeNode 11 72 13 [1,8,4,10,6,11,7,0,3,2] [] [] t196662 = true := by
  dsimp only [t196662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214760_ok]
  decide +kernel
def t196661 : CertTree := (.advance 0 3 t214759)
theorem t196661_ok : checkTreeNode 11 72 13 [1,8,4,0,6,11,7,0,3,2] [10] [] t196661 = true := by
  dsimp only [t196661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214759_ok]
  decide +kernel
def t196660 : CertTree := (.branch false t214756 [(3,t214757),(7,t214758)])
theorem t196660_ok : checkTreeNode 11 72 13 [1,7,4,0,6,10,9,0,3,2] [] [] t196660 = true := by
  dsimp only [t196660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214756_ok,t214757_ok,t214758_ok]
  decide +kernel
def t196659 : CertTree := (.branch false t214753 [(5,t214754),(7,t214755)])
theorem t196659_ok : checkTreeNode 11 72 13 [1,7,4,10,6,0,9,0,3,2] [] [] t196659 = true := by
  dsimp only [t196659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214753_ok,t214754_ok,t214755_ok]
  decide +kernel
def t196658 : CertTree := (.branch false t214750 [(3,t214751),(7,t214752)])
theorem t196658_ok : checkTreeNode 11 72 13 [1,7,4,0,6,9,10,0,3,2] [] [] t196658 = true := by
  dsimp only [t196658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214750_ok,t214751_ok,t214752_ok]
  decide +kernel
def t168298 : CertTree := (.conflictDup 3 5 6 10)
theorem t168298_ok : checkTreeNode 11 72 12 [1,0,4,9,11,6,8,7,3,2] [] [] t168298 = true := by
  decide +kernel
def t168297 : CertTree := (.conflictDup 0 2 7 10)
theorem t168297_ok : checkTreeNode 11 72 12 [1,11,4,9,0,6,8,7,3,2] [] [] t168297 = true := by
  decide +kernel
def t168296 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t168296_ok : checkTreeNode 11 72 12 [1,0,4,9,0,6,8,7,3,2] [11] [] t168296 = true := by
  decide +kernel
def t168295 : CertTree := (.conflictDup 3 5 6 9)
theorem t168295_ok : checkTreeNode 11 72 12 [1,0,4,11,8,6,9,7,3,2] [] [] t168295 = true := by
  decide +kernel
def t168294 : CertTree := (.conflictDup 0 2 7 10)
theorem t168294_ok : checkTreeNode 11 72 12 [1,11,4,0,8,6,9,7,3,2] [] [] t168294 = true := by
  decide +kernel
def t168293 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t168293_ok : checkTreeNode 11 72 12 [1,0,4,0,8,6,9,7,3,2] [11] [] t168293 = true := by
  decide +kernel
def t168292 : CertTree := (.conflictDup 3 6 6 10)
theorem t168292_ok : checkTreeNode 11 72 12 [1,0,4,9,8,6,11,7,3,2] [] [] t168292 = true := by
  decide +kernel
def t168291 : CertTree := (.conflictDup 0 2 7 10)
theorem t168291_ok : checkTreeNode 11 72 12 [1,11,4,9,8,6,0,7,3,2] [] [] t168291 = true := by
  decide +kernel
def t168290 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t168290_ok : checkTreeNode 11 72 12 [1,0,4,9,8,6,0,7,3,2] [11] [] t168290 = true := by
  decide +kernel
def t168289 : CertTree := (.advance 1 3 t196670)
theorem t168289_ok : checkTreeNode 11 72 12 [1,8,4,7,0,6,10,0,3,2] [] [] t168289 = true := by
  dsimp only [t168289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196670_ok]
  decide +kernel
def t168288 : CertTree := (.advance 0 3 t196669)
theorem t168288_ok : checkTreeNode 11 72 12 [1,7,4,0,10,6,9,0,3,2] [] [] t168288 = true := by
  dsimp only [t168288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196669_ok]
  decide +kernel
def t168287 : CertTree := (.advance 0 3 t196668)
theorem t168287_ok : checkTreeNode 11 72 12 [1,7,4,10,0,6,9,0,3,2] [] [] t168287 = true := by
  dsimp only [t168287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196668_ok]
  decide +kernel
def t168286 : CertTree := (.advance 0 3 t196667)
theorem t168286_ok : checkTreeNode 11 72 12 [1,7,4,0,9,6,10,0,3,2] [] [] t168286 = true := by
  dsimp only [t168286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196667_ok]
  decide +kernel
def t168285 : CertTree := (.advance 0 3 t196666)
theorem t168285_ok : checkTreeNode 11 72 12 [1,7,4,10,9,6,0,0,3,2] [] [] t168285 = true := by
  dsimp only [t168285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196666_ok]
  decide +kernel
def t168284 : CertTree := (.advance 0 3 t196665)
theorem t168284_ok : checkTreeNode 11 72 12 [1,7,4,9,0,6,10,0,3,2] [] [] t168284 = true := by
  dsimp only [t168284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196665_ok]
  decide +kernel
def t168283 : CertTree := (.advance 0 3 t196664)
theorem t168283_ok : checkTreeNode 11 72 12 [1,7,4,9,10,6,0,0,3,2] [] [] t168283 = true := by
  dsimp only [t168283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196664_ok]
  decide +kernel
def t168282 : CertTree := (.conflictDup 2 5 6 10)
theorem t168282_ok : checkTreeNode 11 72 12 [1,0,4,11,6,8,9,7,3,2] [] [] t168282 = true := by
  decide +kernel
def t168281 : CertTree := (.conflictDup 0 2 7 10)
theorem t168281_ok : checkTreeNode 11 72 12 [1,11,4,0,6,8,9,7,3,2] [] [] t168281 = true := by
  decide +kernel
def t168280 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t168280_ok : checkTreeNode 11 72 12 [1,0,4,0,6,8,9,7,3,2] [11] [] t168280 = true := by
  decide +kernel
def t168279 : CertTree := (.conflictDup 3 6 6 10)
theorem t168279_ok : checkTreeNode 11 72 12 [1,0,4,9,6,8,11,7,3,2] [] [] t168279 = true := by
  decide +kernel
def t168278 : CertTree := (.conflictDup 0 2 7 10)
theorem t168278_ok : checkTreeNode 11 72 12 [1,11,4,9,6,8,0,7,3,2] [] [] t168278 = true := by
  decide +kernel
def t168277 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t168277_ok : checkTreeNode 11 72 12 [1,0,4,9,6,8,0,7,3,2] [11] [] t168277 = true := by
  decide +kernel
def t168276 : CertTree := (.conflictDup 4 6 7 10)
theorem t168276_ok : checkTreeNode 11 72 12 [1,8,4,0,6,10,7,11,3,2] [] [] t168276 = true := by
  decide +kernel
def t168275 : CertTree := (.conflictDup 3 5 5 7)
theorem t168275_ok : checkTreeNode 11 72 12 [1,8,4,11,6,10,7,0,3,2] [] [] t168275 = true := by
  decide +kernel
def t168274 : CertTree := (.advance 1 3 t196663)
theorem t168274_ok : checkTreeNode 11 72 12 [1,8,4,0,6,10,7,0,3,2] [11] [] t168274 = true := by
  dsimp only [t168274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196663_ok]
  decide +kernel
def t168273 : CertTree := (.conflictDup 3 5 7 10)
theorem t168273_ok : checkTreeNode 11 72 12 [1,8,4,10,6,0,7,11,3,2] [] [] t168273 = true := by
  decide +kernel
def t168272 : CertTree := (.advance 1 3 t196662)
theorem t168272_ok : checkTreeNode 11 72 12 [1,8,4,10,6,11,7,0,3,2] [] [] t168272 = true := by
  dsimp only [t168272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196662_ok]
  decide +kernel
def t168271 : CertTree := (.dual 10003 [(1429,p 0x2a520e4473143188),(1428,p 0x318c)] [])
theorem t168271_ok : checkTreeNode 11 72 12 [1,8,4,10,6,0,7,0,3,2] [11] [] t168271 = true := by
  decide +kernel
def t168270 : CertTree := (.dual 16 [(1,p 0x3c731458a41852082902),(4,p 0x3c63142908)] [])
theorem t168270_ok : checkTreeNode 11 72 12 [1,8,4,0,6,0,7,11,3,2] [10] [] t168270 = true := by
  decide +kernel
def t168269 : CertTree := (.advance 1 3 t196661)
theorem t168269_ok : checkTreeNode 11 72 12 [1,8,4,0,6,11,7,0,3,2] [10] [] t168269 = true := by
  dsimp only [t168269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196661_ok]
  decide +kernel
def t168268 : CertTree := (.dual 10003 [(1429,p 0x2a520e4473143188),(1428,p 0x318c)] [])
theorem t168268_ok : checkTreeNode 11 72 12 [1,8,4,11,6,0,7,0,3,2] [10] [] t168268 = true := by
  decide +kernel
def t168267 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t168267_ok : checkTreeNode 11 72 12 [1,8,4,0,6,0,7,0,3,2] [11,10] [] t168267 = true := by
  decide +kernel
def t168266 : CertTree := (.advance 0 3 t196660)
theorem t168266_ok : checkTreeNode 11 72 12 [1,7,4,0,6,10,9,0,3,2] [] [] t168266 = true := by
  dsimp only [t168266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196660_ok]
  decide +kernel
def t168265 : CertTree := (.advance 0 3 t196659)
theorem t168265_ok : checkTreeNode 11 72 12 [1,7,4,10,6,0,9,0,3,2] [] [] t168265 = true := by
  dsimp only [t168265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196659_ok]
  decide +kernel
def t168264 : CertTree := (.advance 0 3 t196658)
theorem t168264_ok : checkTreeNode 11 72 12 [1,7,4,0,6,9,10,0,3,2] [] [] t168264 = true := by
  dsimp only [t168264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196658_ok]
  decide +kernel
def t131772 : CertTree := (.branch false t168296 [(1,t168297),(4,t168298)])
theorem t131772_ok : checkTreeNode 11 72 11 [1,0,4,9,0,6,8,7,3,2] [] [] t131772 = true := by
  dsimp only [t131772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168296_ok,t168297_ok,t168298_ok]
  decide +kernel
def t131771 : CertTree := (.branch false t168293 [(1,t168294),(3,t168295)])
theorem t131771_ok : checkTreeNode 11 72 11 [1,0,4,0,8,6,9,7,3,2] [] [] t131771 = true := by
  dsimp only [t131771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168293_ok,t168294_ok,t168295_ok]
  decide +kernel
def t131770 : CertTree := (.branch false t168290 [(1,t168291),(6,t168292)])
theorem t131770_ok : checkTreeNode 11 72 11 [1,0,4,9,8,6,0,7,3,2] [] [] t131770 = true := by
  dsimp only [t131770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168290_ok,t168291_ok,t168292_ok]
  decide +kernel
def t131769 : CertTree := (.conflictDup 5 7 7 9)
theorem t131769_ok : checkTreeNode 11 72 11 [1,0,4,0,8,6,7,10,3,2] [9] [] t131769 = true := by
  decide +kernel
def t131768 : CertTree := (.conflictDup 2 4 4 6)
theorem t131768_ok : checkTreeNode 11 72 11 [1,0,4,10,8,6,7,0,3,2] [9] [] t131768 = true := by
  decide +kernel
def t131767 : CertTree := (.conflictDup 1 3 4 6)
theorem t131767_ok : checkTreeNode 11 72 11 [1,10,4,0,8,6,7,0,3,2] [9] [] t131767 = true := by
  decide +kernel
def t131766 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t131766_ok : checkTreeNode 11 72 11 [1,0,4,0,8,6,7,0,3,2] [10,9] [] t131766 = true := by
  decide +kernel
def t131765 : CertTree := (.conflictDup 4 6 7 10)
theorem t131765_ok : checkTreeNode 11 72 11 [1,0,4,8,9,6,7,10,3,2] [] [] t131765 = true := by
  decide +kernel
def t131764 : CertTree := (.conflictDup 1 4 4 7)
theorem t131764_ok : checkTreeNode 11 72 11 [1,10,4,8,9,6,7,0,3,2] [] [] t131764 = true := by
  decide +kernel
def t131763 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t131763_ok : checkTreeNode 11 72 11 [1,0,4,8,9,6,7,0,3,2] [10] [] t131763 = true := by
  decide +kernel
def t131762 : CertTree := (.conflictDup 4 6 7 10)
theorem t131762_ok : checkTreeNode 11 72 11 [1,0,4,0,9,6,7,10,3,2] [8] [] t131762 = true := by
  decide +kernel
def t131761 : CertTree := (.dual 5001 [(682,p 0x2a520e2106122082),(227,p 0x21080e1882)] [])
theorem t131761_ok : checkTreeNode 11 72 11 [1,0,4,10,9,6,7,0,3,2] [8] [] t131761 = true := by
  decide +kernel
def t131760 : CertTree := (.conflictDup 0 3 4 6)
theorem t131760_ok : checkTreeNode 11 72 11 [1,10,4,0,9,6,7,0,3,2] [8] [] t131760 = true := by
  decide +kernel
def t131759 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t131759_ok : checkTreeNode 11 72 11 [1,0,4,0,9,6,7,0,3,2] [10,8] [] t131759 = true := by
  decide +kernel
def t131758 : CertTree := (.conflictDup 4 6 7 9)
theorem t131758_ok : checkTreeNode 11 72 11 [1,0,4,0,7,6,8,10,3,2] [9] [] t131758 = true := by
  decide +kernel
def t131757 : CertTree := (.conflictDup 2 4 5 7)
theorem t131757_ok : checkTreeNode 11 72 11 [1,0,4,10,7,6,8,0,3,2] [9] [] t131757 = true := by
  decide +kernel
def t131756 : CertTree := (.conflictDup 1 3 5 7)
theorem t131756_ok : checkTreeNode 11 72 11 [1,10,4,0,7,6,8,0,3,2] [9] [] t131756 = true := by
  decide +kernel
def t131755 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t131755_ok : checkTreeNode 11 72 11 [1,0,4,0,7,6,8,0,3,2] [10,9] [] t131755 = true := by
  decide +kernel
def t131754 : CertTree := (.conflictDup 5 7 7 10)
theorem t131754_ok : checkTreeNode 11 72 11 [1,0,4,0,7,6,9,10,3,2] [8] [] t131754 = true := by
  decide +kernel
def t131753 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t131753_ok : checkTreeNode 11 72 11 [1,0,4,10,7,6,9,0,3,2] [8] [] t131753 = true := by
  decide +kernel
def t131752 : CertTree := (.conflictDup 0 3 5 7)
theorem t131752_ok : checkTreeNode 11 72 11 [1,10,4,0,7,6,9,0,3,2] [8] [] t131752 = true := by
  decide +kernel
def t131751 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t131751_ok : checkTreeNode 11 72 11 [1,0,4,0,7,6,9,0,3,2] [10,8] [] t131751 = true := by
  decide +kernel
def t131750 : CertTree := (.conflictDup 4 6 7 10)
theorem t131750_ok : checkTreeNode 11 72 11 [1,0,4,7,9,6,8,10,3,2] [] [] t131750 = true := by
  decide +kernel
def t131749 : CertTree := (.conflictDup 1 3 5 7)
theorem t131749_ok : checkTreeNode 11 72 11 [1,10,4,7,9,6,8,0,3,2] [] [] t131749 = true := by
  decide +kernel
def t131748 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t131748_ok : checkTreeNode 11 72 11 [1,0,4,7,9,6,8,0,3,2] [10] [] t131748 = true := by
  decide +kernel
def t131747 : CertTree := (.conflictDup 0 3 7 9)
theorem t131747_ok : checkTreeNode 11 72 11 [1,8,4,7,0,6,0,10,3,2] [] [] t131747 = true := by
  decide +kernel
def t131746 : CertTree := (.advance 2 4 t168289)
theorem t131746_ok : checkTreeNode 11 72 11 [1,8,4,7,0,6,10,0,3,2] [] [] t131746 = true := by
  dsimp only [t131746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168289_ok]
  decide +kernel
def t131745 : CertTree := (.dual 10000 [(3333,p 0xa9e39cc),(3334,p 0x39ce)] [])
theorem t131745_ok : checkTreeNode 11 72 11 [1,8,4,7,10,6,0,0,3,2] [] [] t131745 = true := by
  decide +kernel
def t131744 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t131744_ok : checkTreeNode 11 72 11 [1,8,4,7,0,6,0,0,3,2] [10] [] t131744 = true := by
  decide +kernel
def t131743 : CertTree := (.conflictDup 5 7 7 10)
theorem t131743_ok : checkTreeNode 11 72 11 [1,7,4,0,0,6,9,10,3,2] [] [] t131743 = true := by
  decide +kernel
def t131742 : CertTree := (.advance 1 3 t168288)
theorem t131742_ok : checkTreeNode 11 72 11 [1,7,4,0,10,6,9,0,3,2] [] [] t131742 = true := by
  dsimp only [t131742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168288_ok]
  decide +kernel
def t131741 : CertTree := (.advance 1 3 t168287)
theorem t131741_ok : checkTreeNode 11 72 11 [1,7,4,10,0,6,9,0,3,2] [] [] t131741 = true := by
  dsimp only [t131741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168287_ok]
  decide +kernel
def t131740 : CertTree := (.dual 2 [(1,p 0x25081a2108)] [])
theorem t131740_ok : checkTreeNode 11 72 11 [1,7,4,0,0,6,9,0,3,2] [10] [] t131740 = true := by
  decide +kernel
def t131739 : CertTree := (.conflictDup 4 6 7 10)
theorem t131739_ok : checkTreeNode 11 72 11 [1,7,4,0,9,6,0,10,3,2] [] [] t131739 = true := by
  decide +kernel
def t131738 : CertTree := (.advance 1 3 t168286)
theorem t131738_ok : checkTreeNode 11 72 11 [1,7,4,0,9,6,10,0,3,2] [] [] t131738 = true := by
  dsimp only [t131738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168286_ok]
  decide +kernel
def t131737 : CertTree := (.advance 1 3 t168285)
theorem t131737_ok : checkTreeNode 11 72 11 [1,7,4,10,9,6,0,0,3,2] [] [] t131737 = true := by
  dsimp only [t131737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168285_ok]
  decide +kernel
def t131736 : CertTree := (.dual 2 [(1,p 0x111ce7122106),(1,p 0x2239ce)] [])
theorem t131736_ok : checkTreeNode 11 72 11 [1,7,4,0,9,6,0,0,3,2] [10] [] t131736 = true := by
  decide +kernel
def t131735 : CertTree := (.conflictDup 2 4 7 9)
theorem t131735_ok : checkTreeNode 11 72 11 [1,7,4,9,0,6,0,10,3,2] [] [] t131735 = true := by
  decide +kernel
def t131734 : CertTree := (.advance 1 3 t168284)
theorem t131734_ok : checkTreeNode 11 72 11 [1,7,4,9,0,6,10,0,3,2] [] [] t131734 = true := by
  dsimp only [t131734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168284_ok]
  decide +kernel
def t131733 : CertTree := (.advance 1 3 t168283)
theorem t131733_ok : checkTreeNode 11 72 11 [1,7,4,9,10,6,0,0,3,2] [] [] t131733 = true := by
  dsimp only [t131733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168283_ok]
  decide +kernel
def t131732 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148)] [])
theorem t131732_ok : checkTreeNode 11 72 11 [1,7,4,9,0,6,0,0,3,2] [10] [] t131732 = true := by
  decide +kernel
def t131731 : CertTree := (.branch false t168280 [(1,t168281),(3,t168282)])
theorem t131731_ok : checkTreeNode 11 72 11 [1,0,4,0,6,8,9,7,3,2] [] [] t131731 = true := by
  dsimp only [t131731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168280_ok,t168281_ok,t168282_ok]
  decide +kernel
def t131730 : CertTree := (.branch false t168277 [(1,t168278),(6,t168279)])
theorem t131730_ok : checkTreeNode 11 72 11 [1,0,4,9,6,8,0,7,3,2] [] [] t131730 = true := by
  dsimp only [t131730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168277_ok,t168278_ok,t168279_ok]
  decide +kernel
def t131729 : CertTree := (.conflictDup 5 7 7 10)
theorem t131729_ok : checkTreeNode 11 72 11 [1,0,4,0,6,8,7,10,3,2] [9] [] t131729 = true := by
  decide +kernel
def t131728 : CertTree := (.conflictDup 2 4 4 6)
theorem t131728_ok : checkTreeNode 11 72 11 [1,0,4,10,6,8,7,0,3,2] [9] [] t131728 = true := by
  decide +kernel
def t131727 : CertTree := (.conflictDup 0 3 5 7)
theorem t131727_ok : checkTreeNode 11 72 11 [1,10,4,0,6,8,7,0,3,2] [9] [] t131727 = true := by
  decide +kernel
def t131726 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t131726_ok : checkTreeNode 11 72 11 [1,0,4,0,6,8,7,0,3,2] [10,9] [] t131726 = true := by
  decide +kernel
def t131725 : CertTree := (.conflictDup 4 6 7 10)
theorem t131725_ok : checkTreeNode 11 72 11 [1,0,4,8,6,9,7,10,3,2] [] [] t131725 = true := by
  decide +kernel
def t131724 : CertTree := (.conflictDup 1 4 4 7)
theorem t131724_ok : checkTreeNode 11 72 11 [1,10,4,8,6,9,7,0,3,2] [] [] t131724 = true := by
  decide +kernel
def t131723 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t131723_ok : checkTreeNode 11 72 11 [1,0,4,8,6,9,7,0,3,2] [10] [] t131723 = true := by
  decide +kernel
def t131722 : CertTree := (.conflictDup 0 3 7 9)
theorem t131722_ok : checkTreeNode 11 72 11 [1,8,4,0,6,0,7,10,3,2] [] [] t131722 = true := by
  decide +kernel
def t131721 : CertTree := (.branch false t168274 [(3,t168275),(7,t168276)])
theorem t131721_ok : checkTreeNode 11 72 11 [1,8,4,0,6,10,7,0,3,2] [] [] t131721 = true := by
  dsimp only [t131721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168274_ok,t168275_ok,t168276_ok]
  decide +kernel
def t131720 : CertTree := (.branch false t168271 [(5,t168272),(7,t168273)])
theorem t131720_ok : checkTreeNode 11 72 11 [1,8,4,10,6,0,7,0,3,2] [] [] t131720 = true := by
  dsimp only [t131720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168271_ok,t168272_ok,t168273_ok]
  decide +kernel
def t131719 : CertTree := (.branch false t168267 [(3,t168268),(5,t168269),(7,t168270)])
theorem t131719_ok : checkTreeNode 11 72 11 [1,8,4,0,6,0,7,0,3,2] [10] [] t131719 = true := by
  dsimp only [t131719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168267_ok,t168268_ok,t168269_ok,t168270_ok]
  decide +kernel
def t131718 : CertTree := (.conflictDup 2 4 7 10)
theorem t131718_ok : checkTreeNode 11 72 11 [1,0,4,10,6,7,8,9,3,2] [] [] t131718 = true := by
  decide +kernel
def t131717 : CertTree := (.conflictDup 1 3 7 10)
theorem t131717_ok : checkTreeNode 11 72 11 [1,10,4,0,6,7,8,9,3,2] [] [] t131717 = true := by
  decide +kernel
def t131716 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t131716_ok : checkTreeNode 11 72 11 [1,0,4,0,6,7,8,9,3,2] [10] [] t131716 = true := by
  decide +kernel
def t131715 : CertTree := (.conflictDup 5 7 7 10)
theorem t131715_ok : checkTreeNode 11 72 11 [1,0,4,0,6,7,8,10,3,2] [9] [] t131715 = true := by
  decide +kernel
def t131714 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t131714_ok : checkTreeNode 11 72 11 [1,0,4,10,6,7,8,0,3,2] [9] [] t131714 = true := by
  decide +kernel
def t131713 : CertTree := (.conflictDup 0 3 5 7)
theorem t131713_ok : checkTreeNode 11 72 11 [1,10,4,0,6,7,8,0,3,2] [9] [] t131713 = true := by
  decide +kernel
def t131712 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t131712_ok : checkTreeNode 11 72 11 [1,0,4,0,6,7,8,0,3,2] [10,9] [] t131712 = true := by
  decide +kernel
def t131711 : CertTree := (.conflictDup 4 6 7 9)
theorem t131711_ok : checkTreeNode 11 72 11 [1,0,4,8,6,7,9,10,3,2] [] [] t131711 = true := by
  decide +kernel
def t131710 : CertTree := (.conflictDup 1 4 4 7)
theorem t131710_ok : checkTreeNode 11 72 11 [1,10,4,8,6,7,9,0,3,2] [] [] t131710 = true := by
  decide +kernel
def t131709 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t131709_ok : checkTreeNode 11 72 11 [1,0,4,8,6,7,9,0,3,2] [10] [] t131709 = true := by
  decide +kernel
def t131708 : CertTree := (.dual 2 [(2,p 0x63182108)] [])
theorem t131708_ok : checkTreeNode 11 72 11 [1,7,4,0,6,0,9,10,3,2] [] [] t131708 = true := by
  decide +kernel
def t131707 : CertTree := (.advance 1 3 t168266)
theorem t131707_ok : checkTreeNode 11 72 11 [1,7,4,0,6,10,9,0,3,2] [] [] t131707 = true := by
  dsimp only [t131707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168266_ok]
  decide +kernel
def t131706 : CertTree := (.advance 1 3 t168265)
theorem t131706_ok : checkTreeNode 11 72 11 [1,7,4,10,6,0,9,0,3,2] [] [] t131706 = true := by
  dsimp only [t131706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168265_ok]
  decide +kernel
def t131705 : CertTree := (.dual 8 [(1,p 0x2a520e3c731458a41842082102),(2,p 0x1084063182108),(2,p 0x318c)] [])
theorem t131705_ok : checkTreeNode 11 72 11 [1,7,4,0,6,0,9,0,3,2] [10] [] t131705 = true := by
  decide +kernel
def t131704 : CertTree := (.conflictDup 4 6 7 10)
theorem t131704_ok : checkTreeNode 11 72 11 [1,7,4,0,6,9,0,10,3,2] [] [] t131704 = true := by
  decide +kernel
def t131703 : CertTree := (.advance 1 3 t168264)
theorem t131703_ok : checkTreeNode 11 72 11 [1,7,4,0,6,9,10,0,3,2] [] [] t131703 = true := by
  dsimp only [t131703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168264_ok]
  decide +kernel
def t131702 : CertTree := (.dual 2 [(2,p 0x2239ce)] [])
theorem t131702_ok : checkTreeNode 11 72 11 [1,7,4,10,6,9,0,0,3,2] [] [] t131702 = true := by
  decide +kernel
def t131701 : CertTree := (.dual 2 [(1,p 0x111ce7122106),(1,p 0x2239ce)] [])
theorem t131701_ok : checkTreeNode 11 72 11 [1,7,4,0,6,9,0,0,3,2] [10] [] t131701 = true := by
  decide +kernel
def t92157 : CertTree := (.conflictDup 4 6 6 8)
theorem t92157_ok : checkTreeNode 11 72 10 [1,0,4,0,9,6,8,7,3,2] [] [] t92157 = true := by
  decide +kernel
def t92156 : CertTree := (.advance 7 9 t131772)
theorem t92156_ok : checkTreeNode 11 72 10 [1,0,4,9,0,6,8,7,3,2] [] [] t92156 = true := by
  dsimp only [t92156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131772_ok]
  decide +kernel
def t92155 : CertTree := (.conflictDup 0 2 7 9)
theorem t92155_ok : checkTreeNode 11 72 10 [1,9,4,0,0,6,8,7,3,2] [] [] t92155 = true := by
  decide +kernel
def t92154 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t92154_ok : checkTreeNode 11 72 10 [1,0,4,0,0,6,8,7,3,2] [9] [] t92154 = true := by
  decide +kernel
def t92153 : CertTree := (.advance 7 9 t131771)
theorem t92153_ok : checkTreeNode 11 72 10 [1,0,4,0,8,6,9,7,3,2] [] [] t92153 = true := by
  dsimp only [t92153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131771_ok]
  decide +kernel
def t92152 : CertTree := (.advance 7 9 t131770)
theorem t92152_ok : checkTreeNode 11 72 10 [1,0,4,9,8,6,0,7,3,2] [] [] t92152 = true := by
  dsimp only [t92152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131770_ok]
  decide +kernel
def t92151 : CertTree := (.conflictDup 0 2 7 9)
theorem t92151_ok : checkTreeNode 11 72 10 [1,9,4,0,8,6,0,7,3,2] [] [] t92151 = true := by
  decide +kernel
def t92150 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(1429,p 0x78e730b10830e1882)] [])
theorem t92150_ok : checkTreeNode 11 72 10 [1,0,4,0,8,6,0,7,3,2] [9] [] t92150 = true := by
  decide +kernel
def t92149 : CertTree := (.conflictDup 4 6 7 10)
theorem t92149_ok : checkTreeNode 11 72 10 [1,0,4,0,8,6,7,9,3,2] [] [] t92149 = true := by
  decide +kernel
def t92148 : CertTree := (.conflictDup 2 4 5 7)
theorem t92148_ok : checkTreeNode 11 72 10 [1,0,4,9,8,6,7,0,3,2] [] [] t92148 = true := by
  decide +kernel
def t92147 : CertTree := (.conflictDup 1 3 5 7)
theorem t92147_ok : checkTreeNode 11 72 10 [1,9,4,0,8,6,7,0,3,2] [] [] t92147 = true := by
  decide +kernel
def t92146 : CertTree := (.branch false t131766 [(1,t131767),(3,t131768),(7,t131769)])
theorem t92146_ok : checkTreeNode 11 72 10 [1,0,4,0,8,6,7,0,3,2] [9] [] t92146 = true := by
  dsimp only [t92146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131766_ok,t131767_ok,t131768_ok,t131769_ok]
  decide +kernel
def t92145 : CertTree := (.conflictDup 2 4 7 9)
theorem t92145_ok : checkTreeNode 11 72 10 [1,0,4,8,0,6,7,9,3,2] [] [] t92145 = true := by
  decide +kernel
def t92144 : CertTree := (.branch false t131763 [(1,t131764),(7,t131765)])
theorem t92144_ok : checkTreeNode 11 72 10 [1,0,4,8,9,6,7,0,3,2] [] [] t92144 = true := by
  dsimp only [t92144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131763_ok,t131764_ok,t131765_ok]
  decide +kernel
def t92143 : CertTree := (.conflictDup 1 3 5 7)
theorem t92143_ok : checkTreeNode 11 72 10 [1,9,4,8,0,6,7,0,3,2] [] [] t92143 = true := by
  decide +kernel
def t92142 : CertTree := (.dual 10003 [(714,p 0x2a520e21061e314818a3122082),(715,p 0x2a520e21061e314814a3122082),(714,p 0x14a50a1082)] [])
theorem t92142_ok : checkTreeNode 11 72 10 [1,0,4,8,0,6,7,0,3,2] [9] [] t92142 = true := by
  decide +kernel
def t92141 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t92141_ok : checkTreeNode 11 72 10 [1,0,4,0,0,6,7,9,3,2] [8] [] t92141 = true := by
  decide +kernel
def t92140 : CertTree := (.branch false t131759 [(1,t131760),(3,t131761),(7,t131762)])
theorem t92140_ok : checkTreeNode 11 72 10 [1,0,4,0,9,6,7,0,3,2] [8] [] t92140 = true := by
  dsimp only [t92140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131759_ok,t131760_ok,t131761_ok,t131762_ok]
  decide +kernel
def t92139 : CertTree := (.conflictDup 2 4 5 7)
theorem t92139_ok : checkTreeNode 11 72 10 [1,0,4,9,0,6,7,0,3,2] [8] [] t92139 = true := by
  decide +kernel
def t92138 : CertTree := (.conflictDup 1 3 5 7)
theorem t92138_ok : checkTreeNode 11 72 10 [1,9,4,0,0,6,7,0,3,2] [8] [] t92138 = true := by
  decide +kernel
def t92137 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t92137_ok : checkTreeNode 11 72 10 [1,0,4,0,0,6,7,0,3,2] [9,8] [] t92137 = true := by
  decide +kernel
def t92136 : CertTree := (.conflictDup 5 7 7 10)
theorem t92136_ok : checkTreeNode 11 72 10 [1,0,4,0,7,6,8,9,3,2] [] [] t92136 = true := by
  decide +kernel
def t92135 : CertTree := (.conflictDup 2 4 4 6)
theorem t92135_ok : checkTreeNode 11 72 10 [1,0,4,9,7,6,8,0,3,2] [] [] t92135 = true := by
  decide +kernel
def t92134 : CertTree := (.conflictDup 0 3 5 7)
theorem t92134_ok : checkTreeNode 11 72 10 [1,9,4,0,7,6,8,0,3,2] [] [] t92134 = true := by
  decide +kernel
def t92133 : CertTree := (.branch false t131755 [(1,t131756),(3,t131757),(7,t131758)])
theorem t92133_ok : checkTreeNode 11 72 10 [1,0,4,0,7,6,8,0,3,2] [9] [] t92133 = true := by
  dsimp only [t92133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131755_ok,t131756_ok,t131757_ok,t131758_ok]
  decide +kernel
def t92132 : CertTree := (.conflictDup 2 4 7 9)
theorem t92132_ok : checkTreeNode 11 72 10 [1,0,4,8,7,6,0,9,3,2] [] [] t92132 = true := by
  decide +kernel
def t92131 : CertTree := (.conflictDup 3 5 5 7)
theorem t92131_ok : checkTreeNode 11 72 10 [1,0,4,8,7,6,9,0,3,2] [] [] t92131 = true := by
  decide +kernel
def t92130 : CertTree := (.conflictDup 1 3 4 6)
theorem t92130_ok : checkTreeNode 11 72 10 [1,9,4,8,7,6,0,0,3,2] [] [] t92130 = true := by
  decide +kernel
def t92129 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92129_ok : checkTreeNode 11 72 10 [1,0,4,8,7,6,0,0,3,2] [9] [] t92129 = true := by
  decide +kernel
def t92128 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(1429,p 0x78e730b10830e1882)] [])
theorem t92128_ok : checkTreeNode 11 72 10 [1,0,4,0,7,6,0,9,3,2] [8] [] t92128 = true := by
  decide +kernel
def t92127 : CertTree := (.branch false t131751 [(1,t131752),(3,t131753),(7,t131754)])
theorem t92127_ok : checkTreeNode 11 72 10 [1,0,4,0,7,6,9,0,3,2] [8] [] t92127 = true := by
  dsimp only [t92127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131751_ok,t131752_ok,t131753_ok,t131754_ok]
  decide +kernel
def t92126 : CertTree := (.conflictDup 2 4 4 6)
theorem t92126_ok : checkTreeNode 11 72 10 [1,0,4,9,7,6,0,0,3,2] [8] [] t92126 = true := by
  decide +kernel
def t92125 : CertTree := (.conflictDup 1 3 4 6)
theorem t92125_ok : checkTreeNode 11 72 10 [1,9,4,0,7,6,0,0,3,2] [8] [] t92125 = true := by
  decide +kernel
def t92124 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t92124_ok : checkTreeNode 11 72 10 [1,0,4,0,7,6,0,0,3,2] [9,8] [] t92124 = true := by
  decide +kernel
def t92123 : CertTree := (.conflictDup 5 7 7 10)
theorem t92123_ok : checkTreeNode 11 72 10 [1,0,4,7,0,6,8,9,3,2] [] [] t92123 = true := by
  decide +kernel
def t92122 : CertTree := (.branch false t131748 [(1,t131749),(7,t131750)])
theorem t92122_ok : checkTreeNode 11 72 10 [1,0,4,7,9,6,8,0,3,2] [] [] t92122 = true := by
  dsimp only [t92122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131748_ok,t131749_ok,t131750_ok]
  decide +kernel
def t92121 : CertTree := (.conflictDup 0 3 5 7)
theorem t92121_ok : checkTreeNode 11 72 10 [1,9,4,7,0,6,8,0,3,2] [] [] t92121 = true := by
  decide +kernel
def t92120 : CertTree := (.dual 10003 [(53,p 0x2a520e25061e39481ca31a3082),(263,p 0x2a520e21061e314818a3122082),(947,p 0x2a520e21061e314814a3122082),(53,p 0x2a4a0e21061e314814a3122082),(263,p 0x29081a314814a3122082),(158,p 0x14a50a1082)] [])
theorem t92120_ok : checkTreeNode 11 72 10 [1,0,4,7,0,6,8,0,3,2] [9] [] t92120 = true := by
  decide +kernel
def t92119 : CertTree := (.conflictDup 4 6 7 10)
theorem t92119_ok : checkTreeNode 11 72 10 [1,0,4,7,8,6,0,9,3,2] [] [] t92119 = true := by
  decide +kernel
def t92118 : CertTree := (.conflictDup 3 5 5 7)
theorem t92118_ok : checkTreeNode 11 72 10 [1,0,4,7,8,6,9,0,3,2] [] [] t92118 = true := by
  decide +kernel
def t92117 : CertTree := (.conflictDup 0 3 4 6)
theorem t92117_ok : checkTreeNode 11 72 10 [1,9,4,7,8,6,0,0,3,2] [] [] t92117 = true := by
  decide +kernel
def t92116 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92116_ok : checkTreeNode 11 72 10 [1,0,4,7,8,6,0,0,3,2] [9] [] t92116 = true := by
  decide +kernel
def t92115 : CertTree := (.branch false t131744 [(4,t131745),(6,t131746),(7,t131747)])
theorem t92115_ok : checkTreeNode 11 72 10 [1,8,4,7,0,6,0,0,3,2] [] [] t92115 = true := by
  dsimp only [t92115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131744_ok,t131745_ok,t131746_ok,t131747_ok]
  decide +kernel
def t92114 : CertTree := (.conflictDup 0 3 7 9)
theorem t92114_ok : checkTreeNode 11 72 10 [1,7,4,0,0,6,0,9,3,2] [] [] t92114 = true := by
  decide +kernel
def t92113 : CertTree := (.branch false t131740 [(3,t131741),(4,t131742),(7,t131743)])
theorem t92113_ok : checkTreeNode 11 72 10 [1,7,4,0,0,6,9,0,3,2] [] [] t92113 = true := by
  dsimp only [t92113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131740_ok,t131741_ok,t131742_ok,t131743_ok]
  decide +kernel
def t92112 : CertTree := (.branch false t131736 [(3,t131737),(6,t131738),(7,t131739)])
theorem t92112_ok : checkTreeNode 11 72 10 [1,7,4,0,9,6,0,0,3,2] [] [] t92112 = true := by
  dsimp only [t92112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131736_ok,t131737_ok,t131738_ok,t131739_ok]
  decide +kernel
def t92111 : CertTree := (.branch false t131732 [(4,t131733),(6,t131734),(7,t131735)])
theorem t92111_ok : checkTreeNode 11 72 10 [1,7,4,9,0,6,0,0,3,2] [] [] t92111 = true := by
  dsimp only [t92111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131732_ok,t131733_ok,t131734_ok,t131735_ok]
  decide +kernel
def t92110 : CertTree := (.dual 2 [(1,p 0x44739c5922106),(1,p 0x44739c294a)] [])
theorem t92110_ok : checkTreeNode 11 72 10 [1,7,4,0,0,6,0,0,3,2] [9] [] t92110 = true := by
  decide +kernel
def t92109 : CertTree := (.conflictDup 4 6 6 8)
theorem t92109_ok : checkTreeNode 11 72 10 [1,0,4,0,6,9,8,7,3,2] [] [] t92109 = true := by
  decide +kernel
def t92108 : CertTree := (.conflictDup 3 5 6 8)
theorem t92108_ok : checkTreeNode 11 72 10 [1,0,4,9,6,0,8,7,3,2] [] [] t92108 = true := by
  decide +kernel
def t92107 : CertTree := (.conflictDup 0 2 7 9)
theorem t92107_ok : checkTreeNode 11 72 10 [1,9,4,0,6,0,8,7,3,2] [] [] t92107 = true := by
  decide +kernel
def t92106 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92106_ok : checkTreeNode 11 72 10 [1,0,4,0,6,0,8,7,3,2] [9] [] t92106 = true := by
  decide +kernel
def t92105 : CertTree := (.advance 7 9 t131731)
theorem t92105_ok : checkTreeNode 11 72 10 [1,0,4,0,6,8,9,7,3,2] [] [] t92105 = true := by
  dsimp only [t92105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131731_ok]
  decide +kernel
def t92104 : CertTree := (.advance 7 9 t131730)
theorem t92104_ok : checkTreeNode 11 72 10 [1,0,4,9,6,8,0,7,3,2] [] [] t92104 = true := by
  dsimp only [t92104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131730_ok]
  decide +kernel
def t92103 : CertTree := (.conflictDup 0 2 7 9)
theorem t92103_ok : checkTreeNode 11 72 10 [1,9,4,0,6,8,0,7,3,2] [] [] t92103 = true := by
  decide +kernel
def t92102 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(1429,p 0x78e730b10830e1882)] [])
theorem t92102_ok : checkTreeNode 11 72 10 [1,0,4,0,6,8,0,7,3,2] [9] [] t92102 = true := by
  decide +kernel
def t92101 : CertTree := (.conflictDup 4 6 6 8)
theorem t92101_ok : checkTreeNode 11 72 10 [1,0,4,0,6,9,7,8,3,2] [] [] t92101 = true := by
  decide +kernel
def t92100 : CertTree := (.conflictDup 2 4 7 10)
theorem t92100_ok : checkTreeNode 11 72 10 [1,0,4,9,6,0,7,8,3,2] [] [] t92100 = true := by
  decide +kernel
def t92099 : CertTree := (.conflictDup 1 3 7 10)
theorem t92099_ok : checkTreeNode 11 72 10 [1,9,4,0,6,0,7,8,3,2] [] [] t92099 = true := by
  decide +kernel
def t92098 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92098_ok : checkTreeNode 11 72 10 [1,0,4,0,6,0,7,8,3,2] [9] [] t92098 = true := by
  decide +kernel
def t92097 : CertTree := (.conflictDup 4 6 7 10)
theorem t92097_ok : checkTreeNode 11 72 10 [1,0,4,0,6,8,7,9,3,2] [] [] t92097 = true := by
  decide +kernel
def t92096 : CertTree := (.conflictDup 3 5 5 7)
theorem t92096_ok : checkTreeNode 11 72 10 [1,0,4,9,6,8,7,0,3,2] [] [] t92096 = true := by
  decide +kernel
def t92095 : CertTree := (.conflictDup 0 3 4 6)
theorem t92095_ok : checkTreeNode 11 72 10 [1,9,4,0,6,8,7,0,3,2] [] [] t92095 = true := by
  decide +kernel
def t92094 : CertTree := (.branch false t131726 [(1,t131727),(3,t131728),(7,t131729)])
theorem t92094_ok : checkTreeNode 11 72 10 [1,0,4,0,6,8,7,0,3,2] [9] [] t92094 = true := by
  dsimp only [t92094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131726_ok,t131727_ok,t131728_ok,t131729_ok]
  decide +kernel
def t92093 : CertTree := (.conflictDup 3 5 7 10)
theorem t92093_ok : checkTreeNode 11 72 10 [1,0,4,8,6,0,7,9,3,2] [] [] t92093 = true := by
  decide +kernel
def t92092 : CertTree := (.branch false t131723 [(1,t131724),(7,t131725)])
theorem t92092_ok : checkTreeNode 11 72 10 [1,0,4,8,6,9,7,0,3,2] [] [] t92092 = true := by
  dsimp only [t92092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131723_ok,t131724_ok,t131725_ok]
  decide +kernel
def t92091 : CertTree := (.conflictDup 0 3 3 5)
theorem t92091_ok : checkTreeNode 11 72 10 [1,9,4,8,6,0,7,0,3,2] [] [] t92091 = true := by
  decide +kernel
def t92090 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t92090_ok : checkTreeNode 11 72 10 [1,0,4,8,6,0,7,0,3,2] [9] [] t92090 = true := by
  decide +kernel
def t92089 : CertTree := (.branch false t131719 [(3,t131720),(5,t131721),(7,t131722)])
theorem t92089_ok : checkTreeNode 11 72 10 [1,8,4,0,6,0,7,0,3,2] [] [] t92089 = true := by
  dsimp only [t92089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131719_ok,t131720_ok,t131721_ok,t131722_ok]
  decide +kernel
def t92088 : CertTree := (.branch false t131716 [(1,t131717),(3,t131718)])
theorem t92088_ok : checkTreeNode 11 72 10 [1,0,4,0,6,7,8,9,3,2] [] [] t92088 = true := by
  dsimp only [t92088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131716_ok,t131717_ok,t131718_ok]
  decide +kernel
def t92087 : CertTree := (.conflictDup 3 5 5 7)
theorem t92087_ok : checkTreeNode 11 72 10 [1,0,4,9,6,7,8,0,3,2] [] [] t92087 = true := by
  decide +kernel
def t92086 : CertTree := (.conflictDup 1 3 4 6)
theorem t92086_ok : checkTreeNode 11 72 10 [1,9,4,0,6,7,8,0,3,2] [] [] t92086 = true := by
  decide +kernel
def t92085 : CertTree := (.branch false t131712 [(1,t131713),(3,t131714),(7,t131715)])
theorem t92085_ok : checkTreeNode 11 72 10 [1,0,4,0,6,7,8,0,3,2] [9] [] t92085 = true := by
  dsimp only [t92085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131712_ok,t131713_ok,t131714_ok,t131715_ok]
  decide +kernel
def t92084 : CertTree := (.conflictDup 3 5 7 10)
theorem t92084_ok : checkTreeNode 11 72 10 [1,0,4,8,6,7,0,9,3,2] [] [] t92084 = true := by
  decide +kernel
def t92083 : CertTree := (.branch false t131709 [(1,t131710),(7,t131711)])
theorem t92083_ok : checkTreeNode 11 72 10 [1,0,4,8,6,7,9,0,3,2] [] [] t92083 = true := by
  dsimp only [t92083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131709_ok,t131710_ok,t131711_ok]
  decide +kernel
def t92082 : CertTree := (.conflictDup 1 3 4 6)
theorem t92082_ok : checkTreeNode 11 72 10 [1,9,4,8,6,7,0,0,3,2] [] [] t92082 = true := by
  decide +kernel
def t92081 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92081_ok : checkTreeNode 11 72 10 [1,0,4,8,6,7,0,0,3,2] [9] [] t92081 = true := by
  decide +kernel
def t92080 : CertTree := (.conflictDup 2 5 6 8)
theorem t92080_ok : checkTreeNode 11 72 10 [1,0,4,7,6,0,8,9,3,2] [] [] t92080 = true := by
  decide +kernel
def t92079 : CertTree := (.conflictDup 2 5 5 7)
theorem t92079_ok : checkTreeNode 11 72 10 [1,0,4,7,6,9,8,0,3,2] [] [] t92079 = true := by
  decide +kernel
def t92078 : CertTree := (.conflictDup 1 3 3 5)
theorem t92078_ok : checkTreeNode 11 72 10 [1,9,4,7,6,0,8,0,3,2] [] [] t92078 = true := by
  decide +kernel
def t92077 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t92077_ok : checkTreeNode 11 72 10 [1,0,4,7,6,0,8,0,3,2] [9] [] t92077 = true := by
  decide +kernel
def t92076 : CertTree := (.conflictDup 4 6 7 10)
theorem t92076_ok : checkTreeNode 11 72 10 [1,0,4,7,6,8,0,9,3,2] [] [] t92076 = true := by
  decide +kernel
def t92075 : CertTree := (.conflictDup 2 5 5 7)
theorem t92075_ok : checkTreeNode 11 72 10 [1,0,4,7,6,8,9,0,3,2] [] [] t92075 = true := by
  decide +kernel
def t92074 : CertTree := (.conflictDup 0 3 4 6)
theorem t92074_ok : checkTreeNode 11 72 10 [1,9,4,7,6,8,0,0,3,2] [] [] t92074 = true := by
  decide +kernel
def t92073 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92073_ok : checkTreeNode 11 72 10 [1,0,4,7,6,8,0,0,3,2] [9] [] t92073 = true := by
  decide +kernel
def t92072 : CertTree := (.conflictDup 0 3 7 9)
theorem t92072_ok : checkTreeNode 11 72 10 [1,7,4,0,6,0,0,9,3,2] [] [] t92072 = true := by
  decide +kernel
def t92071 : CertTree := (.branch false t131705 [(3,t131706),(5,t131707),(7,t131708)])
theorem t92071_ok : checkTreeNode 11 72 10 [1,7,4,0,6,0,9,0,3,2] [] [] t92071 = true := by
  dsimp only [t92071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131705_ok,t131706_ok,t131707_ok,t131708_ok]
  decide +kernel
def t92070 : CertTree := (.branch false t131701 [(3,t131702),(6,t131703),(7,t131704)])
theorem t92070_ok : checkTreeNode 11 72 10 [1,7,4,0,6,9,0,0,3,2] [] [] t92070 = true := by
  dsimp only [t92070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131701_ok,t131702_ok,t131703_ok,t131704_ok]
  decide +kernel
def t92069 : CertTree := (.dual 2 [(2,p 0x89e318c)] [])
theorem t92069_ok : checkTreeNode 11 72 10 [1,7,4,9,6,0,0,0,3,2] [] [] t92069 = true := by
  decide +kernel
def t92068 : CertTree := (.dual 2 [(1,p 0x44f18c6122106),(1,p 0x89e318c)] [])
theorem t92068_ok : checkTreeNode 11 72 10 [1,7,4,0,6,0,0,0,3,2] [9] [] t92068 = true := by
  decide +kernel
def t55784 : CertTree := (.branch false t92154 [(1,t92155),(3,t92156),(4,t92157)])
theorem t55784_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,8,7,3,2] [] [] t55784 = true := by
  dsimp only [t55784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92154_ok,t92155_ok,t92156_ok,t92157_ok]
  decide +kernel
def t55783 : CertTree := (.branch false t92150 [(1,t92151),(3,t92152),(6,t92153)])
theorem t55783_ok : checkTreeNode 11 72 9 [1,0,4,0,8,6,0,7,3,2] [] [] t55783 = true := by
  dsimp only [t55783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92150_ok,t92151_ok,t92152_ok,t92153_ok]
  decide +kernel
def t55782 : CertTree := (.conflictDup 2 4 7 10)
theorem t55782_ok : checkTreeNode 11 72 9 [1,0,4,8,0,6,0,7,3,2] [] [] t55782 = true := by
  decide +kernel
def t55781 : CertTree := (.conflictDup 1 3 7 10)
theorem t55781_ok : checkTreeNode 11 72 9 [1,8,4,0,0,6,0,7,3,2] [] [] t55781 = true := by
  decide +kernel
def t55780 : CertTree := (.dual 10000 [(806,p 0x2a51cc44d1883122082),(323,p 0x2239cc34b10830e1882),(645,p 0x39ce34b10830e1882),(323,p 0x39ce34910830e1882)] [])
theorem t55780_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,0,7,3,2] [8] [] t55780 = true := by
  decide +kernel
def t55779 : CertTree := (.conflictDup 5 7 7 10)
theorem t55779_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,7,8,3,2] [] [] t55779 = true := by
  decide +kernel
def t55778 : CertTree := (.branch false t92146 [(1,t92147),(3,t92148),(7,t92149)])
theorem t55778_ok : checkTreeNode 11 72 9 [1,0,4,0,8,6,7,0,3,2] [] [] t55778 = true := by
  dsimp only [t55778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92146_ok,t92147_ok,t92148_ok,t92149_ok]
  decide +kernel
def t55777 : CertTree := (.branch false t92142 [(1,t92143),(4,t92144),(7,t92145)])
theorem t55777_ok : checkTreeNode 11 72 9 [1,0,4,8,0,6,7,0,3,2] [] [] t55777 = true := by
  dsimp only [t55777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92142_ok,t92143_ok,t92144_ok,t92145_ok]
  decide +kernel
def t55776 : CertTree := (.conflictDup 0 3 5 7)
theorem t55776_ok : checkTreeNode 11 72 9 [1,8,4,0,0,6,7,0,3,2] [] [] t55776 = true := by
  decide +kernel
def t55775 : CertTree := (.branch false t92137 [(1,t92138),(3,t92139),(4,t92140),(7,t92141)])
theorem t55775_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,7,0,3,2] [8] [] t55775 = true := by
  dsimp only [t55775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92137_ok,t92138_ok,t92139_ok,t92140_ok,t92141_ok]
  decide +kernel
def t55774 : CertTree := (.conflictDup 4 6 7 10)
theorem t55774_ok : checkTreeNode 11 72 9 [1,0,4,0,7,6,0,8,3,2] [] [] t55774 = true := by
  decide +kernel
def t55773 : CertTree := (.branch false t92133 [(1,t92134),(3,t92135),(7,t92136)])
theorem t55773_ok : checkTreeNode 11 72 9 [1,0,4,0,7,6,8,0,3,2] [] [] t55773 = true := by
  dsimp only [t55773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92133_ok,t92134_ok,t92135_ok,t92136_ok]
  decide +kernel
def t55772 : CertTree := (.branch false t92129 [(1,t92130),(6,t92131),(7,t92132)])
theorem t55772_ok : checkTreeNode 11 72 9 [1,0,4,8,7,6,0,0,3,2] [] [] t55772 = true := by
  dsimp only [t55772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92129_ok,t92130_ok,t92131_ok,t92132_ok]
  decide +kernel
def t55771 : CertTree := (.conflictDup 0 3 4 6)
theorem t55771_ok : checkTreeNode 11 72 9 [1,8,4,0,7,6,0,0,3,2] [] [] t55771 = true := by
  decide +kernel
def t55770 : CertTree := (.branch false t92124 [(1,t92125),(3,t92126),(6,t92127),(7,t92128)])
theorem t55770_ok : checkTreeNode 11 72 9 [1,0,4,0,7,6,0,0,3,2] [8] [] t55770 = true := by
  dsimp only [t55770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92124_ok,t92125_ok,t92126_ok,t92127_ok,t92128_ok]
  decide +kernel
def t55769 : CertTree := (.conflictDup 2 4 7 9)
theorem t55769_ok : checkTreeNode 11 72 9 [1,0,4,7,0,6,0,8,3,2] [] [] t55769 = true := by
  decide +kernel
def t55768 : CertTree := (.branch false t92120 [(1,t92121),(4,t92122),(7,t92123)])
theorem t55768_ok : checkTreeNode 11 72 9 [1,0,4,7,0,6,8,0,3,2] [] [] t55768 = true := by
  dsimp only [t55768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92120_ok,t92121_ok,t92122_ok,t92123_ok]
  decide +kernel
def t55767 : CertTree := (.branch false t92116 [(1,t92117),(6,t92118),(7,t92119)])
theorem t55767_ok : checkTreeNode 11 72 9 [1,0,4,7,8,6,0,0,3,2] [] [] t55767 = true := by
  dsimp only [t55767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92116_ok,t92117_ok,t92118_ok,t92119_ok]
  decide +kernel
def t55766 : CertTree := (.advance 0 2 t92115)
theorem t55766_ok : checkTreeNode 11 72 9 [1,8,4,7,0,6,0,0,3,2] [] [] t55766 = true := by
  dsimp only [t55766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92115_ok]
  decide +kernel
def t55765 : CertTree := (.dual 10001 [(349,p 0x55520e61e314818a3122082),(814,p 0x55520e61e314814a3122082),(349,p 0x5511ce61e314814a3122082),(116,p 0x2a78e730d14a40e1882),(116,p 0x89e39cc18a50e1882)] [])
theorem t55765_ok : checkTreeNode 11 72 9 [1,0,4,7,0,6,0,0,3,2] [8] [] t55765 = true := by
  decide +kernel
def t55764 : CertTree := (.branch false t92110 [(3,t92111),(4,t92112),(6,t92113),(7,t92114)])
theorem t55764_ok : checkTreeNode 11 72 9 [1,7,4,0,0,6,0,0,3,2] [] [] t55764 = true := by
  dsimp only [t55764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92110_ok,t92111_ok,t92112_ok,t92113_ok,t92114_ok]
  decide +kernel
def t55763 : CertTree := (.branch false t92106 [(1,t92107),(3,t92108),(5,t92109)])
theorem t55763_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,8,7,3,2] [] [] t55763 = true := by
  dsimp only [t55763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92106_ok,t92107_ok,t92108_ok,t92109_ok]
  decide +kernel
def t55762 : CertTree := (.branch false t92102 [(1,t92103),(3,t92104),(6,t92105)])
theorem t55762_ok : checkTreeNode 11 72 9 [1,0,4,0,6,8,0,7,3,2] [] [] t55762 = true := by
  dsimp only [t55762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92102_ok,t92103_ok,t92104_ok,t92105_ok]
  decide +kernel
def t55761 : CertTree := (.conflictDup 2 4 7 10)
theorem t55761_ok : checkTreeNode 11 72 9 [1,0,4,8,6,0,0,7,3,2] [] [] t55761 = true := by
  decide +kernel
def t55760 : CertTree := (.conflictDup 1 3 7 10)
theorem t55760_ok : checkTreeNode 11 72 9 [1,8,4,0,6,0,0,7,3,2] [] [] t55760 = true := by
  decide +kernel
def t55759 : CertTree := (.dual 20 [(2,p 0x2a78e628d14830e1882),(2,p 0x2278c628b14830e1882),(1,p 0x79e318a14840e1882)] [])
theorem t55759_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,0,7,3,2] [8] [] t55759 = true := by
  decide +kernel
def t55758 : CertTree := (.branch false t92098 [(1,t92099),(3,t92100),(5,t92101)])
theorem t55758_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,7,8,3,2] [] [] t55758 = true := by
  dsimp only [t55758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92098_ok,t92099_ok,t92100_ok,t92101_ok]
  decide +kernel
def t55757 : CertTree := (.branch false t92094 [(1,t92095),(3,t92096),(7,t92097)])
theorem t55757_ok : checkTreeNode 11 72 9 [1,0,4,0,6,8,7,0,3,2] [] [] t55757 = true := by
  dsimp only [t55757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92094_ok,t92095_ok,t92096_ok,t92097_ok]
  decide +kernel
def t55756 : CertTree := (.branch false t92090 [(1,t92091),(5,t92092),(7,t92093)])
theorem t55756_ok : checkTreeNode 11 72 9 [1,0,4,8,6,0,7,0,3,2] [] [] t55756 = true := by
  dsimp only [t55756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92090_ok,t92091_ok,t92092_ok,t92093_ok]
  decide +kernel
def t55755 : CertTree := (.advance 0 2 t92089)
theorem t55755_ok : checkTreeNode 11 72 9 [1,8,4,0,6,0,7,0,3,2] [] [] t55755 = true := by
  dsimp only [t55755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92089_ok]
  decide +kernel
def t55754 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t55754_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,7,0,3,2] [8] [] t55754 = true := by
  decide +kernel
def t55753 : CertTree := (.conflictDup 4 6 7 10)
theorem t55753_ok : checkTreeNode 11 72 9 [1,0,4,0,6,7,0,8,3,2] [] [] t55753 = true := by
  decide +kernel
def t55752 : CertTree := (.branch false t92085 [(1,t92086),(3,t92087),(7,t92088)])
theorem t55752_ok : checkTreeNode 11 72 9 [1,0,4,0,6,7,8,0,3,2] [] [] t55752 = true := by
  dsimp only [t55752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92085_ok,t92086_ok,t92087_ok,t92088_ok]
  decide +kernel
def t55751 : CertTree := (.branch false t92081 [(1,t92082),(6,t92083),(7,t92084)])
theorem t55751_ok : checkTreeNode 11 72 9 [1,0,4,8,6,7,0,0,3,2] [] [] t55751 = true := by
  dsimp only [t55751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92081_ok,t92082_ok,t92083_ok,t92084_ok]
  decide +kernel
def t55750 : CertTree := (.conflictDup 0 3 4 6)
theorem t55750_ok : checkTreeNode 11 72 9 [1,8,4,0,6,7,0,0,3,2] [] [] t55750 = true := by
  decide +kernel
def t55749 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t55749_ok : checkTreeNode 11 72 9 [1,0,4,0,6,7,0,0,3,2] [8] [] t55749 = true := by
  decide +kernel
def t55748 : CertTree := (.conflictDup 3 5 7 10)
theorem t55748_ok : checkTreeNode 11 72 9 [1,0,4,7,6,0,0,8,3,2] [] [] t55748 = true := by
  decide +kernel
def t55747 : CertTree := (.branch false t92077 [(1,t92078),(5,t92079),(7,t92080)])
theorem t55747_ok : checkTreeNode 11 72 9 [1,0,4,7,6,0,8,0,3,2] [] [] t55747 = true := by
  dsimp only [t55747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92077_ok,t92078_ok,t92079_ok,t92080_ok]
  decide +kernel
def t55746 : CertTree := (.branch false t92073 [(1,t92074),(6,t92075),(7,t92076)])
theorem t55746_ok : checkTreeNode 11 72 9 [1,0,4,7,6,8,0,0,3,2] [] [] t55746 = true := by
  dsimp only [t55746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92073_ok,t92074_ok,t92075_ok,t92076_ok]
  decide +kernel
def t55745 : CertTree := (.conflictDup 0 3 3 5)
theorem t55745_ok : checkTreeNode 11 72 9 [1,8,4,7,6,0,0,0,3,2] [] [] t55745 = true := by
  decide +kernel
def t55744 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t55744_ok : checkTreeNode 11 72 9 [1,0,4,7,6,0,0,0,3,2] [8] [] t55744 = true := by
  decide +kernel
def t55743 : CertTree := (.branch false t92068 [(3,t92069),(5,t92070),(6,t92071),(7,t92072)])
theorem t55743_ok : checkTreeNode 11 72 9 [1,7,4,0,6,0,0,0,3,2] [] [] t55743 = true := by
  dsimp only [t55743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92068_ok,t92069_ok,t92070_ok,t92071_ok,t92072_ok]
  decide +kernel
def t28812 : CertTree := (.branch false t55780 [(1,t55781),(3,t55782),(4,t55783),(6,t55784)])
theorem t28812_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,0,7,3,2] [] [] t28812 = true := by
  dsimp only [t28812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55780_ok,t55781_ok,t55782_ok,t55783_ok,t55784_ok]
  decide +kernel
def t28811 : CertTree := (.branch false t55775 [(1,t55776),(3,t55777),(4,t55778),(7,t55779)])
theorem t28811_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,7,0,3,2] [] [] t28811 = true := by
  dsimp only [t28811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55775_ok,t55776_ok,t55777_ok,t55778_ok,t55779_ok]
  decide +kernel
def t28810 : CertTree := (.branch false t55770 [(1,t55771),(3,t55772),(6,t55773),(7,t55774)])
theorem t28810_ok : checkTreeNode 11 72 8 [1,0,4,0,7,6,0,0,3,2] [] [] t28810 = true := by
  dsimp only [t28810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55770_ok,t55771_ok,t55772_ok,t55773_ok,t55774_ok]
  decide +kernel
def t28809 : CertTree := (.branch false t55765 [(1,t55766),(4,t55767),(6,t55768),(7,t55769)])
theorem t28809_ok : checkTreeNode 11 72 8 [1,0,4,7,0,6,0,0,3,2] [] [] t28809 = true := by
  dsimp only [t28809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55765_ok,t55766_ok,t55767_ok,t55768_ok,t55769_ok]
  decide +kernel
def t28808 : CertTree := (.advance 0 2 t55764)
theorem t28808_ok : checkTreeNode 11 72 8 [1,7,4,0,0,6,0,0,3,2] [] [] t28808 = true := by
  dsimp only [t28808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55764_ok]
  decide +kernel
def t28807 : CertTree := (.dual 10000 [(714,p 0xaaa49cc3cd1883122082),(1429,p 0xa9e39cc34b10830e1882),(714,p 0x739c294a)] [])
theorem t28807_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,0,0,3,2] [7] [] t28807 = true := by
  decide +kernel
def t28806 : CertTree := (.branch false t55759 [(1,t55760),(3,t55761),(5,t55762),(6,t55763)])
theorem t28806_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,0,7,3,2] [] [] t28806 = true := by
  dsimp only [t28806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55759_ok,t55760_ok,t55761_ok,t55762_ok,t55763_ok]
  decide +kernel
def t28805 : CertTree := (.branch false t55754 [(1,t55755),(3,t55756),(5,t55757),(7,t55758)])
theorem t28805_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,7,0,3,2] [] [] t28805 = true := by
  dsimp only [t28805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55754_ok,t55755_ok,t55756_ok,t55757_ok,t55758_ok]
  decide +kernel
def t28804 : CertTree := (.branch false t55749 [(1,t55750),(3,t55751),(6,t55752),(7,t55753)])
theorem t28804_ok : checkTreeNode 11 72 8 [1,0,4,0,6,7,0,0,3,2] [] [] t28804 = true := by
  dsimp only [t28804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55749_ok,t55750_ok,t55751_ok,t55752_ok,t55753_ok]
  decide +kernel
def t28803 : CertTree := (.branch false t55744 [(1,t55745),(5,t55746),(6,t55747),(7,t55748)])
theorem t28803_ok : checkTreeNode 11 72 8 [1,0,4,7,6,0,0,0,3,2] [] [] t28803 = true := by
  dsimp only [t28803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55744_ok,t55745_ok,t55746_ok,t55747_ok,t55748_ok]
  decide +kernel
def t28802 : CertTree := (.advance 0 2 t55743)
theorem t28802_ok : checkTreeNode 11 72 8 [1,7,4,0,6,0,0,0,3,2] [] [] t28802 = true := by
  dsimp only [t28802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55743_ok]
  decide +kernel
def t28801 : CertTree := (.dual 8 [(1,p 0xaa678e628b14830e1882),(1,p 0xa9e78c628b14830e1882),(1,p 0x1e318c)] [])
theorem t28801_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,0,0,3,2] [7] [] t28801 = true := by
  decide +kernel
def t12050 : CertTree := (.branch false t28807 [(1,t28808),(3,t28809),(4,t28810),(6,t28811),(7,t28812)])
theorem t12050_ok : checkTreeNode 11 72 7 [1,0,4,0,0,6,0,0,3,2] [] [] t12050 = true := by
  dsimp only [t12050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28807_ok,t28808_ok,t28809_ok,t28810_ok,t28811_ok,t28812_ok]
  decide +kernel
def t12049 : CertTree := (.branch false t28801 [(1,t28802),(3,t28803),(5,t28804),(6,t28805),(7,t28806)])
theorem t12049_ok : checkTreeNode 11 72 7 [1,0,4,0,6,0,0,0,3,2] [] [] t12049 = true := by
  dsimp only [t12049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28801_ok,t28802_ok,t28803_ok,t28804_ok,t28805_ok,t28806_ok]
  decide +kernel
end Pure11L72
