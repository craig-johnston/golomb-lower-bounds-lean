import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224951 : CertTree := (.conflictDup 3 5 7 9)
theorem t224951_ok : checkTreeNode 11 72 15 [8,3,1,14,6,10,5,13,7,2] [] [] t224951 = true := by
  decide +kernel
def t224950 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224950_ok : checkTreeNode 11 72 15 [8,3,1,0,6,10,5,13,7,2] [14] [] t224950 = true := by
  decide +kernel
def t218095 : CertTree := (.branch false t224950 [(3,t224951)])
theorem t218095_ok : checkTreeNode 11 72 14 [8,3,1,0,6,10,5,13,7,2] [] [] t218095 = true := by
  dsimp only [t218095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224950_ok,t224951_ok]
  decide +kernel
def t218094 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t218094_ok : checkTreeNode 11 72 14 [8,3,1,13,6,10,5,0,7,2] [] [] t218094 = true := by
  decide +kernel
def t218093 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t218093_ok : checkTreeNode 11 72 14 [8,3,1,0,6,10,5,0,7,2] [13] [] t218093 = true := by
  decide +kernel
def t203755 : CertTree := (.dual 3 [(1,p 0x24420c2104)] [])
theorem t203755_ok : checkTreeNode 11 72 13 [6,3,1,0,8,7,11,5,12,2] [] [] t203755 = true := by
  decide +kernel
def t203754 : CertTree := (.conflictDup 1 4 6 8)
theorem t203754_ok : checkTreeNode 11 72 13 [6,3,1,12,8,7,11,5,0,2] [] [] t203754 = true := by
  decide +kernel
def t203753 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203753_ok : checkTreeNode 11 72 13 [6,3,1,0,8,7,11,5,0,2] [12] [] t203753 = true := by
  decide +kernel
def t203752 : CertTree := (.conflictDup 5 7 7 10)
theorem t203752_ok : checkTreeNode 11 72 13 [6,3,1,0,7,8,11,5,12,2] [] [] t203752 = true := by
  decide +kernel
def t203751 : CertTree := (.conflictDup 1 4 6 8)
theorem t203751_ok : checkTreeNode 11 72 13 [6,3,1,12,7,8,11,5,0,2] [] [] t203751 = true := by
  decide +kernel
def t203750 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203750_ok : checkTreeNode 11 72 13 [6,3,1,0,7,8,11,5,0,2] [12] [] t203750 = true := by
  decide +kernel
def t203749 : CertTree := (.branch false t218093 [(3,t218094),(7,t218095)])
theorem t203749_ok : checkTreeNode 11 72 13 [8,3,1,0,6,10,5,0,7,2] [] [] t203749 = true := by
  dsimp only [t203749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218093_ok,t218094_ok,t218095_ok]
  decide +kernel
def t178608 : CertTree := (.conflictDup 3 5 7 9)
theorem t178608_ok : checkTreeNode 11 72 12 [2,0,5,1,11,10,8,9,3,4] [] [] t178608 = true := by
  decide +kernel
def t178607 : CertTree := (.conflictDup 1 3 7 10)
theorem t178607_ok : checkTreeNode 11 72 12 [2,11,5,1,0,10,8,9,3,4] [] [] t178607 = true := by
  decide +kernel
def t178606 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t178606_ok : checkTreeNode 11 72 12 [2,0,5,1,0,10,8,9,3,4] [11] [] t178606 = true := by
  decide +kernel
def t178605 : CertTree := (.conflictDup 3 5 7 9)
theorem t178605_ok : checkTreeNode 11 72 12 [2,0,5,1,11,8,10,9,3,4] [] [] t178605 = true := by
  decide +kernel
def t178604 : CertTree := (.conflictDup 1 3 7 10)
theorem t178604_ok : checkTreeNode 11 72 12 [2,11,5,1,0,8,10,9,3,4] [] [] t178604 = true := by
  decide +kernel
def t178603 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t178603_ok : checkTreeNode 11 72 12 [2,0,5,1,0,8,10,9,3,4] [11] [] t178603 = true := by
  decide +kernel
def t177858 : CertTree := (.conflictDup 5 7 7 10)
theorem t177858_ok : checkTreeNode 11 72 12 [9,3,1,0,6,8,10,11,5,2] [] [] t177858 = true := by
  decide +kernel
def t177857 : CertTree := (.conflictDup 2 5 5 7)
theorem t177857_ok : checkTreeNode 11 72 12 [9,3,1,11,6,8,10,0,5,2] [] [] t177857 = true := by
  decide +kernel
def t177856 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t177856_ok : checkTreeNode 11 72 12 [9,3,1,0,6,8,10,0,5,2] [11] [] t177856 = true := by
  decide +kernel
def t177855 : CertTree := (.dual 3 [(1,p 0x2239cc24420c2104)] [])
theorem t177855_ok : checkTreeNode 11 72 12 [6,3,1,0,8,7,0,5,11,2] [] [] t177855 = true := by
  decide +kernel
def t177854 : CertTree := (.branch false t203753 [(3,t203754),(8,t203755)])
theorem t177854_ok : checkTreeNode 11 72 12 [6,3,1,0,8,7,11,5,0,2] [] [] t177854 = true := by
  dsimp only [t177854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203753_ok,t203754_ok,t203755_ok]
  decide +kernel
def t177853 : CertTree := (.conflictDup 1 4 4 6)
theorem t177853_ok : checkTreeNode 11 72 12 [6,3,1,11,8,7,0,5,0,2] [] [] t177853 = true := by
  decide +kernel
def t177852 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177852_ok : checkTreeNode 11 72 12 [6,3,1,0,8,7,0,5,0,2] [11] [] t177852 = true := by
  decide +kernel
def t177851 : CertTree := (.dual 3 [(1,p 0x2239cc24420c2104)] [])
theorem t177851_ok : checkTreeNode 11 72 12 [6,3,1,0,7,8,0,5,11,2] [] [] t177851 = true := by
  decide +kernel
def t177850 : CertTree := (.branch false t203750 [(3,t203751),(8,t203752)])
theorem t177850_ok : checkTreeNode 11 72 12 [6,3,1,0,7,8,11,5,0,2] [] [] t177850 = true := by
  dsimp only [t177850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203750_ok,t203751_ok,t203752_ok]
  decide +kernel
def t177849 : CertTree := (.conflictDup 1 4 4 6)
theorem t177849_ok : checkTreeNode 11 72 12 [6,3,1,11,7,8,0,5,0,2] [] [] t177849 = true := by
  decide +kernel
def t177848 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177848_ok : checkTreeNode 11 72 12 [6,3,1,0,7,8,0,5,0,2] [11] [] t177848 = true := by
  decide +kernel
def t177847 : CertTree := (.advance 0 3 t203749)
theorem t177847_ok : checkTreeNode 11 72 12 [8,3,1,0,6,10,5,0,7,2] [] [] t177847 = true := by
  dsimp only [t177847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203749_ok]
  decide +kernel
def t144771 : CertTree := (.branch false t178606 [(1,t178607),(4,t178608)])
theorem t144771_ok : checkTreeNode 11 72 11 [2,0,5,1,0,10,8,9,3,4] [] [] t144771 = true := by
  dsimp only [t144771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178606_ok,t178607_ok,t178608_ok]
  decide +kernel
def t144770 : CertTree := (.conflictDup 2 5 7 10)
theorem t144770_ok : checkTreeNode 11 72 11 [2,0,5,1,10,0,8,9,3,4] [] [] t144770 = true := by
  decide +kernel
def t144769 : CertTree := (.conflictDup 1 4 7 10)
theorem t144769_ok : checkTreeNode 11 72 11 [2,10,5,1,0,0,8,9,3,4] [] [] t144769 = true := by
  decide +kernel
def t144768 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t144768_ok : checkTreeNode 11 72 11 [2,0,5,1,0,0,8,9,3,4] [10] [] t144768 = true := by
  decide +kernel
def t144767 : CertTree := (.conflictDup 5 7 7 10)
theorem t144767_ok : checkTreeNode 11 72 11 [2,0,5,1,0,9,8,10,3,4] [] [] t144767 = true := by
  decide +kernel
def t144766 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t144766_ok : checkTreeNode 11 72 11 [2,0,5,1,10,9,8,0,3,4] [] [] t144766 = true := by
  decide +kernel
def t144765 : CertTree := (.conflictDup 0 3 5 7)
theorem t144765_ok : checkTreeNode 11 72 11 [2,10,5,1,0,9,8,0,3,4] [] [] t144765 = true := by
  decide +kernel
def t144764 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144764_ok : checkTreeNode 11 72 11 [2,0,5,1,0,9,8,0,3,4] [10] [] t144764 = true := by
  decide +kernel
def t144763 : CertTree := (.branch false t178603 [(1,t178604),(4,t178605)])
theorem t144763_ok : checkTreeNode 11 72 11 [2,0,5,1,0,8,10,9,3,4] [] [] t144763 = true := by
  dsimp only [t144763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178603_ok,t178604_ok,t178605_ok]
  decide +kernel
def t144762 : CertTree := (.conflictDup 2 5 7 10)
theorem t144762_ok : checkTreeNode 11 72 11 [2,0,5,1,10,8,0,9,3,4] [] [] t144762 = true := by
  decide +kernel
def t144761 : CertTree := (.conflictDup 1 4 7 10)
theorem t144761_ok : checkTreeNode 11 72 11 [2,10,5,1,0,8,0,9,3,4] [] [] t144761 = true := by
  decide +kernel
def t144760 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t144760_ok : checkTreeNode 11 72 11 [2,0,5,1,0,8,0,9,3,4] [10] [] t144760 = true := by
  decide +kernel
def t144759 : CertTree := (.conflictDup 5 7 7 10)
theorem t144759_ok : checkTreeNode 11 72 11 [2,0,5,1,0,8,9,10,3,4] [] [] t144759 = true := by
  decide +kernel
def t144758 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t144758_ok : checkTreeNode 11 72 11 [2,0,5,1,10,8,9,0,3,4] [] [] t144758 = true := by
  decide +kernel
def t144757 : CertTree := (.conflictDup 0 3 5 7)
theorem t144757_ok : checkTreeNode 11 72 11 [2,10,5,1,0,8,9,0,3,4] [] [] t144757 = true := by
  decide +kernel
def t144756 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144756_ok : checkTreeNode 11 72 11 [2,0,5,1,0,8,9,0,3,4] [10] [] t144756 = true := by
  decide +kernel
def t143729 : CertTree := (.dual 3 [(1,p 0x2239cc24420c2104)] [])
theorem t143729_ok : checkTreeNode 11 72 11 [9,3,1,0,6,8,0,10,5,2] [] [] t143729 = true := by
  decide +kernel
def t143728 : CertTree := (.branch false t177856 [(3,t177857),(7,t177858)])
theorem t143728_ok : checkTreeNode 11 72 11 [9,3,1,0,6,8,10,0,5,2] [] [] t143728 = true := by
  dsimp only [t143728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177856_ok,t177857_ok,t177858_ok]
  decide +kernel
def t143727 : CertTree := (.conflictDup 1 4 4 6)
theorem t143727_ok : checkTreeNode 11 72 11 [9,3,1,10,6,8,0,0,5,2] [] [] t143727 = true := by
  decide +kernel
def t143726 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t143726_ok : checkTreeNode 11 72 11 [9,3,1,0,6,8,0,0,5,2] [10] [] t143726 = true := by
  decide +kernel
def t143725 : CertTree := (.branch false t177852 [(3,t177853),(6,t177854),(8,t177855)])
theorem t143725_ok : checkTreeNode 11 72 11 [6,3,1,0,8,7,0,5,0,2] [] [] t143725 = true := by
  dsimp only [t143725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177852_ok,t177853_ok,t177854_ok,t177855_ok]
  decide +kernel
def t143724 : CertTree := (.branch false t177848 [(3,t177849),(6,t177850),(8,t177851)])
theorem t143724_ok : checkTreeNode 11 72 11 [6,3,1,0,7,8,0,5,0,2] [] [] t143724 = true := by
  dsimp only [t143724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177848_ok,t177849_ok,t177850_ok,t177851_ok]
  decide +kernel
def t143723 : CertTree := (.dual 10 [(2,p 0x1e398a2c520c2104),(1,p 0x1a318a)] [])
theorem t143723_ok : checkTreeNode 11 72 11 [8,3,1,0,6,0,5,10,7,2] [] [] t143723 = true := by
  decide +kernel
def t143722 : CertTree := (.advance 0 2 t177847)
theorem t143722_ok : checkTreeNode 11 72 11 [8,3,1,0,6,10,5,0,7,2] [] [] t143722 = true := by
  dsimp only [t143722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177847_ok]
  decide +kernel
def t143721 : CertTree := (.conflictDup 0 2 2 4)
theorem t143721_ok : checkTreeNode 11 72 11 [8,3,1,10,6,0,5,0,7,2] [] [] t143721 = true := by
  decide +kernel
def t143720 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143720_ok : checkTreeNode 11 72 11 [8,3,1,0,6,0,5,0,7,2] [10] [] t143720 = true := by
  decide +kernel
def t105542 : CertTree := (.branch false t144768 [(1,t144769),(4,t144770),(5,t144771)])
theorem t105542_ok : checkTreeNode 11 72 10 [2,0,5,1,0,0,8,9,3,4] [] [] t105542 = true := by
  dsimp only [t105542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144768_ok,t144769_ok,t144770_ok,t144771_ok]
  decide +kernel
def t105541 : CertTree := (.branch false t144764 [(1,t144765),(4,t144766),(7,t144767)])
theorem t105541_ok : checkTreeNode 11 72 10 [2,0,5,1,0,9,8,0,3,4] [] [] t105541 = true := by
  dsimp only [t105541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144764_ok,t144765_ok,t144766_ok,t144767_ok]
  decide +kernel
def t105540 : CertTree := (.dual 8 [(1,p 0x2a520e447314398818c3162882),(1,p 0x4210)] [])
theorem t105540_ok : checkTreeNode 11 72 10 [2,0,5,1,9,0,8,0,3,4] [] [] t105540 = true := by
  decide +kernel
def t105539 : CertTree := (.dual 10000 [(3333,p 0x14840f2c52902946),(3334,p 0x318c)] [])
theorem t105539_ok : checkTreeNode 11 72 10 [2,9,5,1,0,0,8,0,3,4] [] [] t105539 = true := by
  decide +kernel
def t105538 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t105538_ok : checkTreeNode 11 72 10 [2,0,5,1,0,0,8,0,3,4] [9] [] t105538 = true := by
  decide +kernel
def t105537 : CertTree := (.branch false t144760 [(1,t144761),(4,t144762),(6,t144763)])
theorem t105537_ok : checkTreeNode 11 72 10 [2,0,5,1,0,8,0,9,3,4] [] [] t105537 = true := by
  dsimp only [t105537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144760_ok,t144761_ok,t144762_ok,t144763_ok]
  decide +kernel
def t105536 : CertTree := (.branch false t144756 [(1,t144757),(4,t144758),(7,t144759)])
theorem t105536_ok : checkTreeNode 11 72 10 [2,0,5,1,0,8,9,0,3,4] [] [] t105536 = true := by
  dsimp only [t105536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144756_ok,t144757_ok,t144758_ok,t144759_ok]
  decide +kernel
def t105535 : CertTree := (.dual 10002 [(714,p 0x2aa92730739439c81ce3162882),(715,p 0x5531ce6122082)] [])
theorem t105535_ok : checkTreeNode 11 72 10 [2,0,5,1,9,8,0,0,3,4] [] [] t105535 = true := by
  decide +kernel
def t105534 : CertTree := (.dual 10000 [(2222,p 0xa9e39cc3452902946),(1111,p 0x153c7398294a),(3334,p 0x39ce)] [])
theorem t105534_ok : checkTreeNode 11 72 10 [2,9,5,1,0,8,0,0,3,4] [] [] t105534 = true := by
  decide +kernel
def t105533 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t105533_ok : checkTreeNode 11 72 10 [2,0,5,1,0,8,0,0,3,4] [9] [] t105533 = true := by
  decide +kernel
def t104320 : CertTree := (.conflictDup 4 6 7 9)
theorem t104320_ok : checkTreeNode 11 72 10 [0,3,1,0,6,8,0,9,5,2] [] [] t104320 = true := by
  decide +kernel
def t104319 : CertTree := (.dual 5 [(1,p 0xa92838b1483084107)] [])
theorem t104319_ok : checkTreeNode 11 72 10 [0,3,1,0,6,8,9,0,5,2] [] [] t104319 = true := by
  decide +kernel
def t104318 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t104318_ok : checkTreeNode 11 72 10 [0,3,1,9,6,8,0,0,5,2] [] [] t104318 = true := by
  decide +kernel
def t104317 : CertTree := (.branch false t143726 [(3,t143727),(6,t143728),(7,t143729)])
theorem t104317_ok : checkTreeNode 11 72 10 [9,3,1,0,6,8,0,0,5,2] [] [] t104317 = true := by
  dsimp only [t104317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143726_ok,t143727_ok,t143728_ok,t143729_ok]
  decide +kernel
def t104316 : CertTree := (.dual 30 [(1,p 0x55528e610728f18830a410b),(2,p 0x55520e60e728d1483084109),(2,p 0x54f1ce60a4207),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t104316_ok : checkTreeNode 11 72 10 [0,3,1,0,6,8,0,0,5,2] [9] [] t104316 = true := by
  decide +kernel
def t104315 : CertTree := (.conflictDup 0 3 8 10)
theorem t104315_ok : checkTreeNode 11 72 10 [7,3,1,0,6,8,0,5,9,2] [] [] t104315 = true := by
  decide +kernel
def t104314 : CertTree := (.conflictDup 4 6 6 8)
theorem t104314_ok : checkTreeNode 11 72 10 [7,3,1,0,6,8,9,5,0,2] [] [] t104314 = true := by
  decide +kernel
def t104313 : CertTree := (.conflictDup 0 2 2 4)
theorem t104313_ok : checkTreeNode 11 72 10 [7,3,1,9,6,8,0,5,0,2] [] [] t104313 = true := by
  decide +kernel
def t104312 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t104312_ok : checkTreeNode 11 72 10 [7,3,1,0,6,8,0,5,0,2] [9] [] t104312 = true := by
  decide +kernel
def t104311 : CertTree := (.advance 0 3 t143725)
theorem t104311_ok : checkTreeNode 11 72 10 [6,3,1,0,8,7,0,5,0,2] [] [] t104311 = true := by
  dsimp only [t104311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143725_ok]
  decide +kernel
def t104310 : CertTree := (.advance 0 3 t143724)
theorem t104310_ok : checkTreeNode 11 72 10 [6,3,1,0,7,8,0,5,0,2] [] [] t104310 = true := by
  dsimp only [t104310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143724_ok]
  decide +kernel
def t104309 : CertTree := (.branch false t143720 [(3,t143721),(5,t143722),(7,t143723)])
theorem t104309_ok : checkTreeNode 11 72 10 [8,3,1,0,6,0,5,0,7,2] [] [] t104309 = true := by
  dsimp only [t104309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143720_ok,t143721_ok,t143722_ok,t143723_ok]
  decide +kernel
def t66474 : CertTree := (.dual 6 [(1,p 0x2a89a314818a3122082)] [])
theorem t66474_ok : checkTreeNode 11 72 9 [2,0,5,1,0,0,0,8,3,4] [] [] t66474 = true := by
  decide +kernel
def t66473 : CertTree := (.branch false t105538 [(1,t105539),(4,t105540),(5,t105541),(7,t105542)])
theorem t66473_ok : checkTreeNode 11 72 9 [2,0,5,1,0,0,8,0,3,4] [] [] t66473 = true := by
  dsimp only [t66473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105538_ok,t105539_ok,t105540_ok,t105541_ok,t105542_ok]
  decide +kernel
def t66472 : CertTree := (.branch false t105533 [(1,t105534),(4,t105535),(6,t105536),(7,t105537)])
theorem t66472_ok : checkTreeNode 11 72 9 [2,0,5,1,0,8,0,0,3,4] [] [] t66472 = true := by
  dsimp only [t66472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105533_ok,t105534_ok,t105535_ok,t105536_ok,t105537_ok]
  decide +kernel
def t66471 : CertTree := (.dual 8 [(1,p 0x5553c7314398818c3162882),(1,p 0x99e318c)] [])
theorem t66471_ok : checkTreeNode 11 72 9 [2,0,5,1,8,0,0,0,3,4] [] [] t66471 = true := by
  decide +kernel
def t66470 : CertTree := (.dual 5 [(1,p 0xaa279a2948),(1,p 0x2279a294a),(1,p 0x79a294a)] [])
theorem t66470_ok : checkTreeNode 11 72 9 [2,8,5,1,0,0,0,0,3,4] [] [] t66470 = true := by
  decide +kernel
def t66469 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t66469_ok : checkTreeNode 11 72 9 [2,0,5,1,0,0,0,0,3,4] [8] [] t66469 = true := by
  decide +kernel
def t65357 : CertTree := (.dual 16 [(1,p 0x2a78e628b14830a4107),(1,p 0x2a78e628b1483084107),(1,p 0x2678c628b1483084107),(5,p 0xc6303)] [])
theorem t65357_ok : checkTreeNode 11 72 9 [0,3,1,0,6,0,0,8,5,2] [] [] t65357 = true := by
  decide +kernel
def t65356 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628b14830a4107),(3333,p 0xc6303)] [])
theorem t65356_ok : checkTreeNode 11 72 9 [0,3,1,0,6,0,8,0,5,2] [] [] t65356 = true := by
  decide +kernel
def t65355 : CertTree := (.branch false t104316 [(0,t104317),(3,t104318),(6,t104319),(7,t104320)])
theorem t65355_ok : checkTreeNode 11 72 9 [0,3,1,0,6,8,0,0,5,2] [] [] t65355 = true := by
  dsimp only [t65355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104316_ok,t104317_ok,t104318_ok,t104319_ok,t104320_ok]
  decide +kernel
def t65354 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t65354_ok : checkTreeNode 11 72 9 [0,3,1,8,6,0,0,0,5,2] [] [] t65354 = true := by
  decide +kernel
def t65353 : CertTree := (.dual 10003 [(1429,p 0x5513c731458a41852082102),(4285,p 0x89e318c)] [])
theorem t65353_ok : checkTreeNode 11 72 9 [8,3,1,0,6,0,0,0,5,2] [] [] t65353 = true := by
  decide +kernel
def t65352 : CertTree := (.dual 30 [(1,p 0xaaaa90628f18830a410b),(2,p 0xaaa88e628d1483084109),(2,p 0x153cf18c50a4207),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t65352_ok : checkTreeNode 11 72 9 [0,3,1,0,6,0,0,0,5,2] [8] [] t65352 = true := by
  decide +kernel
def t65351 : CertTree := (.conflictDup 0 2 8 10)
theorem t65351_ok : checkTreeNode 11 72 9 [7,3,1,0,6,0,0,5,8,2] [] [] t65351 = true := by
  decide +kernel
def t65350 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e44831458a41852082102),(1428,p 0x94a4318c)] [])
theorem t65350_ok : checkTreeNode 11 72 9 [7,3,1,0,6,0,8,5,0,2] [] [] t65350 = true := by
  decide +kernel
def t65349 : CertTree := (.branch false t104312 [(3,t104313),(6,t104314),(8,t104315)])
theorem t65349_ok : checkTreeNode 11 72 9 [7,3,1,0,6,8,0,5,0,2] [] [] t65349 = true := by
  dsimp only [t65349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104312_ok,t104313_ok,t104314_ok,t104315_ok]
  decide +kernel
def t65348 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t65348_ok : checkTreeNode 11 72 9 [7,3,1,8,6,0,0,5,0,2] [] [] t65348 = true := by
  decide +kernel
def t65347 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t65347_ok : checkTreeNode 11 72 9 [7,3,1,0,6,0,0,5,0,2] [8] [] t65347 = true := by
  decide +kernel
def t65346 : CertTree := (.conflictDup 0 3 8 10)
theorem t65346_ok : checkTreeNode 11 72 9 [6,3,1,0,0,7,0,5,8,2] [] [] t65346 = true := by
  decide +kernel
def t65345 : CertTree := (.dual 10 [(1,p 0x2a525029272258a41852082102),(1,p 0xa94940d24420c2104),(1,p 0x294a)] [])
theorem t65345_ok : checkTreeNode 11 72 9 [6,3,1,0,0,7,8,5,0,2] [] [] t65345 = true := by
  decide +kernel
def t65344 : CertTree := (.advance 0 2 t104311)
theorem t65344_ok : checkTreeNode 11 72 9 [6,3,1,0,8,7,0,5,0,2] [] [] t65344 = true := by
  dsimp only [t65344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104311_ok]
  decide +kernel
def t65343 : CertTree := (.conflictDup 0 2 2 4)
theorem t65343_ok : checkTreeNode 11 72 9 [6,3,1,8,0,7,0,5,0,2] [] [] t65343 = true := by
  decide +kernel
def t65342 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t65342_ok : checkTreeNode 11 72 9 [6,3,1,0,0,7,0,5,0,2] [8] [] t65342 = true := by
  decide +kernel
def t65341 : CertTree := (.conflictDup 0 3 8 10)
theorem t65341_ok : checkTreeNode 11 72 9 [6,3,1,0,7,0,0,5,8,2] [] [] t65341 = true := by
  decide +kernel
def t65340 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e44831458a41852082102),(1428,p 0x94a4318c)] [])
theorem t65340_ok : checkTreeNode 11 72 9 [6,3,1,0,7,0,8,5,0,2] [] [] t65340 = true := by
  decide +kernel
def t65339 : CertTree := (.advance 0 2 t104310)
theorem t65339_ok : checkTreeNode 11 72 9 [6,3,1,0,7,8,0,5,0,2] [] [] t65339 = true := by
  dsimp only [t65339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104310_ok]
  decide +kernel
def t65338 : CertTree := (.conflictDup 0 2 2 4)
theorem t65338_ok : checkTreeNode 11 72 9 [6,3,1,8,7,0,0,5,0,2] [] [] t65338 = true := by
  decide +kernel
def t65337 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t65337_ok : checkTreeNode 11 72 9 [6,3,1,0,7,0,0,5,0,2] [8] [] t65337 = true := by
  decide +kernel
def t65336 : CertTree := (.dual 16 [(1,p 0x78e628b14830a4107),(1,p 0x78e628b1483084107),(1,p 0x78c628b1483084107),(5,p 0xc6303)] [])
theorem t65336_ok : checkTreeNode 11 72 9 [0,3,1,0,6,0,5,8,7,2] [] [] t65336 = true := by
  decide +kernel
def t65335 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830e410b),(1429,p 0x108407),(2143,p 0x3)] [])
theorem t65335_ok : checkTreeNode 11 72 9 [0,3,1,0,6,8,5,0,7,2] [] [] t65335 = true := by
  decide +kernel
def t65334 : CertTree := (.conflictDup 2 4 8 10)
theorem t65334_ok : checkTreeNode 11 72 9 [0,3,1,8,6,0,5,0,7,2] [] [] t65334 = true := by
  decide +kernel
def t65333 : CertTree := (.advance 8 10 t104309)
theorem t65333_ok : checkTreeNode 11 72 9 [8,3,1,0,6,0,5,0,7,2] [] [] t65333 = true := by
  dsimp only [t65333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104309_ok]
  decide +kernel
def t65332 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t65332_ok : checkTreeNode 11 72 9 [0,3,1,0,6,0,5,0,7,2] [8] [] t65332 = true := by
  decide +kernel
def t65331 : CertTree := (.conflictDup 0 2 8 10)
theorem t65331_ok : checkTreeNode 11 72 9 [7,3,1,0,6,0,5,0,8,2] [] [] t65331 = true := by
  decide +kernel
def t65330 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e44831458a41852082102),(1428,p 0x94a4318c)] [])
theorem t65330_ok : checkTreeNode 11 72 9 [7,3,1,0,6,0,5,8,0,2] [] [] t65330 = true := by
  decide +kernel
def t65329 : CertTree := (.dual 10000 [(3333,p 0xaa2420e24420c2104),(1667,p 0xaa2420e)] [])
theorem t65329_ok : checkTreeNode 11 72 9 [7,3,1,0,6,8,5,0,0,2] [] [] t65329 = true := by
  decide +kernel
def t65328 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t65328_ok : checkTreeNode 11 72 9 [7,3,1,8,6,0,5,0,0,2] [] [] t65328 = true := by
  decide +kernel
def t65327 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t65327_ok : checkTreeNode 11 72 9 [7,3,1,0,6,0,5,0,0,2] [8] [] t65327 = true := by
  decide +kernel
def t65326 : CertTree := (.conflictDup 0 3 8 10)
theorem t65326_ok : checkTreeNode 11 72 9 [6,3,1,0,7,0,5,0,8,2] [] [] t65326 = true := by
  decide +kernel
def t65325 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e44831458a41852082102),(1428,p 0x94a4318c)] [])
theorem t65325_ok : checkTreeNode 11 72 9 [6,3,1,0,7,0,5,8,0,2] [] [] t65325 = true := by
  decide +kernel
def t65324 : CertTree := (.dual 2 [(1,p 0x5512107122106)] [])
theorem t65324_ok : checkTreeNode 11 72 9 [6,3,1,0,7,8,5,0,0,2] [] [] t65324 = true := by
  decide +kernel
def t65323 : CertTree := (.conflictDup 0 2 2 4)
theorem t65323_ok : checkTreeNode 11 72 9 [6,3,1,8,7,0,5,0,0,2] [] [] t65323 = true := by
  decide +kernel
def t65322 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t65322_ok : checkTreeNode 11 72 9 [6,3,1,0,7,0,5,0,0,2] [8] [] t65322 = true := by
  decide +kernel
def t35234 : CertTree := (.branch false t66469 [(1,t66470),(4,t66471),(5,t66472),(6,t66473),(7,t66474)])
theorem t35234_ok : checkTreeNode 11 72 8 [2,0,5,1,0,0,0,0,3,4] [] [] t35234 = true := by
  dsimp only [t35234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66469_ok,t66470_ok,t66471_ok,t66472_ok,t66473_ok,t66474_ok]
  decide +kernel
def t34388 : CertTree := (.branch false t65352 [(0,t65353),(3,t65354),(5,t65355),(6,t65356),(7,t65357)])
theorem t34388_ok : checkTreeNode 11 72 8 [0,3,1,0,6,0,0,0,5,2] [] [] t34388 = true := by
  dsimp only [t34388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65352_ok,t65353_ok,t65354_ok,t65355_ok,t65356_ok,t65357_ok]
  decide +kernel
def t34387 : CertTree := (.dual 9999 [(500,p 0x2a88e628b14830a4107),(833,p 0x2278c628b14830a4107),(2000,p 0x44d18c5084207)] [])
theorem t34387_ok : checkTreeNode 11 72 8 [0,3,1,0,6,0,0,5,7,2] [] [] t34387 = true := by
  decide +kernel
def t34386 : CertTree := (.dual 10003 [(1429,p 0xa94940a49c88e628b14830a4109),(714,p 0xa4a478c6287)] [])
theorem t34386_ok : checkTreeNode 11 72 8 [0,3,1,0,6,0,7,5,0,2] [] [] t34386 = true := by
  decide +kernel
def t34385 : CertTree := (.dual 10000 [(714,p 0xa94941520e610728d18830a4109),(238,p 0x54a4a088e730b1483084107),(1191,p 0x2a52504473984884187)] [])
theorem t34385_ok : checkTreeNode 11 72 8 [0,3,1,0,6,7,0,5,0,2] [] [] t34385 = true := by
  decide +kernel
def t34384 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t34384_ok : checkTreeNode 11 72 8 [0,3,1,7,6,0,0,5,0,2] [] [] t34384 = true := by
  decide +kernel
def t34383 : CertTree := (.branch false t65347 [(3,t65348),(5,t65349),(6,t65350),(8,t65351)])
theorem t34383_ok : checkTreeNode 11 72 8 [7,3,1,0,6,0,0,5,0,2] [] [] t34383 = true := by
  dsimp only [t34383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65347_ok,t65348_ok,t65349_ok,t65350_ok,t65351_ok]
  decide +kernel
def t34382 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t34382_ok : checkTreeNode 11 72 8 [0,3,1,0,6,0,0,5,0,2] [7] [] t34382 = true := by
  decide +kernel
def t34381 : CertTree := (.conflictDup 0 2 8 10)
theorem t34381_ok : checkTreeNode 11 72 8 [6,3,1,0,0,0,0,5,7,2] [] [] t34381 = true := by
  decide +kernel
def t34380 : CertTree := (.dual 10001 [(1111,p 0xa94940a49c8a258a41852082102),(556,p 0x2a525044f24420c2104),(555,p 0xa4a46962108)] [])
theorem t34380_ok : checkTreeNode 11 72 8 [6,3,1,0,0,0,7,5,0,2] [] [] t34380 = true := by
  decide +kernel
def t34379 : CertTree := (.branch false t65342 [(3,t65343),(4,t65344),(6,t65345),(8,t65346)])
theorem t34379_ok : checkTreeNode 11 72 8 [6,3,1,0,0,7,0,5,0,2] [] [] t34379 = true := by
  dsimp only [t34379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65342_ok,t65343_ok,t65344_ok,t65345_ok,t65346_ok]
  decide +kernel
def t34378 : CertTree := (.branch false t65337 [(3,t65338),(5,t65339),(6,t65340),(8,t65341)])
theorem t34378_ok : checkTreeNode 11 72 8 [6,3,1,0,7,0,0,5,0,2] [] [] t34378 = true := by
  dsimp only [t34378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65337_ok,t65338_ok,t65339_ok,t65340_ok,t65341_ok]
  decide +kernel
def t34377 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t34377_ok : checkTreeNode 11 72 8 [6,3,1,7,0,0,0,5,0,2] [] [] t34377 = true := by
  decide +kernel
def t34376 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t34376_ok : checkTreeNode 11 72 8 [6,3,1,0,0,0,0,5,0,2] [7] [] t34376 = true := by
  decide +kernel
def t34375 : CertTree := (.dual 10003 [(196,p 0x154cd1483084109),(1177,p 0x113cd1483084109),(196,p 0x89e4884187),(3529,p 0x3)] [])
theorem t34375_ok : checkTreeNode 11 72 8 [0,3,1,0,0,0,5,7,6,2] [] [] t34375 = true := by
  decide +kernel
def t34374 : CertTree := (.dual 10000 [(833,p 0x54a41c420c3cb14830a4109),(834,p 0x2a420e3c91083084107),(833,p 0x2108164884187),(1667,p 0xa5283)] [])
theorem t34374_ok : checkTreeNode 11 72 8 [0,3,1,0,0,7,5,0,6,2] [] [] t34374 = true := by
  decide +kernel
def t34373 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628b14830a4107),(3333,p 0xc6303),(1667,p 0x3)] [])
theorem t34373_ok : checkTreeNode 11 72 8 [0,3,1,0,7,0,5,0,6,2] [] [] t34373 = true := by
  decide +kernel
def t34372 : CertTree := (.conflictDup 2 4 8 10)
theorem t34372_ok : checkTreeNode 11 72 8 [0,3,1,7,0,0,5,0,6,2] [] [] t34372 = true := by
  decide +kernel
def t34371 : CertTree := (.dual 9999 [(769,p 0x54a41c89e58a41852082102),(769,p 0x2a420e3cd24420c2104),(1539,p 0x84206962108),(769,p 0x6962108),(1539,p 0x1a294a)] [])
theorem t34371_ok : checkTreeNode 11 72 8 [7,3,1,0,0,0,5,0,6,2] [] [] t34371 = true := by
  decide +kernel
def t34370 : CertTree := (.dual 30 [(1,p 0xa94839544f18830a410b),(2,p 0xa9483913cd1483084109),(2,p 0x29081e68a4207),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t34370_ok : checkTreeNode 11 72 8 [0,3,1,0,0,0,5,0,6,2] [7] [] t34370 = true := by
  decide +kernel
def t34369 : CertTree := (.branch false t65332 [(0,t65333),(3,t65334),(5,t65335),(7,t65336)])
theorem t34369_ok : checkTreeNode 11 72 8 [0,3,1,0,6,0,5,0,7,2] [] [] t34369 = true := by
  dsimp only [t34369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65332_ok,t65333_ok,t65334_ok,t65335_ok,t65336_ok]
  decide +kernel
def t34368 : CertTree := (.dual 10003 [(1429,p 0xa94940a49c88e628b14830a4109),(714,p 0xa4a478c6287)] [])
theorem t34368_ok : checkTreeNode 11 72 8 [0,3,1,0,6,0,5,7,0,2] [] [] t34368 = true := by
  decide +kernel
def t34367 : CertTree := (.dual 9999 [(154,p 0xaaa520e290614828f1c830e410d),(308,p 0xaaa520e290612828f1c830e410d),(153,p 0xaaa520e290612828f18830c410b),(923,p 0x5512107084207),(308,p 0x152108084207),(923,p 0xa908407)] [])
theorem t34367_ok : checkTreeNode 11 72 8 [0,3,1,0,6,7,5,0,0,2] [] [] t34367 = true := by
  decide +kernel
def t34366 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t34366_ok : checkTreeNode 11 72 8 [0,3,1,7,6,0,5,0,0,2] [] [] t34366 = true := by
  decide +kernel
def t34365 : CertTree := (.branch false t65327 [(3,t65328),(5,t65329),(7,t65330),(8,t65331)])
theorem t34365_ok : checkTreeNode 11 72 8 [7,3,1,0,6,0,5,0,0,2] [] [] t34365 = true := by
  dsimp only [t34365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65327_ok,t65328_ok,t65329_ok,t65330_ok,t65331_ok]
  decide +kernel
def t34364 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t34364_ok : checkTreeNode 11 72 8 [0,3,1,0,6,0,5,0,0,2] [7] [] t34364 = true := by
  decide +kernel
def t34363 : CertTree := (.conflictDup 0 2 8 10)
theorem t34363_ok : checkTreeNode 11 72 8 [6,3,1,0,0,0,5,0,7,2] [] [] t34363 = true := by
  decide +kernel
def t34362 : CertTree := (.dual 10001 [(1111,p 0xa94940a49c8a258a41852082102),(556,p 0x2a525044f24420c2104),(555,p 0xa4a46962108)] [])
theorem t34362_ok : checkTreeNode 11 72 8 [6,3,1,0,0,0,5,7,0,2] [] [] t34362 = true := by
  decide +kernel
def t34361 : CertTree := (.dual 10002 [(182,p 0xaaa520e29062278e41862082902),(909,p 0x553210710830d24420c2104),(1636,p 0x2a890838d24420c2104),(1273,p 0x548420314a)] [])
theorem t34361_ok : checkTreeNode 11 72 8 [6,3,1,0,0,7,5,0,0,2] [] [] t34361 = true := by
  decide +kernel
def t34360 : CertTree := (.branch false t65322 [(3,t65323),(5,t65324),(7,t65325),(8,t65326)])
theorem t34360_ok : checkTreeNode 11 72 8 [6,3,1,0,7,0,5,0,0,2] [] [] t34360 = true := by
  dsimp only [t34360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65322_ok,t65323_ok,t65324_ok,t65325_ok,t65326_ok]
  decide +kernel
def t34359 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t34359_ok : checkTreeNode 11 72 8 [6,3,1,7,0,0,5,0,0,2] [] [] t34359 = true := by
  decide +kernel
def t34358 : CertTree := (.dual 30 [(1,p 0x1554a41caa278c41852082902),(2,p 0x1554a41c89e68a41842082102),(2,p 0x54a42079a2908),(1,p 0xa4a46962108)] [])
theorem t34358_ok : checkTreeNode 11 72 8 [6,3,1,0,0,0,5,0,0,2] [7] [] t34358 = true := by
  decide +kernel
def t15814 : CertTree := (.advance 8 10 t35234)
theorem t15814_ok : checkTreeNode 11 72 7 [2,0,5,1,0,0,0,0,3,4] [] [] t15814 = true := by
  dsimp only [t15814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35234_ok]
  decide +kernel
def t15234 : CertTree := (.dual 10000 [(294,p 0x54f3cb14830a4109),(1471,p 0x44f3cb1083084107),(588,p 0x3cf3491083084107),(294,p 0x79a5884207),(882,p 0x1e68a5285)] [])
theorem t15234_ok : checkTreeNode 11 72 7 [0,3,1,0,0,0,0,6,5,2] [] [] t15234 = true := by
  decide +kernel
def t15233 : CertTree := (.dual 10001 [(1000,p 0xa9483913cb14830a4109),(667,p 0xa90838f3491083084107),(333,p 0x10840f2c91083084107),(2333,p 0x68a5283),(667,p 0x3)] [])
theorem t15233_ok : checkTreeNode 11 72 7 [0,3,1,0,0,0,6,0,5,2] [] [] t15233 = true := by
  decide +kernel
def t15232 : CertTree := (.dual 10000 [(952,p 0xaa239cc3cb1483084107),(1429,p 0xaa239cc3491083084107),(476,p 0x44f1ce61a4884187),(953,p 0x1ce70a5283),(476,p 0xa5283)] [])
theorem t15232_ok : checkTreeNode 11 72 7 [0,3,1,0,0,6,0,0,5,2] [] [] t15232 = true := by
  decide +kernel
def t15231 : CertTree := (.advance 8 10 t34388)
theorem t15231_ok : checkTreeNode 11 72 7 [0,3,1,0,6,0,0,0,5,2] [] [] t15231 = true := by
  dsimp only [t15231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34388_ok]
  decide +kernel
def t15230 : CertTree := (.conflictDup 2 4 8 10)
theorem t15230_ok : checkTreeNode 11 72 7 [0,3,1,6,0,0,0,0,5,2] [] [] t15230 = true := by
  decide +kernel
def t15229 : CertTree := (.dual 4 [(1,p 0x2679a5922106),(1,p 0x99e6962108),(1,p 0x1e6962108),(1,p 0x79a294a)] [])
theorem t15229_ok : checkTreeNode 11 72 7 [6,3,1,0,0,0,0,0,5,2] [] [] t15229 = true := by
  decide +kernel
def t15228 : CertTree := (.dual 30 [(1,p 0x1555544f18830a410b),(2,p 0x155513cd1483084109),(2,p 0x2a79e68a4207),(1,p 0x79a5884205),(9,p 0x3)] [])
theorem t15228_ok : checkTreeNode 11 72 7 [0,3,1,0,0,0,0,0,5,2] [6] [] t15228 = true := by
  decide +kernel
def t15227 : CertTree := (.dual 10000 [(294,p 0x54f3cb14830a4109),(1471,p 0x44f3cb1083084107),(588,p 0x3cf3491083084107),(294,p 0x79a5884207),(882,p 0x1e68a5285)] [])
theorem t15227_ok : checkTreeNode 11 72 7 [0,3,1,0,0,0,0,5,6,2] [] [] t15227 = true := by
  decide +kernel
def t15226 : CertTree := (.dual 7 [(1,p 0x15292814939344b14830a4109)] [])
theorem t15226_ok : checkTreeNode 11 72 7 [0,3,1,0,0,0,6,5,0,2] [] [] t15226 = true := by
  decide +kernel
def t15225 : CertTree := (.dual 10004 [(385,p 0x1529282a41cc44d18830c410b),(1153,p 0x1529282241cc3491083084107),(770,p 0x1529282239cc3491083084107),(1923,p 0xa5283)] [])
theorem t15225_ok : checkTreeNode 11 72 7 [0,3,1,0,0,6,0,5,0,2] [] [] t15225 = true := by
  decide +kernel
def t15224 : CertTree := (.branch false t34382 [(0,t34383),(3,t34384),(5,t34385),(6,t34386),(8,t34387)])
theorem t15224_ok : checkTreeNode 11 72 7 [0,3,1,0,6,0,0,5,0,2] [] [] t15224 = true := by
  dsimp only [t15224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34382_ok,t34383_ok,t34384_ok,t34385_ok,t34386_ok,t34387_ok]
  decide +kernel
def t15223 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a30a510b),(2,p 0xa94941544f18a40a5189),(2,p 0x54a4a079e68a5207),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t15223_ok : checkTreeNode 11 72 7 [0,3,1,6,0,0,0,5,0,2] [] [] t15223 = true := by
  decide +kernel
def t15222 : CertTree := (.branch false t34376 [(3,t34377),(4,t34378),(5,t34379),(6,t34380),(8,t34381)])
theorem t15222_ok : checkTreeNode 11 72 7 [6,3,1,0,0,0,0,5,0,2] [] [] t15222 = true := by
  dsimp only [t15222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34376_ok,t34377_ok,t34378_ok,t34379_ok,t34380_ok,t34381_ok]
  decide +kernel
def t15221 : CertTree := (.dual 30 [(1,p 0x2a525055544f18830a410b),(2,p 0x2a52505513cd1483084109),(2,p 0x54a4a079e68a4207),(1,p 0xa4a479a5884205),(9,p 0x3)] [])
theorem t15221_ok : checkTreeNode 11 72 7 [0,3,1,0,0,0,0,5,0,2] [6] [] t15221 = true := by
  decide +kernel
def t15220 : CertTree := (.branch false t34370 [(0,t34371),(3,t34372),(4,t34373),(5,t34374),(7,t34375)])
theorem t15220_ok : checkTreeNode 11 72 7 [0,3,1,0,0,0,5,0,6,2] [] [] t15220 = true := by
  dsimp only [t15220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34370_ok,t34371_ok,t34372_ok,t34373_ok,t34374_ok,t34375_ok]
  decide +kernel
def t15219 : CertTree := (.dual 7 [(1,p 0x15292814939344b14830a4109)] [])
theorem t15219_ok : checkTreeNode 11 72 7 [0,3,1,0,0,0,5,6,0,2] [] [] t15219 = true := by
  decide +kernel
def t15218 : CertTree := (.dual 10000 [(263,p 0x1554a41c520c44f1c830e410b),(526,p 0x1554841c420c3c91083084107),(2369,p 0x55121071a4884187)] [])
theorem t15218_ok : checkTreeNode 11 72 7 [0,3,1,0,0,6,5,0,0,2] [] [] t15218 = true := by
  decide +kernel
def t15217 : CertTree := (.branch false t34364 [(0,t34365),(3,t34366),(5,t34367),(7,t34368),(8,t34369)])
theorem t15217_ok : checkTreeNode 11 72 7 [0,3,1,0,6,0,5,0,0,2] [] [] t15217 = true := by
  dsimp only [t15217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34364_ok,t34365_ok,t34366_ok,t34367_ok,t34368_ok,t34369_ok]
  decide +kernel
def t15216 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a30a510b),(2,p 0xaaa520e44f18a40a5189),(2,p 0x1529081e68a5207),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t15216_ok : checkTreeNode 11 72 7 [0,3,1,6,0,0,5,0,0,2] [] [] t15216 = true := by
  decide +kernel
def t15215 : CertTree := (.branch false t34358 [(3,t34359),(4,t34360),(5,t34361),(7,t34362),(8,t34363)])
theorem t15215_ok : checkTreeNode 11 72 7 [6,3,1,0,0,0,5,0,0,2] [] [] t15215 = true := by
  dsimp only [t15215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34358_ok,t34359_ok,t34360_ok,t34361_ok,t34362_ok,t34363_ok]
  decide +kernel
def t15214 : CertTree := (.dual 30 [(1,p 0x2aa94839544f18830a410b),(2,p 0x2aa9483913cd1483084109),(2,p 0x1529081e68a4207),(1,p 0x29291a5884205),(9,p 0x3)] [])
theorem t15214_ok : checkTreeNode 11 72 7 [0,3,1,0,0,0,5,0,0,2] [6] [] t15214 = true := by
  decide +kernel
def t5442 : CertTree := (.advance 2 4 t15814)
theorem t5442_ok : checkTreeNode 11 72 6 [2,0,5,1,0,0,0,0,3,4] [] [] t5442 = true := by
  dsimp only [t5442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15814_ok]
  decide +kernel
def t5441 : CertTree := (.conflictDup 0 2 8 10)
theorem t5441_ok : checkTreeNode 11 72 6 [2,5,0,1,0,0,0,0,3,4] [] [] t5441 = true := by
  decide +kernel
def t5440 : CertTree := (.dual 30 [(1,p 0x155554472906962882),(2,p 0x155513c62905922082),(2,p 0x153cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t5440_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,0,0,3,4] [5] [] t5440 = true := by
  decide +kernel
def t5179 : CertTree := (.branch false t15228 [(0,t15229),(3,t15230),(4,t15231),(5,t15232),(6,t15233),(7,t15234)])
theorem t5179_ok : checkTreeNode 11 72 6 [0,3,1,0,0,0,0,0,5,2] [] [] t5179 = true := by
  dsimp only [t5179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15228_ok,t15229_ok,t15230_ok,t15231_ok,t15232_ok,t15233_ok,t15234_ok]
  decide +kernel
def t5178 : CertTree := (.branch false t15221 [(0,t15222),(3,t15223),(4,t15224),(5,t15225),(6,t15226),(8,t15227)])
theorem t5178_ok : checkTreeNode 11 72 6 [0,3,1,0,0,0,0,5,0,2] [] [] t5178 = true := by
  dsimp only [t5178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15221_ok,t15222_ok,t15223_ok,t15224_ok,t15225_ok,t15226_ok,t15227_ok]
  decide +kernel
def t5177 : CertTree := (.branch false t15214 [(0,t15215),(3,t15216),(4,t15217),(5,t15218),(7,t15219),(8,t15220)])
theorem t5177_ok : checkTreeNode 11 72 6 [0,3,1,0,0,0,5,0,0,2] [] [] t5177 = true := by
  dsimp only [t5177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15214_ok,t15215_ok,t15216_ok,t15217_ok,t15218_ok,t15219_ok,t15220_ok]
  decide +kernel
end Pure11L72
