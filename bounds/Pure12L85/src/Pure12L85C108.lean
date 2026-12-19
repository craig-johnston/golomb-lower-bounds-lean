import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210865 : CertTree := (.conflictDup 4 7 8 11)
theorem t210865_ok : checkTreeNode 12 85 17 [3,9,1,0,4,11,8,6,16,5,2] [] [] t210865 = true := by
  decide +kernel
def t210864 : CertTree := (.conflictDup 0 4 4 8)
theorem t210864_ok : checkTreeNode 12 85 17 [3,9,1,16,4,11,8,6,0,5,2] [] [] t210864 = true := by
  decide +kernel
def t210863 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210863_ok : checkTreeNode 12 85 17 [3,9,1,0,4,11,8,6,0,5,2] [16] [] t210863 = true := by
  decide +kernel
def t210862 : CertTree := (.conflictDup 5 8 8 11)
theorem t210862_ok : checkTreeNode 12 85 17 [3,10,1,0,4,8,9,6,16,5,2] [] [] t210862 = true := by
  decide +kernel
def t210861 : CertTree := (.conflictDup 2 4 5 7)
theorem t210861_ok : checkTreeNode 12 85 17 [3,10,1,16,4,8,9,6,0,5,2] [] [] t210861 = true := by
  decide +kernel
def t210860 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210860_ok : checkTreeNode 12 85 17 [3,10,1,0,4,8,9,6,0,5,2] [16] [] t210860 = true := by
  decide +kernel
def t210859 : CertTree := (.conflictDup 4 7 8 10)
theorem t210859_ok : checkTreeNode 12 85 17 [3,9,1,0,4,11,6,8,16,5,2] [] [] t210859 = true := by
  decide +kernel
def t210858 : CertTree := (.conflictDup 2 4 5 7)
theorem t210858_ok : checkTreeNode 12 85 17 [3,9,1,16,4,11,6,8,0,5,2] [] [] t210858 = true := by
  decide +kernel
def t210857 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210857_ok : checkTreeNode 12 85 17 [3,9,1,0,4,11,6,8,0,5,2] [16] [] t210857 = true := by
  decide +kernel
def t210126 : CertTree := (.branch false t210863 [(3,t210864),(8,t210865)])
theorem t210126_ok : checkTreeNode 12 85 16 [3,9,1,0,4,11,8,6,0,5,2] [] [] t210126 = true := by
  dsimp only [t210126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210863_ok,t210864_ok,t210865_ok]
  decide +kernel
def t210125 : CertTree := (.branch false t210860 [(3,t210861),(8,t210862)])
theorem t210125_ok : checkTreeNode 12 85 16 [3,10,1,0,4,8,9,6,0,5,2] [] [] t210125 = true := by
  dsimp only [t210125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210860_ok,t210861_ok,t210862_ok]
  decide +kernel
def t210124 : CertTree := (.branch false t210857 [(3,t210858),(8,t210859)])
theorem t210124_ok : checkTreeNode 12 85 16 [3,9,1,0,4,11,6,8,0,5,2] [] [] t210124 = true := by
  dsimp only [t210124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210857_ok,t210858_ok,t210859_ok]
  decide +kernel
def t207695 : CertTree := (.advance 4 6 t210126)
theorem t207695_ok : checkTreeNode 12 85 15 [3,9,1,0,4,11,8,6,0,5,2] [] [] t207695 = true := by
  dsimp only [t207695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210126_ok]
  decide +kernel
def t207694 : CertTree := (.advance 6 8 t210125)
theorem t207694_ok : checkTreeNode 12 85 15 [3,10,1,0,4,8,9,6,0,5,2] [] [] t207694 = true := by
  dsimp only [t207694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210125_ok]
  decide +kernel
def t207693 : CertTree := (.advance 4 6 t210124)
theorem t207693_ok : checkTreeNode 12 85 15 [3,9,1,0,4,11,6,8,0,5,2] [] [] t207693 = true := by
  dsimp only [t207693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210124_ok]
  decide +kernel
def t207692 : CertTree := (.conflictDup 5 7 8 11)
theorem t207692_ok : checkTreeNode 12 85 15 [3,8,1,0,4,14,6,10,13,5,2] [] [] t207692 = true := by
  decide +kernel
def t207691 : CertTree := (.conflictDup 3 5 8 10)
theorem t207691_ok : checkTreeNode 12 85 15 [3,8,1,14,4,0,6,10,13,5,2] [] [] t207691 = true := by
  decide +kernel
def t207690 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207690_ok : checkTreeNode 12 85 15 [3,8,1,0,4,0,6,10,13,5,2] [14] [] t207690 = true := by
  decide +kernel
def t207689 : CertTree := (.conflictDup 5 7 8 10)
theorem t207689_ok : checkTreeNode 12 85 15 [3,8,1,0,4,13,6,10,14,5,2] [] [] t207689 = true := by
  decide +kernel
def t207688 : CertTree := (.conflictDup 2 5 5 7)
theorem t207688_ok : checkTreeNode 12 85 15 [3,8,1,14,4,13,6,10,0,5,2] [] [] t207688 = true := by
  decide +kernel
def t207687 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207687_ok : checkTreeNode 12 85 15 [3,8,1,0,4,13,6,10,0,5,2] [14] [] t207687 = true := by
  decide +kernel
def t200884 : CertTree := (.advance 6 8 t207695)
theorem t200884_ok : checkTreeNode 12 85 14 [3,9,1,0,4,11,8,6,0,5,2] [] [] t200884 = true := by
  dsimp only [t200884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207695_ok]
  decide +kernel
def t200883 : CertTree := (.advance 0 3 t207694)
theorem t200883_ok : checkTreeNode 12 85 14 [3,10,1,0,4,8,9,6,0,5,2] [] [] t200883 = true := by
  dsimp only [t200883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207694_ok]
  decide +kernel
def t200882 : CertTree := (.advance 6 8 t207693)
theorem t200882_ok : checkTreeNode 12 85 14 [3,9,1,0,4,11,6,8,0,5,2] [] [] t200882 = true := by
  dsimp only [t200882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207693_ok]
  decide +kernel
def t200881 : CertTree := (.branch false t207690 [(3,t207691),(5,t207692)])
theorem t200881_ok : checkTreeNode 12 85 14 [3,8,1,0,4,0,6,10,13,5,2] [] [] t200881 = true := by
  dsimp only [t200881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207690_ok,t207691_ok,t207692_ok]
  decide +kernel
def t200880 : CertTree := (.branch false t207687 [(3,t207688),(8,t207689)])
theorem t200880_ok : checkTreeNode 12 85 14 [3,8,1,0,4,13,6,10,0,5,2] [] [] t200880 = true := by
  dsimp only [t200880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207687_ok,t207688_ok,t207689_ok]
  decide +kernel
def t200879 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200879_ok : checkTreeNode 12 85 14 [3,8,1,13,4,0,6,10,0,5,2] [] [] t200879 = true := by
  decide +kernel
def t200878 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t200878_ok : checkTreeNode 12 85 14 [3,8,1,0,4,0,6,10,0,5,2] [13] [] t200878 = true := by
  decide +kernel
def t184974 : CertTree := (.advance 0 3 t200884)
theorem t184974_ok : checkTreeNode 12 85 13 [3,9,1,0,4,11,8,6,0,5,2] [] [] t184974 = true := by
  dsimp only [t184974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200884_ok]
  decide +kernel
def t184973 : CertTree := (.advance 0 2 t200883)
theorem t184973_ok : checkTreeNode 12 85 13 [3,10,1,0,4,8,9,6,0,5,2] [] [] t184973 = true := by
  dsimp only [t184973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200883_ok]
  decide +kernel
def t184972 : CertTree := (.advance 0 3 t200882)
theorem t184972_ok : checkTreeNode 12 85 13 [3,9,1,0,4,11,6,8,0,5,2] [] [] t184972 = true := by
  dsimp only [t184972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200882_ok]
  decide +kernel
def t184971 : CertTree := (.branch false t200878 [(3,t200879),(5,t200880),(8,t200881)])
theorem t184971_ok : checkTreeNode 12 85 13 [3,8,1,0,4,0,6,10,0,5,2] [] [] t184971 = true := by
  dsimp only [t184971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200878_ok,t200879_ok,t200880_ok,t200881_ok]
  decide +kernel
def t155810 : CertTree := (.dual 10001 [(833,p 0x44831468a41842082102),(834,p 0x22398a2c520c2104)] [])
theorem t155810_ok : checkTreeNode 12 85 12 [3,9,1,0,4,0,8,6,11,5,2] [] [] t155810 = true := by
  decide +kernel
def t155809 : CertTree := (.advance 0 2 t184974)
theorem t155809_ok : checkTreeNode 12 85 12 [3,9,1,0,4,11,8,6,0,5,2] [] [] t155809 = true := by
  dsimp only [t155809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184974_ok]
  decide +kernel
def t155808 : CertTree := (.conflictDup 0 2 2 4)
theorem t155808_ok : checkTreeNode 12 85 12 [3,9,1,11,4,0,8,6,0,5,2] [] [] t155808 = true := by
  decide +kernel
def t155807 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t155807_ok : checkTreeNode 12 85 12 [3,9,1,0,4,0,8,6,0,5,2] [11] [] t155807 = true := by
  decide +kernel
def t155806 : CertTree := (.advance 4 6 t184973)
theorem t155806_ok : checkTreeNode 12 85 12 [3,10,1,0,4,8,9,6,0,5,2] [] [] t155806 = true := by
  dsimp only [t155806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184973_ok]
  decide +kernel
def t155805 : CertTree := (.dual 10001 [(833,p 0x44831468a41842082102),(834,p 0x22398a2c520c2104)] [])
theorem t155805_ok : checkTreeNode 12 85 12 [3,9,1,0,4,0,6,8,11,5,2] [] [] t155805 = true := by
  decide +kernel
def t155804 : CertTree := (.advance 0 2 t184972)
theorem t155804_ok : checkTreeNode 12 85 12 [3,9,1,0,4,11,6,8,0,5,2] [] [] t155804 = true := by
  dsimp only [t155804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184972_ok]
  decide +kernel
def t155803 : CertTree := (.conflictDup 0 2 2 4)
theorem t155803_ok : checkTreeNode 12 85 12 [3,9,1,11,4,0,6,8,0,5,2] [] [] t155803 = true := by
  decide +kernel
def t155802 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t155802_ok : checkTreeNode 12 85 12 [3,9,1,0,4,0,6,8,0,5,2] [11] [] t155802 = true := by
  decide +kernel
def t155801 : CertTree := (.advance 0 3 t184971)
theorem t155801_ok : checkTreeNode 12 85 12 [3,8,1,0,4,0,6,10,0,5,2] [] [] t155801 = true := by
  dsimp only [t155801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184971_ok]
  decide +kernel
def t115767 : CertTree := (.conflictDup 5 7 8 11)
theorem t115767_ok : checkTreeNode 12 85 11 [3,0,1,0,4,9,8,6,10,5,2] [] [] t115767 = true := by
  decide +kernel
def t115766 : CertTree := (.conflictDup 3 5 6 8)
theorem t115766_ok : checkTreeNode 12 85 11 [3,0,1,10,4,9,8,6,0,5,2] [] [] t115766 = true := by
  decide +kernel
def t115765 : CertTree := (.conflictDup 0 3 6 8)
theorem t115765_ok : checkTreeNode 12 85 11 [3,10,1,0,4,9,8,6,0,5,2] [] [] t115765 = true := by
  decide +kernel
def t115764 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115764_ok : checkTreeNode 12 85 11 [3,0,1,0,4,9,8,6,0,5,2] [10] [] t115764 = true := by
  decide +kernel
def t115763 : CertTree := (.branch false t155807 [(3,t155808),(5,t155809),(8,t155810)])
theorem t115763_ok : checkTreeNode 12 85 11 [3,9,1,0,4,0,8,6,0,5,2] [] [] t115763 = true := by
  dsimp only [t115763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155807_ok,t155808_ok,t155809_ok,t155810_ok]
  decide +kernel
def t115762 : CertTree := (.conflictDup 5 7 8 11)
theorem t115762_ok : checkTreeNode 12 85 11 [3,0,1,0,4,8,9,6,10,5,2] [] [] t115762 = true := by
  decide +kernel
def t115761 : CertTree := (.conflictDup 2 5 6 8)
theorem t115761_ok : checkTreeNode 12 85 11 [3,0,1,10,4,8,9,6,0,5,2] [] [] t115761 = true := by
  decide +kernel
def t115760 : CertTree := (.advance 1 3 t155806)
theorem t115760_ok : checkTreeNode 12 85 11 [3,10,1,0,4,8,9,6,0,5,2] [] [] t115760 = true := by
  dsimp only [t115760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155806_ok]
  decide +kernel
def t115759 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115759_ok : checkTreeNode 12 85 11 [3,0,1,0,4,8,9,6,0,5,2] [10] [] t115759 = true := by
  decide +kernel
def t115758 : CertTree := (.conflictDup 5 7 8 10)
theorem t115758_ok : checkTreeNode 12 85 11 [3,0,1,0,4,9,6,8,10,5,2] [] [] t115758 = true := by
  decide +kernel
def t115757 : CertTree := (.conflictDup 3 5 6 8)
theorem t115757_ok : checkTreeNode 12 85 11 [3,0,1,10,4,9,6,8,0,5,2] [] [] t115757 = true := by
  decide +kernel
def t115756 : CertTree := (.conflictDup 0 3 6 8)
theorem t115756_ok : checkTreeNode 12 85 11 [3,10,1,0,4,9,6,8,0,5,2] [] [] t115756 = true := by
  decide +kernel
def t115755 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115755_ok : checkTreeNode 12 85 11 [3,0,1,0,4,9,6,8,0,5,2] [10] [] t115755 = true := by
  decide +kernel
def t115754 : CertTree := (.branch false t155802 [(3,t155803),(5,t155804),(8,t155805)])
theorem t115754_ok : checkTreeNode 12 85 11 [3,9,1,0,4,0,6,8,0,5,2] [] [] t115754 = true := by
  dsimp only [t115754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155802_ok,t155803_ok,t155804_ok,t155805_ok]
  decide +kernel
def t115753 : CertTree := (.dual 4 [(1,p 0x990838f18c5162906),(1,p 0x8420318c)] [])
theorem t115753_ok : checkTreeNode 12 85 11 [3,8,1,0,4,0,6,0,10,5,2] [] [] t115753 = true := by
  decide +kernel
def t115752 : CertTree := (.advance 0 2 t155801)
theorem t115752_ok : checkTreeNode 12 85 11 [3,8,1,0,4,0,6,10,0,5,2] [] [] t115752 = true := by
  dsimp only [t115752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155801_ok]
  decide +kernel
def t115751 : CertTree := (.dual 4 [(1,p 0x5d12107162906),(1,p 0x264210)] [])
theorem t115751_ok : checkTreeNode 12 85 11 [3,8,1,0,4,10,6,0,0,5,2] [] [] t115751 = true := by
  decide +kernel
def t115750 : CertTree := (.conflictDup 0 2 2 4)
theorem t115750_ok : checkTreeNode 12 85 11 [3,8,1,10,4,0,6,0,0,5,2] [] [] t115750 = true := by
  decide +kernel
def t115749 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t115749_ok : checkTreeNode 12 85 11 [3,8,1,0,4,0,6,0,0,5,2] [10] [] t115749 = true := by
  decide +kernel
def t76587 : CertTree := (.conflictDup 6 8 8 10)
theorem t76587_ok : checkTreeNode 12 85 10 [3,0,1,0,4,0,8,6,9,5,2] [] [] t76587 = true := by
  decide +kernel
def t76586 : CertTree := (.branch false t115764 [(1,t115765),(3,t115766),(8,t115767)])
theorem t76586_ok : checkTreeNode 12 85 10 [3,0,1,0,4,9,8,6,0,5,2] [] [] t76586 = true := by
  dsimp only [t76586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115764_ok,t115765_ok,t115766_ok,t115767_ok]
  decide +kernel
def t76585 : CertTree := (.conflictDup 2 5 6 8)
theorem t76585_ok : checkTreeNode 12 85 10 [3,0,1,9,4,0,8,6,0,5,2] [] [] t76585 = true := by
  decide +kernel
def t76584 : CertTree := (.advance 1 3 t115763)
theorem t76584_ok : checkTreeNode 12 85 10 [3,9,1,0,4,0,8,6,0,5,2] [] [] t76584 = true := by
  dsimp only [t76584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115763_ok]
  decide +kernel
def t76583 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76583_ok : checkTreeNode 12 85 10 [3,0,1,0,4,0,8,6,0,5,2] [9] [] t76583 = true := by
  decide +kernel
def t76582 : CertTree := (.dual 8 [(1,p 0x1120e60e728b14830e1882),(1,p 0x88e730b14830e1882)] [])
theorem t76582_ok : checkTreeNode 12 85 10 [3,0,1,0,4,8,0,6,9,5,2] [] [] t76582 = true := by
  decide +kernel
def t76581 : CertTree := (.branch false t115759 [(1,t115760),(3,t115761),(8,t115762)])
theorem t76581_ok : checkTreeNode 12 85 10 [3,0,1,0,4,8,9,6,0,5,2] [] [] t76581 = true := by
  dsimp only [t76581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115759_ok,t115760_ok,t115761_ok,t115762_ok]
  decide +kernel
def t76580 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76580_ok : checkTreeNode 12 85 10 [3,0,1,9,4,8,0,6,0,5,2] [] [] t76580 = true := by
  decide +kernel
def t76579 : CertTree := (.conflictDup 0 2 4 6)
theorem t76579_ok : checkTreeNode 12 85 10 [3,9,1,0,4,8,0,6,0,5,2] [] [] t76579 = true := by
  decide +kernel
def t76578 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76578_ok : checkTreeNode 12 85 10 [3,0,1,0,4,8,0,6,0,5,2] [9] [] t76578 = true := by
  decide +kernel
def t76577 : CertTree := (.conflictDup 6 8 8 10)
theorem t76577_ok : checkTreeNode 12 85 10 [3,0,1,0,4,0,6,8,9,5,2] [] [] t76577 = true := by
  decide +kernel
def t76576 : CertTree := (.branch false t115755 [(1,t115756),(3,t115757),(8,t115758)])
theorem t76576_ok : checkTreeNode 12 85 10 [3,0,1,0,4,9,6,8,0,5,2] [] [] t76576 = true := by
  dsimp only [t76576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115755_ok,t115756_ok,t115757_ok,t115758_ok]
  decide +kernel
def t76575 : CertTree := (.conflictDup 2 5 6 8)
theorem t76575_ok : checkTreeNode 12 85 10 [3,0,1,9,4,0,6,8,0,5,2] [] [] t76575 = true := by
  decide +kernel
def t76574 : CertTree := (.advance 1 3 t115754)
theorem t76574_ok : checkTreeNode 12 85 10 [3,9,1,0,4,0,6,8,0,5,2] [] [] t76574 = true := by
  dsimp only [t76574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115754_ok]
  decide +kernel
def t76573 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76573_ok : checkTreeNode 12 85 10 [3,0,1,0,4,0,6,8,0,5,2] [9] [] t76573 = true := by
  decide +kernel
def t76572 : CertTree := (.branch false t115749 [(3,t115750),(5,t115751),(7,t115752),(8,t115753)])
theorem t76572_ok : checkTreeNode 12 85 10 [3,8,1,0,4,0,6,0,0,5,2] [] [] t76572 = true := by
  dsimp only [t76572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115749_ok,t115750_ok,t115751_ok,t115752_ok,t115753_ok]
  decide +kernel
def t76571 : CertTree := (.dual 8 [(1,p 0x1120e60e728b14830e1882),(1,p 0x88e730b14830e1882)] [])
theorem t76571_ok : checkTreeNode 12 85 10 [3,0,1,0,4,6,0,8,9,5,2] [] [] t76571 = true := by
  decide +kernel
def t76570 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0x1884)] [])
theorem t76570_ok : checkTreeNode 12 85 10 [3,0,1,0,4,6,9,8,0,5,2] [] [] t76570 = true := by
  decide +kernel
def t76569 : CertTree := (.conflictDup 2 4 4 6)
theorem t76569_ok : checkTreeNode 12 85 10 [3,0,1,9,4,6,0,8,0,5,2] [] [] t76569 = true := by
  decide +kernel
def t76568 : CertTree := (.conflictDup 1 3 4 6)
theorem t76568_ok : checkTreeNode 12 85 10 [3,9,1,0,4,6,0,8,0,5,2] [] [] t76568 = true := by
  decide +kernel
def t76567 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76567_ok : checkTreeNode 12 85 10 [3,0,1,0,4,6,0,8,0,5,2] [9] [] t76567 = true := by
  decide +kernel
def t41376 : CertTree := (.dual 10001 [(263,p 0x2e990628f1883162882),(790,p 0x2688e628d1483122082),(789,p 0x89e318a14840e1882)] [])
theorem t41376_ok : checkTreeNode 12 85 9 [3,0,1,0,4,0,0,6,8,5,2] [] [] t41376 = true := by
  decide +kernel
def t41375 : CertTree := (.branch false t76583 [(1,t76584),(3,t76585),(5,t76586),(8,t76587)])
theorem t41375_ok : checkTreeNode 12 85 9 [3,0,1,0,4,0,8,6,0,5,2] [] [] t41375 = true := by
  dsimp only [t41375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76583_ok,t76584_ok,t76585_ok,t76586_ok,t76587_ok]
  decide +kernel
def t41374 : CertTree := (.branch false t76578 [(1,t76579),(3,t76580),(6,t76581),(8,t76582)])
theorem t41374_ok : checkTreeNode 12 85 9 [3,0,1,0,4,8,0,6,0,5,2] [] [] t41374 = true := by
  dsimp only [t41374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76578_ok,t76579_ok,t76580_ok,t76581_ok,t76582_ok]
  decide +kernel
def t41373 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t41373_ok : checkTreeNode 12 85 9 [3,0,1,8,4,0,0,6,0,5,2] [] [] t41373 = true := by
  decide +kernel
def t41372 : CertTree := (.dual 10 [(1,p 0xb96941544831468c41852082902),(2,p 0x25291e318c)] [])
theorem t41372_ok : checkTreeNode 12 85 9 [3,8,1,0,4,0,0,6,0,5,2] [] [] t41372 = true := by
  decide +kernel
def t41371 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t41371_ok : checkTreeNode 12 85 9 [3,0,1,0,4,0,0,6,0,5,2] [8] [] t41371 = true := by
  decide +kernel
def t41370 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t41370_ok : checkTreeNode 12 85 9 [3,0,1,0,4,0,6,0,8,5,2] [] [] t41370 = true := by
  decide +kernel
def t41369 : CertTree := (.branch false t76573 [(1,t76574),(3,t76575),(5,t76576),(8,t76577)])
theorem t41369_ok : checkTreeNode 12 85 9 [3,0,1,0,4,0,6,8,0,5,2] [] [] t41369 = true := by
  dsimp only [t41369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76573_ok,t76574_ok,t76575_ok,t76576_ok,t76577_ok]
  decide +kernel
def t41368 : CertTree := (.dual 4 [(1,p 0x5d3210710830b14830e1882)] [])
theorem t41368_ok : checkTreeNode 12 85 9 [3,0,1,0,4,8,6,0,0,5,2] [] [] t41368 = true := by
  decide +kernel
def t41367 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t41367_ok : checkTreeNode 12 85 9 [3,0,1,8,4,0,6,0,0,5,2] [] [] t41367 = true := by
  decide +kernel
def t41366 : CertTree := (.advance 1 3 t76572)
theorem t41366_ok : checkTreeNode 12 85 9 [3,8,1,0,4,0,6,0,0,5,2] [] [] t41366 = true := by
  dsimp only [t41366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76572_ok]
  decide +kernel
def t41365 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t41365_ok : checkTreeNode 12 85 9 [3,0,1,0,4,0,6,0,0,5,2] [8] [] t41365 = true := by
  decide +kernel
def t41364 : CertTree := (.dual 8 [(1,p 0x5d11ce60e728b14830e1882),(1,p 0x4d11ce60e728b14830e1882)] [])
theorem t41364_ok : checkTreeNode 12 85 9 [3,0,1,0,4,6,0,0,8,5,2] [] [] t41364 = true := by
  decide +kernel
def t41363 : CertTree := (.branch false t76567 [(1,t76568),(3,t76569),(6,t76570),(8,t76571)])
theorem t41363_ok : checkTreeNode 12 85 9 [3,0,1,0,4,6,0,8,0,5,2] [] [] t41363 = true := by
  dsimp only [t41363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76567_ok,t76568_ok,t76569_ok,t76570_ok,t76571_ok]
  decide +kernel
def t41362 : CertTree := (.dual 4 [(1,p 0x5d3210710830b14830e1882)] [])
theorem t41362_ok : checkTreeNode 12 85 9 [3,0,1,0,4,6,8,0,0,5,2] [] [] t41362 = true := by
  decide +kernel
def t41361 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t41361_ok : checkTreeNode 12 85 9 [3,0,1,8,4,6,0,0,0,5,2] [] [] t41361 = true := by
  decide +kernel
def t41360 : CertTree := (.dual 4 [(1,p 0x1744739c2108),(1,p 0x1344739c2108),(2,p 0x44739c2108)] [])
theorem t41360_ok : checkTreeNode 12 85 9 [3,8,1,0,4,6,0,0,0,5,2] [] [] t41360 = true := by
  decide +kernel
def t41359 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t41359_ok : checkTreeNode 12 85 9 [3,0,1,0,4,6,0,0,0,5,2] [8] [] t41359 = true := by
  decide +kernel
def t20433 : CertTree := (.branch false t41371 [(1,t41372),(3,t41373),(5,t41374),(6,t41375),(8,t41376)])
theorem t20433_ok : checkTreeNode 12 85 8 [3,0,1,0,4,0,0,6,0,5,2] [] [] t20433 = true := by
  dsimp only [t20433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41371_ok,t41372_ok,t41373_ok,t41374_ok,t41375_ok,t41376_ok]
  decide +kernel
def t20432 : CertTree := (.branch false t41365 [(1,t41366),(3,t41367),(5,t41368),(7,t41369),(8,t41370)])
theorem t20432_ok : checkTreeNode 12 85 8 [3,0,1,0,4,0,6,0,0,5,2] [] [] t20432 = true := by
  dsimp only [t20432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41365_ok,t41366_ok,t41367_ok,t41368_ok,t41369_ok,t41370_ok]
  decide +kernel
def t20431 : CertTree := (.branch false t41359 [(1,t41360),(3,t41361),(6,t41362),(7,t41363),(8,t41364)])
theorem t20431_ok : checkTreeNode 12 85 8 [3,0,1,0,4,6,0,0,0,5,2] [] [] t20431 = true := by
  dsimp only [t20431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41359_ok,t41360_ok,t41361_ok,t41362_ok,t41363_ok,t41364_ok]
  decide +kernel
def t20430 : CertTree := (.dual 16 [(3,p 0x2278e628b14830e1882),(1,p 0x1e78e628b14830e1882)] [])
theorem t20430_ok : checkTreeNode 12 85 8 [3,0,1,0,4,0,0,5,7,6,2] [] [] t20430 = true := by
  decide +kernel
def t20429 : CertTree := (.dual 10000 [(217,p 0xb96940b49c990628f1883162882),(761,p 0xb96940b49c990628d1883162882),(218,p 0x12948f18c50e1882),(326,p 0x18c60e1882)] [])
theorem t20429_ok : checkTreeNode 12 85 8 [3,0,1,0,4,0,7,5,0,6,2] [] [] t20429 = true := by
  decide +kernel
def t20428 : CertTree := (.dual 10000 [(1154,p 0xb96941320e610728d1883122082),(192,p 0xb96941320e610728b14830e1882),(577,p 0x4a521ce70e1882)] [])
theorem t20428_ok : checkTreeNode 12 85 8 [3,0,1,0,4,7,0,5,0,6,2] [] [] t20428 = true := by
  decide +kernel
def t20427 : CertTree := (.conflictDup 2 4 9 11)
theorem t20427_ok : checkTreeNode 12 85 8 [3,0,1,7,4,0,0,5,0,6,2] [] [] t20427 = true := by
  decide +kernel
def t20426 : CertTree := (.conflictDup 1 3 9 11)
theorem t20426_ok : checkTreeNode 12 85 8 [3,7,1,0,4,0,0,5,0,6,2] [] [] t20426 = true := by
  decide +kernel
def t20425 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20425_ok : checkTreeNode 12 85 8 [3,0,1,0,4,0,0,5,0,6,2] [7] [] t20425 = true := by
  decide +kernel
def t20424 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t20424_ok : checkTreeNode 12 85 8 [3,0,1,0,4,0,5,0,7,6,2] [] [] t20424 = true := by
  decide +kernel
def t20423 : CertTree := (.dual 10000 [(217,p 0xb96940b49c990628f1883162882),(761,p 0xb96940b49c990628d1883162882),(218,p 0x12948f18c50e1882),(326,p 0x18c60e1882)] [])
theorem t20423_ok : checkTreeNode 12 85 8 [3,0,1,0,4,0,5,7,0,6,2] [] [] t20423 = true := by
  decide +kernel
def t20422 : CertTree := (.dual 10000 [(588,p 0xbae5a0e2d0610828f1c831a2882),(294,p 0x5d1210710830910830e1882),(294,p 0x2e890838910830e1882),(295,p 0x2a890838910830e1882),(294,p 0xa90840910830e1882)] [])
theorem t20422_ok : checkTreeNode 12 85 8 [3,0,1,0,4,7,5,0,0,6,2] [] [] t20422 = true := by
  decide +kernel
def t20421 : CertTree := (.conflictDup 2 4 9 11)
theorem t20421_ok : checkTreeNode 12 85 8 [3,0,1,7,4,0,5,0,0,6,2] [] [] t20421 = true := by
  decide +kernel
def t20420 : CertTree := (.conflictDup 1 3 9 11)
theorem t20420_ok : checkTreeNode 12 85 8 [3,7,1,0,4,0,5,0,0,6,2] [] [] t20420 = true := by
  decide +kernel
def t20419 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t20419_ok : checkTreeNode 12 85 8 [3,0,1,0,4,0,5,0,0,6,2] [7] [] t20419 = true := by
  decide +kernel
def t20418 : CertTree := (.dual 10007 [(78,p 0x5d72ce616728f1c831a3082),(232,p 0x5d320e60e728d1883121882),(620,p 0x5d120e60e728d1883121882),(233,p 0x5d120e60e728b14830e1882),(1008,p 0x4cf1ce60e728910830e1882)] [])
theorem t20418_ok : checkTreeNode 12 85 8 [3,0,1,0,4,5,0,0,7,6,2] [] [] t20418 = true := by
  decide +kernel
def t20417 : CertTree := (.dual 10000 [(1154,p 0xb96941320e610728d1883122082),(192,p 0xb96941320e610728b14830e1882),(577,p 0x4a521ce70e1882)] [])
theorem t20417_ok : checkTreeNode 12 85 8 [3,0,1,0,4,5,0,7,0,6,2] [] [] t20417 = true := by
  decide +kernel
def t20416 : CertTree := (.dual 10000 [(588,p 0xbae5a0e2d0610828f1c831a2882),(294,p 0x5d1210710830910830e1882),(294,p 0x2e890838910830e1882),(295,p 0x2a890838910830e1882),(294,p 0xa90840910830e1882)] [])
theorem t20416_ok : checkTreeNode 12 85 8 [3,0,1,0,4,5,7,0,0,6,2] [] [] t20416 = true := by
  decide +kernel
def t20415 : CertTree := (.conflictDup 2 4 9 11)
theorem t20415_ok : checkTreeNode 12 85 8 [3,0,1,7,4,5,0,0,0,6,2] [] [] t20415 = true := by
  decide +kernel
def t20414 : CertTree := (.conflictDup 1 3 9 11)
theorem t20414_ok : checkTreeNode 12 85 8 [3,7,1,0,4,5,0,0,0,6,2] [] [] t20414 = true := by
  decide +kernel
def t20413 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t20413_ok : checkTreeNode 12 85 8 [3,0,1,0,4,5,0,0,0,6,2] [7] [] t20413 = true := by
  decide +kernel
def t9423 : CertTree := (.dual 10001 [(1667,p 0xba278e628b14830e1882),(833,p 0x99e78c628b14830e1882),(833,p 0x1e318c),(834,p 0x39ce)] [])
theorem t9423_ok : checkTreeNode 12 85 7 [3,0,1,0,4,0,0,0,6,5,2] [] [] t9423 = true := by
  decide +kernel
def t9422 : CertTree := (.advance 9 11 t20433)
theorem t9422_ok : checkTreeNode 12 85 7 [3,0,1,0,4,0,0,6,0,5,2] [] [] t9422 = true := by
  dsimp only [t9422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20433_ok]
  decide +kernel
def t9421 : CertTree := (.advance 9 11 t20432)
theorem t9421_ok : checkTreeNode 12 85 7 [3,0,1,0,4,0,6,0,0,5,2] [] [] t9421 = true := by
  dsimp only [t9421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20432_ok]
  decide +kernel
def t9420 : CertTree := (.advance 9 11 t20431)
theorem t9420_ok : checkTreeNode 12 85 7 [3,0,1,0,4,6,0,0,0,5,2] [] [] t9420 = true := by
  dsimp only [t9420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20431_ok]
  decide +kernel
def t9419 : CertTree := (.conflictDup 2 4 9 11)
theorem t9419_ok : checkTreeNode 12 85 7 [3,0,1,6,4,0,0,0,0,5,2] [] [] t9419 = true := by
  decide +kernel
def t9418 : CertTree := (.conflictDup 1 3 9 11)
theorem t9418_ok : checkTreeNode 12 85 7 [3,6,1,0,4,0,0,0,0,5,2] [] [] t9418 = true := by
  decide +kernel
def t9417 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t9417_ok : checkTreeNode 12 85 7 [3,0,1,0,4,0,0,0,0,5,2] [6] [] t9417 = true := by
  decide +kernel
def t9416 : CertTree := (.dual 10001 [(1667,p 0xba278e628b14830e1882),(833,p 0x99e78c628b14830e1882),(833,p 0x1e318c),(834,p 0x39ce)] [])
theorem t9416_ok : checkTreeNode 12 85 7 [3,0,1,0,4,0,0,0,5,6,2] [] [] t9416 = true := by
  decide +kernel
def t9415 : CertTree := (.dual 10002 [(556,p 0x2e5a922d482e992628d1883162882),(277,p 0x2e5a922d4826990628d1883162882),(278,p 0x2e5a922d482678c628b14830e1882),(556,p 0x5cb52479a318a10840e1882)] [])
theorem t9415_ok : checkTreeNode 12 85 7 [3,0,1,0,4,0,0,6,5,0,2] [] [] t9415 = true := by
  decide +kernel
def t9414 : CertTree := (.dual 10000 [(147,p 0x2e5a925cb41c992628d1883162882),(294,p 0x2e5a925cb41c990628b1483162882),(147,p 0x2e5a924c941c78e628b14830e1882),(1324,p 0x2e5a924c841c78e628b14830e1882),(147,p 0x2e5a924c841c78e628910830e1882)] [])
theorem t9414_ok : checkTreeNode 12 85 7 [3,0,1,0,4,0,6,0,5,0,2] [] [] t9414 = true := by
  decide +kernel
def t9413 : CertTree := (.dual 10000 [(222,p 0x2e5a925d728e612728f1c831a3082),(222,p 0x2e5a925d324e610728d1883162082),(445,p 0x2e5a925d320e60e728d1883121882),(444,p 0x2e5a924cf1ce60e728b14830e1882),(556,p 0x2e5a924cf1ce60e1882)] [])
theorem t9413_ok : checkTreeNode 12 85 7 [3,0,1,0,4,6,0,0,5,0,2] [] [] t9413 = true := by
  decide +kernel
def t9412 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398818c3162882),(1,p 0x172d492e9a2398a18c4122082),(2,p 0x172d492e8a2398a18c4122082),(3,p 0xb96a49144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t9412_ok : checkTreeNode 12 85 7 [3,0,1,6,4,0,0,0,5,0,2] [] [] t9412 = true := by
  decide +kernel
def t9411 : CertTree := (.dual 10001 [(345,p 0x2e5a925d34c831468c41852082902),(1034,p 0x172d492a99e398a2c520c2104),(345,p 0xb96a49344f1cc5162906),(690,p 0x2d4a2279a318a)] [])
theorem t9411_ok : checkTreeNode 12 85 7 [3,6,1,0,4,0,0,0,5,0,2] [] [] t9411 = true := by
  decide +kernel
def t9410 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f1883162882),(1,p 0x5cb524ba688e628d1483122082),(2,p 0x5cb524ba288e628d1083122082),(3,p 0x172d492289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t9410_ok : checkTreeNode 12 85 7 [3,0,1,0,4,0,0,0,5,0,2] [6] [] t9410 = true := by
  decide +kernel
def t9409 : CertTree := (.branch false t20425 [(1,t20426),(3,t20427),(5,t20428),(6,t20429),(8,t20430)])
theorem t9409_ok : checkTreeNode 12 85 7 [3,0,1,0,4,0,0,5,0,6,2] [] [] t9409 = true := by
  dsimp only [t9409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20425_ok,t20426_ok,t20427_ok,t20428_ok,t20429_ok,t20430_ok]
  decide +kernel
def t9408 : CertTree := (.dual 10002 [(556,p 0x2e5a922d482e992628d1883162882),(277,p 0x2e5a922d4826990628d1883162882),(278,p 0x2e5a922d482678c628b14830e1882),(556,p 0x5cb52479a318a10840e1882)] [])
theorem t9408_ok : checkTreeNode 12 85 7 [3,0,1,0,4,0,0,5,6,0,2] [] [] t9408 = true := by
  decide +kernel
def t9407 : CertTree := (.dual 9999 [(323,p 0x2eb96940b49c990628f1883162882),(483,p 0x2eb96940b49c990628d1883162882),(323,p 0x2eb94940949c890628b1483121882),(484,p 0x5a9418c60e1882)] [])
theorem t9407_ok : checkTreeNode 12 85 7 [3,0,1,0,4,0,6,5,0,0,2] [] [] t9407 = true := by
  decide +kernel
def t9406 : CertTree := (.dual 9999 [(222,p 0x2eb96941320e610728d1883162882),(1111,p 0x2eb96941320e610728d1883121882),(667,p 0x2e4a521ce70e1882)] [])
theorem t9406_ok : checkTreeNode 12 85 7 [3,0,1,0,4,6,0,5,0,0,2] [] [] t9406 = true := by
  decide +kernel
def t9405 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398818c3162882),(1,p 0x175cb4a09a2398a18c4122082),(2,p 0x175cb4a08a2398a18c4122082),(3,p 0x2e5a5244f18c50e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t9405_ok : checkTreeNode 12 85 7 [3,0,1,6,4,0,0,5,0,0,2] [] [] t9405 = true := by
  decide +kernel
def t9404 : CertTree := (.dual 20 [(2,p 0x2eb96941344831468a41852082902),(2,p 0xb92948f3463142108),(1,p 0x5c94a479a318a),(1,p 0x5c94a439ce),(2,p 0x94a439ce)] [])
theorem t9404_ok : checkTreeNode 12 85 7 [3,6,1,0,4,0,0,5,0,0,2] [] [] t9404 = true := by
  decide +kernel
def t9403 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t9403_ok : checkTreeNode 12 85 7 [3,0,1,0,4,0,0,5,0,0,2] [6] [] t9403 = true := by
  decide +kernel
def t9402 : CertTree := (.branch false t20419 [(1,t20420),(3,t20421),(5,t20422),(7,t20423),(8,t20424)])
theorem t9402_ok : checkTreeNode 12 85 7 [3,0,1,0,4,0,5,0,0,6,2] [] [] t9402 = true := by
  dsimp only [t9402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20419_ok,t20420_ok,t20421_ok,t20422_ok,t20423_ok,t20424_ok]
  decide +kernel
def t9401 : CertTree := (.dual 10000 [(147,p 0x2e5a925cb41c992628d1883162882),(294,p 0x2e5a925cb41c990628b1483162882),(147,p 0x2e5a924c941c78e628b14830e1882),(1324,p 0x2e5a924c841c78e628b14830e1882),(147,p 0x2e5a924c841c78e628910830e1882)] [])
theorem t9401_ok : checkTreeNode 12 85 7 [3,0,1,0,4,0,5,0,6,0,2] [] [] t9401 = true := by
  decide +kernel
def t9400 : CertTree := (.dual 9999 [(323,p 0x2eb96940b49c990628f1883162882),(483,p 0x2eb96940b49c990628d1883162882),(323,p 0x2eb94940949c890628b1483121882),(484,p 0x5a9418c60e1882)] [])
theorem t9400_ok : checkTreeNode 12 85 7 [3,0,1,0,4,0,5,6,0,0,2] [] [] t9400 = true := by
  decide +kernel
def t9399 : CertTree := (.dual 10000 [(117,p 0x2ebae5a0e250610828f1c83162882),(430,p 0x2ebae5a0e250610828f1883162882),(117,p 0x2ebae5a0e210610828f1883162882),(78,p 0x175d72d0710830b1483122082),(860,p 0xbae890838910830e1882),(195,p 0xba6890838910830e1882),(234,p 0x5294)] [])
theorem t9399_ok : checkTreeNode 12 85 7 [3,0,1,0,4,6,5,0,0,0,2] [] [] t9399 = true := by
  decide +kernel
def t9398 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t9398_ok : checkTreeNode 12 85 7 [3,0,1,6,4,0,5,0,0,0,2] [] [] t9398 = true := by
  decide +kernel
def t9397 : CertTree := (.dual 9999 [(185,p 0x2ebae5a0e4c831478c41852082902),(926,p 0x2eba64a0e44731458a41852082102),(370,p 0xbae992838f1cc5162906),(186,p 0x174d121071e318a),(1481,p 0x174c8420318c)] [])
theorem t9397_ok : checkTreeNode 12 85 7 [3,6,1,0,4,0,5,0,0,0,2] [] [] t9397 = true := by
  decide +kernel
def t9396 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t9396_ok : checkTreeNode 12 85 7 [3,0,1,0,4,0,5,0,0,0,2] [6] [] t9396 = true := by
  decide +kernel
def t9395 : CertTree := (.branch false t20413 [(1,t20414),(3,t20415),(6,t20416),(7,t20417),(8,t20418)])
theorem t9395_ok : checkTreeNode 12 85 7 [3,0,1,0,4,5,0,0,0,6,2] [] [] t9395 = true := by
  dsimp only [t9395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20413_ok,t20414_ok,t20415_ok,t20416_ok,t20417_ok,t20418_ok]
  decide +kernel
def t9394 : CertTree := (.dual 10000 [(222,p 0x2e5a925d728e612728f1c831a3082),(222,p 0x2e5a925d324e610728d1883162082),(445,p 0x2e5a925d320e60e728d1883121882),(444,p 0x2e5a924cf1ce60e728b14830e1882),(556,p 0x2e5a924cf1ce60e1882)] [])
theorem t9394_ok : checkTreeNode 12 85 7 [3,0,1,0,4,5,0,0,6,0,2] [] [] t9394 = true := by
  decide +kernel
def t9393 : CertTree := (.dual 9999 [(222,p 0x2eb96941320e610728d1883162882),(1111,p 0x2eb96941320e610728d1883121882),(667,p 0x2e4a521ce70e1882)] [])
theorem t9393_ok : checkTreeNode 12 85 7 [3,0,1,0,4,5,0,6,0,0,2] [] [] t9393 = true := by
  decide +kernel
def t9392 : CertTree := (.dual 10000 [(117,p 0x2ebae5a0e250610828f1c83162882),(430,p 0x2ebae5a0e250610828f1883162882),(117,p 0x2ebae5a0e210610828f1883162882),(78,p 0x175d72d0710830b1483122082),(860,p 0xbae890838910830e1882),(195,p 0xba6890838910830e1882),(234,p 0x5294)] [])
theorem t9392_ok : checkTreeNode 12 85 7 [3,0,1,0,4,5,6,0,0,0,2] [] [] t9392 = true := by
  decide +kernel
def t9391 : CertTree := (.dual 48 [(2,p 0x175d75c939841ca1ce4162882),(1,p 0xbaeba641cc1ce5122082),(2,p 0xbaeba241cc1ce5122082),(3,p 0x5d74511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t9391_ok : checkTreeNode 12 85 7 [3,0,1,6,4,5,0,0,0,0,2] [] [] t9391 = true := by
  decide +kernel
def t9390 : CertTree := (.conflictDup 0 2 4 6)
theorem t9390_ok : checkTreeNode 12 85 7 [3,6,1,0,4,5,0,0,0,0,2] [] [] t9390 = true := by
  decide +kernel
def t9389 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t9389_ok : checkTreeNode 12 85 7 [3,0,1,0,4,5,0,0,0,0,2] [6] [] t9389 = true := by
  decide +kernel
def t3718 : CertTree := (.branch false t9417 [(1,t9418),(3,t9419),(5,t9420),(6,t9421),(7,t9422),(8,t9423)])
theorem t3718_ok : checkTreeNode 12 85 6 [3,0,1,0,4,0,0,0,0,5,2] [] [] t3718 = true := by
  dsimp only [t3718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9417_ok,t9418_ok,t9419_ok,t9420_ok,t9421_ok,t9422_ok,t9423_ok]
  decide +kernel
def t3717 : CertTree := (.branch false t9410 [(1,t9411),(3,t9412),(5,t9413),(6,t9414),(7,t9415),(9,t9416)])
theorem t3717_ok : checkTreeNode 12 85 6 [3,0,1,0,4,0,0,0,5,0,2] [] [] t3717 = true := by
  dsimp only [t3717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9410_ok,t9411_ok,t9412_ok,t9413_ok,t9414_ok,t9415_ok,t9416_ok]
  decide +kernel
def t3716 : CertTree := (.branch false t9403 [(1,t9404),(3,t9405),(5,t9406),(6,t9407),(8,t9408),(9,t9409)])
theorem t3716_ok : checkTreeNode 12 85 6 [3,0,1,0,4,0,0,5,0,0,2] [] [] t3716 = true := by
  dsimp only [t3716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9403_ok,t9404_ok,t9405_ok,t9406_ok,t9407_ok,t9408_ok,t9409_ok]
  decide +kernel
def t3715 : CertTree := (.branch false t9396 [(1,t9397),(3,t9398),(5,t9399),(7,t9400),(8,t9401),(9,t9402)])
theorem t3715_ok : checkTreeNode 12 85 6 [3,0,1,0,4,0,5,0,0,0,2] [] [] t3715 = true := by
  dsimp only [t3715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9396_ok,t9397_ok,t9398_ok,t9399_ok,t9400_ok,t9401_ok,t9402_ok]
  decide +kernel
def t3714 : CertTree := (.branch false t9389 [(1,t9390),(3,t9391),(6,t9392),(7,t9393),(8,t9394),(9,t9395)])
theorem t3714_ok : checkTreeNode 12 85 6 [3,0,1,0,4,5,0,0,0,0,2] [] [] t3714 = true := by
  dsimp only [t3714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9389_ok,t9390_ok,t9391_ok,t9392_ok,t9393_ok,t9394_ok,t9395_ok]
  decide +kernel
def t3713 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398818c3162882),(1,p 0x2ebae9a2398a18c4122082),(2,p 0x2ebae8a2398a18c4122082),(3,p 0x175d144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t3713_ok : checkTreeNode 12 85 6 [3,0,1,5,4,0,0,0,0,0,2] [] [] t3713 = true := by
  decide +kernel
def t3712 : CertTree := (.dual 10001 [(556,p 0x5d75d344831468c41852082902),(555,p 0x5d74d33c731458a41852082902),(1111,p 0xba689e318c),(2222,p 0xaa689e318c)] [])
theorem t3712_ok : checkTreeNode 12 85 6 [3,5,1,0,4,0,0,0,0,0,2] [] [] t3712 = true := by
  decide +kernel
def t3711 : CertTree := (.dual 48 [(2,p 0xbaebae990628f1883162882),(1,p 0xbaeba688e628d1483122082),(2,p 0xbaeba288e628d1083122082),(3,p 0x2eba289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t3711_ok : checkTreeNode 12 85 6 [3,0,1,0,4,0,0,0,0,0,2] [5] [] t3711 = true := by
  decide +kernel
def t1172 : CertTree := (.branch false t3711 [(1,t3712),(3,t3713),(5,t3714),(6,t3715),(7,t3716),(8,t3717),(9,t3718)])
theorem t1172_ok : checkTreeNode 12 85 5 [3,0,1,0,4,0,0,0,0,0,2] [] [] t1172 = true := by
  dsimp only [t1172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3711_ok,t3712_ok,t3713_ok,t3714_ok,t3715_ok,t3716_ok,t3717_ok,t3718_ok]
  decide +kernel
end Pure12L85
