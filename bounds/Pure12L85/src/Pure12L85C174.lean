import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202238 : CertTree := (.conflictDup 5 7 7 10)
theorem t202238_ok : checkTreeNode 12 85 15 [1,7,4,0,2,14,10,5,13,6,3] [] [] t202238 = true := by
  decide +kernel
def t202237 : CertTree := (.conflictDup 1 5 7 11)
theorem t202237_ok : checkTreeNode 12 85 15 [1,7,4,14,2,0,10,5,13,6,3] [] [] t202237 = true := by
  decide +kernel
def t202236 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202236_ok : checkTreeNode 12 85 15 [1,7,4,0,2,0,10,5,13,6,3] [14] [] t202236 = true := by
  decide +kernel
def t188201 : CertTree := (.conflictDup 5 7 8 11)
theorem t188201_ok : checkTreeNode 12 85 14 [1,10,4,0,2,7,13,6,12,5,3] [] [] t188201 = true := by
  decide +kernel
def t188200 : CertTree := (.conflictDup 2 4 8 10)
theorem t188200_ok : checkTreeNode 12 85 14 [1,10,4,13,2,7,0,6,12,5,3] [] [] t188200 = true := by
  decide +kernel
def t188199 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188199_ok : checkTreeNode 12 85 14 [1,10,4,0,2,7,0,6,12,5,3] [13] [] t188199 = true := by
  decide +kernel
def t188198 : CertTree := (.conflictDup 4 7 8 11)
theorem t188198_ok : checkTreeNode 12 85 14 [1,10,4,0,2,7,12,6,13,5,3] [] [] t188198 = true := by
  decide +kernel
def t188197 : CertTree := (.conflictDup 2 5 5 7)
theorem t188197_ok : checkTreeNode 12 85 14 [1,10,4,13,2,7,12,6,0,5,3] [] [] t188197 = true := by
  decide +kernel
def t188196 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188196_ok : checkTreeNode 12 85 14 [1,10,4,0,2,7,12,6,0,5,3] [13] [] t188196 = true := by
  decide +kernel
def t188195 : CertTree := (.branch false t202236 [(3,t202237),(5,t202238)])
theorem t188195_ok : checkTreeNode 12 85 14 [1,7,4,0,2,0,10,5,13,6,3] [] [] t188195 = true := by
  dsimp only [t188195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202236_ok,t202237_ok,t202238_ok]
  decide +kernel
def t188194 : CertTree := (.conflictDup 4 6 6 8)
theorem t188194_ok : checkTreeNode 12 85 14 [1,7,4,0,2,13,10,5,0,6,3] [] [] t188194 = true := by
  decide +kernel
def t188193 : CertTree := (.conflictDup 3 5 6 8)
theorem t188193_ok : checkTreeNode 12 85 14 [1,7,4,13,2,0,10,5,0,6,3] [] [] t188193 = true := by
  decide +kernel
def t188192 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t188192_ok : checkTreeNode 12 85 14 [1,7,4,0,2,0,10,5,0,6,3] [13] [] t188192 = true := by
  decide +kernel
def t161021 : CertTree := (.branch false t188199 [(3,t188200),(6,t188201)])
theorem t161021_ok : checkTreeNode 12 85 13 [1,10,4,0,2,7,0,6,12,5,3] [] [] t161021 = true := by
  dsimp only [t161021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188199_ok,t188200_ok,t188201_ok]
  decide +kernel
def t161020 : CertTree := (.branch false t188196 [(3,t188197),(8,t188198)])
theorem t161020_ok : checkTreeNode 12 85 13 [1,10,4,0,2,7,12,6,0,5,3] [] [] t161020 = true := by
  dsimp only [t161020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188196_ok,t188197_ok,t188198_ok]
  decide +kernel
def t161019 : CertTree := (.conflictDup 1 3 3 5)
theorem t161019_ok : checkTreeNode 12 85 13 [1,10,4,12,2,7,0,6,0,5,3] [] [] t161019 = true := by
  decide +kernel
def t161018 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161018_ok : checkTreeNode 12 85 13 [1,10,4,0,2,7,0,6,0,5,3] [12] [] t161018 = true := by
  decide +kernel
def t161017 : CertTree := (.branch false t188192 [(3,t188193),(5,t188194),(8,t188195)])
theorem t161017_ok : checkTreeNode 12 85 13 [1,7,4,0,2,0,10,5,0,6,3] [] [] t161017 = true := by
  dsimp only [t161017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188192_ok,t188193_ok,t188194_ok,t188195_ok]
  decide +kernel
def t122759 : CertTree := (.branch false t161018 [(3,t161019),(6,t161020),(8,t161021)])
theorem t122759_ok : checkTreeNode 12 85 12 [1,10,4,0,2,7,0,6,0,5,3] [] [] t122759 = true := by
  dsimp only [t122759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161018_ok,t161019_ok,t161020_ok,t161021_ok]
  decide +kernel
def t122758 : CertTree := (.advance 0 3 t161017)
theorem t122758_ok : checkTreeNode 12 85 12 [1,7,4,0,2,0,10,5,0,6,3] [] [] t122758 = true := by
  dsimp only [t122758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161017_ok]
  decide +kernel
def t85729 : CertTree := (.dual 5 [(1,p 0x1120e60e728d14830e1882)] [])
theorem t85729_ok : checkTreeNode 12 85 11 [1,0,4,0,2,7,0,6,10,5,3] [] [] t85729 = true := by
  decide +kernel
def t85728 : CertTree := (.dual 21 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb96940d14830e1882)] [])
theorem t85728_ok : checkTreeNode 12 85 11 [1,0,4,0,2,7,10,6,0,5,3] [] [] t85728 = true := by
  decide +kernel
def t85727 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85727_ok : checkTreeNode 12 85 11 [1,0,4,10,2,7,0,6,0,5,3] [] [] t85727 = true := by
  decide +kernel
def t85726 : CertTree := (.advance 0 2 t122759)
theorem t85726_ok : checkTreeNode 12 85 11 [1,10,4,0,2,7,0,6,0,5,3] [] [] t85726 = true := by
  dsimp only [t85726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122759_ok]
  decide +kernel
def t85725 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t85725_ok : checkTreeNode 12 85 11 [1,0,4,0,2,7,0,6,0,5,3] [10] [] t85725 = true := by
  decide +kernel
def t85724 : CertTree := (.dual 8 [(1,p 0x44f18c5162906),(1,p 0x113c63142908),(1,p 0x113463142908)] [])
theorem t85724_ok : checkTreeNode 12 85 11 [1,7,4,0,2,0,0,5,10,6,3] [] [] t85724 = true := by
  decide +kernel
def t85723 : CertTree := (.advance 1 3 t122758)
theorem t85723_ok : checkTreeNode 12 85 11 [1,7,4,0,2,0,10,5,0,6,3] [] [] t85723 = true := by
  dsimp only [t85723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122758_ok]
  decide +kernel
def t85722 : CertTree := (.conflictDup 0 3 4 6)
theorem t85722_ok : checkTreeNode 12 85 11 [1,7,4,0,2,10,0,5,0,6,3] [] [] t85722 = true := by
  decide +kernel
def t85721 : CertTree := (.conflictDup 0 3 3 5)
theorem t85721_ok : checkTreeNode 12 85 11 [1,7,4,10,2,0,0,5,0,6,3] [] [] t85721 = true := by
  decide +kernel
def t85720 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t85720_ok : checkTreeNode 12 85 11 [1,7,4,0,2,0,0,5,0,6,3] [10] [] t85720 = true := by
  decide +kernel
def t49800 : CertTree := (.dual 10003 [(357,p 0x990628d1483122082),(1072,p 0x88e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t49800_ok : checkTreeNode 12 85 10 [1,0,4,0,2,0,7,6,9,5,3] [] [] t49800 = true := by
  decide +kernel
def t49799 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0xa1082)] [])
theorem t49799_ok : checkTreeNode 12 85 10 [1,0,4,0,2,9,7,6,0,5,3] [] [] t49799 = true := by
  decide +kernel
def t49798 : CertTree := (.conflictDup 2 4 6 8)
theorem t49798_ok : checkTreeNode 12 85 10 [1,0,4,9,2,0,7,6,0,5,3] [] [] t49798 = true := by
  decide +kernel
def t49797 : CertTree := (.conflictDup 1 3 6 8)
theorem t49797_ok : checkTreeNode 12 85 10 [1,9,4,0,2,0,7,6,0,5,3] [] [] t49797 = true := by
  decide +kernel
def t49796 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49796_ok : checkTreeNode 12 85 10 [1,0,4,0,2,0,7,6,0,5,3] [9] [] t49796 = true := by
  decide +kernel
def t49795 : CertTree := (.branch false t85725 [(1,t85726),(3,t85727),(6,t85728),(8,t85729)])
theorem t49795_ok : checkTreeNode 12 85 10 [1,0,4,0,2,7,0,6,0,5,3] [] [] t49795 = true := by
  dsimp only [t49795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85725_ok,t85726_ok,t85727_ok,t85728_ok,t85729_ok]
  decide +kernel
def t49794 : CertTree := (.dual 10000 [(345,p 0x890628d1883162882),(345,p 0x890628d1483162882),(689,p 0x890628d14830e1882),(1724,p 0x1084)] [])
theorem t49794_ok : checkTreeNode 12 85 10 [1,0,4,0,2,0,6,7,9,5,3] [] [] t49794 = true := by
  decide +kernel
def t49793 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0xa1082)] [])
theorem t49793_ok : checkTreeNode 12 85 10 [1,0,4,0,2,9,6,7,0,5,3] [] [] t49793 = true := by
  decide +kernel
def t49792 : CertTree := (.conflictDup 2 4 6 8)
theorem t49792_ok : checkTreeNode 12 85 10 [1,0,4,9,2,0,6,7,0,5,3] [] [] t49792 = true := by
  decide +kernel
def t49791 : CertTree := (.conflictDup 1 3 6 8)
theorem t49791_ok : checkTreeNode 12 85 10 [1,9,4,0,2,0,6,7,0,5,3] [] [] t49791 = true := by
  decide +kernel
def t49790 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49790_ok : checkTreeNode 12 85 10 [1,0,4,0,2,0,6,7,0,5,3] [9] [] t49790 = true := by
  decide +kernel
def t49789 : CertTree := (.dual 16 [(1,p 0x2e4a0e3c731458a41852082902),(2,p 0x990838f1cc5162906),(4,p 0x8420318c)] [])
theorem t49789_ok : checkTreeNode 12 85 10 [1,6,4,0,2,0,8,0,5,9,3] [] [] t49789 = true := by
  decide +kernel
def t49788 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t49788_ok : checkTreeNode 12 85 10 [1,6,4,0,2,0,8,9,5,0,3] [] [] t49788 = true := by
  decide +kernel
def t49787 : CertTree := (.conflictDup 0 3 4 6)
theorem t49787_ok : checkTreeNode 12 85 10 [1,6,4,0,2,9,8,0,5,0,3] [] [] t49787 = true := by
  decide +kernel
def t49786 : CertTree := (.conflictDup 0 3 3 5)
theorem t49786_ok : checkTreeNode 12 85 10 [1,6,4,9,2,0,8,0,5,0,3] [] [] t49786 = true := by
  decide +kernel
def t49785 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49785_ok : checkTreeNode 12 85 10 [1,6,4,0,2,0,8,0,5,0,3] [9] [] t49785 = true := by
  decide +kernel
def t49784 : CertTree := (.branch false t85720 [(3,t85721),(5,t85722),(6,t85723),(8,t85724)])
theorem t49784_ok : checkTreeNode 12 85 10 [1,7,4,0,2,0,0,5,0,6,3] [] [] t49784 = true := by
  dsimp only [t49784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85720_ok,t85721_ok,t85722_ok,t85723_ok,t85724_ok]
  decide +kernel
def t49783 : CertTree := (.dual 16 [(1,p 0x1320e610728d18830e1882),(2,p 0x111ce60e728d14830e1882),(1,p 0x1ce70e1882)] [])
theorem t49783_ok : checkTreeNode 12 85 10 [1,0,4,0,2,6,0,5,9,7,3] [] [] t49783 = true := by
  decide +kernel
def t49782 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(1333,p 0xa1082)] [])
theorem t49782_ok : checkTreeNode 12 85 10 [1,0,4,0,2,6,9,5,0,7,3] [] [] t49782 = true := by
  decide +kernel
def t49781 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t49781_ok : checkTreeNode 12 85 10 [1,0,4,9,2,6,0,5,0,7,3] [] [] t49781 = true := by
  decide +kernel
def t49780 : CertTree := (.conflictDup 0 2 9 11)
theorem t49780_ok : checkTreeNode 12 85 10 [1,9,4,0,2,6,0,5,0,7,3] [] [] t49780 = true := by
  decide +kernel
def t49779 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t49779_ok : checkTreeNode 12 85 10 [1,0,4,0,2,6,0,5,0,7,3] [9] [] t49779 = true := by
  decide +kernel
def t25813 : CertTree := (.branch false t49796 [(1,t49797),(3,t49798),(5,t49799),(8,t49800)])
theorem t25813_ok : checkTreeNode 12 85 9 [1,0,4,0,2,0,7,6,0,5,3] [] [] t25813 = true := by
  dsimp only [t25813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49796_ok,t49797_ok,t49798_ok,t49799_ok,t49800_ok]
  decide +kernel
def t25812 : CertTree := (.advance 4 6 t49795)
theorem t25812_ok : checkTreeNode 12 85 9 [1,0,4,0,2,7,0,6,0,5,3] [] [] t25812 = true := by
  dsimp only [t25812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49795_ok]
  decide +kernel
def t25811 : CertTree := (.branch false t49790 [(1,t49791),(3,t49792),(5,t49793),(8,t49794)])
theorem t25811_ok : checkTreeNode 12 85 9 [1,0,4,0,2,0,6,7,0,5,3] [] [] t25811 = true := by
  dsimp only [t25811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49790_ok,t49791_ok,t49792_ok,t49793_ok,t49794_ok]
  decide +kernel
def t25810 : CertTree := (.conflictDup 0 3 9 11)
theorem t25810_ok : checkTreeNode 12 85 9 [1,6,4,0,2,0,0,0,5,8,3] [] [] t25810 = true := by
  decide +kernel
def t25809 : CertTree := (.dual 10000 [(270,p 0x172d4916a4154c931468c41852082902),(811,p 0x172d4916a41544831468a41852082902),(811,p 0x5ca52479a318a)] [])
theorem t25809_ok : checkTreeNode 12 85 9 [1,6,4,0,2,0,0,8,5,0,3] [] [] t25809 = true := by
  decide +kernel
def t25808 : CertTree := (.branch false t49785 [(3,t49786),(5,t49787),(7,t49788),(9,t49789)])
theorem t25808_ok : checkTreeNode 12 85 9 [1,6,4,0,2,0,8,0,5,0,3] [] [] t25808 = true := by
  dsimp only [t25808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49785_ok,t49786_ok,t49787_ok,t49788_ok,t49789_ok]
  decide +kernel
def t25807 : CertTree := (.conflictDup 1 3 4 6)
theorem t25807_ok : checkTreeNode 12 85 9 [1,6,4,0,2,8,0,0,5,0,3] [] [] t25807 = true := by
  decide +kernel
def t25806 : CertTree := (.conflictDup 1 3 3 5)
theorem t25806_ok : checkTreeNode 12 85 9 [1,6,4,8,2,0,0,0,5,0,3] [] [] t25806 = true := by
  decide +kernel
def t25805 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t25805_ok : checkTreeNode 12 85 9 [1,6,4,0,2,0,0,0,5,0,3] [8] [] t25805 = true := by
  decide +kernel
def t25804 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t25804_ok : checkTreeNode 12 85 9 [1,0,4,0,2,0,7,5,8,6,3] [] [] t25804 = true := by
  decide +kernel
def t25803 : CertTree := (.dual 10009 [(125,p 0x5cb4a05a4e2d2616929120831e3882),(188,p 0x5cb4a05a4e2d2614929120831e3882),(125,p 0x5cb4a05a4e2d261492911c831a3082),(1250,p 0x5a5214840e1882)] [])
theorem t25803_ok : checkTreeNode 12 85 9 [1,0,4,0,2,8,7,5,0,6,3] [] [] t25803 = true := by
  decide +kernel
def t25802 : CertTree := (.conflictDup 2 4 6 8)
theorem t25802_ok : checkTreeNode 12 85 9 [1,0,4,8,2,0,7,5,0,6,3] [] [] t25802 = true := by
  decide +kernel
def t25801 : CertTree := (.conflictDup 0 2 9 11)
theorem t25801_ok : checkTreeNode 12 85 9 [1,8,4,0,2,0,7,5,0,6,3] [] [] t25801 = true := by
  decide +kernel
def t25800 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t25800_ok : checkTreeNode 12 85 9 [1,0,4,0,2,0,7,5,0,6,3] [8] [] t25800 = true := by
  decide +kernel
def t25799 : CertTree := (.advance 9 11 t49784)
theorem t25799_ok : checkTreeNode 12 85 9 [1,7,4,0,2,0,0,5,0,6,3] [] [] t25799 = true := by
  dsimp only [t25799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49784_ok]
  decide +kernel
def t25798 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t25798_ok : checkTreeNode 12 85 9 [1,0,4,0,2,0,6,5,8,7,3] [] [] t25798 = true := by
  decide +kernel
def t25797 : CertTree := (.conflictDup 4 6 9 11)
theorem t25797_ok : checkTreeNode 12 85 9 [1,0,4,0,2,8,6,5,0,7,3] [] [] t25797 = true := by
  decide +kernel
def t25796 : CertTree := (.conflictDup 3 5 9 11)
theorem t25796_ok : checkTreeNode 12 85 9 [1,0,4,8,2,0,6,5,0,7,3] [] [] t25796 = true := by
  decide +kernel
def t25795 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831468a41852082902),(2,p 0x318c)] [])
theorem t25795_ok : checkTreeNode 12 85 9 [1,8,4,0,2,0,6,5,0,7,3] [] [] t25795 = true := by
  decide +kernel
def t25794 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t25794_ok : checkTreeNode 12 85 9 [1,0,4,0,2,0,6,5,0,7,3] [8] [] t25794 = true := by
  decide +kernel
def t25793 : CertTree := (.branch false t49779 [(1,t49780),(3,t49781),(6,t49782),(8,t49783)])
theorem t25793_ok : checkTreeNode 12 85 9 [1,0,4,0,2,6,0,5,0,7,3] [] [] t25793 = true := by
  dsimp only [t25793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49779_ok,t49780_ok,t49781_ok,t49782_ok,t49783_ok]
  decide +kernel
def t12689 : CertTree := (.dual 10001 [(417,p 0x2e992628d1883162882),(416,p 0x2278e628d14830e1882),(625,p 0x2278c628b14830e1882),(625,p 0x89e318a14840e1882)] [])
theorem t12689_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,0,6,7,5,3] [] [] t12689 = true := by
  decide +kernel
def t12688 : CertTree := (.advance 9 11 t25813)
theorem t12688_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,7,6,0,5,3] [] [] t12688 = true := by
  dsimp only [t12688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25813_ok]
  decide +kernel
def t12687 : CertTree := (.advance 9 11 t25812)
theorem t12687_ok : checkTreeNode 12 85 8 [1,0,4,0,2,7,0,6,0,5,3] [] [] t12687 = true := by
  dsimp only [t12687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25812_ok]
  decide +kernel
def t12686 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t12686_ok : checkTreeNode 12 85 8 [1,0,4,7,2,0,0,6,0,5,3] [] [] t12686 = true := by
  decide +kernel
def t12685 : CertTree := (.conflictDup 0 2 9 11)
theorem t12685_ok : checkTreeNode 12 85 8 [1,7,4,0,2,0,0,6,0,5,3] [] [] t12685 = true := by
  decide +kernel
def t12684 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t12684_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,0,6,0,5,3] [7] [] t12684 = true := by
  decide +kernel
def t12683 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t12683_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,6,0,7,5,3] [] [] t12683 = true := by
  decide +kernel
def t12682 : CertTree := (.advance 9 11 t25811)
theorem t12682_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,6,7,0,5,3] [] [] t12682 = true := by
  dsimp only [t12682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25811_ok]
  decide +kernel
def t12681 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0x2e890838910830e1882)] [])
theorem t12681_ok : checkTreeNode 12 85 8 [1,0,4,0,2,7,6,0,0,5,3] [] [] t12681 = true := by
  decide +kernel
def t12680 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t12680_ok : checkTreeNode 12 85 8 [1,0,4,7,2,0,6,0,0,5,3] [] [] t12680 = true := by
  decide +kernel
def t12679 : CertTree := (.conflictDup 0 2 9 11)
theorem t12679_ok : checkTreeNode 12 85 8 [1,7,4,0,2,0,6,0,0,5,3] [] [] t12679 = true := by
  decide +kernel
def t12678 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12678_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,6,0,0,5,3] [7] [] t12678 = true := by
  decide +kernel
def t12677 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t12677_ok : checkTreeNode 12 85 8 [1,0,4,0,2,6,0,0,5,7,3] [] [] t12677 = true := by
  decide +kernel
def t12676 : CertTree := (.dual 10002 [(1061,p 0x172d4916a41320e610728d1883122082),(151,p 0x172d4916a41320e610728d18830e1882),(152,p 0x172d4916a41320e60e728b14830e1882),(606,p 0x2e52921ce70e1882)] [])
theorem t12676_ok : checkTreeNode 12 85 8 [1,0,4,0,2,6,0,7,5,0,3] [] [] t12676 = true := by
  decide +kernel
def t12675 : CertTree := (.dual 10006 [(556,p 0x172d492e5a0e250612828f1c831a3082),(1111,p 0x5cb524990838910830e1882)] [])
theorem t12675_ok : checkTreeNode 12 85 8 [1,0,4,0,2,6,7,0,5,0,3] [] [] t12675 = true := by
  decide +kernel
def t12674 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t12674_ok : checkTreeNode 12 85 8 [1,0,4,7,2,6,0,0,5,0,3] [] [] t12674 = true := by
  decide +kernel
def t12673 : CertTree := (.conflictDup 0 2 4 6)
theorem t12673_ok : checkTreeNode 12 85 8 [1,7,4,0,2,6,0,0,5,0,3] [] [] t12673 = true := by
  decide +kernel
def t12672 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t12672_ok : checkTreeNode 12 85 8 [1,0,4,0,2,6,0,0,5,0,3] [7] [] t12672 = true := by
  decide +kernel
def t12671 : CertTree := (.branch false t25805 [(3,t25806),(5,t25807),(6,t25808),(7,t25809),(9,t25810)])
theorem t12671_ok : checkTreeNode 12 85 8 [1,6,4,0,2,0,0,0,5,0,3] [] [] t12671 = true := by
  dsimp only [t12671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25805_ok,t25806_ok,t25807_ok,t25808_ok,t25809_ok,t25810_ok]
  decide +kernel
def t12670 : CertTree := (.dual 10001 [(417,p 0x2e992628d1883162882),(416,p 0x2278e628d14830e1882),(625,p 0x2278c628b14830e1882),(625,p 0x89e318a14840e1882)] [])
theorem t12670_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,0,5,7,6,3] [] [] t12670 = true := by
  decide +kernel
def t12669 : CertTree := (.branch false t25800 [(1,t25801),(3,t25802),(5,t25803),(8,t25804)])
theorem t12669_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,7,5,0,6,3] [] [] t12669 = true := by
  dsimp only [t12669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25800_ok,t25801_ok,t25802_ok,t25803_ok,t25804_ok]
  decide +kernel
def t12668 : CertTree := (.conflictDup 4 6 9 11)
theorem t12668_ok : checkTreeNode 12 85 8 [1,0,4,0,2,7,0,5,0,6,3] [] [] t12668 = true := by
  decide +kernel
def t12667 : CertTree := (.conflictDup 3 5 9 11)
theorem t12667_ok : checkTreeNode 12 85 8 [1,0,4,7,2,0,0,5,0,6,3] [] [] t12667 = true := by
  decide +kernel
def t12666 : CertTree := (.advance 0 2 t25799)
theorem t12666_ok : checkTreeNode 12 85 8 [1,7,4,0,2,0,0,5,0,6,3] [] [] t12666 = true := by
  dsimp only [t12666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25799_ok]
  decide +kernel
def t12665 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t12665_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,0,5,0,6,3] [7] [] t12665 = true := by
  decide +kernel
def t12664 : CertTree := (.branch false t25794 [(1,t25795),(3,t25796),(5,t25797),(8,t25798)])
theorem t12664_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,6,5,0,7,3] [] [] t12664 = true := by
  dsimp only [t12664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25794_ok,t25795_ok,t25796_ok,t25797_ok,t25798_ok]
  decide +kernel
def t12663 : CertTree := (.dual 10002 [(93,p 0x172d4916a40b51c992628f1883162882),(561,p 0x172d4916a40b51c990628f1883162882),(94,p 0x172d4916a40b51c990628f1483162882),(327,p 0x172d491e398a14840e1882),(514,p 0x172d491a318a14840e1882),(93,p 0x172d491a318a14840a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t12663_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,6,5,7,0,3] [] [] t12663 = true := by
  decide +kernel
def t12662 : CertTree := (.dual 40 [(1,p 0x175cb4a05a4e2d2614929120831e3882),(2,p 0x5d72d2812938d1483122082),(4,p 0x2e5a5214840e1882)] [])
theorem t12662_ok : checkTreeNode 12 85 8 [1,0,4,0,2,7,6,5,0,0,3] [] [] t12662 = true := by
  decide +kernel
def t12661 : CertTree := (.conflictDup 2 4 6 8)
theorem t12661_ok : checkTreeNode 12 85 8 [1,0,4,7,2,0,6,5,0,0,3] [] [] t12661 = true := by
  decide +kernel
def t12660 : CertTree := (.conflictDup 1 3 6 8)
theorem t12660_ok : checkTreeNode 12 85 8 [1,7,4,0,2,0,6,5,0,0,3] [] [] t12660 = true := by
  decide +kernel
def t12659 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t12659_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,6,5,0,0,3] [7] [] t12659 = true := by
  decide +kernel
def t12658 : CertTree := (.advance 4 6 t25793)
theorem t12658_ok : checkTreeNode 12 85 8 [1,0,4,0,2,6,0,5,0,7,3] [] [] t12658 = true := by
  dsimp only [t12658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25793_ok]
  decide +kernel
def t12657 : CertTree := (.dual 10002 [(1061,p 0x172d4916a41320e610728d1883122082),(151,p 0x172d4916a41320e610728d18830e1882),(152,p 0x172d4916a41320e60e728b14830e1882),(606,p 0x2e52921ce70e1882)] [])
theorem t12657_ok : checkTreeNode 12 85 8 [1,0,4,0,2,6,0,5,7,0,3] [] [] t12657 = true := by
  decide +kernel
def t12656 : CertTree := (.dual 40 [(1,p 0x175cb4a05a4e2d2614929120831e3882),(2,p 0x5d72d2812938d1483122082),(4,p 0x2e5a5214840e1882)] [])
theorem t12656_ok : checkTreeNode 12 85 8 [1,0,4,0,2,6,7,5,0,0,3] [] [] t12656 = true := by
  decide +kernel
def t12655 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t12655_ok : checkTreeNode 12 85 8 [1,0,4,7,2,6,0,5,0,0,3] [] [] t12655 = true := by
  decide +kernel
def t12654 : CertTree := (.conflictDup 0 2 4 6)
theorem t12654_ok : checkTreeNode 12 85 8 [1,7,4,0,2,6,0,5,0,0,3] [] [] t12654 = true := by
  decide +kernel
def t12653 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t12653_ok : checkTreeNode 12 85 8 [1,0,4,0,2,6,0,5,0,0,3] [7] [] t12653 = true := by
  decide +kernel
def t5467 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t5467_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,0,0,6,5,3] [] [] t5467 = true := by
  decide +kernel
def t5466 : CertTree := (.branch false t12684 [(1,t12685),(3,t12686),(5,t12687),(6,t12688),(8,t12689)])
theorem t5466_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,0,6,0,5,3] [] [] t5466 = true := by
  dsimp only [t5466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12684_ok,t12685_ok,t12686_ok,t12687_ok,t12688_ok,t12689_ok]
  decide +kernel
def t5465 : CertTree := (.branch false t12678 [(1,t12679),(3,t12680),(5,t12681),(7,t12682),(8,t12683)])
theorem t5465_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,6,0,0,5,3] [] [] t5465 = true := by
  dsimp only [t5465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12678_ok,t12679_ok,t12680_ok,t12681_ok,t12682_ok,t12683_ok]
  decide +kernel
def t5464 : CertTree := (.conflictDup 4 6 9 11)
theorem t5464_ok : checkTreeNode 12 85 7 [1,0,4,0,2,6,0,0,0,5,3] [] [] t5464 = true := by
  decide +kernel
def t5463 : CertTree := (.conflictDup 3 5 9 11)
theorem t5463_ok : checkTreeNode 12 85 7 [1,0,4,6,2,0,0,0,0,5,3] [] [] t5463 = true := by
  decide +kernel
def t5462 : CertTree := (.dual 8 [(1,p 0x175513c731458a41852082902),(2,p 0x9a279a318a),(1,p 0x9a239ce),(1,p 0x2239ce)] [])
theorem t5462_ok : checkTreeNode 12 85 7 [1,6,4,0,2,0,0,0,0,5,3] [] [] t5462 = true := by
  decide +kernel
def t5461 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t5461_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,0,0,0,5,3] [6] [] t5461 = true := by
  decide +kernel
def t5460 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t5460_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,0,0,5,6,3] [] [] t5460 = true := by
  decide +kernel
def t5459 : CertTree := (.dual 10003 [(179,p 0x2e5a922d482e992628d1883162882),(535,p 0x2e5a922d4826992628d1883162882),(715,p 0x2e5a922d482678c628b14830e1882),(357,p 0x2e52923cd18c50e1882)] [])
theorem t5459_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,0,6,5,0,3] [] [] t5459 = true := by
  decide +kernel
def t5458 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t5458_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,6,0,5,0,3] [] [] t5458 = true := by
  decide +kernel
def t5457 : CertTree := (.branch false t12672 [(1,t12673),(3,t12674),(6,t12675),(7,t12676),(9,t12677)])
theorem t5457_ok : checkTreeNode 12 85 7 [1,0,4,0,2,6,0,0,5,0,3] [] [] t5457 = true := by
  dsimp only [t5457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12672_ok,t12673_ok,t12674_ok,t12675_ok,t12676_ok,t12677_ok]
  decide +kernel
def t5456 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398818c3162882),(1,p 0x172d492e9a2398a18c4122082),(2,p 0x172d492e8a2398a18c4122082),(3,p 0xb96a49144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t5456_ok : checkTreeNode 12 85 7 [1,0,4,6,2,0,0,0,5,0,3] [] [] t5456 = true := by
  decide +kernel
def t5455 : CertTree := (.advance 0 2 t12671)
theorem t5455_ok : checkTreeNode 12 85 7 [1,6,4,0,2,0,0,0,5,0,3] [] [] t5455 = true := by
  dsimp only [t5455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12671_ok]
  decide +kernel
def t5454 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f1883162882),(1,p 0x5cb524ba688e628d1483122082),(2,p 0x5cb524ba288e628d1083122082),(3,p 0x172d492289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t5454_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,0,0,5,0,3] [6] [] t5454 = true := by
  decide +kernel
def t5453 : CertTree := (.branch false t12665 [(1,t12666),(3,t12667),(5,t12668),(6,t12669),(8,t12670)])
theorem t5453_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,0,5,0,6,3] [] [] t5453 = true := by
  dsimp only [t5453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12665_ok,t12666_ok,t12667_ok,t12668_ok,t12669_ok,t12670_ok]
  decide +kernel
def t5452 : CertTree := (.dual 10003 [(179,p 0x2e5a922d482e992628d1883162882),(535,p 0x2e5a922d4826992628d1883162882),(715,p 0x2e5a922d482678c628b14830e1882),(357,p 0x2e52923cd18c50e1882)] [])
theorem t5452_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,0,5,6,0,3] [] [] t5452 = true := by
  decide +kernel
def t5451 : CertTree := (.branch false t12659 [(1,t12660),(3,t12661),(5,t12662),(8,t12663),(9,t12664)])
theorem t5451_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,6,5,0,0,3] [] [] t5451 = true := by
  dsimp only [t5451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12659_ok,t12660_ok,t12661_ok,t12662_ok,t12663_ok,t12664_ok]
  decide +kernel
def t5450 : CertTree := (.branch false t12653 [(1,t12654),(3,t12655),(6,t12656),(8,t12657),(9,t12658)])
theorem t5450_ok : checkTreeNode 12 85 7 [1,0,4,0,2,6,0,5,0,0,3] [] [] t5450 = true := by
  dsimp only [t5450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12653_ok,t12654_ok,t12655_ok,t12656_ok,t12657_ok,t12658_ok]
  decide +kernel
def t5449 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398818c3162882),(1,p 0x175cb4a09a2398a18c4122082),(2,p 0x175cb4a08a2398a18c4122082),(3,p 0x2e5a5244f18c50e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t5449_ok : checkTreeNode 12 85 7 [1,0,4,6,2,0,0,5,0,0,3] [] [] t5449 = true := by
  decide +kernel
def t5448 : CertTree := (.dual 10003 [(526,p 0x2eb96941544831468c41852082902),(527,p 0x2eb96941344831468a41852082902),(1052,p 0x174c94a089a318a),(1053,p 0x5294)] [])
theorem t5448_ok : checkTreeNode 12 85 7 [1,6,4,0,2,0,0,5,0,0,3] [] [] t5448 = true := by
  decide +kernel
def t5447 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t5447_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,0,5,0,0,3] [6] [] t5447 = true := by
  decide +kernel
def t1980 : CertTree := (.dual 48 [(2,p 0xbaeb96839320c51e6962882),(1,p 0xbaeb9283911cc51a5922082),(2,p 0xbaeb9083911cc51a4922082),(3,p 0xbae890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t1980_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,4,0,0,0,3] [5] [] t1980 = true := by
  decide +kernel
def t1971 : CertTree := (.branch false t5461 [(1,t5462),(3,t5463),(5,t5464),(6,t5465),(7,t5466),(8,t5467)])
theorem t1971_ok : checkTreeNode 12 85 6 [1,0,4,0,2,0,0,0,0,5,3] [] [] t1971 = true := by
  dsimp only [t1971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5461_ok,t5462_ok,t5463_ok,t5464_ok,t5465_ok,t5466_ok,t5467_ok]
  decide +kernel
def t1970 : CertTree := (.branch false t5454 [(1,t5455),(3,t5456),(5,t5457),(6,t5458),(7,t5459),(9,t5460)])
theorem t1970_ok : checkTreeNode 12 85 6 [1,0,4,0,2,0,0,0,5,0,3] [] [] t1970 = true := by
  dsimp only [t1970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5454_ok,t5455_ok,t5456_ok,t5457_ok,t5458_ok,t5459_ok,t5460_ok]
  decide +kernel
def t1969 : CertTree := (.branch false t5447 [(1,t5448),(3,t5449),(5,t5450),(6,t5451),(8,t5452),(9,t5453)])
theorem t1969_ok : checkTreeNode 12 85 6 [1,0,4,0,2,0,0,5,0,0,3] [] [] t1969 = true := by
  dsimp only [t1969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5447_ok,t5448_ok,t5449_ok,t5450_ok,t5451_ok,t5452_ok,t5453_ok]
  decide +kernel
end Pure12L85
