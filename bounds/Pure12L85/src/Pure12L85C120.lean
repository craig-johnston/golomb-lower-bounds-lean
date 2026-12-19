import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207866 : CertTree := (.conflictDup 5 7 8 11)
theorem t207866_ok : checkTreeNode 12 85 15 [2,7,4,0,1,14,6,10,12,5,3] [] [] t207866 = true := by
  decide +kernel
def t207865 : CertTree := (.conflictDup 0 4 7 10)
theorem t207865_ok : checkTreeNode 12 85 15 [2,7,4,14,1,0,6,10,12,5,3] [] [] t207865 = true := by
  decide +kernel
def t207864 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207864_ok : checkTreeNode 12 85 15 [2,7,4,0,1,0,6,10,12,5,3] [14] [] t207864 = true := by
  decide +kernel
def t201216 : CertTree := (.branch false t207864 [(3,t207865),(5,t207866)])
theorem t201216_ok : checkTreeNode 12 85 14 [2,7,4,0,1,0,6,10,12,5,3] [] [] t201216 = true := by
  dsimp only [t201216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207864_ok,t207865_ok,t207866_ok]
  decide +kernel
def t185656 : CertTree := (.dual 9 [(1,p 0x44831468a41852082902),(1,p 0x1a318a)] [])
theorem t185656_ok : checkTreeNode 12 85 13 [2,7,4,0,1,0,10,6,12,5,3] [] [] t185656 = true := by
  decide +kernel
def t185655 : CertTree := (.conflictDup 0 3 4 6)
theorem t185655_ok : checkTreeNode 12 85 13 [2,7,4,0,1,12,10,6,0,5,3] [] [] t185655 = true := by
  decide +kernel
def t185654 : CertTree := (.conflictDup 2 4 6 8)
theorem t185654_ok : checkTreeNode 12 85 13 [2,7,4,12,1,0,10,6,0,5,3] [] [] t185654 = true := by
  decide +kernel
def t185653 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t185653_ok : checkTreeNode 12 85 13 [2,7,4,0,1,0,10,6,0,5,3] [12] [] t185653 = true := by
  decide +kernel
def t185652 : CertTree := (.advance 0 3 t201216)
theorem t185652_ok : checkTreeNode 12 85 13 [2,7,4,0,1,0,6,10,12,5,3] [] [] t185652 = true := by
  dsimp only [t185652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201216_ok]
  decide +kernel
def t185651 : CertTree := (.conflictDup 0 3 4 6)
theorem t185651_ok : checkTreeNode 12 85 13 [2,7,4,0,1,12,6,10,0,5,3] [] [] t185651 = true := by
  decide +kernel
def t185650 : CertTree := (.conflictDup 2 4 6 8)
theorem t185650_ok : checkTreeNode 12 85 13 [2,7,4,12,1,0,6,10,0,5,3] [] [] t185650 = true := by
  decide +kernel
def t185649 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t185649_ok : checkTreeNode 12 85 13 [2,7,4,0,1,0,6,10,0,5,3] [12] [] t185649 = true := by
  decide +kernel
def t156836 : CertTree := (.branch false t185653 [(3,t185654),(5,t185655),(8,t185656)])
theorem t156836_ok : checkTreeNode 12 85 12 [2,7,4,0,1,0,10,6,0,5,3] [] [] t156836 = true := by
  dsimp only [t156836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185653_ok,t185654_ok,t185655_ok,t185656_ok]
  decide +kernel
def t156835 : CertTree := (.branch false t185649 [(3,t185650),(5,t185651),(8,t185652)])
theorem t156835_ok : checkTreeNode 12 85 12 [2,7,4,0,1,0,6,10,0,5,3] [] [] t156835 = true := by
  dsimp only [t156835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185649_ok,t185650_ok,t185651_ok,t185652_ok]
  decide +kernel
def t116847 : CertTree := (.dual 8 [(1,p 0x44f18c5162906),(1,p 0x113c63142908),(1,p 0x113463142908)] [])
theorem t116847_ok : checkTreeNode 12 85 11 [2,7,4,0,1,0,0,6,10,5,3] [] [] t116847 = true := by
  decide +kernel
def t116846 : CertTree := (.advance 1 3 t156836)
theorem t116846_ok : checkTreeNode 12 85 11 [2,7,4,0,1,0,10,6,0,5,3] [] [] t116846 = true := by
  dsimp only [t116846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156836_ok]
  decide +kernel
def t116845 : CertTree := (.conflictDup 1 3 4 6)
theorem t116845_ok : checkTreeNode 12 85 11 [2,7,4,0,1,10,0,6,0,5,3] [] [] t116845 = true := by
  decide +kernel
def t116844 : CertTree := (.conflictDup 1 3 3 5)
theorem t116844_ok : checkTreeNode 12 85 11 [2,7,4,10,1,0,0,6,0,5,3] [] [] t116844 = true := by
  decide +kernel
def t116843 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t116843_ok : checkTreeNode 12 85 11 [2,7,4,0,1,0,0,6,0,5,3] [10] [] t116843 = true := by
  decide +kernel
def t116842 : CertTree := (.dual 4 [(1,p 0x990838f1cc5162906),(1,p 0x4210)] [])
theorem t116842_ok : checkTreeNode 12 85 11 [2,7,4,0,1,0,6,0,10,5,3] [] [] t116842 = true := by
  decide +kernel
def t116841 : CertTree := (.advance 1 3 t156835)
theorem t116841_ok : checkTreeNode 12 85 11 [2,7,4,0,1,0,6,10,0,5,3] [] [] t116841 = true := by
  dsimp only [t116841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156835_ok]
  decide +kernel
def t116840 : CertTree := (.conflictDup 1 3 4 6)
theorem t116840_ok : checkTreeNode 12 85 11 [2,7,4,0,1,10,6,0,0,5,3] [] [] t116840 = true := by
  decide +kernel
def t116839 : CertTree := (.conflictDup 1 3 3 5)
theorem t116839_ok : checkTreeNode 12 85 11 [2,7,4,10,1,0,6,0,0,5,3] [] [] t116839 = true := by
  decide +kernel
def t116838 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t116838_ok : checkTreeNode 12 85 11 [2,7,4,0,1,0,6,0,0,5,3] [10] [] t116838 = true := by
  decide +kernel
def t77803 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t77803_ok : checkTreeNode 12 85 10 [2,0,4,0,1,0,7,6,9,5,3] [] [] t77803 = true := by
  decide +kernel
def t77802 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0x1884)] [])
theorem t77802_ok : checkTreeNode 12 85 10 [2,0,4,0,1,9,7,6,0,5,3] [] [] t77802 = true := by
  decide +kernel
def t77801 : CertTree := (.conflictDup 2 4 6 8)
theorem t77801_ok : checkTreeNode 12 85 10 [2,0,4,9,1,0,7,6,0,5,3] [] [] t77801 = true := by
  decide +kernel
def t77800 : CertTree := (.conflictDup 1 3 6 8)
theorem t77800_ok : checkTreeNode 12 85 10 [2,9,4,0,1,0,7,6,0,5,3] [] [] t77800 = true := by
  decide +kernel
def t77799 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t77799_ok : checkTreeNode 12 85 10 [2,0,4,0,1,0,7,6,0,5,3] [9] [] t77799 = true := by
  decide +kernel
def t77798 : CertTree := (.branch false t116843 [(3,t116844),(5,t116845),(6,t116846),(8,t116847)])
theorem t77798_ok : checkTreeNode 12 85 10 [2,7,4,0,1,0,0,6,0,5,3] [] [] t77798 = true := by
  dsimp only [t77798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116843_ok,t116844_ok,t116845_ok,t116846_ok,t116847_ok]
  decide +kernel
def t77797 : CertTree := (.dual 10003 [(357,p 0x990628d1483122082),(1072,p 0x88e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t77797_ok : checkTreeNode 12 85 10 [2,0,4,0,1,0,6,7,9,5,3] [] [] t77797 = true := by
  decide +kernel
def t77796 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0x1884)] [])
theorem t77796_ok : checkTreeNode 12 85 10 [2,0,4,0,1,9,6,7,0,5,3] [] [] t77796 = true := by
  decide +kernel
def t77795 : CertTree := (.conflictDup 2 4 6 8)
theorem t77795_ok : checkTreeNode 12 85 10 [2,0,4,9,1,0,6,7,0,5,3] [] [] t77795 = true := by
  decide +kernel
def t77794 : CertTree := (.conflictDup 1 3 6 8)
theorem t77794_ok : checkTreeNode 12 85 10 [2,9,4,0,1,0,6,7,0,5,3] [] [] t77794 = true := by
  decide +kernel
def t77793 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t77793_ok : checkTreeNode 12 85 10 [2,0,4,0,1,0,6,7,0,5,3] [9] [] t77793 = true := by
  decide +kernel
def t77792 : CertTree := (.branch false t116838 [(3,t116839),(5,t116840),(7,t116841),(8,t116842)])
theorem t77792_ok : checkTreeNode 12 85 10 [2,7,4,0,1,0,6,0,0,5,3] [] [] t77792 = true := by
  dsimp only [t77792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116838_ok,t116839_ok,t116840_ok,t116841_ok,t116842_ok]
  decide +kernel
def t77791 : CertTree := (.dual 10001 [(645,p 0x5d120e610728d18830e1882),(968,p 0x5511ce60e728d14830e1882),(645,p 0x133c739839ca14840e1882),(323,p 0x111ce70e1082)] [])
theorem t77791_ok : checkTreeNode 12 85 10 [2,0,4,0,1,6,0,0,9,5,3] [] [] t77791 = true := by
  decide +kernel
def t77790 : CertTree := (.dual 6 [(1,p 0xb96941120e610728d18830e1882)] [])
theorem t77790_ok : checkTreeNode 12 85 10 [2,0,4,0,1,6,0,9,0,5,3] [] [] t77790 = true := by
  decide +kernel
def t77789 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t77789_ok : checkTreeNode 12 85 10 [2,0,4,0,1,6,9,0,0,5,3] [] [] t77789 = true := by
  decide +kernel
def t77788 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t77788_ok : checkTreeNode 12 85 10 [2,0,4,9,1,6,0,0,0,5,3] [] [] t77788 = true := by
  decide +kernel
def t77787 : CertTree := (.dual 10000 [(714,p 0xbae990730839468c41852082902),(715,p 0x2e9a239cc1ce5162906),(2142,p 0x9a239ce)] [])
theorem t77787_ok : checkTreeNode 12 85 10 [2,9,4,0,1,6,0,0,0,5,3] [] [] t77787 = true := by
  decide +kernel
def t77786 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t77786_ok : checkTreeNode 12 85 10 [2,0,4,0,1,6,0,0,0,5,3] [9] [] t77786 = true := by
  decide +kernel
def t42172 : CertTree := (.branch false t77799 [(1,t77800),(3,t77801),(5,t77802),(8,t77803)])
theorem t42172_ok : checkTreeNode 12 85 9 [2,0,4,0,1,0,7,6,0,5,3] [] [] t42172 = true := by
  dsimp only [t42172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77799_ok,t77800_ok,t77801_ok,t77802_ok,t77803_ok]
  decide +kernel
def t42171 : CertTree := (.advance 0 2 t77798)
theorem t42171_ok : checkTreeNode 12 85 9 [2,7,4,0,1,0,0,6,0,5,3] [] [] t42171 = true := by
  dsimp only [t42171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77798_ok]
  decide +kernel
def t42170 : CertTree := (.branch false t77793 [(1,t77794),(3,t77795),(5,t77796),(8,t77797)])
theorem t42170_ok : checkTreeNode 12 85 9 [2,0,4,0,1,0,6,7,0,5,3] [] [] t42170 = true := by
  dsimp only [t42170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77793_ok,t77794_ok,t77795_ok,t77796_ok,t77797_ok]
  decide +kernel
def t42169 : CertTree := (.advance 0 2 t77792)
theorem t42169_ok : checkTreeNode 12 85 9 [2,7,4,0,1,0,6,0,0,5,3] [] [] t42169 = true := by
  dsimp only [t42169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77792_ok]
  decide +kernel
def t42168 : CertTree := (.branch false t77786 [(1,t77787),(3,t77788),(6,t77789),(7,t77790),(8,t77791)])
theorem t42168_ok : checkTreeNode 12 85 9 [2,0,4,0,1,6,0,0,0,5,3] [] [] t42168 = true := by
  dsimp only [t42168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77786_ok,t77787_ok,t77788_ok,t77789_ok,t77790_ok,t77791_ok]
  decide +kernel
def t20986 : CertTree := (.dual 16 [(3,p 0x2278e628b14830e1882),(1,p 0x1e78e628b14830e1882)] [])
theorem t20986_ok : checkTreeNode 12 85 8 [2,0,4,0,1,0,0,6,7,5,3] [] [] t20986 = true := by
  decide +kernel
def t20985 : CertTree := (.advance 9 11 t42172)
theorem t20985_ok : checkTreeNode 12 85 8 [2,0,4,0,1,0,7,6,0,5,3] [] [] t20985 = true := by
  dsimp only [t20985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42172_ok]
  decide +kernel
def t20984 : CertTree := (.conflictDup 4 6 9 11)
theorem t20984_ok : checkTreeNode 12 85 8 [2,0,4,0,1,7,0,6,0,5,3] [] [] t20984 = true := by
  decide +kernel
def t20983 : CertTree := (.conflictDup 3 5 9 11)
theorem t20983_ok : checkTreeNode 12 85 8 [2,0,4,7,1,0,0,6,0,5,3] [] [] t20983 = true := by
  decide +kernel
def t20982 : CertTree := (.advance 9 11 t42171)
theorem t20982_ok : checkTreeNode 12 85 8 [2,7,4,0,1,0,0,6,0,5,3] [] [] t20982 = true := by
  dsimp only [t20982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42171_ok]
  decide +kernel
def t20981 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20981_ok : checkTreeNode 12 85 8 [2,0,4,0,1,0,0,6,0,5,3] [7] [] t20981 = true := by
  decide +kernel
def t20980 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t20980_ok : checkTreeNode 12 85 8 [2,0,4,0,1,0,6,0,7,5,3] [] [] t20980 = true := by
  decide +kernel
def t20979 : CertTree := (.advance 9 11 t42170)
theorem t20979_ok : checkTreeNode 12 85 8 [2,0,4,0,1,0,6,7,0,5,3] [] [] t20979 = true := by
  dsimp only [t20979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42170_ok]
  decide +kernel
def t20978 : CertTree := (.conflictDup 4 6 9 11)
theorem t20978_ok : checkTreeNode 12 85 8 [2,0,4,0,1,7,6,0,0,5,3] [] [] t20978 = true := by
  decide +kernel
def t20977 : CertTree := (.conflictDup 3 5 9 11)
theorem t20977_ok : checkTreeNode 12 85 8 [2,0,4,7,1,0,6,0,0,5,3] [] [] t20977 = true := by
  decide +kernel
def t20976 : CertTree := (.advance 9 11 t42169)
theorem t20976_ok : checkTreeNode 12 85 8 [2,7,4,0,1,0,6,0,0,5,3] [] [] t20976 = true := by
  dsimp only [t20976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42169_ok]
  decide +kernel
def t20975 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t20975_ok : checkTreeNode 12 85 8 [2,0,4,0,1,0,6,0,0,5,3] [7] [] t20975 = true := by
  decide +kernel
def t20974 : CertTree := (.advance 9 11 t42168)
theorem t20974_ok : checkTreeNode 12 85 8 [2,0,4,0,1,6,0,0,0,5,3] [] [] t20974 = true := by
  dsimp only [t20974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42168_ok]
  decide +kernel
def t20973 : CertTree := (.dual 16 [(3,p 0x2278e628b14830e1882),(1,p 0x1e78e628b14830e1882)] [])
theorem t20973_ok : checkTreeNode 12 85 8 [2,0,4,0,1,0,0,5,7,6,3] [] [] t20973 = true := by
  decide +kernel
def t20972 : CertTree := (.dual 10001 [(660,p 0xb96940b49c990628f1883162882),(283,p 0xb96940b49c890628d1483162882),(48,p 0xb94940949c890628b14830e1882),(566,p 0x12948d18c50e1882)] [])
theorem t20972_ok : checkTreeNode 12 85 8 [2,0,4,0,1,0,7,5,0,6,3] [] [] t20972 = true := by
  decide +kernel
def t20971 : CertTree := (.dual 10000 [(345,p 0xb96941720e610728d1883162882),(345,p 0xb96941520e610728d1483162882),(689,p 0xb96941120e610728d14830e1882),(1724,p 0x1084)] [])
theorem t20971_ok : checkTreeNode 12 85 8 [2,0,4,0,1,7,0,5,0,6,3] [] [] t20971 = true := by
  decide +kernel
def t20970 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t20970_ok : checkTreeNode 12 85 8 [2,0,4,7,1,0,0,5,0,6,3] [] [] t20970 = true := by
  decide +kernel
def t20969 : CertTree := (.conflictDup 0 2 9 11)
theorem t20969_ok : checkTreeNode 12 85 8 [2,7,4,0,1,0,0,5,0,6,3] [] [] t20969 = true := by
  decide +kernel
def t20968 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20968_ok : checkTreeNode 12 85 8 [2,0,4,0,1,0,0,5,0,6,3] [7] [] t20968 = true := by
  decide +kernel
def t20967 : CertTree := (.dual 16 [(1,p 0x5ca41c78e628b14830e1882),(3,p 0x4c841c78e628b14830e1882)] [])
theorem t20967_ok : checkTreeNode 12 85 8 [2,0,4,0,1,0,5,0,7,6,3] [] [] t20967 = true := by
  decide +kernel
def t20966 : CertTree := (.dual 10001 [(660,p 0xb96940b49c990628f1883162882),(283,p 0xb96940b49c890628d1483162882),(48,p 0xb94940949c890628b14830e1882),(566,p 0x12948d18c50e1882)] [])
theorem t20966_ok : checkTreeNode 12 85 8 [2,0,4,0,1,0,5,7,0,6,3] [] [] t20966 = true := by
  decide +kernel
def t20965 : CertTree := (.dual 4 [(1,p 0x5d3210710830b14830e1882)] [])
theorem t20965_ok : checkTreeNode 12 85 8 [2,0,4,0,1,7,5,0,0,6,3] [] [] t20965 = true := by
  decide +kernel
def t20964 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t20964_ok : checkTreeNode 12 85 8 [2,0,4,7,1,0,5,0,0,6,3] [] [] t20964 = true := by
  decide +kernel
def t20963 : CertTree := (.conflictDup 0 2 9 11)
theorem t20963_ok : checkTreeNode 12 85 8 [2,7,4,0,1,0,5,0,0,6,3] [] [] t20963 = true := by
  decide +kernel
def t20962 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t20962_ok : checkTreeNode 12 85 8 [2,0,4,0,1,0,5,0,0,6,3] [7] [] t20962 = true := by
  decide +kernel
def t20961 : CertTree := (.conflictDup 1 3 9 11)
theorem t20961_ok : checkTreeNode 12 85 8 [2,6,4,0,1,0,5,0,0,7,3] [] [] t20961 = true := by
  decide +kernel
def t20960 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t20960_ok : checkTreeNode 12 85 8 [2,6,4,0,1,0,5,0,7,0,3] [] [] t20960 = true := by
  decide +kernel
def t20959 : CertTree := (.conflictDup 0 3 6 8)
theorem t20959_ok : checkTreeNode 12 85 8 [2,6,4,0,1,0,5,7,0,0,3] [] [] t20959 = true := by
  decide +kernel
def t20958 : CertTree := (.conflictDup 0 3 5 7)
theorem t20958_ok : checkTreeNode 12 85 8 [2,6,4,0,1,7,5,0,0,0,3] [] [] t20958 = true := by
  decide +kernel
def t20957 : CertTree := (.conflictDup 0 2 3 5)
theorem t20957_ok : checkTreeNode 12 85 8 [2,6,4,7,1,0,5,0,0,0,3] [] [] t20957 = true := by
  decide +kernel
def t20956 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t20956_ok : checkTreeNode 12 85 8 [2,6,4,0,1,0,5,0,0,0,3] [7] [] t20956 = true := by
  decide +kernel
def t9912 : CertTree := (.dual 10001 [(71,p 0xba278e628d1883162882),(429,p 0xba278e628d14830e1882),(1214,p 0xba278e628b14830e1882),(286,p 0x9a278e628b14830e1882),(143,p 0x99e78e628b14830e1882),(286,p 0x2279e318a14840e1882)] [])
theorem t9912_ok : checkTreeNode 12 85 7 [2,0,4,0,1,0,0,0,6,5,3] [] [] t9912 = true := by
  decide +kernel
def t9911 : CertTree := (.branch false t20981 [(1,t20982),(3,t20983),(5,t20984),(6,t20985),(8,t20986)])
theorem t9911_ok : checkTreeNode 12 85 7 [2,0,4,0,1,0,0,6,0,5,3] [] [] t9911 = true := by
  dsimp only [t9911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20981_ok,t20982_ok,t20983_ok,t20984_ok,t20985_ok,t20986_ok]
  decide +kernel
def t9910 : CertTree := (.branch false t20975 [(1,t20976),(3,t20977),(5,t20978),(7,t20979),(8,t20980)])
theorem t9910_ok : checkTreeNode 12 85 7 [2,0,4,0,1,0,6,0,0,5,3] [] [] t9910 = true := by
  dsimp only [t9910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20975_ok,t20976_ok,t20977_ok,t20978_ok,t20979_ok,t20980_ok]
  decide +kernel
def t9909 : CertTree := (.advance 4 6 t20974)
theorem t9909_ok : checkTreeNode 12 85 7 [2,0,4,0,1,6,0,0,0,5,3] [] [] t9909 = true := by
  dsimp only [t9909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20974_ok]
  decide +kernel
def t9908 : CertTree := (.dual 48 [(2,p 0x175d74c8314398818c3162882),(1,p 0xbae9a2398a18c4122082),(2,p 0xbae8a2398a18c4122082),(3,p 0x5d144f18c50e1882),(1,p 0x44f18c60a1082)] [])
theorem t9908_ok : checkTreeNode 12 85 7 [2,0,4,6,1,0,0,0,0,5,3] [] [] t9908 = true := by
  decide +kernel
def t9907 : CertTree := (.conflictDup 0 2 9 11)
theorem t9907_ok : checkTreeNode 12 85 7 [2,6,4,0,1,0,0,0,0,5,3] [] [] t9907 = true := by
  decide +kernel
def t9906 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t9906_ok : checkTreeNode 12 85 7 [2,0,4,0,1,0,0,0,0,5,3] [6] [] t9906 = true := by
  decide +kernel
def t9905 : CertTree := (.dual 10001 [(71,p 0xba278e628d1883162882),(429,p 0xba278e628d14830e1882),(1214,p 0xba278e628b14830e1882),(286,p 0x9a278e628b14830e1882),(143,p 0x99e78e628b14830e1882),(286,p 0x2279e318a14840e1882)] [])
theorem t9905_ok : checkTreeNode 12 85 7 [2,0,4,0,1,0,0,0,5,6,3] [] [] t9905 = true := by
  decide +kernel
def t9904 : CertTree := (.dual 10000 [(472,p 0x2e5a922d482e992628d1883162882),(754,p 0x2e5a922d482688e628d1483122082),(283,p 0x5cb52452903cd18c50e1882),(95,p 0xb94a48d18c50e1082)] [])
theorem t9904_ok : checkTreeNode 12 85 7 [2,0,4,0,1,0,0,6,5,0,3] [] [] t9904 = true := by
  decide +kernel
def t9903 : CertTree := (.dual 10000 [(147,p 0x2e5a925cb41c992628d1883162882),(294,p 0x2e5a925cb41c990628b1483162882),(147,p 0x2e5a924c941c78e628b14830e1882),(1324,p 0x2e5a924c841c78e628b14830e1882),(147,p 0x2e5a924c841c78e628910830e1882)] [])
theorem t9903_ok : checkTreeNode 12 85 7 [2,0,4,0,1,0,6,0,5,0,3] [] [] t9903 = true := by
  decide +kernel
def t9902 : CertTree := (.dual 10004 [(40,p 0x2e5a925d72ce616728f1c831a3082),(39,p 0x2e5a925d724e612728f1c831a3082),(477,p 0x2e5a925d324e612728d1883162882),(476,p 0x2e5a925d11ce60e728d14830e1882),(873,p 0xb96a4933c739839ca14840e1882)] [])
theorem t9902_ok : checkTreeNode 12 85 7 [2,0,4,0,1,6,0,0,5,0,3] [] [] t9902 = true := by
  decide +kernel
def t9901 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398818c3162882),(1,p 0x172d492e9a2398a18c4122082),(2,p 0x172d492e8a2398a18c4122082),(3,p 0xb96a49144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t9901_ok : checkTreeNode 12 85 7 [2,0,4,6,1,0,0,0,5,0,3] [] [] t9901 = true := by
  decide +kernel
def t9900 : CertTree := (.dual 73 [(1,p 0x2e5a925d74c931468c41852082902),(3,p 0x2e5a925d344831468a41852082902),(2,p 0xb96a4954cf1cc5162906),(7,p 0xb96a49344f1cc5162906),(3,p 0x1729492679a318a)] [])
theorem t9900_ok : checkTreeNode 12 85 7 [2,6,4,0,1,0,0,0,5,0,3] [] [] t9900 = true := by
  decide +kernel
def t9899 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f1883162882),(1,p 0x5cb524ba688e628d1483122082),(2,p 0x5cb524ba288e628d1083122082),(3,p 0x172d492289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t9899_ok : checkTreeNode 12 85 7 [2,0,4,0,1,0,0,0,5,0,3] [6] [] t9899 = true := by
  decide +kernel
def t9898 : CertTree := (.branch false t20968 [(1,t20969),(3,t20970),(5,t20971),(6,t20972),(8,t20973)])
theorem t9898_ok : checkTreeNode 12 85 7 [2,0,4,0,1,0,0,5,0,6,3] [] [] t9898 = true := by
  dsimp only [t9898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20968_ok,t20969_ok,t20970_ok,t20971_ok,t20972_ok,t20973_ok]
  decide +kernel
def t9897 : CertTree := (.dual 10000 [(472,p 0x2e5a922d482e992628d1883162882),(754,p 0x2e5a922d482688e628d1483122082),(283,p 0x5cb52452903cd18c50e1882),(95,p 0xb94a48d18c50e1082)] [])
theorem t9897_ok : checkTreeNode 12 85 7 [2,0,4,0,1,0,0,5,6,0,3] [] [] t9897 = true := by
  decide +kernel
def t9896 : CertTree := (.dual 9999 [(323,p 0x2eb96940b49c990628f1883162882),(483,p 0x2eb96940b49c990628d1883162882),(323,p 0x2eb94940949c890628b1483121882),(484,p 0x5a9418c60e1882)] [])
theorem t9896_ok : checkTreeNode 12 85 7 [2,0,4,0,1,0,6,5,0,0,3] [] [] t9896 = true := by
  decide +kernel
def t9895 : CertTree := (.dual 9999 [(222,p 0x2eb96941320e610728d1883162882),(1111,p 0x2eb96941320e610728d1883121882),(667,p 0x2e4a521ce70e1882)] [])
theorem t9895_ok : checkTreeNode 12 85 7 [2,0,4,0,1,6,0,5,0,0,3] [] [] t9895 = true := by
  decide +kernel
def t9894 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398818c3162882),(1,p 0x175cb4a09a2398a18c4122082),(2,p 0x175cb4a08a2398a18c4122082),(3,p 0x2e5a5244f18c50e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t9894_ok : checkTreeNode 12 85 7 [2,0,4,6,1,0,0,5,0,0,3] [] [] t9894 = true := by
  decide +kernel
def t9893 : CertTree := (.dual 10000 [(556,p 0x2eb96941744831468c41852082902),(555,p 0x2eb96941344831458a41852082902),(1111,p 0x5c94a479a318a)] [])
theorem t9893_ok : checkTreeNode 12 85 7 [2,6,4,0,1,0,0,5,0,0,3] [] [] t9893 = true := by
  decide +kernel
def t9892 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t9892_ok : checkTreeNode 12 85 7 [2,0,4,0,1,0,0,5,0,0,3] [6] [] t9892 = true := by
  decide +kernel
def t9891 : CertTree := (.branch false t20962 [(1,t20963),(3,t20964),(5,t20965),(7,t20966),(8,t20967)])
theorem t9891_ok : checkTreeNode 12 85 7 [2,0,4,0,1,0,5,0,0,6,3] [] [] t9891 = true := by
  dsimp only [t9891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20962_ok,t20963_ok,t20964_ok,t20965_ok,t20966_ok,t20967_ok]
  decide +kernel
def t9890 : CertTree := (.dual 10000 [(147,p 0x2e5a925cb41c992628d1883162882),(294,p 0x2e5a925cb41c990628b1483162882),(147,p 0x2e5a924c941c78e628b14830e1882),(1324,p 0x2e5a924c841c78e628b14830e1882),(147,p 0x2e5a924c841c78e628910830e1882)] [])
theorem t9890_ok : checkTreeNode 12 85 7 [2,0,4,0,1,0,5,0,6,0,3] [] [] t9890 = true := by
  decide +kernel
def t9889 : CertTree := (.dual 9999 [(323,p 0x2eb96940b49c990628f1883162882),(483,p 0x2eb96940b49c990628d1883162882),(323,p 0x2eb94940949c890628b1483121882),(484,p 0x5a9418c60e1882)] [])
theorem t9889_ok : checkTreeNode 12 85 7 [2,0,4,0,1,0,5,6,0,0,3] [] [] t9889 = true := by
  decide +kernel
def t9888 : CertTree := (.dual 9998 [(294,p 0x2ebae5a0e29061482911c831a3082),(294,p 0x2ebae520e250612828f18831a3082),(294,p 0x2eba6420e18840e1882),(294,p 0xbae4a1018840e1882),(883,p 0x5d321080a1082),(882,p 0x5294)] [])
theorem t9888_ok : checkTreeNode 12 85 7 [2,0,4,0,1,6,5,0,0,0,3] [] [] t9888 = true := by
  decide +kernel
def t9887 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t9887_ok : checkTreeNode 12 85 7 [2,0,4,6,1,0,5,0,0,0,3] [] [] t9887 = true := by
  decide +kernel
def t9886 : CertTree := (.branch false t20956 [(3,t20957),(5,t20958),(7,t20959),(8,t20960),(9,t20961)])
theorem t9886_ok : checkTreeNode 12 85 7 [2,6,4,0,1,0,5,0,0,0,3] [] [] t9886 = true := by
  dsimp only [t9886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20956_ok,t20957_ok,t20958_ok,t20959_ok,t20960_ok,t20961_ok]
  decide +kernel
def t9885 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t9885_ok : checkTreeNode 12 85 7 [2,0,4,0,1,0,5,0,0,0,3] [6] [] t9885 = true := by
  decide +kernel
def t3987 : CertTree := (.branch false t9906 [(1,t9907),(3,t9908),(5,t9909),(6,t9910),(7,t9911),(8,t9912)])
theorem t3987_ok : checkTreeNode 12 85 6 [2,0,4,0,1,0,0,0,0,5,3] [] [] t3987 = true := by
  dsimp only [t3987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9906_ok,t9907_ok,t9908_ok,t9909_ok,t9910_ok,t9911_ok,t9912_ok]
  decide +kernel
def t3986 : CertTree := (.branch false t9899 [(1,t9900),(3,t9901),(5,t9902),(6,t9903),(7,t9904),(9,t9905)])
theorem t3986_ok : checkTreeNode 12 85 6 [2,0,4,0,1,0,0,0,5,0,3] [] [] t3986 = true := by
  dsimp only [t3986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9899_ok,t9900_ok,t9901_ok,t9902_ok,t9903_ok,t9904_ok,t9905_ok]
  decide +kernel
def t3985 : CertTree := (.branch false t9892 [(1,t9893),(3,t9894),(5,t9895),(6,t9896),(8,t9897),(9,t9898)])
theorem t3985_ok : checkTreeNode 12 85 6 [2,0,4,0,1,0,0,5,0,0,3] [] [] t3985 = true := by
  dsimp only [t3985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9892_ok,t9893_ok,t9894_ok,t9895_ok,t9896_ok,t9897_ok,t9898_ok]
  decide +kernel
def t3984 : CertTree := (.branch false t9885 [(1,t9886),(3,t9887),(5,t9888),(7,t9889),(8,t9890),(9,t9891)])
theorem t3984_ok : checkTreeNode 12 85 6 [2,0,4,0,1,0,5,0,0,0,3] [] [] t3984 = true := by
  dsimp only [t3984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9885_ok,t9886_ok,t9887_ok,t9888_ok,t9889_ok,t9890_ok,t9891_ok]
  decide +kernel
def t3983 : CertTree := (.dual 10003 [(336,p 0x5d75d728e614728f1c831a3082),(201,p 0x5d75d524e612728f18831a3082),(537,p 0x5d75511ce60e728d14830e1882),(604,p 0x174d11ce70e1082),(335,p 0x5d321080a1082),(672,p 0x5294)] [])
theorem t3983_ok : checkTreeNode 12 85 6 [2,0,4,0,1,5,0,0,0,0,3] [] [] t3983 = true := by
  decide +kernel
def t3982 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398818c3162882),(1,p 0x2ebae9a2398a18c4122082),(2,p 0x2ebae8a2398a18c4122082),(3,p 0x175d144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t3982_ok : checkTreeNode 12 85 6 [2,0,4,5,1,0,0,0,0,0,3] [] [] t3982 = true := by
  decide +kernel
def t3981 : CertTree := (.dual 10001 [(909,p 0x5d75d344831468a41852082902),(455,p 0x175d344f1cc5162906),(909,p 0x2e9a279a318a),(454,p 0x2e9a239ce),(455,p 0x94a439ce)] [])
theorem t3981_ok : checkTreeNode 12 85 6 [2,5,4,0,1,0,0,0,0,0,3] [] [] t3981 = true := by
  decide +kernel
def t3980 : CertTree := (.dual 48 [(2,p 0xbaebae990628f1883162882),(1,p 0xbaeba688e628d1483122082),(2,p 0xbaeba288e628d1083122082),(3,p 0x2eba289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t3980_ok : checkTreeNode 12 85 6 [2,0,4,0,1,0,0,0,0,0,3] [5] [] t3980 = true := by
  decide +kernel
def t1335 : CertTree := (.dual 9998 [(294,p 0xbaebae51cc28e52279a3082),(294,p 0xbaebaa49cc24e51e69a3082),(294,p 0xbae9a239cc1ce51a38e1882),(294,p 0xbae99e39cc1ce51a38e1882),(883,p 0x174c842038a1082),(882,p 0x5294)] [])
theorem t1335_ok : checkTreeNode 12 85 5 [2,0,0,0,1,4,0,0,0,0,3] [] [] t1335 = true := by
  decide +kernel
def t1334 : CertTree := (.dual 400 [(22,p 0xbaebae89062883106962882),(2,p 0xbaebae88e62873105962882),(18,p 0xbaeba678e62873105962882),(13,p 0x2eba279a318a18c40a1082),(19,p 0x5d344f18c60a1082)] [])
theorem t1334_ok : checkTreeNode 12 85 5 [2,0,0,4,1,0,0,0,0,0,3] [] [] t1334 = true := by
  decide +kernel
def t1333 : CertTree := (.branch false t3980 [(1,t3981),(3,t3982),(5,t3983),(6,t3984),(7,t3985),(8,t3986),(9,t3987)])
theorem t1333_ok : checkTreeNode 12 85 5 [2,0,4,0,1,0,0,0,0,0,3] [] [] t1333 = true := by
  dsimp only [t1333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3980_ok,t3981_ok,t3982_ok,t3983_ok,t3984_ok,t3985_ok,t3986_ok,t3987_ok]
  decide +kernel
end Pure12L85
