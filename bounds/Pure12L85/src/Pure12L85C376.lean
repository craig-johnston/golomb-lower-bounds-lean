import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209753 : CertTree := (.conflictDup 1 4 6 10)
theorem t209753_ok : checkTreeNode 12 85 16 [1,12,7,10,4,0,5,15,3,6,2] [] [] t209753 = true := by
  decide +kernel
def t209752 : CertTree := (.conflictDup 0 3 5 7)
theorem t209752_ok : checkTreeNode 12 85 16 [1,12,7,10,4,15,5,0,3,6,2] [] [] t209752 = true := by
  decide +kernel
def t209751 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t209751_ok : checkTreeNode 12 85 16 [1,12,7,10,4,0,5,0,3,6,2] [15] [] t209751 = true := by
  decide +kernel
def t209750 : CertTree := (.conflictDup 5 7 7 9)
theorem t209750_ok : checkTreeNode 12 85 16 [1,7,0,6,4,13,5,15,3,9,2] [] [] t209750 = true := by
  decide +kernel
def t209749 : CertTree := (.conflictDup 1 3 4 7)
theorem t209749_ok : checkTreeNode 12 85 16 [1,7,15,6,4,13,5,0,3,9,2] [] [] t209749 = true := by
  decide +kernel
def t209748 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209748_ok : checkTreeNode 12 85 16 [1,7,0,6,4,13,5,0,3,9,2] [15] [] t209748 = true := by
  decide +kernel
def t206300 : CertTree := (.conflictDup 2 5 7 11)
theorem t206300_ok : checkTreeNode 12 85 15 [1,12,9,11,4,0,6,14,3,5,2] [] [] t206300 = true := by
  decide +kernel
def t206299 : CertTree := (.conflictDup 2 4 5 7)
theorem t206299_ok : checkTreeNode 12 85 15 [1,12,9,11,4,14,6,0,3,5,2] [] [] t206299 = true := by
  decide +kernel
def t206298 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206298_ok : checkTreeNode 12 85 15 [1,12,9,11,4,0,6,0,3,5,2] [14] [] t206298 = true := by
  decide +kernel
def t206297 : CertTree := (.branch false t209751 [(5,t209752),(7,t209753)])
theorem t206297_ok : checkTreeNode 12 85 15 [1,12,7,10,4,0,5,0,3,6,2] [] [] t206297 = true := by
  dsimp only [t206297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209751_ok,t209752_ok,t209753_ok]
  decide +kernel
def t206296 : CertTree := (.branch false t209748 [(2,t209749),(7,t209750)])
theorem t206296_ok : checkTreeNode 12 85 15 [1,7,0,6,4,13,5,0,3,9,2] [] [] t206296 = true := by
  dsimp only [t206296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209748_ok,t209749_ok,t209750_ok]
  decide +kernel
def t196878 : CertTree := (.conflictDup 4 6 7 9)
theorem t196878_ok : checkTreeNode 12 85 14 [1,0,9,11,4,12,6,13,3,5,2] [] [] t196878 = true := by
  decide +kernel
def t196877 : CertTree := (.conflictDup 1 3 4 7)
theorem t196877_ok : checkTreeNode 12 85 14 [1,13,9,11,4,12,6,0,3,5,2] [] [] t196877 = true := by
  decide +kernel
def t196876 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t196876_ok : checkTreeNode 12 85 14 [1,0,9,11,4,12,6,0,3,5,2] [13] [] t196876 = true := by
  decide +kernel
def t196875 : CertTree := (.branch false t206298 [(5,t206299),(7,t206300)])
theorem t196875_ok : checkTreeNode 12 85 14 [1,12,9,11,4,0,6,0,3,5,2] [] [] t196875 = true := by
  dsimp only [t196875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206298_ok,t206299_ok,t206300_ok]
  decide +kernel
def t196874 : CertTree := (.advance 3 5 t206297)
theorem t196874_ok : checkTreeNode 12 85 14 [1,12,7,10,4,0,5,0,3,6,2] [] [] t196874 = true := by
  dsimp only [t196874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206297_ok]
  decide +kernel
def t196873 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t196873_ok : checkTreeNode 12 85 14 [1,7,0,6,4,0,5,13,3,9,2] [] [] t196873 = true := by
  decide +kernel
def t196872 : CertTree := (.advance 8 11 t206296)
theorem t196872_ok : checkTreeNode 12 85 14 [1,7,0,6,4,13,5,0,3,9,2] [] [] t196872 = true := by
  dsimp only [t196872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206296_ok]
  decide +kernel
def t196871 : CertTree := (.dual 8 [(1,p 0x2e5a0e3c73143988),(2,p 0x318c)] [])
theorem t196871_ok : checkTreeNode 12 85 14 [1,7,13,6,4,0,5,0,3,9,2] [] [] t196871 = true := by
  decide +kernel
def t196870 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t196870_ok : checkTreeNode 12 85 14 [1,7,0,6,4,0,5,0,3,9,2] [13] [] t196870 = true := by
  decide +kernel
def t176897 : CertTree := (.conflictDup 4 6 7 9)
theorem t176897_ok : checkTreeNode 12 85 13 [1,0,9,0,4,11,6,12,3,5,2] [] [] t176897 = true := by
  decide +kernel
def t176896 : CertTree := (.conflictDup 2 4 4 7)
theorem t176896_ok : checkTreeNode 12 85 13 [1,0,9,12,4,11,6,0,3,5,2] [] [] t176896 = true := by
  decide +kernel
def t176895 : CertTree := (.conflictDup 1 3 4 7)
theorem t176895_ok : checkTreeNode 12 85 13 [1,12,9,0,4,11,6,0,3,5,2] [] [] t176895 = true := by
  decide +kernel
def t176894 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t176894_ok : checkTreeNode 12 85 13 [1,0,9,0,4,11,6,0,3,5,2] [12] [] t176894 = true := by
  decide +kernel
def t176893 : CertTree := (.conflictDup 2 4 7 10)
theorem t176893_ok : checkTreeNode 12 85 13 [1,0,9,11,4,0,6,12,3,5,2] [] [] t176893 = true := by
  decide +kernel
def t176892 : CertTree := (.branch false t196876 [(1,t196877),(7,t196878)])
theorem t176892_ok : checkTreeNode 12 85 13 [1,0,9,11,4,12,6,0,3,5,2] [] [] t176892 = true := by
  dsimp only [t176892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196876_ok,t196877_ok,t196878_ok]
  decide +kernel
def t176891 : CertTree := (.advance 0 2 t196875)
theorem t176891_ok : checkTreeNode 12 85 13 [1,12,9,11,4,0,6,0,3,5,2] [] [] t176891 = true := by
  dsimp only [t176891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196875_ok]
  decide +kernel
def t176890 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t176890_ok : checkTreeNode 12 85 13 [1,0,9,11,4,0,6,0,3,5,2] [12] [] t176890 = true := by
  decide +kernel
def t176889 : CertTree := (.conflictDup 5 7 7 10)
theorem t176889_ok : checkTreeNode 12 85 13 [1,0,6,0,4,11,9,12,3,5,2] [] [] t176889 = true := by
  decide +kernel
def t176888 : CertTree := (.dual 10001 [(1667,p 0x1721070e1882),(833,p 0x25080e1882)] [])
theorem t176888_ok : checkTreeNode 12 85 13 [1,0,6,12,4,11,9,0,3,5,2] [] [] t176888 = true := by
  decide +kernel
def t176887 : CertTree := (.dual 10001 [(1429,p 0x172107162906),(1428,p 0x2508162106)] [])
theorem t176887_ok : checkTreeNode 12 85 13 [1,12,6,0,4,11,9,0,3,5,2] [] [] t176887 = true := by
  decide +kernel
def t176886 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t176886_ok : checkTreeNode 12 85 13 [1,0,6,0,4,11,9,0,3,5,2] [12] [] t176886 = true := by
  decide +kernel
def t176885 : CertTree := (.conflictDup 5 7 7 9)
theorem t176885_ok : checkTreeNode 12 85 13 [1,0,7,0,4,10,5,12,3,6,2] [] [] t176885 = true := by
  decide +kernel
def t176884 : CertTree := (.conflictDup 2 4 4 7)
theorem t176884_ok : checkTreeNode 12 85 13 [1,0,7,12,4,10,5,0,3,6,2] [] [] t176884 = true := by
  decide +kernel
def t176883 : CertTree := (.conflictDup 1 3 4 7)
theorem t176883_ok : checkTreeNode 12 85 13 [1,12,7,0,4,10,5,0,3,6,2] [] [] t176883 = true := by
  decide +kernel
def t176882 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t176882_ok : checkTreeNode 12 85 13 [1,0,7,0,4,10,5,0,3,6,2] [12] [] t176882 = true := by
  decide +kernel
def t176881 : CertTree := (.conflictDup 2 5 7 10)
theorem t176881_ok : checkTreeNode 12 85 13 [1,0,7,10,4,0,5,12,3,6,2] [] [] t176881 = true := by
  decide +kernel
def t176880 : CertTree := (.conflictDup 2 4 5 7)
theorem t176880_ok : checkTreeNode 12 85 13 [1,0,7,10,4,12,5,0,3,6,2] [] [] t176880 = true := by
  decide +kernel
def t176879 : CertTree := (.advance 0 2 t196874)
theorem t176879_ok : checkTreeNode 12 85 13 [1,12,7,10,4,0,5,0,3,6,2] [] [] t176879 = true := by
  dsimp only [t176879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196874_ok]
  decide +kernel
def t176878 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t176878_ok : checkTreeNode 12 85 13 [1,0,7,10,4,0,5,0,3,6,2] [12] [] t176878 = true := by
  decide +kernel
def t176877 : CertTree := (.branch false t196870 [(2,t196871),(5,t196872),(7,t196873)])
theorem t176877_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,5,0,3,9,2] [] [] t176877 = true := by
  dsimp only [t176877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196870_ok,t196871_ok,t196872_ok,t196873_ok]
  decide +kernel
def t176876 : CertTree := (.conflictDup 1 3 7 9)
theorem t176876_ok : checkTreeNode 12 85 13 [1,6,9,0,4,0,5,12,3,8,2] [] [] t176876 = true := by
  decide +kernel
def t176875 : CertTree := (.conflictDup 0 3 4 6)
theorem t176875_ok : checkTreeNode 12 85 13 [1,6,9,0,4,12,5,0,3,8,2] [] [] t176875 = true := by
  decide +kernel
def t176874 : CertTree := (.conflictDup 0 3 3 5)
theorem t176874_ok : checkTreeNode 12 85 13 [1,6,9,12,4,0,5,0,3,8,2] [] [] t176874 = true := by
  decide +kernel
def t176873 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t176873_ok : checkTreeNode 12 85 13 [1,6,9,0,4,0,5,0,3,8,2] [12] [] t176873 = true := by
  decide +kernel
def t143694 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t143694_ok : checkTreeNode 12 85 12 [1,0,9,0,4,0,6,11,3,5,2] [] [] t143694 = true := by
  decide +kernel
def t143693 : CertTree := (.branch false t176894 [(1,t176895),(3,t176896),(7,t176897)])
theorem t143693_ok : checkTreeNode 12 85 12 [1,0,9,0,4,11,6,0,3,5,2] [] [] t143693 = true := by
  dsimp only [t143693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176894_ok,t176895_ok,t176896_ok,t176897_ok]
  decide +kernel
def t143692 : CertTree := (.branch false t176890 [(1,t176891),(5,t176892),(7,t176893)])
theorem t143692_ok : checkTreeNode 12 85 12 [1,0,9,11,4,0,6,0,3,5,2] [] [] t143692 = true := by
  dsimp only [t143692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176890_ok,t176891_ok,t176892_ok,t176893_ok]
  decide +kernel
def t143691 : CertTree := (.dual 10002 [(1667,p 0xb92838f1cc5162906),(3333,p 0x63182108)] [])
theorem t143691_ok : checkTreeNode 12 85 12 [1,11,9,0,4,0,6,0,3,5,2] [] [] t143691 = true := by
  decide +kernel
def t143690 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t143690_ok : checkTreeNode 12 85 12 [1,0,9,0,4,0,6,0,3,5,2] [11] [] t143690 = true := by
  decide +kernel
def t143689 : CertTree := (.dual 10000 [(234,p 0xb8e628f1883122082),(351,p 0x78e628d1483122082),(351,p 0x78e628d14830e1882),(204,p 0x78e628d10830e1882),(410,p 0x78c628b10830e1882),(146,p 0x78c628b10830a1082),(29,p 0x1e318a14840a1082),(1140,p 0x318c10840a1082)] [])
theorem t143689_ok : checkTreeNode 12 85 12 [1,0,6,0,4,0,9,11,3,5,2] [] [] t143689 = true := by
  decide +kernel
def t143688 : CertTree := (.branch false t176886 [(1,t176887),(3,t176888),(7,t176889)])
theorem t143688_ok : checkTreeNode 12 85 12 [1,0,6,0,4,11,9,0,3,5,2] [] [] t143688 = true := by
  dsimp only [t143688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176886_ok,t176887_ok,t176888_ok,t176889_ok]
  decide +kernel
def t143687 : CertTree := (.dual 8 [(1,p 0x1725071e398a18c40e1882),(1,p 0x12840f18c50e1882)] [])
theorem t143687_ok : checkTreeNode 12 85 12 [1,0,6,11,4,0,9,0,3,5,2] [] [] t143687 = true := by
  decide +kernel
def t143686 : CertTree := (.dual 10002 [(1667,p 0xb92838f1cc5162906),(3333,p 0x63182108)] [])
theorem t143686_ok : checkTreeNode 12 85 12 [1,11,6,0,4,0,9,0,3,5,2] [] [] t143686 = true := by
  decide +kernel
def t143685 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t143685_ok : checkTreeNode 12 85 12 [1,0,6,0,4,0,9,0,3,5,2] [11] [] t143685 = true := by
  decide +kernel
def t143684 : CertTree := (.conflictDup 4 6 9 11)
theorem t143684_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,0,5,3,11,2] [] [] t143684 = true := by
  decide +kernel
def t143683 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t143683_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,11,5,3,0,2] [] [] t143683 = true := by
  decide +kernel
def t143682 : CertTree := (.dual 10002 [(556,p 0x5cb5245a904c939839ca),(1111,p 0x2e5a922d482641cc)] [])
theorem t143682_ok : checkTreeNode 12 85 12 [1,6,11,10,4,9,0,5,3,0,2] [] [] t143682 = true := by
  decide +kernel
def t143681 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143681_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,0,5,3,0,2] [11] [] t143681 = true := by
  decide +kernel
def t143680 : CertTree := (.conflictDup 4 6 9 11)
theorem t143680_ok : checkTreeNode 12 85 12 [1,6,10,0,4,9,0,5,3,11,2] [] [] t143680 = true := by
  decide +kernel
def t143679 : CertTree := (.conflictDup 1 3 6 8)
theorem t143679_ok : checkTreeNode 12 85 12 [1,6,10,0,4,9,11,5,3,0,2] [] [] t143679 = true := by
  decide +kernel
def t143678 : CertTree := (.dual 10002 [(556,p 0x5cb5245a904c939839ca),(1111,p 0x2e5a922d482641cc)] [])
theorem t143678_ok : checkTreeNode 12 85 12 [1,6,10,11,4,9,0,5,3,0,2] [] [] t143678 = true := by
  decide +kernel
def t143677 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t143677_ok : checkTreeNode 12 85 12 [1,6,10,0,4,9,0,5,3,0,2] [11] [] t143677 = true := by
  decide +kernel
def t143676 : CertTree := (.conflictDup 3 5 9 11)
theorem t143676_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,0,5,3,11,2] [] [] t143676 = true := by
  decide +kernel
def t143675 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t143675_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,11,5,3,0,2] [] [] t143675 = true := by
  decide +kernel
def t143674 : CertTree := (.dual 10002 [(556,p 0x5cb5245a904c939839ca),(1111,p 0x2e5a922d482641cc)] [])
theorem t143674_ok : checkTreeNode 12 85 12 [1,6,11,9,4,10,0,5,3,0,2] [] [] t143674 = true := by
  decide +kernel
def t143673 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143673_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,0,5,3,0,2] [11] [] t143673 = true := by
  decide +kernel
def t143672 : CertTree := (.conflictDup 0 3 8 11)
theorem t143672_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,0,5,3,11,2] [] [] t143672 = true := by
  decide +kernel
def t143671 : CertTree := (.conflictDup 0 3 6 8)
theorem t143671_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,11,5,3,0,2] [] [] t143671 = true := by
  decide +kernel
def t143670 : CertTree := (.conflictDup 1 3 3 5)
theorem t143670_ok : checkTreeNode 12 85 12 [1,6,9,11,4,10,0,5,3,0,2] [] [] t143670 = true := by
  decide +kernel
def t143669 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t143669_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,0,5,3,0,2] [11] [] t143669 = true := by
  decide +kernel
def t143668 : CertTree := (.branch false t176882 [(1,t176883),(3,t176884),(7,t176885)])
theorem t143668_ok : checkTreeNode 12 85 12 [1,0,7,0,4,10,5,0,3,6,2] [] [] t143668 = true := by
  dsimp only [t143668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176882_ok,t176883_ok,t176884_ok,t176885_ok]
  decide +kernel
def t143667 : CertTree := (.branch false t176878 [(1,t176879),(5,t176880),(7,t176881)])
theorem t143667_ok : checkTreeNode 12 85 12 [1,0,7,10,4,0,5,0,3,6,2] [] [] t143667 = true := by
  dsimp only [t143667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176878_ok,t176879_ok,t176880_ok,t176881_ok]
  decide +kernel
def t143666 : CertTree := (.advance 8 10 t176877)
theorem t143666_ok : checkTreeNode 12 85 12 [1,7,0,6,4,0,5,0,3,9,2] [] [] t143666 = true := by
  dsimp only [t143666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176877_ok]
  decide +kernel
def t143665 : CertTree := (.branch false t176873 [(3,t176874),(5,t176875),(7,t176876)])
theorem t143665_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,5,0,3,8,2] [] [] t143665 = true := by
  dsimp only [t143665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176873_ok,t176874_ok,t176875_ok,t176876_ok]
  decide +kernel
def t104595 : CertTree := (.branch false t143690 [(1,t143691),(3,t143692),(5,t143693),(7,t143694)])
theorem t104595_ok : checkTreeNode 12 85 11 [1,0,9,0,4,0,6,0,3,5,2] [] [] t104595 = true := by
  dsimp only [t104595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143690_ok,t143691_ok,t143692_ok,t143693_ok,t143694_ok]
  decide +kernel
def t104594 : CertTree := (.branch false t143685 [(1,t143686),(3,t143687),(5,t143688),(7,t143689)])
theorem t104594_ok : checkTreeNode 12 85 11 [1,0,6,0,4,0,9,0,3,5,2] [] [] t104594 = true := by
  dsimp only [t104594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143685_ok,t143686_ok,t143687_ok,t143688_ok,t143689_ok]
  decide +kernel
def t104593 : CertTree := (.conflictDup 4 6 8 10)
theorem t104593_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,0,5,3,10,2] [] [] t104593 = true := by
  decide +kernel
def t104592 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t104592_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,10,5,3,0,2] [] [] t104592 = true := by
  decide +kernel
def t104591 : CertTree := (.branch false t143681 [(2,t143682),(6,t143683),(9,t143684)])
theorem t104591_ok : checkTreeNode 12 85 11 [1,6,0,10,4,9,0,5,3,0,2] [] [] t104591 = true := by
  dsimp only [t104591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143681_ok,t143682_ok,t143683_ok,t143684_ok]
  decide +kernel
def t104590 : CertTree := (.branch false t143677 [(3,t143678),(6,t143679),(9,t143680)])
theorem t104590_ok : checkTreeNode 12 85 11 [1,6,10,0,4,9,0,5,3,0,2] [] [] t104590 = true := by
  dsimp only [t104590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143677_ok,t143678_ok,t143679_ok,t143680_ok]
  decide +kernel
def t104589 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t104589_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,0,5,3,0,2] [10] [] t104589 = true := by
  decide +kernel
def t104588 : CertTree := (.conflictDup 3 5 8 10)
theorem t104588_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,0,5,3,10,2] [] [] t104588 = true := by
  decide +kernel
def t104587 : CertTree := (.dual 10000 [(313,p 0xb96a48b5205a8e4c931439882c518828c2),(312,p 0xb96a48b5205a8e4c831431882c518828c2),(312,p 0xb96a48b5205a8e4c831431882c418820c2),(313,p 0xb96a48b5205a8e44731431882c418820c2)] [])
theorem t104587_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,10,5,3,0,2] [] [] t104587 = true := by
  decide +kernel
def t104586 : CertTree := (.branch false t143673 [(2,t143674),(6,t143675),(9,t143676)])
theorem t104586_ok : checkTreeNode 12 85 11 [1,6,0,9,4,10,0,5,3,0,2] [] [] t104586 = true := by
  dsimp only [t104586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143673_ok,t143674_ok,t143675_ok,t143676_ok]
  decide +kernel
def t104585 : CertTree := (.dual 10002 [(357,p 0x172d4916a4174c83143188),(1072,p 0x172d4916a4134473143188),(357,p 0x294a1a318a),(357,p 0x5294)] [])
theorem t104585_ok : checkTreeNode 12 85 11 [1,6,10,9,4,0,0,5,3,0,2] [] [] t104585 = true := by
  decide +kernel
def t104584 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t104584_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,0,5,3,0,2] [10] [] t104584 = true := by
  decide +kernel
def t104583 : CertTree := (.conflictDup 1 3 8 11)
theorem t104583_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,0,5,3,10,2] [] [] t104583 = true := by
  decide +kernel
def t104582 : CertTree := (.conflictDup 1 3 6 8)
theorem t104582_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,10,5,3,0,2] [] [] t104582 = true := by
  decide +kernel
def t104581 : CertTree := (.branch false t143669 [(3,t143670),(6,t143671),(9,t143672)])
theorem t104581_ok : checkTreeNode 12 85 11 [1,6,9,0,4,10,0,5,3,0,2] [] [] t104581 = true := by
  dsimp only [t104581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143669_ok,t143670_ok,t143671_ok,t143672_ok]
  decide +kernel
def t104580 : CertTree := (.dual 10002 [(357,p 0x172d4916a4174c83143188),(1072,p 0x172d4916a4134473143188),(357,p 0x294a1a318a),(357,p 0x5294)] [])
theorem t104580_ok : checkTreeNode 12 85 11 [1,6,9,10,4,0,0,5,3,0,2] [] [] t104580 = true := by
  decide +kernel
def t104579 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t104579_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,0,5,3,0,2] [10] [] t104579 = true := by
  decide +kernel
def t104578 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t104578_ok : checkTreeNode 12 85 11 [1,0,7,0,4,0,5,10,3,6,2] [] [] t104578 = true := by
  decide +kernel
def t104577 : CertTree := (.advance 8 11 t143668)
theorem t104577_ok : checkTreeNode 12 85 11 [1,0,7,0,4,10,5,0,3,6,2] [] [] t104577 = true := by
  dsimp only [t104577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143668_ok]
  decide +kernel
def t104576 : CertTree := (.advance 8 11 t143667)
theorem t104576_ok : checkTreeNode 12 85 11 [1,0,7,10,4,0,5,0,3,6,2] [] [] t104576 = true := by
  dsimp only [t104576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143667_ok]
  decide +kernel
def t104575 : CertTree := (.conflictDup 0 2 8 11)
theorem t104575_ok : checkTreeNode 12 85 11 [1,10,7,0,4,0,5,0,3,6,2] [] [] t104575 = true := by
  decide +kernel
def t104574 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t104574_ok : checkTreeNode 12 85 11 [1,0,7,0,4,0,5,0,3,6,2] [10] [] t104574 = true := by
  decide +kernel
def t104573 : CertTree := (.advance 9 11 t143666)
theorem t104573_ok : checkTreeNode 12 85 11 [1,7,0,6,4,0,5,0,3,9,2] [] [] t104573 = true := by
  dsimp only [t104573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143666_ok]
  decide +kernel
def t104572 : CertTree := (.advance 8 10 t143665)
theorem t104572_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,5,0,3,8,2] [] [] t104572 = true := by
  dsimp only [t104572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143665_ok]
  decide +kernel
def t104571 : CertTree := (.conflictDup 4 6 9 11)
theorem t104571_ok : checkTreeNode 12 85 11 [1,6,9,0,4,8,5,0,3,10,2] [] [] t104571 = true := by
  decide +kernel
def t104570 : CertTree := (.conflictDup 5 7 7 9)
theorem t104570_ok : checkTreeNode 12 85 11 [1,6,9,0,4,8,5,10,3,0,2] [] [] t104570 = true := by
  decide +kernel
def t104569 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t104569_ok : checkTreeNode 12 85 11 [1,6,9,10,4,8,5,0,3,0,2] [] [] t104569 = true := by
  decide +kernel
def t104568 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t104568_ok : checkTreeNode 12 85 11 [1,6,9,0,4,8,5,0,3,0,2] [10] [] t104568 = true := by
  decide +kernel
def t104567 : CertTree := (.conflictDup 3 5 9 11)
theorem t104567_ok : checkTreeNode 12 85 11 [1,6,0,8,4,9,5,0,3,10,2] [] [] t104567 = true := by
  decide +kernel
def t104566 : CertTree := (.conflictDup 4 6 7 9)
theorem t104566_ok : checkTreeNode 12 85 11 [1,6,0,8,4,9,5,10,3,0,2] [] [] t104566 = true := by
  decide +kernel
def t104565 : CertTree := (.conflictDup 2 4 4 7)
theorem t104565_ok : checkTreeNode 12 85 11 [1,6,10,8,4,9,5,0,3,0,2] [] [] t104565 = true := by
  decide +kernel
def t104564 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104564_ok : checkTreeNode 12 85 11 [1,6,0,8,4,9,5,0,3,0,2] [10] [] t104564 = true := by
  decide +kernel
def t66759 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t66759_ok : checkTreeNode 12 85 10 [1,0,0,0,4,0,6,9,3,5,2] [] [] t66759 = true := by
  decide +kernel
def t66758 : CertTree := (.dual 10000 [(3333,p 0x1321071638a1082),(1667,p 0x1638a1082)] [])
theorem t66758_ok : checkTreeNode 12 85 10 [1,0,0,0,4,9,6,0,3,5,2] [] [] t66758 = true := by
  decide +kernel
def t66757 : CertTree := (.dual 10002 [(1667,p 0x5c941c78e628631058e1882),(1666,p 0x631838a1082)] [])
theorem t66757_ok : checkTreeNode 12 85 10 [1,0,0,9,4,0,6,0,3,5,2] [] [] t66757 = true := by
  decide +kernel
def t66756 : CertTree := (.advance 8 11 t104595)
theorem t66756_ok : checkTreeNode 12 85 10 [1,0,9,0,4,0,6,0,3,5,2] [] [] t66756 = true := by
  dsimp only [t66756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104595_ok]
  decide +kernel
def t66755 : CertTree := (.conflictDup 0 2 8 11)
theorem t66755_ok : checkTreeNode 12 85 10 [1,9,0,0,4,0,6,0,3,5,2] [] [] t66755 = true := by
  decide +kernel
def t66754 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t66754_ok : checkTreeNode 12 85 10 [1,0,0,0,4,0,6,0,3,5,2] [9] [] t66754 = true := by
  decide +kernel
def t66753 : CertTree := (.dual 10000 [(234,p 0x2eb8e628f1883122082),(351,p 0x2a78e628d1483122082),(351,p 0x2678e628d14830e1882),(204,p 0x2678e628d10830e1882),(410,p 0x1e78c628b10830e1882),(146,p 0x1e78c628b10830a1082),(29,p 0x79e318a14840a1082),(1140,p 0x1e318c10840a1082)] [])
theorem t66753_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,0,9,3,5,2] [] [] t66753 = true := by
  decide +kernel
def t66752 : CertTree := (.advance 8 11 t104594)
theorem t66752_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,9,0,3,5,2] [] [] t66752 = true := by
  dsimp only [t66752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104594_ok]
  decide +kernel
def t66751 : CertTree := (.dual 10001 [(1667,p 0x5d11ce60e728d14830e1882),(1666,p 0x2239ce10840a1082),(1667,p 0x39ce)] [])
theorem t66751_ok : checkTreeNode 12 85 10 [1,0,6,0,4,9,0,0,3,5,2] [] [] t66751 = true := by
  decide +kernel
def t66750 : CertTree := (.dual 10001 [(1667,p 0x2e89e398a18c40e1882),(1666,p 0x44f18c60a1082)] [])
theorem t66750_ok : checkTreeNode 12 85 10 [1,0,6,9,4,0,0,0,3,5,2] [] [] t66750 = true := by
  decide +kernel
def t66749 : CertTree := (.conflictDup 0 2 8 11)
theorem t66749_ok : checkTreeNode 12 85 10 [1,9,6,0,4,0,0,0,3,5,2] [] [] t66749 = true := by
  decide +kernel
def t66748 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t66748_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,0,0,3,5,2] [9] [] t66748 = true := by
  decide +kernel
def t66747 : CertTree := (.dual 10 [(1,p 0x2678c628b2c318818c2),(1,p 0x2268c628b1c318818c2),(2,p 0x44d18c51618c6)] [])
theorem t66747_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,0,5,3,9,2] [] [] t66747 = true := by
  decide +kernel
def t66746 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c992628d2c518828c2)] [])
theorem t66746_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,9,5,3,0,2] [] [] t66746 = true := by
  decide +kernel
def t66745 : CertTree := (.branch false t104589 [(2,t104590),(3,t104591),(6,t104592),(9,t104593)])
theorem t66745_ok : checkTreeNode 12 85 10 [1,6,0,0,4,9,0,5,3,0,2] [] [] t66745 = true := by
  dsimp only [t66745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104589_ok,t104590_ok,t104591_ok,t104592_ok,t104593_ok]
  decide +kernel
def t66744 : CertTree := (.branch false t104584 [(2,t104585),(5,t104586),(6,t104587),(9,t104588)])
theorem t66744_ok : checkTreeNode 12 85 10 [1,6,0,9,4,0,0,5,3,0,2] [] [] t66744 = true := by
  dsimp only [t66744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104584_ok,t104585_ok,t104586_ok,t104587_ok,t104588_ok]
  decide +kernel
def t66743 : CertTree := (.branch false t104579 [(3,t104580),(5,t104581),(6,t104582),(9,t104583)])
theorem t66743_ok : checkTreeNode 12 85 10 [1,6,9,0,4,0,0,5,3,0,2] [] [] t66743 = true := by
  dsimp only [t66743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104579_ok,t104580_ok,t104581_ok,t104582_ok,t104583_ok]
  decide +kernel
def t66742 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t66742_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,0,5,3,0,2] [9] [] t66742 = true := by
  decide +kernel
def t66741 : CertTree := (.branch false t104574 [(1,t104575),(3,t104576),(5,t104577),(7,t104578)])
theorem t66741_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,5,0,3,6,2] [] [] t66741 = true := by
  dsimp only [t66741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104574_ok,t104575_ok,t104576_ok,t104577_ok,t104578_ok]
  decide +kernel
def t66740 : CertTree := (.advance 3 5 t104573)
theorem t66740_ok : checkTreeNode 12 85 10 [1,7,0,6,4,0,5,0,3,9,2] [] [] t66740 = true := by
  dsimp only [t66740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104573_ok]
  decide +kernel
def t66739 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t66739_ok : checkTreeNode 12 85 10 [1,7,0,6,4,0,5,9,3,0,2] [] [] t66739 = true := by
  decide +kernel
def t66738 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x172d49264a0e2c418820c2),(3462,p 0x5294)] [])
theorem t66738_ok : checkTreeNode 12 85 10 [1,7,0,6,4,9,5,0,3,0,2] [] [] t66738 = true := by
  decide +kernel
def t66737 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t66737_ok : checkTreeNode 12 85 10 [1,7,9,6,4,0,5,0,3,0,2] [] [] t66737 = true := by
  decide +kernel
def t66736 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t66736_ok : checkTreeNode 12 85 10 [1,7,0,6,4,0,5,0,3,0,2] [9] [] t66736 = true := by
  decide +kernel
def t66735 : CertTree := (.conflictDup 0 3 8 11)
theorem t66735_ok : checkTreeNode 12 85 10 [1,7,6,0,4,0,5,0,3,9,2] [] [] t66735 = true := by
  decide +kernel
def t66734 : CertTree := (.conflictDup 0 3 6 8)
theorem t66734_ok : checkTreeNode 12 85 10 [1,7,6,0,4,0,5,9,3,0,2] [] [] t66734 = true := by
  decide +kernel
def t66733 : CertTree := (.conflictDup 0 3 5 7)
theorem t66733_ok : checkTreeNode 12 85 10 [1,7,6,0,4,9,5,0,3,0,2] [] [] t66733 = true := by
  decide +kernel
def t66732 : CertTree := (.conflictDup 1 3 3 5)
theorem t66732_ok : checkTreeNode 12 85 10 [1,7,6,9,4,0,5,0,3,0,2] [] [] t66732 = true := by
  decide +kernel
def t66731 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66731_ok : checkTreeNode 12 85 10 [1,7,6,0,4,0,5,0,3,0,2] [9] [] t66731 = true := by
  decide +kernel
def t66730 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t66730_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,5,9,3,8,2] [] [] t66730 = true := by
  decide +kernel
def t66729 : CertTree := (.conflictDup 4 6 8 11)
theorem t66729_ok : checkTreeNode 12 85 10 [1,6,0,0,4,9,5,0,3,8,2] [] [] t66729 = true := by
  decide +kernel
def t66728 : CertTree := (.conflictDup 3 5 8 11)
theorem t66728_ok : checkTreeNode 12 85 10 [1,6,0,9,4,0,5,0,3,8,2] [] [] t66728 = true := by
  decide +kernel
def t66727 : CertTree := (.advance 9 11 t104572)
theorem t66727_ok : checkTreeNode 12 85 10 [1,6,9,0,4,0,5,0,3,8,2] [] [] t66727 = true := by
  dsimp only [t66727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104572_ok]
  decide +kernel
def t66726 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t66726_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,5,0,3,8,2] [9] [] t66726 = true := by
  decide +kernel
def t66725 : CertTree := (.conflictDup 4 6 8 10)
theorem t66725_ok : checkTreeNode 12 85 10 [1,6,0,0,4,8,5,0,3,9,2] [] [] t66725 = true := by
  decide +kernel
def t66724 : CertTree := (.conflictDup 4 6 7 9)
theorem t66724_ok : checkTreeNode 12 85 10 [1,6,0,0,4,8,5,9,3,0,2] [] [] t66724 = true := by
  decide +kernel
def t66723 : CertTree := (.conflictDup 3 5 5 7)
theorem t66723_ok : checkTreeNode 12 85 10 [1,6,0,9,4,8,5,0,3,0,2] [] [] t66723 = true := by
  decide +kernel
def t66722 : CertTree := (.branch false t104568 [(3,t104569),(7,t104570),(9,t104571)])
theorem t66722_ok : checkTreeNode 12 85 10 [1,6,9,0,4,8,5,0,3,0,2] [] [] t66722 = true := by
  dsimp only [t66722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104568_ok,t104569_ok,t104570_ok,t104571_ok]
  decide +kernel
def t66721 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t66721_ok : checkTreeNode 12 85 10 [1,6,0,0,4,8,5,0,3,0,2] [9] [] t66721 = true := by
  decide +kernel
def t66720 : CertTree := (.conflictDup 3 5 8 10)
theorem t66720_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,5,0,3,9,2] [] [] t66720 = true := by
  decide +kernel
def t66719 : CertTree := (.conflictDup 3 5 7 9)
theorem t66719_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,5,9,3,0,2] [] [] t66719 = true := by
  decide +kernel
def t66718 : CertTree := (.branch false t104564 [(2,t104565),(7,t104566),(9,t104567)])
theorem t66718_ok : checkTreeNode 12 85 10 [1,6,0,8,4,9,5,0,3,0,2] [] [] t66718 = true := by
  dsimp only [t66718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104564_ok,t104565_ok,t104566_ok,t104567_ok]
  decide +kernel
def t66717 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t66717_ok : checkTreeNode 12 85 10 [1,6,9,8,4,0,5,0,3,0,2] [] [] t66717 = true := by
  decide +kernel
def t66716 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t66716_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,5,0,3,0,2] [9] [] t66716 = true := by
  decide +kernel
def t66715 : CertTree := (.conflictDup 1 3 8 11)
theorem t66715_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,5,0,3,9,2] [] [] t66715 = true := by
  decide +kernel
def t66714 : CertTree := (.conflictDup 1 3 6 8)
theorem t66714_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,5,9,3,0,2] [] [] t66714 = true := by
  decide +kernel
def t66713 : CertTree := (.conflictDup 1 3 5 7)
theorem t66713_ok : checkTreeNode 12 85 10 [1,6,8,0,4,9,5,0,3,0,2] [] [] t66713 = true := by
  decide +kernel
def t66712 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t66712_ok : checkTreeNode 12 85 10 [1,6,8,9,4,0,5,0,3,0,2] [] [] t66712 = true := by
  decide +kernel
def t66711 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66711_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,5,0,3,0,2] [9] [] t66711 = true := by
  decide +kernel
def t35893 : CertTree := (.branch false t66754 [(1,t66755),(2,t66756),(3,t66757),(5,t66758),(7,t66759)])
theorem t35893_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,6,0,3,5,2] [] [] t35893 = true := by
  dsimp only [t35893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66754_ok,t66755_ok,t66756_ok,t66757_ok,t66758_ok,t66759_ok]
  decide +kernel
def t35892 : CertTree := (.branch false t66748 [(1,t66749),(3,t66750),(5,t66751),(6,t66752),(7,t66753)])
theorem t35892_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,0,0,3,5,2] [] [] t35892 = true := by
  dsimp only [t35892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66748_ok,t66749_ok,t66750_ok,t66751_ok,t66752_ok,t66753_ok]
  decide +kernel
def t35891 : CertTree := (.branch false t66742 [(2,t66743),(3,t66744),(5,t66745),(6,t66746),(9,t66747)])
theorem t35891_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,0,5,3,0,2] [] [] t35891 = true := by
  dsimp only [t35891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66742_ok,t66743_ok,t66744_ok,t66745_ok,t66746_ok,t66747_ok]
  decide +kernel
def t35890 : CertTree := (.advance 8 10 t66741)
theorem t35890_ok : checkTreeNode 12 85 9 [1,0,7,0,4,0,5,0,3,6,2] [] [] t35890 = true := by
  dsimp only [t35890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66741_ok]
  decide +kernel
def t35889 : CertTree := (.branch false t66736 [(2,t66737),(5,t66738),(7,t66739),(9,t66740)])
theorem t35889_ok : checkTreeNode 12 85 9 [1,7,0,6,4,0,5,0,3,0,2] [] [] t35889 = true := by
  dsimp only [t35889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66736_ok,t66737_ok,t66738_ok,t66739_ok,t66740_ok]
  decide +kernel
def t35888 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t35888_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,5,8,3,7,2] [] [] t35888 = true := by
  decide +kernel
def t35887 : CertTree := (.conflictDup 4 6 8 11)
theorem t35887_ok : checkTreeNode 12 85 9 [1,0,6,0,4,8,5,0,3,7,2] [] [] t35887 = true := by
  decide +kernel
def t35886 : CertTree := (.conflictDup 3 5 8 11)
theorem t35886_ok : checkTreeNode 12 85 9 [1,0,6,8,4,0,5,0,3,7,2] [] [] t35886 = true := by
  decide +kernel
def t35885 : CertTree := (.conflictDup 0 2 9 11)
theorem t35885_ok : checkTreeNode 12 85 9 [1,8,6,0,4,0,5,0,3,7,2] [] [] t35885 = true := by
  decide +kernel
def t35884 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t35884_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,5,0,3,7,2] [8] [] t35884 = true := by
  decide +kernel
def t35883 : CertTree := (.branch false t66731 [(3,t66732),(5,t66733),(7,t66734),(9,t66735)])
theorem t35883_ok : checkTreeNode 12 85 9 [1,7,6,0,4,0,5,0,3,0,2] [] [] t35883 = true := by
  dsimp only [t35883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66731_ok,t66732_ok,t66733_ok,t66734_ok,t66735_ok]
  decide +kernel
def t35882 : CertTree := (.branch false t66726 [(2,t66727),(3,t66728),(5,t66729),(7,t66730)])
theorem t35882_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,5,0,3,8,2] [] [] t35882 = true := by
  dsimp only [t35882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66726_ok,t66727_ok,t66728_ok,t66729_ok,t66730_ok]
  decide +kernel
def t35881 : CertTree := (.dual 10001 [(88,p 0x172d4916a40b51cb92629134518828c2),(131,p 0x172d4916a40b51c992628f34518828c2),(307,p 0x172d4916a40b51c990628f34518828c2),(88,p 0x172d4916a40b51c990628f2c418820c2),(132,p 0x172d4916a40b51c990628d2c418820c2),(350,p 0x172d4916a40b51c88e628b2c418820c2),(132,p 0x172d4916a40b51c88e628b24318818c2)] [])
theorem t35881_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,5,8,3,0,2] [] [] t35881 = true := by
  decide +kernel
def t35880 : CertTree := (.branch false t66721 [(2,t66722),(3,t66723),(7,t66724),(9,t66725)])
theorem t35880_ok : checkTreeNode 12 85 9 [1,6,0,0,4,8,5,0,3,0,2] [] [] t35880 = true := by
  dsimp only [t35880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66721_ok,t66722_ok,t66723_ok,t66724_ok,t66725_ok]
  decide +kernel
def t35879 : CertTree := (.branch false t66716 [(2,t66717),(5,t66718),(7,t66719),(9,t66720)])
theorem t35879_ok : checkTreeNode 12 85 9 [1,6,0,8,4,0,5,0,3,0,2] [] [] t35879 = true := by
  dsimp only [t35879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66716_ok,t66717_ok,t66718_ok,t66719_ok,t66720_ok]
  decide +kernel
def t35878 : CertTree := (.branch false t66711 [(3,t66712),(5,t66713),(7,t66714),(9,t66715)])
theorem t35878_ok : checkTreeNode 12 85 9 [1,6,8,0,4,0,5,0,3,0,2] [] [] t35878 = true := by
  dsimp only [t35878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66711_ok,t66712_ok,t66713_ok,t66714_ok,t66715_ok]
  decide +kernel
def t35877 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t35877_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,5,0,3,0,2] [8] [] t35877 = true := by
  decide +kernel
def t18195 : CertTree := (.advance 8 10 t35893)
theorem t18195_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,6,0,3,5,2] [] [] t18195 = true := by
  dsimp only [t18195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35893_ok]
  decide +kernel
def t18194 : CertTree := (.advance 8 10 t35892)
theorem t18194_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,0,0,3,5,2] [] [] t18194 = true := by
  dsimp only [t18194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35892_ok]
  decide +kernel
def t18193 : CertTree := (.conflictDup 4 6 8 10)
theorem t18193_ok : checkTreeNode 12 85 8 [1,0,0,0,4,6,0,5,3,7,2] [] [] t18193 = true := by
  decide +kernel
def t18192 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d471e6962882),(1,p 0x2e5a922d481a5922082),(2,p 0x2e5a922d481a4922082),(3,p 0x172d491638e1882),(1,p 0x5a9410840a1082)] [])
theorem t18192_ok : checkTreeNode 12 85 8 [1,0,0,0,4,6,7,5,3,0,2] [] [] t18192 = true := by
  decide +kernel
def t18191 : CertTree := (.dual 10004 [(108,p 0x172d4916a4172ce614728939069a3082),(1021,p 0xb96a48b52099273083946922082),(538,p 0xb96a48a52038a1082)] [])
theorem t18191_ok : checkTreeNode 12 85 8 [1,0,0,7,4,6,0,5,3,0,2] [] [] t18191 = true := by
  decide +kernel
def t18190 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e610728d1883122082),(1,p 0x2d4a0a1082)] [])
theorem t18190_ok : checkTreeNode 12 85 8 [1,0,7,0,4,6,0,5,3,0,2] [] [] t18190 = true := by
  decide +kernel
def t18189 : CertTree := (.conflictDup 0 2 7 9)
theorem t18189_ok : checkTreeNode 12 85 8 [1,7,0,0,4,6,0,5,3,0,2] [] [] t18189 = true := by
  decide +kernel
def t18188 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc20e51e6962882),(1,p 0x2e5a922d482641cc1ce51a5922082),(2,p 0x2e5a922d482241cc1ce51a4922082),(3,p 0xb96a4911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t18188_ok : checkTreeNode 12 85 8 [1,0,0,0,4,6,0,5,3,0,2] [7] [] t18188 = true := by
  decide +kernel
def t18187 : CertTree := (.advance 7 9 t35891)
theorem t18187_ok : checkTreeNode 12 85 8 [1,6,0,0,4,0,0,5,3,0,2] [] [] t18187 = true := by
  dsimp only [t18187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35891_ok]
  decide +kernel
def t18186 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t18186_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,5,7,3,6,2] [] [] t18186 = true := by
  decide +kernel
def t18185 : CertTree := (.conflictDup 4 6 8 11)
theorem t18185_ok : checkTreeNode 12 85 8 [1,0,0,0,4,7,5,0,3,6,2] [] [] t18185 = true := by
  decide +kernel
def t18184 : CertTree := (.conflictDup 3 5 8 11)
theorem t18184_ok : checkTreeNode 12 85 8 [1,0,0,7,4,0,5,0,3,6,2] [] [] t18184 = true := by
  decide +kernel
def t18183 : CertTree := (.advance 9 11 t35890)
theorem t18183_ok : checkTreeNode 12 85 8 [1,0,7,0,4,0,5,0,3,6,2] [] [] t18183 = true := by
  dsimp only [t18183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35890_ok]
  decide +kernel
def t18182 : CertTree := (.conflictDup 0 2 9 11)
theorem t18182_ok : checkTreeNode 12 85 8 [1,7,0,0,4,0,5,0,3,6,2] [] [] t18182 = true := by
  decide +kernel
def t18181 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t18181_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,5,0,3,6,2] [7] [] t18181 = true := by
  decide +kernel
def t18180 : CertTree := (.conflictDup 3 5 8 10)
theorem t18180_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,5,0,3,7,2] [] [] t18180 = true := by
  decide +kernel
def t18179 : CertTree := (.conflictDup 3 5 7 9)
theorem t18179_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,5,7,3,0,2] [] [] t18179 = true := by
  decide +kernel
def t18178 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t18178_ok : checkTreeNode 12 85 8 [1,0,0,6,4,7,5,0,3,0,2] [] [] t18178 = true := by
  decide +kernel
def t18177 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t18177_ok : checkTreeNode 12 85 8 [1,0,7,6,4,0,5,0,3,0,2] [] [] t18177 = true := by
  decide +kernel
def t18176 : CertTree := (.advance 0 2 t35889)
theorem t18176_ok : checkTreeNode 12 85 8 [1,7,0,6,4,0,5,0,3,0,2] [] [] t18176 = true := by
  dsimp only [t18176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35889_ok]
  decide +kernel
def t18175 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t18175_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,5,0,3,0,2] [7] [] t18175 = true := by
  decide +kernel
def t18174 : CertTree := (.branch false t35884 [(1,t35885),(3,t35886),(5,t35887),(7,t35888)])
theorem t18174_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,5,0,3,7,2] [] [] t18174 = true := by
  dsimp only [t18174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35884_ok,t35885_ok,t35886_ok,t35887_ok,t35888_ok]
  decide +kernel
def t18173 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t18173_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,5,7,3,0,2] [] [] t18173 = true := by
  decide +kernel
def t18172 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t18172_ok : checkTreeNode 12 85 8 [1,0,6,0,4,7,5,0,3,0,2] [] [] t18172 = true := by
  decide +kernel
def t18171 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t18171_ok : checkTreeNode 12 85 8 [1,0,6,7,4,0,5,0,3,0,2] [] [] t18171 = true := by
  decide +kernel
def t18170 : CertTree := (.advance 0 2 t35883)
theorem t18170_ok : checkTreeNode 12 85 8 [1,7,6,0,4,0,5,0,3,0,2] [] [] t18170 = true := by
  dsimp only [t18170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35883_ok]
  decide +kernel
def t18169 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t18169_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,5,0,3,0,2] [7] [] t18169 = true := by
  decide +kernel
def t18168 : CertTree := (.branch false t35877 [(2,t35878),(3,t35879),(5,t35880),(7,t35881),(9,t35882)])
theorem t18168_ok : checkTreeNode 12 85 8 [1,6,0,0,4,0,5,0,3,0,2] [] [] t18168 = true := by
  dsimp only [t18168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35877_ok,t35878_ok,t35879_ok,t35880_ok,t35881_ok,t35882_ok]
  decide +kernel
def t8524 : CertTree := (.dual 50 [(2,p 0x5d320c51e6962882),(2,p 0x4d11cc51a5922082),(1,p 0x44f18c51a38e1882),(4,p 0x44f18c51638e1882),(1,p 0x3cd18c51638a1082)] [])
theorem t8524_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,0,6,3,5,2] [] [] t8524 = true := by
  decide +kernel
def t8523 : CertTree := (.advance 9 11 t18195)
theorem t8523_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,6,0,3,5,2] [] [] t8523 = true := by
  dsimp only [t8523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18195_ok]
  decide +kernel
def t8522 : CertTree := (.conflictDup 4 6 8 11)
theorem t8522_ok : checkTreeNode 12 85 7 [1,0,0,0,4,6,0,0,3,5,2] [] [] t8522 = true := by
  decide +kernel
def t8521 : CertTree := (.conflictDup 3 5 8 11)
theorem t8521_ok : checkTreeNode 12 85 7 [1,0,0,6,4,0,0,0,3,5,2] [] [] t8521 = true := by
  decide +kernel
def t8520 : CertTree := (.advance 9 11 t18194)
theorem t8520_ok : checkTreeNode 12 85 7 [1,0,6,0,4,0,0,0,3,5,2] [] [] t8520 = true := by
  dsimp only [t8520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18194_ok]
  decide +kernel
def t8519 : CertTree := (.conflictDup 0 2 9 11)
theorem t8519_ok : checkTreeNode 12 85 7 [1,6,0,0,4,0,0,0,3,5,2] [] [] t8519 = true := by
  decide +kernel
def t8518 : CertTree := (.dual 48 [(2,p 0x175d320c51e6962882),(1,p 0x174d11cc51a5922082),(2,p 0x174511cc51a4922082),(3,p 0x1144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t8518_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,0,0,3,5,2] [6] [] t8518 = true := by
  decide +kernel
def t8517 : CertTree := (.conflictDup 7 9 9 11)
theorem t8517_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,0,5,3,6,2] [] [] t8517 = true := by
  decide +kernel
def t8516 : CertTree := (.dual 10002 [(93,p 0x2e5a922d4816a39324c51e6962882),(561,p 0x2e5a922d4816a39320c51e6962882),(94,p 0x2e5a922d4816a39320c51e5962882),(327,p 0xb96a48f1cc51638e1882),(514,p 0xb96a48d18c51638e1882),(93,p 0xb96a48d18c51638a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t8516_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,6,5,3,0,2] [] [] t8516 = true := by
  decide +kernel
def t8515 : CertTree := (.branch false t18188 [(1,t18189),(2,t18190),(3,t18191),(6,t18192),(9,t18193)])
theorem t8515_ok : checkTreeNode 12 85 7 [1,0,0,0,4,6,0,5,3,0,2] [] [] t8515 = true := by
  dsimp only [t8515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18188_ok,t18189_ok,t18190_ok,t18191_ok,t18192_ok,t18193_ok]
  decide +kernel
def t8514 : CertTree := (.dual 10002 [(588,p 0x2e5a922d482e99062873106962882),(490,p 0x2e5a922d482688e62863105922082),(98,p 0x2e5a922d482668c628631048e1882),(295,p 0x2e5a922d481e68c628631038a1082),(686,p 0xa1082)] [])
theorem t8514_ok : checkTreeNode 12 85 7 [1,0,0,6,4,0,0,5,3,0,2] [] [] t8514 = true := by
  decide +kernel
def t8513 : CertTree := (.dual 10002 [(556,p 0x2e5a922d482e992628d1883162882),(277,p 0x2e5a922d4826990628d1883162882),(278,p 0x2e5a922d482678c628b14830e1882),(556,p 0x5cb52479a318a10840e1882)] [])
theorem t8513_ok : checkTreeNode 12 85 7 [1,0,6,0,4,0,0,5,3,0,2] [] [] t8513 = true := by
  decide +kernel
def t8512 : CertTree := (.advance 0 2 t18187)
theorem t8512_ok : checkTreeNode 12 85 7 [1,6,0,0,4,0,0,5,3,0,2] [] [] t8512 = true := by
  dsimp only [t8512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18187_ok]
  decide +kernel
def t8511 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d320c51e6962882),(1,p 0x5cb5245a904d11cc51a5922082),(2,p 0x5cb5245a904511cc51a4922082),(3,p 0x2e5a9244f18c51638e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t8511_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,0,5,3,0,2] [6] [] t8511 = true := by
  decide +kernel
def t8510 : CertTree := (.branch false t18181 [(1,t18182),(2,t18183),(3,t18184),(5,t18185),(7,t18186)])
theorem t8510_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,5,0,3,6,2] [] [] t8510 = true := by
  dsimp only [t8510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18181_ok,t18182_ok,t18183_ok,t18184_ok,t18185_ok,t18186_ok]
  decide +kernel
def t8509 : CertTree := (.dual 10002 [(93,p 0x2e5a922d4816a39324c51e6962882),(561,p 0x2e5a922d4816a39320c51e6962882),(94,p 0x2e5a922d4816a39320c51e5962882),(327,p 0xb96a48f1cc51638e1882),(514,p 0xb96a48d18c51638e1882),(93,p 0xb96a48d18c51638a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t8509_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,5,6,3,0,2] [] [] t8509 = true := by
  decide +kernel
def t8508 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t8508_ok : checkTreeNode 12 85 7 [1,0,0,0,4,6,5,0,3,0,2] [] [] t8508 = true := by
  decide +kernel
def t8507 : CertTree := (.branch false t18175 [(1,t18176),(2,t18177),(5,t18178),(7,t18179),(9,t18180)])
theorem t8507_ok : checkTreeNode 12 85 7 [1,0,0,6,4,0,5,0,3,0,2] [] [] t8507 = true := by
  dsimp only [t8507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18175_ok,t18176_ok,t18177_ok,t18178_ok,t18179_ok,t18180_ok]
  decide +kernel
def t8506 : CertTree := (.branch false t18169 [(1,t18170),(3,t18171),(5,t18172),(7,t18173),(9,t18174)])
theorem t8506_ok : checkTreeNode 12 85 7 [1,0,6,0,4,0,5,0,3,0,2] [] [] t8506 = true := by
  dsimp only [t8506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18169_ok,t18170_ok,t18171_ok,t18172_ok,t18173_ok,t18174_ok]
  decide +kernel
def t8505 : CertTree := (.advance 0 2 t18168)
theorem t8505_ok : checkTreeNode 12 85 7 [1,6,0,0,4,0,5,0,3,0,2] [] [] t8505 = true := by
  dsimp only [t8505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18168_ok]
  decide +kernel
def t8504 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t8504_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,5,0,3,0,2] [6] [] t8504 = true := by
  decide +kernel
def t3206 : CertTree := (.dual 48 [(2,p 0xb96a4975c939889e6962882),(1,p 0xb96a4974c839879a5922082),(2,p 0xb96a49744839879a4922082),(3,p 0xb96a49144739869638e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t3206_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,0,3,0,2] [5] [] t3206 = true := by
  decide +kernel
def t3205 : CertTree := (.branch false t8518 [(1,t8519),(2,t8520),(3,t8521),(5,t8522),(6,t8523),(7,t8524)])
theorem t3205_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,0,3,5,2] [] [] t3205 = true := by
  dsimp only [t3205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8518_ok,t8519_ok,t8520_ok,t8521_ok,t8522_ok,t8523_ok,t8524_ok]
  decide +kernel
def t3204 : CertTree := (.branch false t8511 [(1,t8512),(2,t8513),(3,t8514),(5,t8515),(6,t8516),(9,t8517)])
theorem t3204_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,5,3,0,2] [] [] t3204 = true := by
  dsimp only [t3204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8511_ok,t8512_ok,t8513_ok,t8514_ok,t8515_ok,t8516_ok,t8517_ok]
  decide +kernel
def t3203 : CertTree := (.branch false t8504 [(1,t8505),(2,t8506),(3,t8507),(5,t8508),(7,t8509),(9,t8510)])
theorem t3203_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,5,0,3,0,2] [] [] t3203 = true := by
  dsimp only [t3203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8504_ok,t8505_ok,t8506_ok,t8507_ok,t8508_ok,t8509_ok,t8510_ok]
  decide +kernel
end Pure12L85
