import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230476 : CertTree := (.conflictDup 2 4 6 9)
theorem t230476_ok : checkTreeNode 11 72 19 [1,7,18,4,11,6,10,9,3,2] [13] [] t230476 = true := by
  decide +kernel
def t230475 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230475_ok : checkTreeNode 11 72 19 [1,7,0,4,11,6,10,9,3,2] [18,13] [] t230475 = true := by
  decide +kernel
def t230128 : CertTree := (.branch false t230475 [(2,t230476)])
theorem t230128_ok : checkTreeNode 11 72 18 [1,7,0,4,11,6,10,9,3,2] [13] [] t230128 = true := by
  dsimp only [t230128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230475_ok,t230476_ok]
  decide +kernel
def t229338 : CertTree := (.conflictDup 0 3 6 10)
theorem t229338_ok : checkTreeNode 11 72 17 [1,8,16,4,11,6,13,7,3,2] [14] [] t229338 = true := by
  decide +kernel
def t229337 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229337_ok : checkTreeNode 11 72 17 [1,8,0,4,11,6,13,7,3,2] [16,14] [] t229337 = true := by
  decide +kernel
def t229336 : CertTree := (.conflictDup 3 6 7 10)
theorem t229336_ok : checkTreeNode 11 72 17 [1,8,10,4,11,6,7,16,3,2] [12] [] t229336 = true := by
  decide +kernel
def t229335 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229335_ok : checkTreeNode 11 72 17 [1,8,10,4,11,6,7,0,3,2] [16,12] [] t229335 = true := by
  decide +kernel
def t229334 : CertTree := (.conflictDup 2 4 7 10)
theorem t229334_ok : checkTreeNode 11 72 17 [1,9,16,4,7,6,8,15,3,2] [12] [] t229334 = true := by
  decide +kernel
def t229333 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229333_ok : checkTreeNode 11 72 17 [1,9,0,4,7,6,8,15,3,2] [16,12] [] t229333 = true := by
  decide +kernel
def t229332 : CertTree := (.advance 4 6 t230128)
theorem t229332_ok : checkTreeNode 11 72 17 [1,7,0,4,11,6,10,9,3,2] [13] [] t229332 = true := by
  dsimp only [t229332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230128_ok]
  decide +kernel
def t227357 : CertTree := (.branch false t229337 [(2,t229338)])
theorem t227357_ok : checkTreeNode 11 72 16 [1,8,0,4,11,6,13,7,3,2] [14] [] t227357 = true := by
  dsimp only [t227357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229337_ok,t229338_ok]
  decide +kernel
def t227356 : CertTree := (.conflictDup 3 6 7 9)
theorem t227356_ok : checkTreeNode 11 72 16 [1,9,0,4,8,6,7,15,3,2] [11] [] t227356 = true := by
  decide +kernel
def t227355 : CertTree := (.conflictDup 0 3 3 7)
theorem t227355_ok : checkTreeNode 11 72 16 [1,9,15,4,8,6,7,0,3,2] [11] [] t227355 = true := by
  decide +kernel
def t227354 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t227354_ok : checkTreeNode 11 72 16 [1,9,0,4,8,6,7,0,3,2] [15,11] [] t227354 = true := by
  decide +kernel
def t227353 : CertTree := (.branch false t229335 [(7,t229336)])
theorem t227353_ok : checkTreeNode 11 72 16 [1,8,10,4,11,6,7,0,3,2] [12] [] t227353 = true := by
  dsimp only [t227353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229335_ok,t229336_ok]
  decide +kernel
def t227352 : CertTree := (.branch false t229333 [(2,t229334)])
theorem t227352_ok : checkTreeNode 11 72 16 [1,9,0,4,7,6,8,15,3,2] [12] [] t227352 = true := by
  dsimp only [t227352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229333_ok,t229334_ok]
  decide +kernel
def t227351 : CertTree := (.conflictDup 0 3 3 7)
theorem t227351_ok : checkTreeNode 11 72 16 [1,9,15,4,7,6,8,0,3,2] [12] [] t227351 = true := by
  decide +kernel
def t227350 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t227350_ok : checkTreeNode 11 72 16 [1,9,0,4,7,6,8,0,3,2] [15,12] [] t227350 = true := by
  decide +kernel
def t227349 : CertTree := (.advance 5 7 t229332)
theorem t227349_ok : checkTreeNode 11 72 16 [1,7,0,4,11,6,10,9,3,2] [13] [] t227349 = true := by
  dsimp only [t227349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229332_ok]
  decide +kernel
def t223698 : CertTree := (.conflictDup 0 3 6 9)
theorem t223698_ok : checkTreeNode 11 72 15 [1,8,14,4,11,6,13,7,3,2] [] [] t223698 = true := by
  decide +kernel
def t223697 : CertTree := (.advance 3 5 t227357)
theorem t223697_ok : checkTreeNode 11 72 15 [1,8,0,4,11,6,13,7,3,2] [14] [] t223697 = true := by
  dsimp only [t223697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227357_ok]
  decide +kernel
def t223696 : CertTree := (.branch false t227354 [(2,t227355),(7,t227356)])
theorem t223696_ok : checkTreeNode 11 72 15 [1,9,0,4,8,6,7,0,3,2] [11] [] t223696 = true := by
  dsimp only [t223696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227354_ok,t227355_ok,t227356_ok]
  decide +kernel
def t223695 : CertTree := (.conflictDup 1 3 7 9)
theorem t223695_ok : checkTreeNode 11 72 15 [1,9,8,4,0,6,7,14,3,2] [11] [] t223695 = true := by
  decide +kernel
def t223694 : CertTree := (.conflictDup 0 3 3 5)
theorem t223694_ok : checkTreeNode 11 72 15 [1,9,8,4,14,6,7,0,3,2] [11] [] t223694 = true := by
  decide +kernel
def t223693 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t223693_ok : checkTreeNode 11 72 15 [1,9,8,4,0,6,7,0,3,2] [14,11] [] t223693 = true := by
  decide +kernel
def t223692 : CertTree := (.advance 3 5 t227353)
theorem t223692_ok : checkTreeNode 11 72 15 [1,8,10,4,11,6,7,0,3,2] [12] [] t223692 = true := by
  dsimp only [t223692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227353_ok]
  decide +kernel
def t223691 : CertTree := (.conflictDup 1 3 7 10)
theorem t223691_ok : checkTreeNode 11 72 15 [1,8,11,4,12,6,7,14,3,2] [10] [] t223691 = true := by
  decide +kernel
def t223690 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223690_ok : checkTreeNode 11 72 15 [1,8,11,4,12,6,7,0,3,2] [14,10] [] t223690 = true := by
  decide +kernel
def t223689 : CertTree := (.branch false t227350 [(2,t227351),(7,t227352)])
theorem t223689_ok : checkTreeNode 11 72 15 [1,9,0,4,7,6,8,0,3,2] [12] [] t223689 = true := by
  dsimp only [t223689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227350_ok,t227351_ok,t227352_ok]
  decide +kernel
def t223688 : CertTree := (.conflictDup 3 6 7 9)
theorem t223688_ok : checkTreeNode 11 72 15 [1,8,0,4,7,6,10,14,3,2] [12] [] t223688 = true := by
  decide +kernel
def t223687 : CertTree := (.conflictDup 0 3 4 7)
theorem t223687_ok : checkTreeNode 11 72 15 [1,8,14,4,7,6,10,0,3,2] [12] [] t223687 = true := by
  decide +kernel
def t223686 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t223686_ok : checkTreeNode 11 72 15 [1,8,0,4,7,6,10,0,3,2] [14,12] [] t223686 = true := by
  decide +kernel
def t223685 : CertTree := (.advance 3 5 t227349)
theorem t223685_ok : checkTreeNode 11 72 15 [1,7,0,4,11,6,10,9,3,2] [13] [] t223685 = true := by
  dsimp only [t223685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227349_ok]
  decide +kernel
def t223684 : CertTree := (.conflictDup 0 4 6 10)
theorem t223684_ok : checkTreeNode 11 72 15 [1,7,14,4,12,6,11,10,3,2] [9] [] t223684 = true := by
  decide +kernel
def t223683 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223683_ok : checkTreeNode 11 72 15 [1,7,0,4,12,6,11,10,3,2] [14,9] [] t223683 = true := by
  decide +kernel
def t214902 : CertTree := (.conflictDup 3 6 6 10)
theorem t214902_ok : checkTreeNode 11 72 14 [1,8,0,4,13,6,11,7,3,2] [] [] t214902 = true := by
  decide +kernel
def t214901 : CertTree := (.conflictDup 1 3 6 9)
theorem t214901_ok : checkTreeNode 11 72 14 [1,8,13,4,0,6,11,7,3,2] [] [] t214901 = true := by
  decide +kernel
def t214900 : CertTree := (.dual 7 [(1,p 0x1e31482c418820c2)] [])
theorem t214900_ok : checkTreeNode 11 72 14 [1,8,0,4,0,6,11,7,3,2] [13] [] t214900 = true := by
  decide +kernel
def t214899 : CertTree := (.branch false t223697 [(2,t223698)])
theorem t214899_ok : checkTreeNode 11 72 14 [1,8,0,4,11,6,13,7,3,2] [] [] t214899 = true := by
  dsimp only [t214899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223697_ok,t223698_ok]
  decide +kernel
def t214898 : CertTree := (.conflictDup 2 4 4 6)
theorem t214898_ok : checkTreeNode 11 72 14 [1,8,13,4,11,6,0,7,3,2] [] [] t214898 = true := by
  decide +kernel
def t214897 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t214897_ok : checkTreeNode 11 72 14 [1,8,0,4,11,6,0,7,3,2] [13] [] t214897 = true := by
  decide +kernel
def t214896 : CertTree := (.conflictDup 1 4 6 9)
theorem t214896_ok : checkTreeNode 11 72 14 [1,8,11,4,0,6,13,7,3,2] [] [] t214896 = true := by
  decide +kernel
def t214895 : CertTree := (.conflictDup 1 3 4 6)
theorem t214895_ok : checkTreeNode 11 72 14 [1,8,11,4,13,6,0,7,3,2] [] [] t214895 = true := by
  decide +kernel
def t214894 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t214894_ok : checkTreeNode 11 72 14 [1,8,11,4,0,6,0,7,3,2] [13] [] t214894 = true := by
  decide +kernel
def t214893 : CertTree := (.advance 4 6 t223696)
theorem t214893_ok : checkTreeNode 11 72 14 [1,9,0,4,8,6,7,0,3,2] [11] [] t214893 = true := by
  dsimp only [t214893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223696_ok]
  decide +kernel
def t214892 : CertTree := (.branch false t223693 [(4,t223694),(7,t223695)])
theorem t214892_ok : checkTreeNode 11 72 14 [1,9,8,4,0,6,7,0,3,2] [11] [] t214892 = true := by
  dsimp only [t214892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223693_ok,t223694_ok,t223695_ok]
  decide +kernel
def t214891 : CertTree := (.advance 2 4 t223692)
theorem t214891_ok : checkTreeNode 11 72 14 [1,8,10,4,11,6,7,0,3,2] [12] [] t214891 = true := by
  dsimp only [t214891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223692_ok]
  decide +kernel
def t214890 : CertTree := (.branch false t223690 [(7,t223691)])
theorem t214890_ok : checkTreeNode 11 72 14 [1,8,11,4,12,6,7,0,3,2] [10] [] t214890 = true := by
  dsimp only [t214890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223690_ok,t223691_ok]
  decide +kernel
def t214889 : CertTree := (.advance 5 7 t223689)
theorem t214889_ok : checkTreeNode 11 72 14 [1,9,0,4,7,6,8,0,3,2] [12] [] t214889 = true := by
  dsimp only [t214889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223689_ok]
  decide +kernel
def t214888 : CertTree := (.branch false t223686 [(2,t223687),(7,t223688)])
theorem t214888_ok : checkTreeNode 11 72 14 [1,8,0,4,7,6,10,0,3,2] [12] [] t214888 = true := by
  dsimp only [t214888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223686_ok,t223687_ok,t223688_ok]
  decide +kernel
def t214887 : CertTree := (.conflictDup 1 3 7 9)
theorem t214887_ok : checkTreeNode 11 72 14 [1,9,7,4,0,6,8,13,3,2] [12] [] t214887 = true := by
  decide +kernel
def t214886 : CertTree := (.conflictDup 0 3 3 5)
theorem t214886_ok : checkTreeNode 11 72 14 [1,9,7,4,13,6,8,0,3,2] [12] [] t214886 = true := by
  decide +kernel
def t214885 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t214885_ok : checkTreeNode 11 72 14 [1,9,7,4,0,6,8,0,3,2] [13,12] [] t214885 = true := by
  decide +kernel
def t214884 : CertTree := (.conflictDup 1 4 6 10)
theorem t214884_ok : checkTreeNode 11 72 14 [1,7,13,4,11,6,10,9,3,2] [] [] t214884 = true := by
  decide +kernel
def t214883 : CertTree := (.advance 7 10 t223685)
theorem t214883_ok : checkTreeNode 11 72 14 [1,7,0,4,11,6,10,9,3,2] [13] [] t214883 = true := by
  dsimp only [t214883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223685_ok]
  decide +kernel
def t214882 : CertTree := (.conflictDup 3 6 6 9)
theorem t214882_ok : checkTreeNode 11 72 14 [1,7,0,4,13,6,11,9,3,2] [10] [] t214882 = true := by
  decide +kernel
def t214881 : CertTree := (.conflictDup 0 4 6 10)
theorem t214881_ok : checkTreeNode 11 72 14 [1,7,13,4,0,6,11,9,3,2] [10] [] t214881 = true := by
  decide +kernel
def t214880 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t214880_ok : checkTreeNode 11 72 14 [1,7,0,4,0,6,11,9,3,2] [13,10] [] t214880 = true := by
  decide +kernel
def t214879 : CertTree := (.branch false t223683 [(2,t223684)])
theorem t214879_ok : checkTreeNode 11 72 14 [1,7,0,4,12,6,11,10,3,2] [9] [] t214879 = true := by
  dsimp only [t214879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223683_ok,t223684_ok]
  decide +kernel
def t196925 : CertTree := (.branch false t214900 [(2,t214901),(4,t214902)])
theorem t196925_ok : checkTreeNode 11 72 13 [1,8,0,4,0,6,11,7,3,2] [] [] t196925 = true := by
  dsimp only [t196925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214900_ok,t214901_ok,t214902_ok]
  decide +kernel
def t196924 : CertTree := (.branch false t214897 [(2,t214898),(6,t214899)])
theorem t196924_ok : checkTreeNode 11 72 13 [1,8,0,4,11,6,0,7,3,2] [] [] t196924 = true := by
  dsimp only [t196924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214897_ok,t214898_ok,t214899_ok]
  decide +kernel
def t196923 : CertTree := (.branch false t214894 [(4,t214895),(6,t214896)])
theorem t196923_ok : checkTreeNode 11 72 13 [1,8,11,4,0,6,0,7,3,2] [] [] t196923 = true := by
  dsimp only [t196923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214894_ok,t214895_ok,t214896_ok]
  decide +kernel
def t196922 : CertTree := (.advance 5 7 t214893)
theorem t196922_ok : checkTreeNode 11 72 13 [1,9,0,4,8,6,7,0,3,2] [11] [] t196922 = true := by
  dsimp only [t196922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214893_ok]
  decide +kernel
def t196921 : CertTree := (.advance 5 7 t214892)
theorem t196921_ok : checkTreeNode 11 72 13 [1,9,8,4,0,6,7,0,3,2] [11] [] t196921 = true := by
  dsimp only [t196921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214892_ok]
  decide +kernel
def t196920 : CertTree := (.dual 10 [(1,p 0x2c418820c2),(3,p 0x18c6)] [])
theorem t196920_ok : checkTreeNode 11 72 13 [1,8,0,4,10,6,7,12,3,2] [11] [] t196920 = true := by
  decide +kernel
def t196919 : CertTree := (.conflictDup 2 4 4 6)
theorem t196919_ok : checkTreeNode 11 72 13 [1,8,12,4,10,6,7,0,3,2] [11] [] t196919 = true := by
  decide +kernel
def t196918 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196918_ok : checkTreeNode 11 72 13 [1,8,0,4,10,6,7,0,3,2] [12,11] [] t196918 = true := by
  decide +kernel
def t196917 : CertTree := (.conflictDup 4 6 7 10)
theorem t196917_ok : checkTreeNode 11 72 13 [1,8,10,4,11,6,7,12,3,2] [] [] t196917 = true := by
  decide +kernel
def t196916 : CertTree := (.advance 5 7 t214891)
theorem t196916_ok : checkTreeNode 11 72 13 [1,8,10,4,11,6,7,0,3,2] [12] [] t196916 = true := by
  dsimp only [t196916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214891_ok]
  decide +kernel
def t196915 : CertTree := (.conflictDup 1 4 6 9)
theorem t196915_ok : checkTreeNode 11 72 13 [1,8,10,4,0,6,7,12,3,2] [11] [] t196915 = true := by
  decide +kernel
def t196914 : CertTree := (.conflictDup 1 3 4 6)
theorem t196914_ok : checkTreeNode 11 72 13 [1,8,10,4,12,6,7,0,3,2] [11] [] t196914 = true := by
  decide +kernel
def t196913 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t196913_ok : checkTreeNode 11 72 13 [1,8,10,4,0,6,7,0,3,2] [12,11] [] t196913 = true := by
  decide +kernel
def t196912 : CertTree := (.conflictDup 4 6 7 10)
theorem t196912_ok : checkTreeNode 11 72 13 [1,8,0,4,11,6,7,12,3,2] [10] [] t196912 = true := by
  decide +kernel
def t196911 : CertTree := (.conflictDup 1 4 4 7)
theorem t196911_ok : checkTreeNode 11 72 13 [1,8,12,4,11,6,7,0,3,2] [10] [] t196911 = true := by
  decide +kernel
def t196910 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196910_ok : checkTreeNode 11 72 13 [1,8,0,4,11,6,7,0,3,2] [12,10] [] t196910 = true := by
  decide +kernel
def t196909 : CertTree := (.conflictDup 2 4 7 9)
theorem t196909_ok : checkTreeNode 11 72 13 [1,8,11,4,0,6,7,12,3,2] [10] [] t196909 = true := by
  decide +kernel
def t196908 : CertTree := (.advance 5 7 t214890)
theorem t196908_ok : checkTreeNode 11 72 13 [1,8,11,4,12,6,7,0,3,2] [10] [] t196908 = true := by
  dsimp only [t196908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214890_ok]
  decide +kernel
def t196907 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t196907_ok : checkTreeNode 11 72 13 [1,8,11,4,0,6,7,0,3,2] [12,10] [] t196907 = true := by
  decide +kernel
def t196906 : CertTree := (.conflictDup 3 6 7 10)
theorem t196906_ok : checkTreeNode 11 72 13 [1,9,0,4,7,6,8,12,3,2] [] [] t196906 = true := by
  decide +kernel
def t196905 : CertTree := (.conflictDup 1 3 4 7)
theorem t196905_ok : checkTreeNode 11 72 13 [1,9,12,4,7,6,8,0,3,2] [] [] t196905 = true := by
  decide +kernel
def t196904 : CertTree := (.advance 4 6 t214889)
theorem t196904_ok : checkTreeNode 11 72 13 [1,9,0,4,7,6,8,0,3,2] [12] [] t196904 = true := by
  dsimp only [t196904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214889_ok]
  decide +kernel
def t196903 : CertTree := (.conflictDup 3 6 7 10)
theorem t196903_ok : checkTreeNode 11 72 13 [1,8,0,4,7,6,10,12,3,2] [] [] t196903 = true := by
  decide +kernel
def t196902 : CertTree := (.conflictDup 2 4 5 7)
theorem t196902_ok : checkTreeNode 11 72 13 [1,8,12,4,7,6,10,0,3,2] [] [] t196902 = true := by
  decide +kernel
def t196901 : CertTree := (.advance 4 6 t214888)
theorem t196901_ok : checkTreeNode 11 72 13 [1,8,0,4,7,6,10,0,3,2] [12] [] t196901 = true := by
  dsimp only [t196901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214888_ok]
  decide +kernel
def t196900 : CertTree := (.conflictDup 3 6 7 10)
theorem t196900_ok : checkTreeNode 11 72 13 [1,8,10,4,7,6,0,12,3,2] [] [] t196900 = true := by
  decide +kernel
def t196899 : CertTree := (.conflictDup 1 3 5 7)
theorem t196899_ok : checkTreeNode 11 72 13 [1,8,10,4,7,6,12,0,3,2] [] [] t196899 = true := by
  decide +kernel
def t196898 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t196898_ok : checkTreeNode 11 72 13 [1,8,10,4,7,6,0,0,3,2] [12] [] t196898 = true := by
  decide +kernel
def t196897 : CertTree := (.conflictDup 0 3 7 10)
theorem t196897_ok : checkTreeNode 11 72 13 [1,9,7,4,0,6,8,12,3,2] [] [] t196897 = true := by
  decide +kernel
def t196896 : CertTree := (.conflictDup 1 3 3 5)
theorem t196896_ok : checkTreeNode 11 72 13 [1,9,7,4,12,6,8,0,3,2] [] [] t196896 = true := by
  decide +kernel
def t196895 : CertTree := (.branch false t214885 [(4,t214886),(7,t214887)])
theorem t196895_ok : checkTreeNode 11 72 13 [1,9,7,4,0,6,8,0,3,2] [12] [] t196895 = true := by
  dsimp only [t196895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214885_ok,t214886_ok,t214887_ok]
  decide +kernel
def t196894 : CertTree := (.branch false t214883 [(2,t214884)])
theorem t196894_ok : checkTreeNode 11 72 13 [1,7,0,4,11,6,10,9,3,2] [] [] t196894 = true := by
  dsimp only [t196894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214883_ok,t214884_ok]
  decide +kernel
def t196893 : CertTree := (.branch false t214880 [(2,t214881),(4,t214882)])
theorem t196893_ok : checkTreeNode 11 72 13 [1,7,0,4,0,6,11,9,3,2] [10] [] t196893 = true := by
  dsimp only [t196893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214880_ok,t214881_ok,t214882_ok]
  decide +kernel
def t196892 : CertTree := (.conflictDup 5 7 7 9)
theorem t196892_ok : checkTreeNode 11 72 13 [1,7,0,4,10,6,9,12,3,2] [11] [] t196892 = true := by
  decide +kernel
def t196891 : CertTree := (.conflictDup 2 4 4 6)
theorem t196891_ok : checkTreeNode 11 72 13 [1,7,12,4,10,6,9,0,3,2] [11] [] t196891 = true := by
  decide +kernel
def t196890 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196890_ok : checkTreeNode 11 72 13 [1,7,0,4,10,6,9,0,3,2] [12,11] [] t196890 = true := by
  decide +kernel
def t196889 : CertTree := (.conflictDup 1 3 7 10)
theorem t196889_ok : checkTreeNode 11 72 13 [1,7,10,4,0,6,9,12,3,2] [11] [] t196889 = true := by
  decide +kernel
def t196888 : CertTree := (.conflictDup 0 3 4 6)
theorem t196888_ok : checkTreeNode 11 72 13 [1,7,10,4,12,6,9,0,3,2] [11] [] t196888 = true := by
  decide +kernel
def t196887 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t196887_ok : checkTreeNode 11 72 13 [1,7,10,4,0,6,9,0,3,2] [12,11] [] t196887 = true := by
  decide +kernel
def t196886 : CertTree := (.conflictDup 3 5 7 10)
theorem t196886_ok : checkTreeNode 11 72 13 [1,7,0,4,12,6,9,11,3,2] [10] [] t196886 = true := by
  decide +kernel
def t196885 : CertTree := (.conflictDup 2 4 7 10)
theorem t196885_ok : checkTreeNode 11 72 13 [1,7,12,4,0,6,9,11,3,2] [10] [] t196885 = true := by
  decide +kernel
def t196884 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t196884_ok : checkTreeNode 11 72 13 [1,7,0,4,0,6,9,11,3,2] [12,10] [] t196884 = true := by
  decide +kernel
def t196883 : CertTree := (.conflictDup 4 6 7 9)
theorem t196883_ok : checkTreeNode 11 72 13 [1,7,0,4,9,6,10,12,3,2] [11] [] t196883 = true := by
  decide +kernel
def t196882 : CertTree := (.conflictDup 2 4 5 7)
theorem t196882_ok : checkTreeNode 11 72 13 [1,7,12,4,9,6,10,0,3,2] [11] [] t196882 = true := by
  decide +kernel
def t196881 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196881_ok : checkTreeNode 11 72 13 [1,7,0,4,9,6,10,0,3,2] [12,11] [] t196881 = true := by
  decide +kernel
def t196880 : CertTree := (.conflictDup 5 7 7 10)
theorem t196880_ok : checkTreeNode 11 72 13 [1,7,0,4,9,6,11,12,3,2] [10] [] t196880 = true := by
  decide +kernel
def t196879 : CertTree := (.conflictDup 1 3 3 6)
theorem t196879_ok : checkTreeNode 11 72 13 [1,7,12,4,9,6,11,0,3,2] [10] [] t196879 = true := by
  decide +kernel
def t196878 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196878_ok : checkTreeNode 11 72 13 [1,7,0,4,9,6,11,0,3,2] [12,10] [] t196878 = true := by
  decide +kernel
def t196877 : CertTree := (.advance 7 9 t214879)
theorem t196877_ok : checkTreeNode 11 72 13 [1,7,0,4,12,6,11,10,3,2] [9] [] t196877 = true := by
  dsimp only [t196877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214879_ok]
  decide +kernel
def t196876 : CertTree := (.conflictDup 0 4 6 9)
theorem t196876_ok : checkTreeNode 11 72 13 [1,7,12,4,0,6,11,10,3,2] [9] [] t196876 = true := by
  decide +kernel
def t196875 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t196875_ok : checkTreeNode 11 72 13 [1,7,0,4,0,6,11,10,3,2] [12,9] [] t196875 = true := by
  decide +kernel
def t196874 : CertTree := (.conflictDup 4 6 7 10)
theorem t196874_ok : checkTreeNode 11 72 13 [1,7,0,4,11,6,10,12,3,2] [9] [] t196874 = true := by
  decide +kernel
def t196873 : CertTree := (.conflictDup 2 4 5 7)
theorem t196873_ok : checkTreeNode 11 72 13 [1,7,12,4,11,6,10,0,3,2] [9] [] t196873 = true := by
  decide +kernel
def t196872 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196872_ok : checkTreeNode 11 72 13 [1,7,0,4,11,6,10,0,3,2] [12,9] [] t196872 = true := by
  decide +kernel
def t196871 : CertTree := (.conflictDup 2 4 7 9)
theorem t196871_ok : checkTreeNode 11 72 13 [1,7,11,4,0,6,10,12,3,2] [9] [] t196871 = true := by
  decide +kernel
def t196870 : CertTree := (.conflictDup 3 5 5 7)
theorem t196870_ok : checkTreeNode 11 72 13 [1,7,11,4,12,6,10,0,3,2] [9] [] t196870 = true := by
  decide +kernel
def t196869 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t196869_ok : checkTreeNode 11 72 13 [1,7,11,4,0,6,10,0,3,2] [12,9] [] t196869 = true := by
  decide +kernel
def t196868 : CertTree := (.conflictDup 5 7 7 10)
theorem t196868_ok : checkTreeNode 11 72 13 [1,7,0,4,10,6,11,12,3,2] [9] [] t196868 = true := by
  decide +kernel
def t196867 : CertTree := (.conflictDup 2 4 4 6)
theorem t196867_ok : checkTreeNode 11 72 13 [1,7,12,4,10,6,11,0,3,2] [9] [] t196867 = true := by
  decide +kernel
def t196866 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196866_ok : checkTreeNode 11 72 13 [1,7,0,4,10,6,11,0,3,2] [12,9] [] t196866 = true := by
  decide +kernel
def t196865 : CertTree := (.conflictDup 4 6 7 10)
theorem t196865_ok : checkTreeNode 11 72 13 [1,8,0,4,11,6,10,12,3,2] [7] [] t196865 = true := by
  decide +kernel
def t196864 : CertTree := (.conflictDup 2 4 5 7)
theorem t196864_ok : checkTreeNode 11 72 13 [1,8,12,4,11,6,10,0,3,2] [7] [] t196864 = true := by
  decide +kernel
def t196863 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196863_ok : checkTreeNode 11 72 13 [1,8,0,4,11,6,10,0,3,2] [12,7] [] t196863 = true := by
  decide +kernel
def t196862 : CertTree := (.conflictDup 2 4 7 9)
theorem t196862_ok : checkTreeNode 11 72 13 [1,8,11,4,0,6,10,12,3,2] [7] [] t196862 = true := by
  decide +kernel
def t196861 : CertTree := (.conflictDup 3 5 5 7)
theorem t196861_ok : checkTreeNode 11 72 13 [1,8,11,4,12,6,10,0,3,2] [7] [] t196861 = true := by
  decide +kernel
def t196860 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t196860_ok : checkTreeNode 11 72 13 [1,8,11,4,0,6,10,0,3,2] [12,7] [] t196860 = true := by
  decide +kernel
def t196859 : CertTree := (.conflictDup 5 7 7 10)
theorem t196859_ok : checkTreeNode 11 72 13 [1,8,0,4,10,6,11,12,3,2] [7] [] t196859 = true := by
  decide +kernel
def t196858 : CertTree := (.conflictDup 2 4 4 6)
theorem t196858_ok : checkTreeNode 11 72 13 [1,8,12,4,10,6,11,0,3,2] [7] [] t196858 = true := by
  decide +kernel
def t196857 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t196857_ok : checkTreeNode 11 72 13 [1,8,0,4,10,6,11,0,3,2] [12,7] [] t196857 = true := by
  decide +kernel
def t168591 : CertTree := (.conflictDup 3 5 6 8)
theorem t168591_ok : checkTreeNode 11 72 12 [1,0,9,4,11,6,8,7,3,2] [] [] t168591 = true := by
  decide +kernel
def t168590 : CertTree := (.conflictDup 0 2 7 10)
theorem t168590_ok : checkTreeNode 11 72 12 [1,11,9,4,0,6,8,7,3,2] [] [] t168590 = true := by
  decide +kernel
def t168589 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t168589_ok : checkTreeNode 11 72 12 [1,0,9,4,0,6,8,7,3,2] [11] [] t168589 = true := by
  decide +kernel
def t168588 : CertTree := (.advance 7 10 t196925)
theorem t168588_ok : checkTreeNode 11 72 12 [1,8,0,4,0,6,11,7,3,2] [] [] t168588 = true := by
  dsimp only [t168588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196925_ok]
  decide +kernel
def t168587 : CertTree := (.advance 7 10 t196924)
theorem t168587_ok : checkTreeNode 11 72 12 [1,8,0,4,11,6,0,7,3,2] [] [] t168587 = true := by
  dsimp only [t168587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196924_ok]
  decide +kernel
def t168586 : CertTree := (.advance 7 10 t196923)
theorem t168586_ok : checkTreeNode 11 72 12 [1,8,11,4,0,6,0,7,3,2] [] [] t168586 = true := by
  dsimp only [t168586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196923_ok]
  decide +kernel
def t168585 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t168585_ok : checkTreeNode 11 72 12 [1,8,0,4,0,6,0,7,3,2] [11] [] t168585 = true := by
  decide +kernel
def t168584 : CertTree := (.conflictDup 4 6 7 9)
theorem t168584_ok : checkTreeNode 11 72 12 [1,9,0,4,8,6,7,11,3,2] [] [] t168584 = true := by
  decide +kernel
def t168583 : CertTree := (.conflictDup 0 3 4 7)
theorem t168583_ok : checkTreeNode 11 72 12 [1,9,11,4,8,6,7,0,3,2] [] [] t168583 = true := by
  decide +kernel
def t168582 : CertTree := (.advance 3 5 t196922)
theorem t168582_ok : checkTreeNode 11 72 12 [1,9,0,4,8,6,7,0,3,2] [11] [] t168582 = true := by
  dsimp only [t168582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196922_ok]
  decide +kernel
def t168581 : CertTree := (.conflictDup 1 4 6 9)
theorem t168581_ok : checkTreeNode 11 72 12 [1,9,8,4,0,6,7,11,3,2] [] [] t168581 = true := by
  decide +kernel
def t168580 : CertTree := (.conflictDup 1 3 4 6)
theorem t168580_ok : checkTreeNode 11 72 12 [1,9,8,4,11,6,7,0,3,2] [] [] t168580 = true := by
  decide +kernel
def t168579 : CertTree := (.advance 2 4 t196921)
theorem t168579_ok : checkTreeNode 11 72 12 [1,9,8,4,0,6,7,0,3,2] [11] [] t168579 = true := by
  dsimp only [t168579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196921_ok]
  decide +kernel
def t168578 : CertTree := (.conflictDup 4 6 7 10)
theorem t168578_ok : checkTreeNode 11 72 12 [1,8,0,4,10,6,7,11,3,2] [] [] t168578 = true := by
  decide +kernel
def t168577 : CertTree := (.conflictDup 1 4 4 7)
theorem t168577_ok : checkTreeNode 11 72 12 [1,8,11,4,10,6,7,0,3,2] [] [] t168577 = true := by
  decide +kernel
def t168576 : CertTree := (.branch false t196918 [(2,t196919),(7,t196920)])
theorem t168576_ok : checkTreeNode 11 72 12 [1,8,0,4,10,6,7,0,3,2] [11] [] t168576 = true := by
  dsimp only [t168576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196918_ok,t196919_ok,t196920_ok]
  decide +kernel
def t168575 : CertTree := (.conflictDup 2 4 7 9)
theorem t168575_ok : checkTreeNode 11 72 12 [1,8,10,4,0,6,7,11,3,2] [] [] t168575 = true := by
  decide +kernel
def t168574 : CertTree := (.branch false t196916 [(7,t196917)])
theorem t168574_ok : checkTreeNode 11 72 12 [1,8,10,4,11,6,7,0,3,2] [] [] t168574 = true := by
  dsimp only [t168574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196916_ok,t196917_ok]
  decide +kernel
def t168573 : CertTree := (.branch false t196913 [(4,t196914),(7,t196915)])
theorem t168573_ok : checkTreeNode 11 72 12 [1,8,10,4,0,6,7,0,3,2] [11] [] t168573 = true := by
  dsimp only [t168573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196913_ok,t196914_ok,t196915_ok]
  decide +kernel
def t168572 : CertTree := (.dual 8 [(1,p 0x1e394834418820c2)] [])
theorem t168572_ok : checkTreeNode 11 72 12 [1,8,0,4,0,6,7,11,3,2] [10] [] t168572 = true := by
  decide +kernel
def t168571 : CertTree := (.branch false t196910 [(2,t196911),(7,t196912)])
theorem t168571_ok : checkTreeNode 11 72 12 [1,8,0,4,11,6,7,0,3,2] [10] [] t168571 = true := by
  dsimp only [t168571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196910_ok,t196911_ok,t196912_ok]
  decide +kernel
def t168570 : CertTree := (.branch false t196907 [(4,t196908),(7,t196909)])
theorem t168570_ok : checkTreeNode 11 72 12 [1,8,11,4,0,6,7,0,3,2] [10] [] t168570 = true := by
  dsimp only [t168570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196907_ok,t196908_ok,t196909_ok]
  decide +kernel
def t168569 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t168569_ok : checkTreeNode 11 72 12 [1,8,0,4,0,6,7,0,3,2] [11,10] [] t168569 = true := by
  decide +kernel
def t168568 : CertTree := (.branch false t196904 [(2,t196905),(7,t196906)])
theorem t168568_ok : checkTreeNode 11 72 12 [1,9,0,4,7,6,8,0,3,2] [] [] t168568 = true := by
  dsimp only [t168568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196904_ok,t196905_ok,t196906_ok]
  decide +kernel
def t168567 : CertTree := (.branch false t196901 [(2,t196902),(7,t196903)])
theorem t168567_ok : checkTreeNode 11 72 12 [1,8,0,4,7,6,10,0,3,2] [] [] t168567 = true := by
  dsimp only [t168567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196901_ok,t196902_ok,t196903_ok]
  decide +kernel
def t168566 : CertTree := (.branch false t196898 [(6,t196899),(7,t196900)])
theorem t168566_ok : checkTreeNode 11 72 12 [1,8,10,4,7,6,0,0,3,2] [] [] t168566 = true := by
  dsimp only [t168566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196898_ok,t196899_ok,t196900_ok]
  decide +kernel
def t168565 : CertTree := (.branch false t196895 [(4,t196896),(7,t196897)])
theorem t168565_ok : checkTreeNode 11 72 12 [1,9,7,4,0,6,8,0,3,2] [] [] t168565 = true := by
  dsimp only [t168565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196895_ok,t196896_ok,t196897_ok]
  decide +kernel
def t168564 : CertTree := (.advance 7 9 t196894)
theorem t168564_ok : checkTreeNode 11 72 12 [1,7,0,4,11,6,10,9,3,2] [] [] t168564 = true := by
  dsimp only [t168564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196894_ok]
  decide +kernel
def t168563 : CertTree := (.conflictDup 1 4 6 9)
theorem t168563_ok : checkTreeNode 11 72 12 [1,7,11,4,0,6,10,9,3,2] [] [] t168563 = true := by
  decide +kernel
def t168562 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t168562_ok : checkTreeNode 11 72 12 [1,7,0,4,0,6,10,9,3,2] [11] [] t168562 = true := by
  decide +kernel
def t168561 : CertTree := (.advance 7 9 t196893)
theorem t168561_ok : checkTreeNode 11 72 12 [1,7,0,4,0,6,11,9,3,2] [10] [] t168561 = true := by
  dsimp only [t168561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196893_ok]
  decide +kernel
def t168560 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t168560_ok : checkTreeNode 11 72 12 [1,7,0,4,11,6,0,9,3,2] [10] [] t168560 = true := by
  decide +kernel
def t168559 : CertTree := (.dual 4 [(1,p 0x131ce61a3148)] [])
theorem t168559_ok : checkTreeNode 11 72 12 [1,7,11,4,0,6,0,9,3,2] [10] [] t168559 = true := by
  decide +kernel
def t168558 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t168558_ok : checkTreeNode 11 72 12 [1,7,0,4,0,6,0,9,3,2] [11,10] [] t168558 = true := by
  decide +kernel
def t168557 : CertTree := (.conflictDup 4 6 7 10)
theorem t168557_ok : checkTreeNode 11 72 12 [1,7,0,4,10,6,9,11,3,2] [] [] t168557 = true := by
  decide +kernel
def t168556 : CertTree := (.conflictDup 2 4 5 7)
theorem t168556_ok : checkTreeNode 11 72 12 [1,7,11,4,10,6,9,0,3,2] [] [] t168556 = true := by
  decide +kernel
def t168555 : CertTree := (.branch false t196890 [(2,t196891),(7,t196892)])
theorem t168555_ok : checkTreeNode 11 72 12 [1,7,0,4,10,6,9,0,3,2] [11] [] t168555 = true := by
  dsimp only [t168555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196890_ok,t196891_ok,t196892_ok]
  decide +kernel
def t168554 : CertTree := (.conflictDup 2 4 7 9)
theorem t168554_ok : checkTreeNode 11 72 12 [1,7,10,4,0,6,9,11,3,2] [] [] t168554 = true := by
  decide +kernel
def t168553 : CertTree := (.conflictDup 3 5 5 7)
theorem t168553_ok : checkTreeNode 11 72 12 [1,7,10,4,11,6,9,0,3,2] [] [] t168553 = true := by
  decide +kernel
def t168552 : CertTree := (.branch false t196887 [(4,t196888),(7,t196889)])
theorem t168552_ok : checkTreeNode 11 72 12 [1,7,10,4,0,6,9,0,3,2] [11] [] t168552 = true := by
  dsimp only [t168552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196887_ok,t196888_ok,t196889_ok]
  decide +kernel
def t168551 : CertTree := (.branch false t196884 [(2,t196885),(4,t196886)])
theorem t168551_ok : checkTreeNode 11 72 12 [1,7,0,4,0,6,9,11,3,2] [10] [] t168551 = true := by
  dsimp only [t168551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196884_ok,t196885_ok,t196886_ok]
  decide +kernel
def t168550 : CertTree := (.conflictDup 3 5 5 7)
theorem t168550_ok : checkTreeNode 11 72 12 [1,7,0,4,11,6,9,0,3,2] [10] [] t168550 = true := by
  decide +kernel
def t168549 : CertTree := (.conflictDup 2 4 5 7)
theorem t168549_ok : checkTreeNode 11 72 12 [1,7,11,4,0,6,9,0,3,2] [10] [] t168549 = true := by
  decide +kernel
def t168548 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t168548_ok : checkTreeNode 11 72 12 [1,7,0,4,0,6,9,0,3,2] [11,10] [] t168548 = true := by
  decide +kernel
def t168547 : CertTree := (.conflictDup 5 7 7 10)
theorem t168547_ok : checkTreeNode 11 72 12 [1,7,0,4,9,6,10,11,3,2] [] [] t168547 = true := by
  decide +kernel
def t168546 : CertTree := (.conflictDup 2 4 4 6)
theorem t168546_ok : checkTreeNode 11 72 12 [1,7,11,4,9,6,10,0,3,2] [] [] t168546 = true := by
  decide +kernel
def t168545 : CertTree := (.branch false t196881 [(2,t196882),(7,t196883)])
theorem t168545_ok : checkTreeNode 11 72 12 [1,7,0,4,9,6,10,0,3,2] [11] [] t168545 = true := by
  dsimp only [t168545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196881_ok,t196882_ok,t196883_ok]
  decide +kernel
def t168544 : CertTree := (.conflictDup 2 4 7 9)
theorem t168544_ok : checkTreeNode 11 72 12 [1,7,10,4,9,6,0,11,3,2] [] [] t168544 = true := by
  decide +kernel
def t168543 : CertTree := (.conflictDup 1 3 5 7)
theorem t168543_ok : checkTreeNode 11 72 12 [1,7,10,4,9,6,11,0,3,2] [] [] t168543 = true := by
  decide +kernel
def t168542 : CertTree := (.dual 5 [(1,p 0x153c739839ca),(1,p 0x89e39cc)] [])
theorem t168542_ok : checkTreeNode 11 72 12 [1,7,10,4,9,6,0,0,3,2] [11] [] t168542 = true := by
  decide +kernel
def t168541 : CertTree := (.dual 2 [(1,p 0x3c739820c6)] [])
theorem t168541_ok : checkTreeNode 11 72 12 [1,7,0,4,9,6,0,11,3,2] [10] [] t168541 = true := by
  decide +kernel
def t168540 : CertTree := (.branch false t196878 [(2,t196879),(7,t196880)])
theorem t168540_ok : checkTreeNode 11 72 12 [1,7,0,4,9,6,11,0,3,2] [10] [] t168540 = true := by
  dsimp only [t168540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196878_ok,t196879_ok,t196880_ok]
  decide +kernel
def t168539 : CertTree := (.conflictDup 2 4 4 6)
theorem t168539_ok : checkTreeNode 11 72 12 [1,7,11,4,9,6,0,0,3,2] [10] [] t168539 = true := by
  decide +kernel
def t168538 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t168538_ok : checkTreeNode 11 72 12 [1,7,0,4,9,6,0,0,3,2] [11,10] [] t168538 = true := by
  decide +kernel
def t168537 : CertTree := (.branch false t196875 [(2,t196876),(4,t196877)])
theorem t168537_ok : checkTreeNode 11 72 12 [1,7,0,4,0,6,11,10,3,2] [9] [] t168537 = true := by
  dsimp only [t168537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196875_ok,t196876_ok,t196877_ok]
  decide +kernel
def t168536 : CertTree := (.conflictDup 3 5 7 10)
theorem t168536_ok : checkTreeNode 11 72 12 [1,7,0,4,11,6,0,10,3,2] [9] [] t168536 = true := by
  decide +kernel
def t168535 : CertTree := (.conflictDup 2 4 7 10)
theorem t168535_ok : checkTreeNode 11 72 12 [1,7,11,4,0,6,0,10,3,2] [9] [] t168535 = true := by
  decide +kernel
def t168534 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t168534_ok : checkTreeNode 11 72 12 [1,7,0,4,0,6,0,10,3,2] [11,9] [] t168534 = true := by
  decide +kernel
def t168533 : CertTree := (.conflictDup 5 7 7 10)
theorem t168533_ok : checkTreeNode 11 72 12 [1,7,0,4,0,6,10,11,3,2] [9] [] t168533 = true := by
  decide +kernel
def t168532 : CertTree := (.branch false t196872 [(2,t196873),(7,t196874)])
theorem t168532_ok : checkTreeNode 11 72 12 [1,7,0,4,11,6,10,0,3,2] [9] [] t168532 = true := by
  dsimp only [t168532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196872_ok,t196873_ok,t196874_ok]
  decide +kernel
def t168531 : CertTree := (.branch false t196869 [(4,t196870),(7,t196871)])
theorem t168531_ok : checkTreeNode 11 72 12 [1,7,11,4,0,6,10,0,3,2] [9] [] t168531 = true := by
  dsimp only [t168531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196869_ok,t196870_ok,t196871_ok]
  decide +kernel
def t168530 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t168530_ok : checkTreeNode 11 72 12 [1,7,0,4,0,6,10,0,3,2] [11,9] [] t168530 = true := by
  decide +kernel
def t168529 : CertTree := (.conflictDup 4 6 7 10)
theorem t168529_ok : checkTreeNode 11 72 12 [1,7,0,4,10,6,0,11,3,2] [9] [] t168529 = true := by
  decide +kernel
def t168528 : CertTree := (.branch false t196866 [(2,t196867),(7,t196868)])
theorem t168528_ok : checkTreeNode 11 72 12 [1,7,0,4,10,6,11,0,3,2] [9] [] t168528 = true := by
  dsimp only [t168528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196866_ok,t196867_ok,t196868_ok]
  decide +kernel
def t168527 : CertTree := (.dual 3 [(1,p 0x153c739839ca)] [])
theorem t168527_ok : checkTreeNode 11 72 12 [1,7,11,4,10,6,0,0,3,2] [9] [] t168527 = true := by
  decide +kernel
def t168526 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t168526_ok : checkTreeNode 11 72 12 [1,7,0,4,10,6,0,0,3,2] [11,9] [] t168526 = true := by
  decide +kernel
def t168525 : CertTree := (.conflictDup 5 7 7 10)
theorem t168525_ok : checkTreeNode 11 72 12 [1,8,0,4,0,6,10,11,3,2] [7] [] t168525 = true := by
  decide +kernel
def t168524 : CertTree := (.branch false t196863 [(2,t196864),(7,t196865)])
theorem t168524_ok : checkTreeNode 11 72 12 [1,8,0,4,11,6,10,0,3,2] [7] [] t168524 = true := by
  dsimp only [t168524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196863_ok,t196864_ok,t196865_ok]
  decide +kernel
def t168523 : CertTree := (.branch false t196860 [(4,t196861),(7,t196862)])
theorem t168523_ok : checkTreeNode 11 72 12 [1,8,11,4,0,6,10,0,3,2] [7] [] t168523 = true := by
  dsimp only [t168523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196860_ok,t196861_ok,t196862_ok]
  decide +kernel
def t168522 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t168522_ok : checkTreeNode 11 72 12 [1,8,0,4,0,6,10,0,3,2] [11,7] [] t168522 = true := by
  decide +kernel
def t168521 : CertTree := (.conflictDup 4 6 7 10)
theorem t168521_ok : checkTreeNode 11 72 12 [1,8,0,4,10,6,0,11,3,2] [7] [] t168521 = true := by
  decide +kernel
def t168520 : CertTree := (.branch false t196857 [(2,t196858),(7,t196859)])
theorem t168520_ok : checkTreeNode 11 72 12 [1,8,0,4,10,6,11,0,3,2] [7] [] t168520 = true := by
  dsimp only [t168520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196857_ok,t196858_ok,t196859_ok]
  decide +kernel
def t168519 : CertTree := (.conflictDup 0 3 3 6)
theorem t168519_ok : checkTreeNode 11 72 12 [1,8,11,4,10,6,0,0,3,2] [7] [] t168519 = true := by
  decide +kernel
def t168518 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t168518_ok : checkTreeNode 11 72 12 [1,8,0,4,10,6,0,0,3,2] [11,7] [] t168518 = true := by
  decide +kernel
def t132002 : CertTree := (.branch false t168589 [(1,t168590),(4,t168591)])
theorem t132002_ok : checkTreeNode 11 72 11 [1,0,9,4,0,6,8,7,3,2] [] [] t132002 = true := by
  dsimp only [t132002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168589_ok,t168590_ok,t168591_ok]
  decide +kernel
def t132001 : CertTree := (.branch false t168585 [(2,t168586),(4,t168587),(6,t168588)])
theorem t132001_ok : checkTreeNode 11 72 11 [1,8,0,4,0,6,0,7,3,2] [] [] t132001 = true := by
  dsimp only [t132001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168585_ok,t168586_ok,t168587_ok,t168588_ok]
  decide +kernel
def t132000 : CertTree := (.branch false t168582 [(2,t168583),(7,t168584)])
theorem t132000_ok : checkTreeNode 11 72 11 [1,9,0,4,8,6,7,0,3,2] [] [] t132000 = true := by
  dsimp only [t132000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168582_ok,t168583_ok,t168584_ok]
  decide +kernel
def t131999 : CertTree := (.branch false t168579 [(4,t168580),(7,t168581)])
theorem t131999_ok : checkTreeNode 11 72 11 [1,9,8,4,0,6,7,0,3,2] [] [] t131999 = true := by
  dsimp only [t131999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168579_ok,t168580_ok,t168581_ok]
  decide +kernel
def t131998 : CertTree := (.conflictDup 5 7 7 9)
theorem t131998_ok : checkTreeNode 11 72 11 [1,8,0,4,0,6,7,10,3,2] [] [] t131998 = true := by
  decide +kernel
def t131997 : CertTree := (.branch false t168576 [(2,t168577),(7,t168578)])
theorem t131997_ok : checkTreeNode 11 72 11 [1,8,0,4,10,6,7,0,3,2] [] [] t131997 = true := by
  dsimp only [t131997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168576_ok,t168577_ok,t168578_ok]
  decide +kernel
def t131996 : CertTree := (.branch false t168573 [(4,t168574),(7,t168575)])
theorem t131996_ok : checkTreeNode 11 72 11 [1,8,10,4,0,6,7,0,3,2] [] [] t131996 = true := by
  dsimp only [t131996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168573_ok,t168574_ok,t168575_ok]
  decide +kernel
def t131995 : CertTree := (.branch false t168569 [(2,t168570),(4,t168571),(7,t168572)])
theorem t131995_ok : checkTreeNode 11 72 11 [1,8,0,4,0,6,7,0,3,2] [10] [] t131995 = true := by
  dsimp only [t131995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168569_ok,t168570_ok,t168571_ok,t168572_ok]
  decide +kernel
def t131994 : CertTree := (.advance 3 5 t168568)
theorem t131994_ok : checkTreeNode 11 72 11 [1,9,0,4,7,6,8,0,3,2] [] [] t131994 = true := by
  dsimp only [t131994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168568_ok]
  decide +kernel
def t131993 : CertTree := (.conflictDup 5 7 7 10)
theorem t131993_ok : checkTreeNode 11 72 11 [1,0,8,4,7,6,9,10,3,2] [] [] t131993 = true := by
  decide +kernel
def t131992 : CertTree := (.conflictDup 1 4 4 7)
theorem t131992_ok : checkTreeNode 11 72 11 [1,10,8,4,7,6,9,0,3,2] [] [] t131992 = true := by
  decide +kernel
def t131991 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t131991_ok : checkTreeNode 11 72 11 [1,0,8,4,7,6,9,0,3,2] [10] [] t131991 = true := by
  decide +kernel
def t131990 : CertTree := (.conflictDup 4 6 7 9)
theorem t131990_ok : checkTreeNode 11 72 11 [1,8,0,4,7,6,0,10,3,2] [] [] t131990 = true := by
  decide +kernel
def t131989 : CertTree := (.advance 3 5 t168567)
theorem t131989_ok : checkTreeNode 11 72 11 [1,8,0,4,7,6,10,0,3,2] [] [] t131989 = true := by
  dsimp only [t131989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168567_ok]
  decide +kernel
def t131988 : CertTree := (.advance 3 5 t168566)
theorem t131988_ok : checkTreeNode 11 72 11 [1,8,10,4,7,6,0,0,3,2] [] [] t131988 = true := by
  dsimp only [t131988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168566_ok]
  decide +kernel
def t131987 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t131987_ok : checkTreeNode 11 72 11 [1,8,0,4,7,6,0,0,3,2] [10] [] t131987 = true := by
  decide +kernel
def t131986 : CertTree := (.conflictDup 4 6 7 10)
theorem t131986_ok : checkTreeNode 11 72 11 [1,0,7,4,9,6,8,10,3,2] [] [] t131986 = true := by
  decide +kernel
def t131985 : CertTree := (.conflictDup 0 2 2 4)
theorem t131985_ok : checkTreeNode 11 72 11 [1,10,7,4,9,6,8,0,3,2] [] [] t131985 = true := by
  decide +kernel
def t131984 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t131984_ok : checkTreeNode 11 72 11 [1,0,7,4,9,6,8,0,3,2] [10] [] t131984 = true := by
  decide +kernel
def t131983 : CertTree := (.advance 2 4 t168565)
theorem t131983_ok : checkTreeNode 11 72 11 [1,9,7,4,0,6,8,0,3,2] [] [] t131983 = true := by
  dsimp only [t131983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168565_ok]
  decide +kernel
def t131982 : CertTree := (.conflictDup 5 7 7 10)
theorem t131982_ok : checkTreeNode 11 72 11 [1,0,7,4,8,6,9,10,3,2] [] [] t131982 = true := by
  decide +kernel
def t131981 : CertTree := (.conflictDup 0 3 3 6)
theorem t131981_ok : checkTreeNode 11 72 11 [1,10,7,4,8,6,9,0,3,2] [] [] t131981 = true := by
  decide +kernel
def t131980 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t131980_ok : checkTreeNode 11 72 11 [1,0,7,4,8,6,9,0,3,2] [10] [] t131980 = true := by
  decide +kernel
def t131979 : CertTree := (.conflictDup 1 3 7 10)
theorem t131979_ok : checkTreeNode 11 72 11 [1,8,7,4,0,6,0,10,3,2] [] [] t131979 = true := by
  decide +kernel
def t131978 : CertTree := (.conflictDup 0 3 5 7)
theorem t131978_ok : checkTreeNode 11 72 11 [1,8,7,4,0,6,10,0,3,2] [] [] t131978 = true := by
  decide +kernel
def t131977 : CertTree := (.conflictDup 0 3 4 6)
theorem t131977_ok : checkTreeNode 11 72 11 [1,8,7,4,10,6,0,0,3,2] [] [] t131977 = true := by
  decide +kernel
def t131976 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148)] [])
theorem t131976_ok : checkTreeNode 11 72 11 [1,8,7,4,0,6,0,0,3,2] [10] [] t131976 = true := by
  decide +kernel
def t131975 : CertTree := (.branch false t168562 [(2,t168563),(4,t168564)])
theorem t131975_ok : checkTreeNode 11 72 11 [1,7,0,4,0,6,10,9,3,2] [] [] t131975 = true := by
  dsimp only [t131975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168562_ok,t168563_ok,t168564_ok]
  decide +kernel
def t131974 : CertTree := (.conflictDup 3 5 7 10)
theorem t131974_ok : checkTreeNode 11 72 11 [1,7,0,4,10,6,0,9,3,2] [] [] t131974 = true := by
  decide +kernel
def t131973 : CertTree := (.conflictDup 2 4 7 10)
theorem t131973_ok : checkTreeNode 11 72 11 [1,7,10,4,0,6,0,9,3,2] [] [] t131973 = true := by
  decide +kernel
def t131972 : CertTree := (.branch false t168558 [(2,t168559),(4,t168560),(6,t168561)])
theorem t131972_ok : checkTreeNode 11 72 11 [1,7,0,4,0,6,0,9,3,2] [10] [] t131972 = true := by
  dsimp only [t131972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168558_ok,t168559_ok,t168560_ok,t168561_ok]
  decide +kernel
def t131971 : CertTree := (.conflictDup 5 7 7 10)
theorem t131971_ok : checkTreeNode 11 72 11 [1,7,0,4,0,6,9,10,3,2] [] [] t131971 = true := by
  decide +kernel
def t131970 : CertTree := (.branch false t168555 [(2,t168556),(7,t168557)])
theorem t131970_ok : checkTreeNode 11 72 11 [1,7,0,4,10,6,9,0,3,2] [] [] t131970 = true := by
  dsimp only [t131970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168555_ok,t168556_ok,t168557_ok]
  decide +kernel
def t131969 : CertTree := (.branch false t168552 [(4,t168553),(7,t168554)])
theorem t131969_ok : checkTreeNode 11 72 11 [1,7,10,4,0,6,9,0,3,2] [] [] t131969 = true := by
  dsimp only [t131969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168552_ok,t168553_ok,t168554_ok]
  decide +kernel
def t131968 : CertTree := (.branch false t168548 [(2,t168549),(4,t168550),(7,t168551)])
theorem t131968_ok : checkTreeNode 11 72 11 [1,7,0,4,0,6,9,0,3,2] [10] [] t131968 = true := by
  dsimp only [t131968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168548_ok,t168549_ok,t168550_ok,t168551_ok]
  decide +kernel
def t131967 : CertTree := (.conflictDup 4 6 7 10)
theorem t131967_ok : checkTreeNode 11 72 11 [1,7,0,4,9,6,0,10,3,2] [] [] t131967 = true := by
  decide +kernel
def t131966 : CertTree := (.branch false t168545 [(2,t168546),(7,t168547)])
theorem t131966_ok : checkTreeNode 11 72 11 [1,7,0,4,9,6,10,0,3,2] [] [] t131966 = true := by
  dsimp only [t131966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168545_ok,t168546_ok,t168547_ok]
  decide +kernel
def t131965 : CertTree := (.branch false t168542 [(6,t168543),(7,t168544)])
theorem t131965_ok : checkTreeNode 11 72 11 [1,7,10,4,9,6,0,0,3,2] [] [] t131965 = true := by
  dsimp only [t131965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168542_ok,t168543_ok,t168544_ok]
  decide +kernel
def t131964 : CertTree := (.branch false t168538 [(2,t168539),(6,t168540),(7,t168541)])
theorem t131964_ok : checkTreeNode 11 72 11 [1,7,0,4,9,6,0,0,3,2] [10] [] t131964 = true := by
  dsimp only [t131964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168538_ok,t168539_ok,t168540_ok,t168541_ok]
  decide +kernel
def t131963 : CertTree := (.conflictDup 2 4 7 9)
theorem t131963_ok : checkTreeNode 11 72 11 [1,7,9,4,0,6,0,10,3,2] [] [] t131963 = true := by
  decide +kernel
def t131962 : CertTree := (.conflictDup 1 3 5 7)
theorem t131962_ok : checkTreeNode 11 72 11 [1,7,9,4,0,6,10,0,3,2] [] [] t131962 = true := by
  decide +kernel
def t131961 : CertTree := (.conflictDup 1 3 4 6)
theorem t131961_ok : checkTreeNode 11 72 11 [1,7,9,4,10,6,0,0,3,2] [] [] t131961 = true := by
  decide +kernel
def t131960 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148)] [])
theorem t131960_ok : checkTreeNode 11 72 11 [1,7,9,4,0,6,0,0,3,2] [10] [] t131960 = true := by
  decide +kernel
def t131959 : CertTree := (.branch false t168534 [(2,t168535),(4,t168536),(6,t168537)])
theorem t131959_ok : checkTreeNode 11 72 11 [1,7,0,4,0,6,0,10,3,2] [9] [] t131959 = true := by
  dsimp only [t131959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168534_ok,t168535_ok,t168536_ok,t168537_ok]
  decide +kernel
def t131958 : CertTree := (.branch false t168530 [(2,t168531),(4,t168532),(7,t168533)])
theorem t131958_ok : checkTreeNode 11 72 11 [1,7,0,4,0,6,10,0,3,2] [9] [] t131958 = true := by
  dsimp only [t131958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168530_ok,t168531_ok,t168532_ok,t168533_ok]
  decide +kernel
def t131957 : CertTree := (.branch false t168526 [(2,t168527),(6,t168528),(7,t168529)])
theorem t131957_ok : checkTreeNode 11 72 11 [1,7,0,4,10,6,0,0,3,2] [9] [] t131957 = true := by
  dsimp only [t131957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168526_ok,t168527_ok,t168528_ok,t168529_ok]
  decide +kernel
def t131956 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148)] [])
theorem t131956_ok : checkTreeNode 11 72 11 [1,7,10,4,0,6,0,0,3,2] [9] [] t131956 = true := by
  decide +kernel
def t131955 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t131955_ok : checkTreeNode 11 72 11 [1,7,0,4,0,6,0,0,3,2] [10,9] [] t131955 = true := by
  decide +kernel
def t131954 : CertTree := (.dual 10 [(1,p 0x1520e61a314824418820c2),(2,p 0x1e39cc34529020c6)] [])
theorem t131954_ok : checkTreeNode 11 72 11 [1,8,0,4,0,6,0,10,3,2] [7] [] t131954 = true := by
  decide +kernel
def t131953 : CertTree := (.branch false t168522 [(2,t168523),(4,t168524),(7,t168525)])
theorem t131953_ok : checkTreeNode 11 72 11 [1,8,0,4,0,6,10,0,3,2] [7] [] t131953 = true := by
  dsimp only [t131953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168522_ok,t168523_ok,t168524_ok,t168525_ok]
  decide +kernel
def t131952 : CertTree := (.branch false t168518 [(2,t168519),(6,t168520),(7,t168521)])
theorem t131952_ok : checkTreeNode 11 72 11 [1,8,0,4,10,6,0,0,3,2] [7] [] t131952 = true := by
  dsimp only [t131952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168518_ok,t168519_ok,t168520_ok,t168521_ok]
  decide +kernel
def t131951 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148)] [])
theorem t131951_ok : checkTreeNode 11 72 11 [1,8,10,4,0,6,0,0,3,2] [7] [] t131951 = true := by
  decide +kernel
def t131950 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t131950_ok : checkTreeNode 11 72 11 [1,8,0,4,0,6,0,0,3,2] [10,7] [] t131950 = true := by
  decide +kernel
def t92356 : CertTree := (.conflictDup 4 6 6 8)
theorem t92356_ok : checkTreeNode 11 72 10 [1,0,0,4,9,6,8,7,3,2] [] [] t92356 = true := by
  decide +kernel
def t92355 : CertTree := (.advance 7 9 t132002)
theorem t92355_ok : checkTreeNode 11 72 10 [1,0,9,4,0,6,8,7,3,2] [] [] t92355 = true := by
  dsimp only [t92355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132002_ok]
  decide +kernel
def t92354 : CertTree := (.conflictDup 0 2 7 9)
theorem t92354_ok : checkTreeNode 11 72 10 [1,9,0,4,0,6,8,7,3,2] [] [] t92354 = true := by
  decide +kernel
def t92353 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t92353_ok : checkTreeNode 11 72 10 [1,0,0,4,0,6,8,7,3,2] [9] [] t92353 = true := by
  decide +kernel
def t92352 : CertTree := (.advance 7 9 t132001)
theorem t92352_ok : checkTreeNode 11 72 10 [1,8,0,4,0,6,0,7,3,2] [] [] t92352 = true := by
  dsimp only [t92352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132001_ok]
  decide +kernel
def t92351 : CertTree := (.conflictDup 4 6 7 10)
theorem t92351_ok : checkTreeNode 11 72 10 [1,0,0,4,8,6,7,9,3,2] [] [] t92351 = true := by
  decide +kernel
def t92350 : CertTree := (.conflictDup 2 4 5 7)
theorem t92350_ok : checkTreeNode 11 72 10 [1,0,9,4,8,6,7,0,3,2] [] [] t92350 = true := by
  decide +kernel
def t92349 : CertTree := (.advance 0 2 t132000)
theorem t92349_ok : checkTreeNode 11 72 10 [1,9,0,4,8,6,7,0,3,2] [] [] t92349 = true := by
  dsimp only [t92349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132000_ok]
  decide +kernel
def t92348 : CertTree := (.dual 8 [(1,p 0xa9483884185922082),(1,p 0x842038a1082)] [])
theorem t92348_ok : checkTreeNode 11 72 10 [1,0,0,4,8,6,7,0,3,2] [9] [] t92348 = true := by
  decide +kernel
def t92347 : CertTree := (.conflictDup 2 4 7 9)
theorem t92347_ok : checkTreeNode 11 72 10 [1,0,8,4,0,6,7,9,3,2] [] [] t92347 = true := by
  decide +kernel
def t92346 : CertTree := (.conflictDup 3 5 5 7)
theorem t92346_ok : checkTreeNode 11 72 10 [1,0,8,4,9,6,7,0,3,2] [] [] t92346 = true := by
  decide +kernel
def t92345 : CertTree := (.advance 0 2 t131999)
theorem t92345_ok : checkTreeNode 11 72 10 [1,9,8,4,0,6,7,0,3,2] [] [] t92345 = true := by
  dsimp only [t92345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131999_ok]
  decide +kernel
def t92344 : CertTree := (.dual 10003 [(714,p 0x2a520e21061e314818a3122082),(715,p 0x2a520e21061e314814a3122082),(714,p 0x14a50a1082)] [])
theorem t92344_ok : checkTreeNode 11 72 10 [1,0,8,4,0,6,7,0,3,2] [9] [] t92344 = true := by
  decide +kernel
def t92343 : CertTree := (.branch false t131995 [(2,t131996),(4,t131997),(7,t131998)])
theorem t92343_ok : checkTreeNode 11 72 10 [1,8,0,4,0,6,7,0,3,2] [] [] t92343 = true := by
  dsimp only [t92343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131995_ok,t131996_ok,t131997_ok,t131998_ok]
  decide +kernel
def t92342 : CertTree := (.conflictDup 5 7 7 10)
theorem t92342_ok : checkTreeNode 11 72 10 [1,0,0,4,7,6,8,9,3,2] [] [] t92342 = true := by
  decide +kernel
def t92341 : CertTree := (.conflictDup 2 4 4 6)
theorem t92341_ok : checkTreeNode 11 72 10 [1,0,9,4,7,6,8,0,3,2] [] [] t92341 = true := by
  decide +kernel
def t92340 : CertTree := (.advance 0 2 t131994)
theorem t92340_ok : checkTreeNode 11 72 10 [1,9,0,4,7,6,8,0,3,2] [] [] t92340 = true := by
  dsimp only [t92340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131994_ok]
  decide +kernel
def t92339 : CertTree := (.dual 16 [(1,p 0xa9483884186962882),(3,p 0xa42048a1082),(1,p 0xa1082)] [])
theorem t92339_ok : checkTreeNode 11 72 10 [1,0,0,4,7,6,8,0,3,2] [9] [] t92339 = true := by
  decide +kernel
def t92338 : CertTree := (.conflictDup 2 4 7 9)
theorem t92338_ok : checkTreeNode 11 72 10 [1,0,8,4,7,6,0,9,3,2] [] [] t92338 = true := by
  decide +kernel
def t92337 : CertTree := (.branch false t131991 [(1,t131992),(7,t131993)])
theorem t92337_ok : checkTreeNode 11 72 10 [1,0,8,4,7,6,9,0,3,2] [] [] t92337 = true := by
  dsimp only [t92337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131991_ok,t131992_ok,t131993_ok]
  decide +kernel
def t92336 : CertTree := (.conflictDup 1 3 3 6)
theorem t92336_ok : checkTreeNode 11 72 10 [1,9,8,4,7,6,0,0,3,2] [] [] t92336 = true := by
  decide +kernel
def t92335 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92335_ok : checkTreeNode 11 72 10 [1,0,8,4,7,6,0,0,3,2] [9] [] t92335 = true := by
  decide +kernel
def t92334 : CertTree := (.branch false t131987 [(2,t131988),(6,t131989),(7,t131990)])
theorem t92334_ok : checkTreeNode 11 72 10 [1,8,0,4,7,6,0,0,3,2] [] [] t92334 = true := by
  dsimp only [t92334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131987_ok,t131988_ok,t131989_ok,t131990_ok]
  decide +kernel
def t92333 : CertTree := (.conflictDup 5 7 7 10)
theorem t92333_ok : checkTreeNode 11 72 10 [1,0,7,4,0,6,8,9,3,2] [] [] t92333 = true := by
  decide +kernel
def t92332 : CertTree := (.branch false t131984 [(1,t131985),(7,t131986)])
theorem t92332_ok : checkTreeNode 11 72 10 [1,0,7,4,9,6,8,0,3,2] [] [] t92332 = true := by
  dsimp only [t92332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131984_ok,t131985_ok,t131986_ok]
  decide +kernel
def t92331 : CertTree := (.advance 0 2 t131983)
theorem t92331_ok : checkTreeNode 11 72 10 [1,9,7,4,0,6,8,0,3,2] [] [] t92331 = true := by
  dsimp only [t92331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131983_ok]
  decide +kernel
def t92330 : CertTree := (.dual 10003 [(714,p 0x2a520e21061e314818a3122082),(715,p 0x2a520e21061e314814a3122082),(714,p 0x14a50a1082)] [])
theorem t92330_ok : checkTreeNode 11 72 10 [1,0,7,4,0,6,8,0,3,2] [9] [] t92330 = true := by
  decide +kernel
def t92329 : CertTree := (.conflictDup 4 6 7 10)
theorem t92329_ok : checkTreeNode 11 72 10 [1,0,7,4,8,6,0,9,3,2] [] [] t92329 = true := by
  decide +kernel
def t92328 : CertTree := (.branch false t131980 [(1,t131981),(7,t131982)])
theorem t92328_ok : checkTreeNode 11 72 10 [1,0,7,4,8,6,9,0,3,2] [] [] t92328 = true := by
  dsimp only [t92328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131980_ok,t131981_ok,t131982_ok]
  decide +kernel
def t92327 : CertTree := (.dual 10000 [(3333,p 0xa9e39cc),(3334,p 0x39ce)] [])
theorem t92327_ok : checkTreeNode 11 72 10 [1,9,7,4,8,6,0,0,3,2] [] [] t92327 = true := by
  decide +kernel
def t92326 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92326_ok : checkTreeNode 11 72 10 [1,0,7,4,8,6,0,0,3,2] [9] [] t92326 = true := by
  decide +kernel
def t92325 : CertTree := (.branch false t131976 [(4,t131977),(6,t131978),(7,t131979)])
theorem t92325_ok : checkTreeNode 11 72 10 [1,8,7,4,0,6,0,0,3,2] [] [] t92325 = true := by
  dsimp only [t92325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131976_ok,t131977_ok,t131978_ok,t131979_ok]
  decide +kernel
def t92324 : CertTree := (.branch false t131972 [(2,t131973),(4,t131974),(6,t131975)])
theorem t92324_ok : checkTreeNode 11 72 10 [1,7,0,4,0,6,0,9,3,2] [] [] t92324 = true := by
  dsimp only [t92324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131972_ok,t131973_ok,t131974_ok,t131975_ok]
  decide +kernel
def t92323 : CertTree := (.branch false t131968 [(2,t131969),(4,t131970),(7,t131971)])
theorem t92323_ok : checkTreeNode 11 72 10 [1,7,0,4,0,6,9,0,3,2] [] [] t92323 = true := by
  dsimp only [t92323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131968_ok,t131969_ok,t131970_ok,t131971_ok]
  decide +kernel
def t92322 : CertTree := (.branch false t131964 [(2,t131965),(6,t131966),(7,t131967)])
theorem t92322_ok : checkTreeNode 11 72 10 [1,7,0,4,9,6,0,0,3,2] [] [] t92322 = true := by
  dsimp only [t92322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131964_ok,t131965_ok,t131966_ok,t131967_ok]
  decide +kernel
def t92321 : CertTree := (.branch false t131960 [(4,t131961),(6,t131962),(7,t131963)])
theorem t92321_ok : checkTreeNode 11 72 10 [1,7,9,4,0,6,0,0,3,2] [] [] t92321 = true := by
  dsimp only [t92321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131960_ok,t131961_ok,t131962_ok,t131963_ok]
  decide +kernel
def t92320 : CertTree := (.branch false t131955 [(2,t131956),(4,t131957),(6,t131958),(7,t131959)])
theorem t92320_ok : checkTreeNode 11 72 10 [1,7,0,4,0,6,0,0,3,2] [9] [] t92320 = true := by
  dsimp only [t92320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131955_ok,t131956_ok,t131957_ok,t131958_ok,t131959_ok]
  decide +kernel
def t92319 : CertTree := (.branch false t131950 [(2,t131951),(4,t131952),(6,t131953),(7,t131954)])
theorem t92319_ok : checkTreeNode 11 72 10 [1,8,0,4,0,6,0,0,3,2] [7] [] t92319 = true := by
  dsimp only [t92319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131950_ok,t131951_ok,t131952_ok,t131953_ok,t131954_ok]
  decide +kernel
def t55891 : CertTree := (.branch false t92353 [(1,t92354),(2,t92355),(4,t92356)])
theorem t55891_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,8,7,3,2] [] [] t55891 = true := by
  dsimp only [t55891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92353_ok,t92354_ok,t92355_ok,t92356_ok]
  decide +kernel
def t55890 : CertTree := (.conflictDup 3 5 7 10)
theorem t55890_ok : checkTreeNode 11 72 9 [1,0,0,4,8,6,0,7,3,2] [] [] t55890 = true := by
  decide +kernel
def t55889 : CertTree := (.conflictDup 2 4 7 10)
theorem t55889_ok : checkTreeNode 11 72 9 [1,0,8,4,0,6,0,7,3,2] [] [] t55889 = true := by
  decide +kernel
def t55888 : CertTree := (.advance 0 2 t92352)
theorem t55888_ok : checkTreeNode 11 72 9 [1,8,0,4,0,6,0,7,3,2] [] [] t55888 = true := by
  dsimp only [t55888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92352_ok]
  decide +kernel
def t55887 : CertTree := (.dual 8 [(1,p 0x2a49cc3462904922082),(1,p 0x39ce34629048a1082)] [])
theorem t55887_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,0,7,3,2] [8] [] t55887 = true := by
  decide +kernel
def t55886 : CertTree := (.conflictDup 5 7 7 10)
theorem t55886_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,7,8,3,2] [] [] t55886 = true := by
  decide +kernel
def t55885 : CertTree := (.branch false t92348 [(1,t92349),(2,t92350),(7,t92351)])
theorem t55885_ok : checkTreeNode 11 72 9 [1,0,0,4,8,6,7,0,3,2] [] [] t55885 = true := by
  dsimp only [t55885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92348_ok,t92349_ok,t92350_ok,t92351_ok]
  decide +kernel
def t55884 : CertTree := (.branch false t92344 [(1,t92345),(4,t92346),(7,t92347)])
theorem t55884_ok : checkTreeNode 11 72 9 [1,0,8,4,0,6,7,0,3,2] [] [] t55884 = true := by
  dsimp only [t55884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92344_ok,t92345_ok,t92346_ok,t92347_ok]
  decide +kernel
def t55883 : CertTree := (.advance 0 2 t92343)
theorem t55883_ok : checkTreeNode 11 72 9 [1,8,0,4,0,6,7,0,3,2] [] [] t55883 = true := by
  dsimp only [t55883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92343_ok]
  decide +kernel
def t55882 : CertTree := (.dual 7 [(1,p 0x54a41c420c3c72905922082)] [])
theorem t55882_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,7,0,3,2] [8] [] t55882 = true := by
  decide +kernel
def t55881 : CertTree := (.conflictDup 4 6 7 10)
theorem t55881_ok : checkTreeNode 11 72 9 [1,0,0,4,7,6,0,8,3,2] [] [] t55881 = true := by
  decide +kernel
def t55880 : CertTree := (.branch false t92339 [(1,t92340),(2,t92341),(7,t92342)])
theorem t55880_ok : checkTreeNode 11 72 9 [1,0,0,4,7,6,8,0,3,2] [] [] t55880 = true := by
  dsimp only [t55880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92339_ok,t92340_ok,t92341_ok,t92342_ok]
  decide +kernel
def t55879 : CertTree := (.branch false t92335 [(1,t92336),(6,t92337),(7,t92338)])
theorem t55879_ok : checkTreeNode 11 72 9 [1,0,8,4,7,6,0,0,3,2] [] [] t55879 = true := by
  dsimp only [t55879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92335_ok,t92336_ok,t92337_ok,t92338_ok]
  decide +kernel
def t55878 : CertTree := (.advance 0 2 t92334)
theorem t55878_ok : checkTreeNode 11 72 9 [1,8,0,4,7,6,0,0,3,2] [] [] t55878 = true := by
  dsimp only [t55878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92334_ok]
  decide +kernel
def t55877 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t55877_ok : checkTreeNode 11 72 9 [1,0,0,4,7,6,0,0,3,2] [8] [] t55877 = true := by
  decide +kernel
def t55876 : CertTree := (.conflictDup 2 4 7 9)
theorem t55876_ok : checkTreeNode 11 72 9 [1,0,7,4,0,6,0,8,3,2] [] [] t55876 = true := by
  decide +kernel
def t55875 : CertTree := (.branch false t92330 [(1,t92331),(4,t92332),(7,t92333)])
theorem t55875_ok : checkTreeNode 11 72 9 [1,0,7,4,0,6,8,0,3,2] [] [] t55875 = true := by
  dsimp only [t55875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92330_ok,t92331_ok,t92332_ok,t92333_ok]
  decide +kernel
def t55874 : CertTree := (.branch false t92326 [(1,t92327),(6,t92328),(7,t92329)])
theorem t55874_ok : checkTreeNode 11 72 9 [1,0,7,4,8,6,0,0,3,2] [] [] t55874 = true := by
  dsimp only [t55874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92326_ok,t92327_ok,t92328_ok,t92329_ok]
  decide +kernel
def t55873 : CertTree := (.advance 0 2 t92325)
theorem t55873_ok : checkTreeNode 11 72 9 [1,8,7,4,0,6,0,0,3,2] [] [] t55873 = true := by
  dsimp only [t55873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92325_ok]
  decide +kernel
def t55872 : CertTree := (.dual 10001 [(349,p 0x55520e61e314818a3122082),(814,p 0x55520e61e314814a3122082),(349,p 0x5511ce61e314814a3122082),(116,p 0x2a78e730d14a40e1882),(116,p 0x89e39cc18a50e1882)] [])
theorem t55872_ok : checkTreeNode 11 72 9 [1,0,7,4,0,6,0,0,3,2] [8] [] t55872 = true := by
  decide +kernel
def t55871 : CertTree := (.branch false t92320 [(2,t92321),(4,t92322),(6,t92323),(7,t92324)])
theorem t55871_ok : checkTreeNode 11 72 9 [1,7,0,4,0,6,0,0,3,2] [] [] t55871 = true := by
  dsimp only [t55871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92320_ok,t92321_ok,t92322_ok,t92323_ok,t92324_ok]
  decide +kernel
def t55870 : CertTree := (.dual 16 [(2,p 0x2a41cc3c62905922082),(1,p 0x1e39cc34629048a1082)] [])
theorem t55870_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,0,8,3,2] [7] [] t55870 = true := by
  decide +kernel
def t55869 : CertTree := (.dual 7 [(1,p 0x54a41c420c3c72905922082)] [])
theorem t55869_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,8,0,3,2] [7] [] t55869 = true := by
  decide +kernel
def t55868 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t55868_ok : checkTreeNode 11 72 9 [1,0,0,4,8,6,0,0,3,2] [7] [] t55868 = true := by
  decide +kernel
def t55867 : CertTree := (.dual 10001 [(349,p 0x55520e61e314818a3122082),(814,p 0x55520e61e314814a3122082),(349,p 0x5511ce61e314814a3122082),(116,p 0x2a78e730d14a40e1882),(116,p 0x89e39cc18a50e1882)] [])
theorem t55867_ok : checkTreeNode 11 72 9 [1,0,8,4,0,6,0,0,3,2] [7] [] t55867 = true := by
  decide +kernel
def t55866 : CertTree := (.advance 0 2 t92319)
theorem t55866_ok : checkTreeNode 11 72 9 [1,8,0,4,0,6,0,0,3,2] [7] [] t55866 = true := by
  dsimp only [t55866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92319_ok]
  decide +kernel
def t55865 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55865_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,0,0,3,2] [8,7] [] t55865 = true := by
  decide +kernel
def t28850 : CertTree := (.branch false t55887 [(1,t55888),(2,t55889),(4,t55890),(6,t55891)])
theorem t28850_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,0,7,3,2] [] [] t28850 = true := by
  dsimp only [t28850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55887_ok,t55888_ok,t55889_ok,t55890_ok,t55891_ok]
  decide +kernel
def t28849 : CertTree := (.branch false t55882 [(1,t55883),(2,t55884),(4,t55885),(7,t55886)])
theorem t28849_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,7,0,3,2] [] [] t28849 = true := by
  dsimp only [t28849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55882_ok,t55883_ok,t55884_ok,t55885_ok,t55886_ok]
  decide +kernel
def t28848 : CertTree := (.branch false t55877 [(1,t55878),(2,t55879),(6,t55880),(7,t55881)])
theorem t28848_ok : checkTreeNode 11 72 8 [1,0,0,4,7,6,0,0,3,2] [] [] t28848 = true := by
  dsimp only [t28848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55877_ok,t55878_ok,t55879_ok,t55880_ok,t55881_ok]
  decide +kernel
def t28847 : CertTree := (.branch false t55872 [(1,t55873),(4,t55874),(6,t55875),(7,t55876)])
theorem t28847_ok : checkTreeNode 11 72 8 [1,0,7,4,0,6,0,0,3,2] [] [] t28847 = true := by
  dsimp only [t28847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55872_ok,t55873_ok,t55874_ok,t55875_ok,t55876_ok]
  decide +kernel
def t28846 : CertTree := (.advance 0 2 t55871)
theorem t28846_ok : checkTreeNode 11 72 8 [1,7,0,4,0,6,0,0,3,2] [] [] t28846 = true := by
  dsimp only [t28846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55871_ok]
  decide +kernel
def t28845 : CertTree := (.branch false t55865 [(1,t55866),(2,t55867),(4,t55868),(6,t55869),(7,t55870)])
theorem t28845_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,0,0,3,2] [7] [] t28845 = true := by
  dsimp only [t28845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55865_ok,t55866_ok,t55867_ok,t55868_ok,t55869_ok,t55870_ok]
  decide +kernel
def t12057 : CertTree := (.branch false t28845 [(1,t28846),(2,t28847),(4,t28848),(6,t28849),(7,t28850)])
theorem t12057_ok : checkTreeNode 11 72 7 [1,0,0,4,0,6,0,0,3,2] [] [] t12057 = true := by
  dsimp only [t12057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28845_ok,t28846_ok,t28847_ok,t28848_ok,t28849_ok,t28850_ok]
  decide +kernel
end Pure11L72
