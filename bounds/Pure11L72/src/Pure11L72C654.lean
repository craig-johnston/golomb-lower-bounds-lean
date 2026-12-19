import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226020 : CertTree := (.conflictDup 2 5 5 8)
theorem t226020_ok : checkTreeNode 11 72 16 [1,4,15,2,9,8,12,6,7,3] [14] [] t226020 = true := by
  decide +kernel
def t226019 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226019_ok : checkTreeNode 11 72 16 [1,4,0,2,9,8,12,6,7,3] [15,14] [] t226019 = true := by
  decide +kernel
def t226018 : CertTree := (.conflictDup 1 5 6 10)
theorem t226018_ok : checkTreeNode 11 72 16 [1,4,15,2,9,8,14,6,7,3] [12] [] t226018 = true := by
  decide +kernel
def t226017 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226017_ok : checkTreeNode 11 72 16 [1,4,0,2,9,8,14,6,7,3] [15,12] [] t226017 = true := by
  decide +kernel
def t226016 : CertTree := (.conflictDup 2 4 7 10)
theorem t226016_ok : checkTreeNode 11 72 16 [1,4,15,2,7,12,10,6,8,3] [13] [] t226016 = true := by
  decide +kernel
def t226015 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226015_ok : checkTreeNode 11 72 16 [1,4,0,2,7,12,10,6,8,3] [15,13] [] t226015 = true := by
  decide +kernel
def t220697 : CertTree := (.conflictDup 2 4 7 10)
theorem t220697_ok : checkTreeNode 11 72 15 [1,4,14,2,9,8,12,6,7,3] [] [] t220697 = true := by
  decide +kernel
def t220696 : CertTree := (.branch false t226019 [(2,t226020)])
theorem t220696_ok : checkTreeNode 11 72 15 [1,4,0,2,9,8,12,6,7,3] [14] [] t220696 = true := by
  dsimp only [t220696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226019_ok,t226020_ok]
  decide +kernel
def t220695 : CertTree := (.branch false t226017 [(2,t226018)])
theorem t220695_ok : checkTreeNode 11 72 15 [1,4,0,2,9,8,14,6,7,3] [12] [] t220695 = true := by
  dsimp only [t220695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226017_ok,t226018_ok]
  decide +kernel
def t220694 : CertTree := (.conflictDup 2 4 7 10)
theorem t220694_ok : checkTreeNode 11 72 15 [1,4,14,2,9,8,0,6,7,3] [12] [] t220694 = true := by
  decide +kernel
def t220693 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t220693_ok : checkTreeNode 11 72 15 [1,4,0,2,9,8,0,6,7,3] [14,12] [] t220693 = true := by
  decide +kernel
def t220692 : CertTree := (.branch false t226015 [(2,t226016)])
theorem t220692_ok : checkTreeNode 11 72 15 [1,4,0,2,7,12,10,6,8,3] [13] [] t220692 = true := by
  dsimp only [t220692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226015_ok,t226016_ok]
  decide +kernel
def t208564 : CertTree := (.branch false t220696 [(2,t220697)])
theorem t208564_ok : checkTreeNode 11 72 14 [1,4,0,2,9,8,12,6,7,3] [] [] t208564 = true := by
  dsimp only [t208564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220696_ok,t220697_ok]
  decide +kernel
def t208563 : CertTree := (.branch false t220693 [(2,t220694),(6,t220695)])
theorem t208563_ok : checkTreeNode 11 72 14 [1,4,0,2,9,8,0,6,7,3] [12] [] t208563 = true := by
  dsimp only [t208563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220693_ok,t220694_ok,t220695_ok]
  decide +kernel
def t208562 : CertTree := (.conflictDup 1 3 7 10)
theorem t208562_ok : checkTreeNode 11 72 14 [1,4,13,2,7,12,10,6,8,3] [] [] t208562 = true := by
  decide +kernel
def t208561 : CertTree := (.advance 7 9 t220692)
theorem t208561_ok : checkTreeNode 11 72 14 [1,4,0,2,7,12,10,6,8,3] [13] [] t208561 = true := by
  dsimp only [t208561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220692_ok]
  decide +kernel
def t185615 : CertTree := (.conflictDup 4 6 6 9)
theorem t185615_ok : checkTreeNode 11 72 13 [1,4,0,2,9,12,8,6,7,3] [] [] t185615 = true := by
  decide +kernel
def t185614 : CertTree := (.conflictDup 1 3 7 10)
theorem t185614_ok : checkTreeNode 11 72 13 [1,4,12,2,9,0,8,6,7,3] [] [] t185614 = true := by
  decide +kernel
def t185613 : CertTree := (.dual 10001 [(263,p 0x548314398834518828c2),(1053,p 0x44731431882c418820c2),(789,p 0x318c)] [])
theorem t185613_ok : checkTreeNode 11 72 13 [1,4,0,2,9,0,8,6,7,3] [12] [] t185613 = true := by
  decide +kernel
def t185612 : CertTree := (.advance 7 9 t208564)
theorem t185612_ok : checkTreeNode 11 72 13 [1,4,0,2,9,8,12,6,7,3] [] [] t185612 = true := by
  dsimp only [t185612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208564_ok]
  decide +kernel
def t185611 : CertTree := (.conflictDup 1 3 7 10)
theorem t185611_ok : checkTreeNode 11 72 13 [1,4,12,2,9,8,0,6,7,3] [] [] t185611 = true := by
  decide +kernel
def t185610 : CertTree := (.advance 7 9 t208563)
theorem t185610_ok : checkTreeNode 11 72 13 [1,4,0,2,9,8,0,6,7,3] [12] [] t185610 = true := by
  dsimp only [t185610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208563_ok]
  decide +kernel
def t185609 : CertTree := (.branch false t208561 [(2,t208562)])
theorem t185609_ok : checkTreeNode 11 72 13 [1,4,0,2,7,12,10,6,8,3] [] [] t185609 = true := by
  dsimp only [t185609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208561_ok,t208562_ok]
  decide +kernel
def t185608 : CertTree := (.conflictDup 0 3 7 10)
theorem t185608_ok : checkTreeNode 11 72 13 [1,4,12,2,7,0,10,6,8,3] [] [] t185608 = true := by
  decide +kernel
def t185607 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2)] [])
theorem t185607_ok : checkTreeNode 11 72 13 [1,4,0,2,7,0,10,6,8,3] [12] [] t185607 = true := by
  decide +kernel
def t185606 : CertTree := (.conflictDup 5 7 7 10)
theorem t185606_ok : checkTreeNode 11 72 13 [1,4,0,2,9,12,6,8,7,3] [] [] t185606 = true := by
  decide +kernel
def t185605 : CertTree := (.conflictDup 1 4 7 10)
theorem t185605_ok : checkTreeNode 11 72 13 [1,4,12,2,9,0,6,8,7,3] [] [] t185605 = true := by
  decide +kernel
def t185604 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2)] [])
theorem t185604_ok : checkTreeNode 11 72 13 [1,4,0,2,9,0,6,8,7,3] [12] [] t185604 = true := by
  decide +kernel
def t185603 : CertTree := (.conflictDup 3 6 7 9)
theorem t185603_ok : checkTreeNode 11 72 13 [1,4,0,2,9,8,6,12,7,3] [] [] t185603 = true := by
  decide +kernel
def t185602 : CertTree := (.conflictDup 2 4 5 7)
theorem t185602_ok : checkTreeNode 11 72 13 [1,4,12,2,9,8,6,0,7,3] [] [] t185602 = true := by
  decide +kernel
def t185601 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t185601_ok : checkTreeNode 11 72 13 [1,4,0,2,9,8,6,0,7,3] [12] [] t185601 = true := by
  decide +kernel
def t185600 : CertTree := (.conflictDup 2 4 8 10)
theorem t185600_ok : checkTreeNode 11 72 13 [1,4,12,2,8,9,6,7,11,3] [] [] t185600 = true := by
  decide +kernel
def t185599 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t185599_ok : checkTreeNode 11 72 13 [1,4,0,2,8,9,6,7,11,3] [12] [] t185599 = true := by
  decide +kernel
def t185598 : CertTree := (.conflictDup 3 6 7 10)
theorem t185598_ok : checkTreeNode 11 72 13 [1,4,0,2,7,12,6,10,8,3] [] [] t185598 = true := by
  decide +kernel
def t185597 : CertTree := (.conflictDup 2 5 7 10)
theorem t185597_ok : checkTreeNode 11 72 13 [1,4,12,2,7,0,6,10,8,3] [] [] t185597 = true := by
  decide +kernel
def t185596 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185596_ok : checkTreeNode 11 72 13 [1,4,0,2,7,0,6,10,8,3] [12] [] t185596 = true := by
  decide +kernel
def t185595 : CertTree := (.conflictDup 4 7 7 10)
theorem t185595_ok : checkTreeNode 11 72 13 [1,4,0,2,7,10,6,12,8,3] [] [] t185595 = true := by
  decide +kernel
def t185594 : CertTree := (.conflictDup 1 3 5 7)
theorem t185594_ok : checkTreeNode 11 72 13 [1,4,12,2,7,10,6,0,8,3] [] [] t185594 = true := by
  decide +kernel
def t185593 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t185593_ok : checkTreeNode 11 72 13 [1,4,0,2,7,10,6,0,8,3] [12] [] t185593 = true := by
  decide +kernel
def t153925 : CertTree := (.conflictDup 3 5 7 9)
theorem t153925_ok : checkTreeNode 11 72 12 [1,4,0,2,11,9,8,6,7,3] [] [] t153925 = true := by
  decide +kernel
def t153924 : CertTree := (.conflictDup 0 3 7 10)
theorem t153924_ok : checkTreeNode 11 72 12 [1,4,11,2,0,9,8,6,7,3] [] [] t153924 = true := by
  decide +kernel
def t153923 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t153923_ok : checkTreeNode 11 72 12 [1,4,0,2,0,9,8,6,7,3] [11] [] t153923 = true := by
  decide +kernel
def t153922 : CertTree := (.branch false t185613 [(2,t185614),(5,t185615)])
theorem t153922_ok : checkTreeNode 11 72 12 [1,4,0,2,9,0,8,6,7,3] [] [] t153922 = true := by
  dsimp only [t153922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185613_ok,t185614_ok,t185615_ok]
  decide +kernel
def t153921 : CertTree := (.conflictDup 3 5 7 9)
theorem t153921_ok : checkTreeNode 11 72 12 [1,4,0,2,11,8,9,6,7,3] [] [] t153921 = true := by
  decide +kernel
def t153920 : CertTree := (.conflictDup 0 3 7 10)
theorem t153920_ok : checkTreeNode 11 72 12 [1,4,11,2,0,8,9,6,7,3] [] [] t153920 = true := by
  decide +kernel
def t153919 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t153919_ok : checkTreeNode 11 72 12 [1,4,0,2,0,8,9,6,7,3] [11] [] t153919 = true := by
  decide +kernel
def t153918 : CertTree := (.branch false t185610 [(2,t185611),(6,t185612)])
theorem t153918_ok : checkTreeNode 11 72 12 [1,4,0,2,9,8,0,6,7,3] [] [] t153918 = true := by
  dsimp only [t153918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185610_ok,t185611_ok,t185612_ok]
  decide +kernel
def t153917 : CertTree := (.conflictDup 5 7 7 10)
theorem t153917_ok : checkTreeNode 11 72 12 [1,4,0,2,8,11,7,6,9,3] [] [] t153917 = true := by
  decide +kernel
def t153916 : CertTree := (.conflictDup 0 4 7 10)
theorem t153916_ok : checkTreeNode 11 72 12 [1,4,11,2,8,0,7,6,9,3] [] [] t153916 = true := by
  decide +kernel
def t153915 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153915_ok : checkTreeNode 11 72 12 [1,4,0,2,8,0,7,6,9,3] [11] [] t153915 = true := by
  decide +kernel
def t153914 : CertTree := (.conflictDup 4 6 7 9)
theorem t153914_ok : checkTreeNode 11 72 12 [1,4,0,2,8,9,7,6,11,3] [] [] t153914 = true := by
  decide +kernel
def t153913 : CertTree := (.conflictDup 2 4 6 8)
theorem t153913_ok : checkTreeNode 11 72 12 [1,4,11,2,8,9,7,6,0,3] [] [] t153913 = true := by
  decide +kernel
def t153912 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153912_ok : checkTreeNode 11 72 12 [1,4,0,2,8,9,7,6,0,3] [11] [] t153912 = true := by
  decide +kernel
def t153911 : CertTree := (.branch false t185607 [(2,t185608),(5,t185609)])
theorem t153911_ok : checkTreeNode 11 72 12 [1,4,0,2,7,0,10,6,8,3] [] [] t153911 = true := by
  dsimp only [t153911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185607_ok,t185608_ok,t185609_ok]
  decide +kernel
def t153910 : CertTree := (.conflictDup 5 7 7 10)
theorem t153910_ok : checkTreeNode 11 72 12 [1,4,0,2,7,11,8,6,10,3] [] [] t153910 = true := by
  decide +kernel
def t153909 : CertTree := (.conflictDup 2 4 8 10)
theorem t153909_ok : checkTreeNode 11 72 12 [1,4,11,2,7,0,8,6,10,3] [] [] t153909 = true := by
  decide +kernel
def t153908 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153908_ok : checkTreeNode 11 72 12 [1,4,0,2,7,0,8,6,10,3] [11] [] t153908 = true := by
  decide +kernel
def t153907 : CertTree := (.conflictDup 6 8 8 10)
theorem t153907_ok : checkTreeNode 11 72 12 [1,4,0,2,7,10,8,6,11,3] [] [] t153907 = true := by
  decide +kernel
def t153906 : CertTree := (.conflictDup 1 5 5 8)
theorem t153906_ok : checkTreeNode 11 72 12 [1,4,11,2,7,10,8,6,0,3] [] [] t153906 = true := by
  decide +kernel
def t153905 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153905_ok : checkTreeNode 11 72 12 [1,4,0,2,7,10,8,6,0,3] [11] [] t153905 = true := by
  decide +kernel
def t153904 : CertTree := (.conflictDup 5 7 7 10)
theorem t153904_ok : checkTreeNode 11 72 12 [1,4,0,2,7,8,11,6,10,3] [] [] t153904 = true := by
  decide +kernel
def t153903 : CertTree := (.conflictDup 2 4 8 10)
theorem t153903_ok : checkTreeNode 11 72 12 [1,4,11,2,7,8,0,6,10,3] [] [] t153903 = true := by
  decide +kernel
def t153902 : CertTree := (.dual 10002 [(370,p 0xa92730839441c834618830c2),(618,p 0xa90730739439c82c518828c2),(987,p 0x39ce)] [])
theorem t153902_ok : checkTreeNode 11 72 12 [1,4,0,2,7,8,0,6,10,3] [11] [] t153902 = true := by
  decide +kernel
def t153901 : CertTree := (.conflictDup 3 6 7 9)
theorem t153901_ok : checkTreeNode 11 72 12 [1,4,0,2,7,8,10,6,11,3] [] [] t153901 = true := by
  decide +kernel
def t153900 : CertTree := (.conflictDup 0 3 6 8)
theorem t153900_ok : checkTreeNode 11 72 12 [1,4,11,2,7,8,10,6,0,3] [] [] t153900 = true := by
  decide +kernel
def t153899 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153899_ok : checkTreeNode 11 72 12 [1,4,0,2,7,8,10,6,0,3] [11] [] t153899 = true := by
  decide +kernel
def t153898 : CertTree := (.branch false t185604 [(2,t185605),(5,t185606)])
theorem t153898_ok : checkTreeNode 11 72 12 [1,4,0,2,9,0,6,8,7,3] [] [] t153898 = true := by
  dsimp only [t153898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185604_ok,t185605_ok,t185606_ok]
  decide +kernel
def t153897 : CertTree := (.conflictDup 4 6 7 10)
theorem t153897_ok : checkTreeNode 11 72 12 [1,4,0,2,11,8,6,9,7,3] [] [] t153897 = true := by
  decide +kernel
def t153896 : CertTree := (.conflictDup 0 3 7 9)
theorem t153896_ok : checkTreeNode 11 72 12 [1,4,11,2,0,8,6,9,7,3] [] [] t153896 = true := by
  decide +kernel
def t153895 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t153895_ok : checkTreeNode 11 72 12 [1,4,0,2,0,8,6,9,7,3] [11] [] t153895 = true := by
  decide +kernel
def t153894 : CertTree := (.branch false t185601 [(2,t185602),(7,t185603)])
theorem t153894_ok : checkTreeNode 11 72 12 [1,4,0,2,9,8,6,0,7,3] [] [] t153894 = true := by
  dsimp only [t153894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185601_ok,t185602_ok,t185603_ok]
  decide +kernel
def t153893 : CertTree := (.conflictDup 4 6 7 10)
theorem t153893_ok : checkTreeNode 11 72 12 [1,4,0,2,8,11,6,7,9,3] [] [] t153893 = true := by
  decide +kernel
def t153892 : CertTree := (.conflictDup 0 3 7 9)
theorem t153892_ok : checkTreeNode 11 72 12 [1,4,11,2,8,0,6,7,9,3] [] [] t153892 = true := by
  decide +kernel
def t153891 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153891_ok : checkTreeNode 11 72 12 [1,4,0,2,8,0,6,7,9,3] [11] [] t153891 = true := by
  decide +kernel
def t153890 : CertTree := (.branch false t185599 [(2,t185600)])
theorem t153890_ok : checkTreeNode 11 72 12 [1,4,0,2,8,9,6,7,11,3] [] [] t153890 = true := by
  dsimp only [t153890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185599_ok,t185600_ok]
  decide +kernel
def t153889 : CertTree := (.conflictDup 2 4 6 8)
theorem t153889_ok : checkTreeNode 11 72 12 [1,4,11,2,8,9,6,7,0,3] [] [] t153889 = true := by
  decide +kernel
def t153888 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153888_ok : checkTreeNode 11 72 12 [1,4,0,2,8,9,6,7,0,3] [11] [] t153888 = true := by
  decide +kernel
def t153887 : CertTree := (.conflictDup 3 7 7 10)
theorem t153887_ok : checkTreeNode 11 72 12 [1,4,0,2,8,7,6,11,9,3] [] [] t153887 = true := by
  decide +kernel
def t153886 : CertTree := (.conflictDup 2 4 5 7)
theorem t153886_ok : checkTreeNode 11 72 12 [1,4,11,2,8,7,6,0,9,3] [] [] t153886 = true := by
  decide +kernel
def t153885 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2),(2,p 0x4210)] [])
theorem t153885_ok : checkTreeNode 11 72 12 [1,4,0,2,8,7,6,0,9,3] [11] [] t153885 = true := by
  decide +kernel
def t153884 : CertTree := (.branch false t185596 [(2,t185597),(5,t185598)])
theorem t153884_ok : checkTreeNode 11 72 12 [1,4,0,2,7,0,6,10,8,3] [] [] t153884 = true := by
  dsimp only [t153884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185596_ok,t185597_ok,t185598_ok]
  decide +kernel
def t153883 : CertTree := (.branch false t185593 [(2,t185594),(7,t185595)])
theorem t153883_ok : checkTreeNode 11 72 12 [1,4,0,2,7,10,6,0,8,3] [] [] t153883 = true := by
  dsimp only [t153883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185593_ok,t185594_ok,t185595_ok]
  decide +kernel
def t153882 : CertTree := (.conflictDup 4 6 7 9)
theorem t153882_ok : checkTreeNode 11 72 12 [1,4,0,2,7,11,6,8,10,3] [] [] t153882 = true := by
  decide +kernel
def t153881 : CertTree := (.conflictDup 2 4 8 10)
theorem t153881_ok : checkTreeNode 11 72 12 [1,4,11,2,7,0,6,8,10,3] [] [] t153881 = true := by
  decide +kernel
def t153880 : CertTree := (.dual 9 [(1,p 0x3c731439882c518828c2)] [])
theorem t153880_ok : checkTreeNode 11 72 12 [1,4,0,2,7,0,6,8,10,3] [11] [] t153880 = true := by
  decide +kernel
def t153879 : CertTree := (.conflictDup 6 8 8 10)
theorem t153879_ok : checkTreeNode 11 72 12 [1,4,0,2,7,10,6,8,11,3] [] [] t153879 = true := by
  decide +kernel
def t153878 : CertTree := (.conflictDup 1 5 5 8)
theorem t153878_ok : checkTreeNode 11 72 12 [1,4,11,2,7,10,6,8,0,3] [] [] t153878 = true := by
  decide +kernel
def t153877 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153877_ok : checkTreeNode 11 72 12 [1,4,0,2,7,10,6,8,0,3] [11] [] t153877 = true := by
  decide +kernel
def t153876 : CertTree := (.conflictDup 4 7 7 9)
theorem t153876_ok : checkTreeNode 11 72 12 [1,4,0,2,7,8,6,11,10,3] [] [] t153876 = true := by
  decide +kernel
def t153875 : CertTree := (.conflictDup 2 4 8 10)
theorem t153875_ok : checkTreeNode 11 72 12 [1,4,11,2,7,8,6,0,10,3] [] [] t153875 = true := by
  decide +kernel
def t153874 : CertTree := (.dual 9 [(1,p 0x2a520e2c518828c2)] [])
theorem t153874_ok : checkTreeNode 11 72 12 [1,4,0,2,7,8,6,0,10,3] [11] [] t153874 = true := by
  decide +kernel
def t153873 : CertTree := (.conflictDup 5 7 8 10)
theorem t153873_ok : checkTreeNode 11 72 12 [1,4,0,2,7,8,6,10,11,3] [] [] t153873 = true := by
  decide +kernel
def t153872 : CertTree := (.conflictDup 0 3 6 8)
theorem t153872_ok : checkTreeNode 11 72 12 [1,4,11,2,7,8,6,10,0,3] [] [] t153872 = true := by
  decide +kernel
def t153871 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153871_ok : checkTreeNode 11 72 12 [1,4,0,2,7,8,6,10,0,3] [11] [] t153871 = true := by
  decide +kernel
def t116197 : CertTree := (.branch false t153923 [(2,t153924),(4,t153925)])
theorem t116197_ok : checkTreeNode 11 72 11 [1,4,0,2,0,9,8,6,7,3] [] [] t116197 = true := by
  dsimp only [t116197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153923_ok,t153924_ok,t153925_ok]
  decide +kernel
def t116196 : CertTree := (.advance 3 5 t153922)
theorem t116196_ok : checkTreeNode 11 72 11 [1,4,0,2,9,0,8,6,7,3] [] [] t116196 = true := by
  dsimp only [t116196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153922_ok]
  decide +kernel
def t116195 : CertTree := (.branch false t153919 [(2,t153920),(4,t153921)])
theorem t116195_ok : checkTreeNode 11 72 11 [1,4,0,2,0,8,9,6,7,3] [] [] t116195 = true := by
  dsimp only [t116195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153919_ok,t153920_ok,t153921_ok]
  decide +kernel
def t116194 : CertTree := (.advance 3 5 t153918)
theorem t116194_ok : checkTreeNode 11 72 11 [1,4,0,2,9,8,0,6,7,3] [] [] t116194 = true := by
  dsimp only [t116194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153918_ok]
  decide +kernel
def t116193 : CertTree := (.conflictDup 3 6 6 9)
theorem t116193_ok : checkTreeNode 11 72 11 [1,4,0,2,10,9,7,6,8,3] [] [] t116193 = true := by
  decide +kernel
def t116192 : CertTree := (.conflictDup 0 4 7 10)
theorem t116192_ok : checkTreeNode 11 72 11 [1,4,10,2,0,9,7,6,8,3] [] [] t116192 = true := by
  decide +kernel
def t116191 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(1666,p 0x162948)] [])
theorem t116191_ok : checkTreeNode 11 72 11 [1,4,0,2,0,9,7,6,8,3] [10] [] t116191 = true := by
  decide +kernel
def t116190 : CertTree := (.conflictDup 6 8 8 10)
theorem t116190_ok : checkTreeNode 11 72 11 [1,4,0,2,9,8,7,6,10,3] [] [] t116190 = true := by
  decide +kernel
def t116189 : CertTree := (.conflictDup 2 5 5 8)
theorem t116189_ok : checkTreeNode 11 72 11 [1,4,10,2,9,8,7,6,0,3] [] [] t116189 = true := by
  decide +kernel
def t116188 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t116188_ok : checkTreeNode 11 72 11 [1,4,0,2,9,8,7,6,0,3] [10] [] t116188 = true := by
  decide +kernel
def t116187 : CertTree := (.branch false t153915 [(2,t153916),(5,t153917)])
theorem t116187_ok : checkTreeNode 11 72 11 [1,4,0,2,8,0,7,6,9,3] [] [] t116187 = true := by
  dsimp only [t116187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153915_ok,t153916_ok,t153917_ok]
  decide +kernel
def t116186 : CertTree := (.branch false t153912 [(2,t153913),(8,t153914)])
theorem t116186_ok : checkTreeNode 11 72 11 [1,4,0,2,8,9,7,6,0,3] [] [] t116186 = true := by
  dsimp only [t116186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153912_ok,t153913_ok,t153914_ok]
  decide +kernel
def t116185 : CertTree := (.conflictDup 4 6 7 10)
theorem t116185_ok : checkTreeNode 11 72 11 [1,4,0,2,10,7,9,6,8,3] [] [] t116185 = true := by
  decide +kernel
def t116184 : CertTree := (.conflictDup 0 4 7 10)
theorem t116184_ok : checkTreeNode 11 72 11 [1,4,10,2,0,7,9,6,8,3] [] [] t116184 = true := by
  decide +kernel
def t116183 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(1666,p 0x162948)] [])
theorem t116183_ok : checkTreeNode 11 72 11 [1,4,0,2,0,7,9,6,8,3] [10] [] t116183 = true := by
  decide +kernel
def t116182 : CertTree := (.conflictDup 4 6 7 9)
theorem t116182_ok : checkTreeNode 11 72 11 [1,4,0,2,9,7,8,6,10,3] [] [] t116182 = true := by
  decide +kernel
def t116181 : CertTree := (.conflictDup 1 3 6 8)
theorem t116181_ok : checkTreeNode 11 72 11 [1,4,10,2,9,7,8,6,0,3] [] [] t116181 = true := by
  decide +kernel
def t116180 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t116180_ok : checkTreeNode 11 72 11 [1,4,0,2,9,7,8,6,0,3] [10] [] t116180 = true := by
  decide +kernel
def t116179 : CertTree := (.advance 8 10 t153911)
theorem t116179_ok : checkTreeNode 11 72 11 [1,4,0,2,7,0,10,6,8,3] [] [] t116179 = true := by
  dsimp only [t116179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153911_ok]
  decide +kernel
def t116178 : CertTree := (.conflictDup 4 6 7 10)
theorem t116178_ok : checkTreeNode 11 72 11 [1,4,0,2,7,10,0,6,8,3] [] [] t116178 = true := by
  decide +kernel
def t116177 : CertTree := (.conflictDup 0 4 7 10)
theorem t116177_ok : checkTreeNode 11 72 11 [1,4,10,2,7,0,0,6,8,3] [] [] t116177 = true := by
  decide +kernel
def t116176 : CertTree := (.dual 16 [(1,p 0x1544631431882c518828c2),(1,p 0x113c631431882c418820c2),(7,p 0x1e318c)] [])
theorem t116176_ok : checkTreeNode 11 72 11 [1,4,0,2,7,0,0,6,8,3] [10] [] t116176 = true := by
  decide +kernel
def t116175 : CertTree := (.branch false t153908 [(2,t153909),(5,t153910)])
theorem t116175_ok : checkTreeNode 11 72 11 [1,4,0,2,7,0,8,6,10,3] [] [] t116175 = true := by
  dsimp only [t116175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153908_ok,t153909_ok,t153910_ok]
  decide +kernel
def t116174 : CertTree := (.branch false t153905 [(2,t153906),(8,t153907)])
theorem t116174_ok : checkTreeNode 11 72 11 [1,4,0,2,7,10,8,6,0,3] [] [] t116174 = true := by
  dsimp only [t116174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153905_ok,t153906_ok,t153907_ok]
  decide +kernel
def t116173 : CertTree := (.conflictDup 1 3 6 8)
theorem t116173_ok : checkTreeNode 11 72 11 [1,4,10,2,7,0,8,6,0,3] [] [] t116173 = true := by
  decide +kernel
def t116172 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t116172_ok : checkTreeNode 11 72 11 [1,4,0,2,7,0,8,6,0,3] [10] [] t116172 = true := by
  decide +kernel
def t116171 : CertTree := (.branch false t153902 [(2,t153903),(6,t153904)])
theorem t116171_ok : checkTreeNode 11 72 11 [1,4,0,2,7,8,0,6,10,3] [] [] t116171 = true := by
  dsimp only [t116171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153902_ok,t153903_ok,t153904_ok]
  decide +kernel
def t116170 : CertTree := (.branch false t153899 [(2,t153900),(8,t153901)])
theorem t116170_ok : checkTreeNode 11 72 11 [1,4,0,2,7,8,10,6,0,3] [] [] t116170 = true := by
  dsimp only [t116170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153899_ok,t153900_ok,t153901_ok]
  decide +kernel
def t116169 : CertTree := (.conflictDup 0 3 4 6)
theorem t116169_ok : checkTreeNode 11 72 11 [1,4,10,2,7,8,0,6,0,3] [] [] t116169 = true := by
  decide +kernel
def t116168 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t116168_ok : checkTreeNode 11 72 11 [1,4,0,2,7,8,0,6,0,3] [10] [] t116168 = true := by
  decide +kernel
def t116167 : CertTree := (.advance 3 5 t153898)
theorem t116167_ok : checkTreeNode 11 72 11 [1,4,0,2,9,0,6,8,7,3] [] [] t116167 = true := by
  dsimp only [t116167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153898_ok]
  decide +kernel
def t116166 : CertTree := (.branch false t153895 [(2,t153896),(4,t153897)])
theorem t116166_ok : checkTreeNode 11 72 11 [1,4,0,2,0,8,6,9,7,3] [] [] t116166 = true := by
  dsimp only [t116166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153895_ok,t153896_ok,t153897_ok]
  decide +kernel
def t116165 : CertTree := (.advance 3 5 t153894)
theorem t116165_ok : checkTreeNode 11 72 11 [1,4,0,2,9,8,6,0,7,3] [] [] t116165 = true := by
  dsimp only [t116165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153894_ok]
  decide +kernel
def t116164 : CertTree := (.conflictDup 3 5 8 10)
theorem t116164_ok : checkTreeNode 11 72 11 [1,4,0,2,10,8,6,7,9,3] [] [] t116164 = true := by
  decide +kernel
def t116163 : CertTree := (.conflictDup 2 4 8 10)
theorem t116163_ok : checkTreeNode 11 72 11 [1,4,10,2,0,8,6,7,9,3] [] [] t116163 = true := by
  decide +kernel
def t116162 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(1666,p 0x162948)] [])
theorem t116162_ok : checkTreeNode 11 72 11 [1,4,0,2,0,8,6,7,9,3] [10] [] t116162 = true := by
  decide +kernel
def t116161 : CertTree := (.conflictDup 6 8 8 10)
theorem t116161_ok : checkTreeNode 11 72 11 [1,4,0,2,9,8,6,7,10,3] [] [] t116161 = true := by
  decide +kernel
def t116160 : CertTree := (.conflictDup 2 5 5 8)
theorem t116160_ok : checkTreeNode 11 72 11 [1,4,10,2,9,8,6,7,0,3] [] [] t116160 = true := by
  decide +kernel
def t116159 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t116159_ok : checkTreeNode 11 72 11 [1,4,0,2,9,8,6,7,0,3] [10] [] t116159 = true := by
  decide +kernel
def t116158 : CertTree := (.branch false t153891 [(2,t153892),(5,t153893)])
theorem t116158_ok : checkTreeNode 11 72 11 [1,4,0,2,8,0,6,7,9,3] [] [] t116158 = true := by
  dsimp only [t116158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153891_ok,t153892_ok,t153893_ok]
  decide +kernel
def t116157 : CertTree := (.branch false t153888 [(2,t153889),(8,t153890)])
theorem t116157_ok : checkTreeNode 11 72 11 [1,4,0,2,8,9,6,7,0,3] [] [] t116157 = true := by
  dsimp only [t116157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153888_ok,t153889_ok,t153890_ok]
  decide +kernel
def t116156 : CertTree := (.conflictDup 4 6 7 9)
theorem t116156_ok : checkTreeNode 11 72 11 [1,4,0,2,10,7,6,9,8,3] [] [] t116156 = true := by
  decide +kernel
def t116155 : CertTree := (.conflictDup 0 4 7 9)
theorem t116155_ok : checkTreeNode 11 72 11 [1,4,10,2,0,7,6,9,8,3] [] [] t116155 = true := by
  decide +kernel
def t116154 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t116154_ok : checkTreeNode 11 72 11 [1,4,0,2,0,7,6,9,8,3] [10] [] t116154 = true := by
  decide +kernel
def t116153 : CertTree := (.conflictDup 3 5 8 10)
theorem t116153_ok : checkTreeNode 11 72 11 [1,4,0,2,10,7,6,8,9,3] [] [] t116153 = true := by
  decide +kernel
def t116152 : CertTree := (.conflictDup 2 4 8 10)
theorem t116152_ok : checkTreeNode 11 72 11 [1,4,10,2,0,7,6,8,9,3] [] [] t116152 = true := by
  decide +kernel
def t116151 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(1666,p 0x162948)] [])
theorem t116151_ok : checkTreeNode 11 72 11 [1,4,0,2,0,7,6,8,9,3] [10] [] t116151 = true := by
  decide +kernel
def t116150 : CertTree := (.conflictDup 5 7 8 10)
theorem t116150_ok : checkTreeNode 11 72 11 [1,4,0,2,9,7,6,8,10,3] [] [] t116150 = true := by
  decide +kernel
def t116149 : CertTree := (.conflictDup 1 3 6 8)
theorem t116149_ok : checkTreeNode 11 72 11 [1,4,10,2,9,7,6,8,0,3] [] [] t116149 = true := by
  decide +kernel
def t116148 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t116148_ok : checkTreeNode 11 72 11 [1,4,0,2,9,7,6,8,0,3] [10] [] t116148 = true := by
  decide +kernel
def t116147 : CertTree := (.branch false t153885 [(2,t153886),(7,t153887)])
theorem t116147_ok : checkTreeNode 11 72 11 [1,4,0,2,8,7,6,0,9,3] [] [] t116147 = true := by
  dsimp only [t116147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153885_ok,t153886_ok,t153887_ok]
  decide +kernel
def t116146 : CertTree := (.advance 8 10 t153884)
theorem t116146_ok : checkTreeNode 11 72 11 [1,4,0,2,7,0,6,10,8,3] [] [] t116146 = true := by
  dsimp only [t116146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153884_ok]
  decide +kernel
def t116145 : CertTree := (.advance 8 10 t153883)
theorem t116145_ok : checkTreeNode 11 72 11 [1,4,0,2,7,10,6,0,8,3] [] [] t116145 = true := by
  dsimp only [t116145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153883_ok]
  decide +kernel
def t116144 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143188),(1428,p 0x21081a318a)] [])
theorem t116144_ok : checkTreeNode 11 72 11 [1,4,10,2,7,0,6,0,8,3] [] [] t116144 = true := by
  decide +kernel
def t116143 : CertTree := (.dual 9999 [(139,p 0x2a520e54a31451883c618828c2),(833,p 0x2a520e448314398834518828c2)] [])
theorem t116143_ok : checkTreeNode 11 72 11 [1,4,0,2,7,0,6,0,8,3] [10] [] t116143 = true := by
  decide +kernel
def t116142 : CertTree := (.branch false t153880 [(2,t153881),(5,t153882)])
theorem t116142_ok : checkTreeNode 11 72 11 [1,4,0,2,7,0,6,8,10,3] [] [] t116142 = true := by
  dsimp only [t116142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153880_ok,t153881_ok,t153882_ok]
  decide +kernel
def t116141 : CertTree := (.branch false t153877 [(2,t153878),(8,t153879)])
theorem t116141_ok : checkTreeNode 11 72 11 [1,4,0,2,7,10,6,8,0,3] [] [] t116141 = true := by
  dsimp only [t116141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153877_ok,t153878_ok,t153879_ok]
  decide +kernel
def t116140 : CertTree := (.conflictDup 1 3 6 8)
theorem t116140_ok : checkTreeNode 11 72 11 [1,4,10,2,7,0,6,8,0,3] [] [] t116140 = true := by
  decide +kernel
def t116139 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t116139_ok : checkTreeNode 11 72 11 [1,4,0,2,7,0,6,8,0,3] [10] [] t116139 = true := by
  decide +kernel
def t116138 : CertTree := (.branch false t153874 [(2,t153875),(7,t153876)])
theorem t116138_ok : checkTreeNode 11 72 11 [1,4,0,2,7,8,6,0,10,3] [] [] t116138 = true := by
  dsimp only [t116138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153874_ok,t153875_ok,t153876_ok]
  decide +kernel
def t116137 : CertTree := (.branch false t153871 [(2,t153872),(8,t153873)])
theorem t116137_ok : checkTreeNode 11 72 11 [1,4,0,2,7,8,6,10,0,3] [] [] t116137 = true := by
  dsimp only [t116137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153871_ok,t153872_ok,t153873_ok]
  decide +kernel
def t116136 : CertTree := (.conflictDup 1 3 5 7)
theorem t116136_ok : checkTreeNode 11 72 11 [1,4,10,2,7,8,6,0,0,3] [] [] t116136 = true := by
  decide +kernel
def t116135 : CertTree := (.dual 10005 [(667,p 0x555290714830a41442083c718838c2),(3333,p 0x4a52)] [])
theorem t116135_ok : checkTreeNode 11 72 11 [1,4,0,2,7,8,6,0,0,3] [10] [] t116135 = true := by
  decide +kernel
def t77703 : CertTree := (.advance 8 10 t116197)
theorem t77703_ok : checkTreeNode 11 72 10 [1,4,0,2,0,9,8,6,7,3] [] [] t77703 = true := by
  dsimp only [t77703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116197_ok]
  decide +kernel
def t77702 : CertTree := (.advance 8 10 t116196)
theorem t77702_ok : checkTreeNode 11 72 10 [1,4,0,2,9,0,8,6,7,3] [] [] t77702 = true := by
  dsimp only [t77702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116196_ok]
  decide +kernel
def t77701 : CertTree := (.conflictDup 0 4 7 10)
theorem t77701_ok : checkTreeNode 11 72 10 [1,4,9,2,0,0,8,6,7,3] [] [] t77701 = true := by
  decide +kernel
def t77700 : CertTree := (.dual 8 [(1,p 0x99a314824418820c2),(2,p 0xd2c529018c6)] [])
theorem t77700_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,8,6,7,3] [9] [] t77700 = true := by
  decide +kernel
def t77699 : CertTree := (.advance 8 10 t116195)
theorem t77699_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,9,6,7,3] [] [] t77699 = true := by
  dsimp only [t77699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116195_ok]
  decide +kernel
def t77698 : CertTree := (.advance 8 10 t116194)
theorem t77698_ok : checkTreeNode 11 72 10 [1,4,0,2,9,8,0,6,7,3] [] [] t77698 = true := by
  dsimp only [t77698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116194_ok]
  decide +kernel
def t77697 : CertTree := (.conflictDup 0 4 7 10)
theorem t77697_ok : checkTreeNode 11 72 10 [1,4,9,2,0,8,0,6,7,3] [] [] t77697 = true := by
  decide +kernel
def t77696 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x1ce7162948)] [])
theorem t77696_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,0,6,7,3] [9] [] t77696 = true := by
  decide +kernel
def t77695 : CertTree := (.branch false t116191 [(2,t116192),(4,t116193)])
theorem t77695_ok : checkTreeNode 11 72 10 [1,4,0,2,0,9,7,6,8,3] [] [] t77695 = true := by
  dsimp only [t77695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116191_ok,t116192_ok,t116193_ok]
  decide +kernel
def t77694 : CertTree := (.conflictDup 3 5 8 10)
theorem t77694_ok : checkTreeNode 11 72 10 [1,4,0,2,9,0,7,6,8,3] [] [] t77694 = true := by
  decide +kernel
def t77693 : CertTree := (.conflictDup 2 4 8 10)
theorem t77693_ok : checkTreeNode 11 72 10 [1,4,9,2,0,0,7,6,8,3] [] [] t77693 = true := by
  decide +kernel
def t77692 : CertTree := (.dual 8 [(1,p 0x99a314824418820c2),(2,p 0xd2c529018c6)] [])
theorem t77692_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,7,6,8,3] [9] [] t77692 = true := by
  decide +kernel
def t77691 : CertTree := (.conflictDup 5 7 7 9)
theorem t77691_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,7,6,9,3] [] [] t77691 = true := by
  decide +kernel
def t77690 : CertTree := (.branch false t116188 [(2,t116189),(8,t116190)])
theorem t77690_ok : checkTreeNode 11 72 10 [1,4,0,2,9,8,7,6,0,3] [] [] t77690 = true := by
  dsimp only [t77690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116188_ok,t116189_ok,t116190_ok]
  decide +kernel
def t77689 : CertTree := (.conflictDup 1 3 6 8)
theorem t77689_ok : checkTreeNode 11 72 10 [1,4,9,2,0,8,7,6,0,3] [] [] t77689 = true := by
  decide +kernel
def t77688 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e292622394834518828c2),(1053,p 0x2a525029271e31482c418820c2),(789,p 0xa4a4294a)] [])
theorem t77688_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,7,6,0,3] [9] [] t77688 = true := by
  decide +kernel
def t77687 : CertTree := (.advance 3 5 t116187)
theorem t77687_ok : checkTreeNode 11 72 10 [1,4,0,2,8,0,7,6,9,3] [] [] t77687 = true := by
  dsimp only [t77687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116187_ok]
  decide +kernel
def t77686 : CertTree := (.advance 3 5 t116186)
theorem t77686_ok : checkTreeNode 11 72 10 [1,4,0,2,8,9,7,6,0,3] [] [] t77686 = true := by
  dsimp only [t77686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116186_ok]
  decide +kernel
def t77685 : CertTree := (.conflictDup 1 3 6 8)
theorem t77685_ok : checkTreeNode 11 72 10 [1,4,9,2,8,0,7,6,0,3] [] [] t77685 = true := by
  decide +kernel
def t77684 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2)] [])
theorem t77684_ok : checkTreeNode 11 72 10 [1,4,0,2,8,0,7,6,0,3] [9] [] t77684 = true := by
  decide +kernel
def t77683 : CertTree := (.branch false t116183 [(2,t116184),(4,t116185)])
theorem t77683_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,9,6,8,3] [] [] t77683 = true := by
  dsimp only [t77683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116183_ok,t116184_ok,t116185_ok]
  decide +kernel
def t77682 : CertTree := (.conflictDup 3 5 8 10)
theorem t77682_ok : checkTreeNode 11 72 10 [1,4,0,2,9,7,0,6,8,3] [] [] t77682 = true := by
  decide +kernel
def t77681 : CertTree := (.conflictDup 2 4 8 10)
theorem t77681_ok : checkTreeNode 11 72 10 [1,4,9,2,0,7,0,6,8,3] [] [] t77681 = true := by
  decide +kernel
def t77680 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x1ce7162948)] [])
theorem t77680_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,0,6,8,3] [9] [] t77680 = true := by
  decide +kernel
def t77679 : CertTree := (.conflictDup 5 7 7 9)
theorem t77679_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,8,6,9,3] [] [] t77679 = true := by
  decide +kernel
def t77678 : CertTree := (.branch false t116180 [(2,t116181),(8,t116182)])
theorem t77678_ok : checkTreeNode 11 72 10 [1,4,0,2,9,7,8,6,0,3] [] [] t77678 = true := by
  dsimp only [t77678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116180_ok,t116181_ok,t116182_ok]
  decide +kernel
def t77677 : CertTree := (.conflictDup 0 3 6 8)
theorem t77677_ok : checkTreeNode 11 72 10 [1,4,9,2,0,7,8,6,0,3] [] [] t77677 = true := by
  decide +kernel
def t77676 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e292622394834518828c2),(1053,p 0x2a525029271e31482c418820c2),(789,p 0xa4a4294a)] [])
theorem t77676_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,8,6,0,3] [9] [] t77676 = true := by
  decide +kernel
def t77675 : CertTree := (.conflictDup 4 6 7 9)
theorem t77675_ok : checkTreeNode 11 72 10 [1,4,0,2,8,7,0,6,9,3] [] [] t77675 = true := by
  decide +kernel
def t77674 : CertTree := (.conflictDup 4 6 6 8)
theorem t77674_ok : checkTreeNode 11 72 10 [1,4,0,2,8,7,9,6,0,3] [] [] t77674 = true := by
  decide +kernel
def t77673 : CertTree := (.conflictDup 1 4 4 6)
theorem t77673_ok : checkTreeNode 11 72 10 [1,4,9,2,8,7,0,6,0,3] [] [] t77673 = true := by
  decide +kernel
def t77672 : CertTree := (.dual 9997 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0x94a439ce)] [])
theorem t77672_ok : checkTreeNode 11 72 10 [1,4,0,2,8,7,0,6,0,3] [9] [] t77672 = true := by
  decide +kernel
def t77671 : CertTree := (.branch false t116176 [(2,t116177),(5,t116178),(6,t116179)])
theorem t77671_ok : checkTreeNode 11 72 10 [1,4,0,2,7,0,0,6,8,3] [] [] t77671 = true := by
  dsimp only [t77671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116176_ok,t116177_ok,t116178_ok,t116179_ok]
  decide +kernel
def t77670 : CertTree := (.branch false t116172 [(2,t116173),(5,t116174),(8,t116175)])
theorem t77670_ok : checkTreeNode 11 72 10 [1,4,0,2,7,0,8,6,0,3] [] [] t77670 = true := by
  dsimp only [t77670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116172_ok,t116173_ok,t116174_ok,t116175_ok]
  decide +kernel
def t77669 : CertTree := (.branch false t116168 [(2,t116169),(6,t116170),(8,t116171)])
theorem t77669_ok : checkTreeNode 11 72 10 [1,4,0,2,7,8,0,6,0,3] [] [] t77669 = true := by
  dsimp only [t77669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116168_ok,t116169_ok,t116170_ok,t116171_ok]
  decide +kernel
def t77668 : CertTree := (.conflictDup 5 7 7 9)
theorem t77668_ok : checkTreeNode 11 72 10 [1,4,0,2,0,9,6,8,7,3] [] [] t77668 = true := by
  decide +kernel
def t77667 : CertTree := (.advance 8 10 t116167)
theorem t77667_ok : checkTreeNode 11 72 10 [1,4,0,2,9,0,6,8,7,3] [] [] t77667 = true := by
  dsimp only [t77667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116167_ok]
  decide +kernel
def t77666 : CertTree := (.conflictDup 1 4 7 9)
theorem t77666_ok : checkTreeNode 11 72 10 [1,4,9,2,0,0,6,8,7,3] [] [] t77666 = true := by
  decide +kernel
def t77665 : CertTree := (.dual 9998 [(667,p 0x99e39482c518820c2),(666,p 0x89e39482c418820c2)] [])
theorem t77665_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,6,8,7,3] [9] [] t77665 = true := by
  decide +kernel
def t77664 : CertTree := (.advance 8 10 t116166)
theorem t77664_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,6,9,7,3] [] [] t77664 = true := by
  dsimp only [t77664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116166_ok]
  decide +kernel
def t77663 : CertTree := (.advance 8 10 t116165)
theorem t77663_ok : checkTreeNode 11 72 10 [1,4,0,2,9,8,6,0,7,3] [] [] t77663 = true := by
  dsimp only [t77663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116165_ok]
  decide +kernel
def t77662 : CertTree := (.conflictDup 0 3 5 7)
theorem t77662_ok : checkTreeNode 11 72 10 [1,4,9,2,0,8,6,0,7,3] [] [] t77662 = true := by
  decide +kernel
def t77661 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t77661_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,6,0,7,3] [9] [] t77661 = true := by
  decide +kernel
def t77660 : CertTree := (.conflictDup 5 7 7 9)
theorem t77660_ok : checkTreeNode 11 72 10 [1,4,0,2,0,9,6,7,8,3] [] [] t77660 = true := by
  decide +kernel
def t77659 : CertTree := (.conflictDup 3 5 8 10)
theorem t77659_ok : checkTreeNode 11 72 10 [1,4,0,2,9,0,6,7,8,3] [] [] t77659 = true := by
  decide +kernel
def t77658 : CertTree := (.conflictDup 2 4 8 10)
theorem t77658_ok : checkTreeNode 11 72 10 [1,4,9,2,0,0,6,7,8,3] [] [] t77658 = true := by
  decide +kernel
def t77657 : CertTree := (.dual 9998 [(667,p 0x99e39482c518820c2),(666,p 0x89e39482c418820c2)] [])
theorem t77657_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,6,7,8,3] [9] [] t77657 = true := by
  decide +kernel
def t77656 : CertTree := (.branch false t116162 [(2,t116163),(4,t116164)])
theorem t77656_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,6,7,9,3] [] [] t77656 = true := by
  dsimp only [t77656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116162_ok,t116163_ok,t116164_ok]
  decide +kernel
def t77655 : CertTree := (.branch false t116159 [(2,t116160),(8,t116161)])
theorem t77655_ok : checkTreeNode 11 72 10 [1,4,0,2,9,8,6,7,0,3] [] [] t77655 = true := by
  dsimp only [t77655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116159_ok,t116160_ok,t116161_ok]
  decide +kernel
def t77654 : CertTree := (.conflictDup 1 3 6 8)
theorem t77654_ok : checkTreeNode 11 72 10 [1,4,9,2,0,8,6,7,0,3] [] [] t77654 = true := by
  decide +kernel
def t77653 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e292622394834518828c2),(1053,p 0x2a525029271e31482c418820c2),(789,p 0xa4a4294a)] [])
theorem t77653_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,6,7,0,3] [9] [] t77653 = true := by
  decide +kernel
def t77652 : CertTree := (.advance 3 5 t116158)
theorem t77652_ok : checkTreeNode 11 72 10 [1,4,0,2,8,0,6,7,9,3] [] [] t77652 = true := by
  dsimp only [t77652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116158_ok]
  decide +kernel
def t77651 : CertTree := (.advance 3 5 t116157)
theorem t77651_ok : checkTreeNode 11 72 10 [1,4,0,2,8,9,6,7,0,3] [] [] t77651 = true := by
  dsimp only [t77651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116157_ok]
  decide +kernel
def t77650 : CertTree := (.conflictDup 1 3 6 8)
theorem t77650_ok : checkTreeNode 11 72 10 [1,4,9,2,8,0,6,7,0,3] [] [] t77650 = true := by
  decide +kernel
def t77649 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2)] [])
theorem t77649_ok : checkTreeNode 11 72 10 [1,4,0,2,8,0,6,7,0,3] [9] [] t77649 = true := by
  decide +kernel
def t77648 : CertTree := (.branch false t116154 [(2,t116155),(4,t116156)])
theorem t77648_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,6,9,8,3] [] [] t77648 = true := by
  dsimp only [t77648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116154_ok,t116155_ok,t116156_ok]
  decide +kernel
def t77647 : CertTree := (.conflictDup 3 5 8 10)
theorem t77647_ok : checkTreeNode 11 72 10 [1,4,0,2,9,7,6,0,8,3] [] [] t77647 = true := by
  decide +kernel
def t77646 : CertTree := (.conflictDup 2 4 8 10)
theorem t77646_ok : checkTreeNode 11 72 10 [1,4,9,2,0,7,6,0,8,3] [] [] t77646 = true := by
  decide +kernel
def t77645 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t77645_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,6,0,8,3] [9] [] t77645 = true := by
  decide +kernel
def t77644 : CertTree := (.branch false t116151 [(2,t116152),(4,t116153)])
theorem t77644_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,6,8,9,3] [] [] t77644 = true := by
  dsimp only [t77644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116151_ok,t116152_ok,t116153_ok]
  decide +kernel
def t77643 : CertTree := (.branch false t116148 [(2,t116149),(8,t116150)])
theorem t77643_ok : checkTreeNode 11 72 10 [1,4,0,2,9,7,6,8,0,3] [] [] t77643 = true := by
  dsimp only [t77643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116148_ok,t116149_ok,t116150_ok]
  decide +kernel
def t77642 : CertTree := (.conflictDup 0 3 6 8)
theorem t77642_ok : checkTreeNode 11 72 10 [1,4,9,2,0,7,6,8,0,3] [] [] t77642 = true := by
  decide +kernel
def t77641 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e292622394834518828c2),(1053,p 0x2a525029271e31482c418820c2),(789,p 0xa4a4294a)] [])
theorem t77641_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,6,8,0,3] [9] [] t77641 = true := by
  decide +kernel
def t77640 : CertTree := (.advance 3 5 t116147)
theorem t77640_ok : checkTreeNode 11 72 10 [1,4,0,2,8,7,6,0,9,3] [] [] t77640 = true := by
  dsimp only [t77640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116147_ok]
  decide +kernel
def t77639 : CertTree := (.conflictDup 4 6 6 8)
theorem t77639_ok : checkTreeNode 11 72 10 [1,4,0,2,8,7,6,9,0,3] [] [] t77639 = true := by
  decide +kernel
def t77638 : CertTree := (.conflictDup 1 3 5 7)
theorem t77638_ok : checkTreeNode 11 72 10 [1,4,9,2,8,7,6,0,0,3] [] [] t77638 = true := by
  decide +kernel
def t77637 : CertTree := (.dual 10005 [(667,p 0x555290714830a4144a083c718838c2),(666,p 0x2a4210)] [])
theorem t77637_ok : checkTreeNode 11 72 10 [1,4,0,2,8,7,6,0,0,3] [9] [] t77637 = true := by
  decide +kernel
def t77636 : CertTree := (.branch false t116143 [(2,t116144),(5,t116145),(7,t116146)])
theorem t77636_ok : checkTreeNode 11 72 10 [1,4,0,2,7,0,6,0,8,3] [] [] t77636 = true := by
  dsimp only [t77636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116143_ok,t116144_ok,t116145_ok,t116146_ok]
  decide +kernel
def t77635 : CertTree := (.branch false t116139 [(2,t116140),(5,t116141),(8,t116142)])
theorem t77635_ok : checkTreeNode 11 72 10 [1,4,0,2,7,0,6,8,0,3] [] [] t77635 = true := by
  dsimp only [t77635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116139_ok,t116140_ok,t116141_ok,t116142_ok]
  decide +kernel
def t77634 : CertTree := (.branch false t116135 [(2,t116136),(7,t116137),(8,t116138)])
theorem t77634_ok : checkTreeNode 11 72 10 [1,4,0,2,7,8,6,0,0,3] [] [] t77634 = true := by
  dsimp only [t77634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116135_ok,t116136_ok,t116137_ok,t116138_ok]
  decide +kernel
def t44475 : CertTree := (.branch false t77700 [(2,t77701),(4,t77702),(5,t77703)])
theorem t44475_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,8,6,7,3] [] [] t44475 = true := by
  dsimp only [t44475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77700_ok,t77701_ok,t77702_ok,t77703_ok]
  decide +kernel
def t44474 : CertTree := (.branch false t77696 [(2,t77697),(4,t77698),(6,t77699)])
theorem t44474_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,0,6,7,3] [] [] t44474 = true := by
  dsimp only [t44474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77696_ok,t77697_ok,t77698_ok,t77699_ok]
  decide +kernel
def t44473 : CertTree := (.conflictDup 3 5 8 10)
theorem t44473_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,0,6,7,3] [] [] t44473 = true := by
  decide +kernel
def t44472 : CertTree := (.conflictDup 2 4 8 10)
theorem t44472_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,0,6,7,3] [] [] t44472 = true := by
  decide +kernel
def t44471 : CertTree := (.dual 7 [(1,p 0x2a89e31482c418820c2)] [])
theorem t44471_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,0,6,7,3] [8] [] t44471 = true := by
  decide +kernel
def t44470 : CertTree := (.branch false t77692 [(2,t77693),(4,t77694),(5,t77695)])
theorem t44470_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,7,6,8,3] [] [] t44470 = true := by
  dsimp only [t44470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77692_ok,t77693_ok,t77694_ok,t77695_ok]
  decide +kernel
def t44469 : CertTree := (.branch false t77688 [(2,t77689),(4,t77690),(8,t77691)])
theorem t44469_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,7,6,0,3] [] [] t44469 = true := by
  dsimp only [t44469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77688_ok,t77689_ok,t77690_ok,t77691_ok]
  decide +kernel
def t44468 : CertTree := (.branch false t77684 [(2,t77685),(5,t77686),(8,t77687)])
theorem t44468_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,7,6,0,3] [] [] t44468 = true := by
  dsimp only [t44468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77684_ok,t77685_ok,t77686_ok,t77687_ok]
  decide +kernel
def t44467 : CertTree := (.conflictDup 0 3 6 8)
theorem t44467_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,7,6,0,3] [] [] t44467 = true := by
  decide +kernel
def t44466 : CertTree := (.dual 10001 [(263,p 0xa94940a49caa2394834518828c2),(1053,p 0xa94940a49c89e31482c418820c2),(789,p 0x29291a294a)] [])
theorem t44466_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,7,6,0,3] [8] [] t44466 = true := by
  decide +kernel
def t44465 : CertTree := (.branch false t77680 [(2,t77681),(4,t77682),(6,t77683)])
theorem t44465_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,0,6,8,3] [] [] t44465 = true := by
  dsimp only [t44465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77680_ok,t77681_ok,t77682_ok,t77683_ok]
  decide +kernel
def t44464 : CertTree := (.branch false t77676 [(2,t77677),(4,t77678),(8,t77679)])
theorem t44464_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,8,6,0,3] [] [] t44464 = true := by
  dsimp only [t44464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77676_ok,t77677_ok,t77678_ok,t77679_ok]
  decide +kernel
def t44463 : CertTree := (.branch false t77672 [(2,t77673),(6,t77674),(8,t77675)])
theorem t44463_ok : checkTreeNode 11 72 9 [1,4,0,2,8,7,0,6,0,3] [] [] t44463 = true := by
  dsimp only [t44463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77672_ok,t77673_ok,t77674_ok,t77675_ok]
  decide +kernel
def t44462 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t44462_ok : checkTreeNode 11 72 9 [1,4,8,2,0,7,0,6,0,3] [] [] t44462 = true := by
  decide +kernel
def t44461 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t44461_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,0,6,0,3] [8] [] t44461 = true := by
  decide +kernel
def t44460 : CertTree := (.advance 3 5 t77671)
theorem t44460_ok : checkTreeNode 11 72 9 [1,4,0,2,7,0,0,6,8,3] [] [] t44460 = true := by
  dsimp only [t44460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77671_ok]
  decide +kernel
def t44459 : CertTree := (.advance 3 5 t77670)
theorem t44459_ok : checkTreeNode 11 72 9 [1,4,0,2,7,0,8,6,0,3] [] [] t44459 = true := by
  dsimp only [t44459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77670_ok]
  decide +kernel
def t44458 : CertTree := (.advance 3 5 t77669)
theorem t44458_ok : checkTreeNode 11 72 9 [1,4,0,2,7,8,0,6,0,3] [] [] t44458 = true := by
  dsimp only [t44458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77669_ok]
  decide +kernel
def t44457 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t44457_ok : checkTreeNode 11 72 9 [1,4,8,2,7,0,0,6,0,3] [] [] t44457 = true := by
  decide +kernel
def t44456 : CertTree := (.dual 9 [(1,p 0xa94941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t44456_ok : checkTreeNode 11 72 9 [1,4,0,2,7,0,0,6,0,3] [8] [] t44456 = true := by
  decide +kernel
def t44455 : CertTree := (.branch false t77665 [(2,t77666),(4,t77667),(5,t77668)])
theorem t44455_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,6,8,7,3] [] [] t44455 = true := by
  dsimp only [t44455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77665_ok,t77666_ok,t77667_ok,t77668_ok]
  decide +kernel
def t44454 : CertTree := (.branch false t77661 [(2,t77662),(4,t77663),(7,t77664)])
theorem t44454_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,6,0,7,3] [] [] t44454 = true := by
  dsimp only [t44454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77661_ok,t77662_ok,t77663_ok,t77664_ok]
  decide +kernel
def t44453 : CertTree := (.conflictDup 3 5 8 10)
theorem t44453_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,6,0,7,3] [] [] t44453 = true := by
  decide +kernel
def t44452 : CertTree := (.conflictDup 2 4 8 10)
theorem t44452_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,6,0,7,3] [] [] t44452 = true := by
  decide +kernel
def t44451 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t44451_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,6,0,7,3] [8] [] t44451 = true := by
  decide +kernel
def t44450 : CertTree := (.branch false t77657 [(2,t77658),(4,t77659),(5,t77660)])
theorem t44450_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,6,7,8,3] [] [] t44450 = true := by
  dsimp only [t44450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77657_ok,t77658_ok,t77659_ok,t77660_ok]
  decide +kernel
def t44449 : CertTree := (.branch false t77653 [(2,t77654),(4,t77655),(8,t77656)])
theorem t44449_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,6,7,0,3] [] [] t44449 = true := by
  dsimp only [t44449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77653_ok,t77654_ok,t77655_ok,t77656_ok]
  decide +kernel
def t44448 : CertTree := (.branch false t77649 [(2,t77650),(5,t77651),(8,t77652)])
theorem t44448_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,6,7,0,3] [] [] t44448 = true := by
  dsimp only [t44448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77649_ok,t77650_ok,t77651_ok,t77652_ok]
  decide +kernel
def t44447 : CertTree := (.conflictDup 0 3 6 8)
theorem t44447_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,6,7,0,3] [] [] t44447 = true := by
  decide +kernel
def t44446 : CertTree := (.dual 10001 [(263,p 0xa94940a49caa2394834518828c2),(1053,p 0xa94940a49c89e31482c418820c2),(789,p 0x29291a294a)] [])
theorem t44446_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,6,7,0,3] [8] [] t44446 = true := by
  decide +kernel
def t44445 : CertTree := (.branch false t77645 [(2,t77646),(4,t77647),(7,t77648)])
theorem t44445_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,6,0,8,3] [] [] t44445 = true := by
  dsimp only [t44445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77645_ok,t77646_ok,t77647_ok,t77648_ok]
  decide +kernel
def t44444 : CertTree := (.branch false t77641 [(2,t77642),(4,t77643),(8,t77644)])
theorem t44444_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,6,8,0,3] [] [] t44444 = true := by
  dsimp only [t44444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77641_ok,t77642_ok,t77643_ok,t77644_ok]
  decide +kernel
def t44443 : CertTree := (.branch false t77637 [(2,t77638),(7,t77639),(8,t77640)])
theorem t44443_ok : checkTreeNode 11 72 9 [1,4,0,2,8,7,6,0,0,3] [] [] t44443 = true := by
  dsimp only [t44443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77637_ok,t77638_ok,t77639_ok,t77640_ok]
  decide +kernel
def t44442 : CertTree := (.conflictDup 0 3 5 7)
theorem t44442_ok : checkTreeNode 11 72 9 [1,4,8,2,0,7,6,0,0,3] [] [] t44442 = true := by
  decide +kernel
def t44441 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t44441_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,6,0,0,3] [8] [] t44441 = true := by
  decide +kernel
def t44440 : CertTree := (.advance 3 5 t77636)
theorem t44440_ok : checkTreeNode 11 72 9 [1,4,0,2,7,0,6,0,8,3] [] [] t44440 = true := by
  dsimp only [t44440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77636_ok]
  decide +kernel
def t44439 : CertTree := (.advance 3 5 t77635)
theorem t44439_ok : checkTreeNode 11 72 9 [1,4,0,2,7,0,6,8,0,3] [] [] t44439 = true := by
  dsimp only [t44439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77635_ok]
  decide +kernel
def t44438 : CertTree := (.advance 3 5 t77634)
theorem t44438_ok : checkTreeNode 11 72 9 [1,4,0,2,7,8,6,0,0,3] [] [] t44438 = true := by
  dsimp only [t44438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77634_ok]
  decide +kernel
def t44437 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t44437_ok : checkTreeNode 11 72 9 [1,4,8,2,7,0,6,0,0,3] [] [] t44437 = true := by
  decide +kernel
def t44436 : CertTree := (.dual 9 [(1,p 0xaaa4a0e44731439882c518828c2),(2,p 0x4c8420318c)] [])
theorem t44436_ok : checkTreeNode 11 72 9 [1,4,0,2,7,0,6,0,0,3] [8] [] t44436 = true := by
  decide +kernel
def t21784 : CertTree := (.branch false t44471 [(2,t44472),(4,t44473),(5,t44474),(6,t44475)])
theorem t21784_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,0,6,7,3] [] [] t21784 = true := by
  dsimp only [t21784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44471_ok,t44472_ok,t44473_ok,t44474_ok,t44475_ok]
  decide +kernel
def t21783 : CertTree := (.branch false t44466 [(2,t44467),(4,t44468),(5,t44469),(8,t44470)])
theorem t21783_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,7,6,0,3] [] [] t21783 = true := by
  dsimp only [t21783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44466_ok,t44467_ok,t44468_ok,t44469_ok,t44470_ok]
  decide +kernel
def t21782 : CertTree := (.branch false t44461 [(2,t44462),(4,t44463),(6,t44464),(8,t44465)])
theorem t21782_ok : checkTreeNode 11 72 8 [1,4,0,2,0,7,0,6,0,3] [] [] t21782 = true := by
  dsimp only [t21782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44461_ok,t44462_ok,t44463_ok,t44464_ok,t44465_ok]
  decide +kernel
def t21781 : CertTree := (.branch false t44456 [(2,t44457),(5,t44458),(6,t44459),(8,t44460)])
theorem t21781_ok : checkTreeNode 11 72 8 [1,4,0,2,7,0,0,6,0,3] [] [] t21781 = true := by
  dsimp only [t21781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44456_ok,t44457_ok,t44458_ok,t44459_ok,t44460_ok]
  decide +kernel
def t21780 : CertTree := (.dual 10003 [(541,p 0xa94941144f18a40a51852882942),(1081,p 0x1529282289a2948),(270,p 0x1529282279a2948),(540,p 0x152528227962948),(271,p 0x1525281e7962948)] [])
theorem t21780_ok : checkTreeNode 11 72 8 [1,4,7,2,0,0,0,6,0,3] [] [] t21780 = true := by
  decide +kernel
def t21779 : CertTree := (.dual 7 [(1,p 0x1529282a89e31482c418820c2)] [])
theorem t21779_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,0,6,0,3] [7] [] t21779 = true := by
  decide +kernel
def t21778 : CertTree := (.branch false t44451 [(2,t44452),(4,t44453),(5,t44454),(7,t44455)])
theorem t21778_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,6,0,7,3] [] [] t21778 = true := by
  dsimp only [t21778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44451_ok,t44452_ok,t44453_ok,t44454_ok,t44455_ok]
  decide +kernel
def t21777 : CertTree := (.branch false t44446 [(2,t44447),(4,t44448),(5,t44449),(8,t44450)])
theorem t21777_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,6,7,0,3] [] [] t21777 = true := by
  dsimp only [t21777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44446_ok,t44447_ok,t44448_ok,t44449_ok,t44450_ok]
  decide +kernel
def t21776 : CertTree := (.branch false t44441 [(2,t44442),(4,t44443),(7,t44444),(8,t44445)])
theorem t21776_ok : checkTreeNode 11 72 8 [1,4,0,2,0,7,6,0,0,3] [] [] t21776 = true := by
  dsimp only [t21776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44441_ok,t44442_ok,t44443_ok,t44444_ok,t44445_ok]
  decide +kernel
def t21775 : CertTree := (.branch false t44436 [(2,t44437),(5,t44438),(7,t44439),(8,t44440)])
theorem t21775_ok : checkTreeNode 11 72 8 [1,4,0,2,7,0,6,0,0,3] [] [] t21775 = true := by
  dsimp only [t21775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44436_ok,t44437_ok,t44438_ok,t44439_ok,t44440_ok]
  decide +kernel
def t21774 : CertTree := (.dual 10001 [(1429,p 0x154c841c79a2948),(1428,p 0x1544841c79a2948),(714,p 0x1544841c7962948),(715,p 0xaa2420e)] [])
theorem t21774_ok : checkTreeNode 11 72 8 [1,4,7,2,0,0,6,0,0,3] [] [] t21774 = true := by
  decide +kernel
def t21773 : CertTree := (.dual 9999 [(667,p 0x1554a41c99e39482c518820c2),(666,p 0x1554a41c89e39482c418820c2),(1334,p 0x4a52)] [])
theorem t21773_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,6,0,0,3] [7] [] t21773 = true := by
  decide +kernel
def t8236 : CertTree := (.branch false t21779 [(2,t21780),(4,t21781),(5,t21782),(6,t21783),(8,t21784)])
theorem t8236_ok : checkTreeNode 11 72 7 [1,4,0,2,0,0,0,6,0,3] [] [] t8236 = true := by
  dsimp only [t8236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21779_ok,t21780_ok,t21781_ok,t21782_ok,t21783_ok,t21784_ok]
  decide +kernel
def t8235 : CertTree := (.branch false t21773 [(2,t21774),(4,t21775),(5,t21776),(7,t21777),(8,t21778)])
theorem t8235_ok : checkTreeNode 11 72 7 [1,4,0,2,0,0,6,0,0,3] [] [] t8235 = true := by
  dsimp only [t8235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21773_ok,t21774_ok,t21775_ok,t21776_ok,t21777_ok,t21778_ok]
  decide +kernel
end Pure11L72
