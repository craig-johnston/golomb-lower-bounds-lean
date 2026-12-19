import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230304 : CertTree := (.conflictDup 2 5 7 10)
theorem t230304_ok : checkTreeNode 11 72 18 [7,4,8,13,1,9,6,17,2,3] [] [] t230304 = true := by
  decide +kernel
def t230303 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230303_ok : checkTreeNode 11 72 18 [7,4,8,13,1,9,6,0,2,3] [17] [] t230303 = true := by
  decide +kernel
def t229790 : CertTree := (.branch false t230303 [(7,t230304)])
theorem t229790_ok : checkTreeNode 11 72 17 [7,4,8,13,1,9,6,0,2,3] [] [] t229790 = true := by
  dsimp only [t229790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230303_ok,t230304_ok]
  decide +kernel
def t228388 : CertTree := (.advance 4 7 t229790)
theorem t228388_ok : checkTreeNode 11 72 16 [7,4,8,13,1,9,6,0,2,3] [] [] t228388 = true := by
  dsimp only [t228388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229790_ok]
  decide +kernel
def t225607 : CertTree := (.advance 5 7 t228388)
theorem t225607_ok : checkTreeNode 11 72 15 [7,4,8,13,1,9,6,0,2,3] [] [] t225607 = true := by
  dsimp only [t225607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228388_ok]
  decide +kernel
def t225606 : CertTree := (.conflictDup 3 5 7 9)
theorem t225606_ok : checkTreeNode 11 72 15 [7,4,6,14,1,8,12,13,2,3] [] [] t225606 = true := by
  decide +kernel
def t225605 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t225605_ok : checkTreeNode 11 72 15 [7,4,6,0,1,8,12,13,2,3] [14] [] t225605 = true := by
  decide +kernel
def t225604 : CertTree := (.conflictDup 4 7 7 9)
theorem t225604_ok : checkTreeNode 11 72 15 [6,4,13,11,1,8,7,14,2,3] [] [] t225604 = true := by
  decide +kernel
def t225603 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225603_ok : checkTreeNode 11 72 15 [6,4,13,11,1,8,7,0,2,3] [14] [] t225603 = true := by
  decide +kernel
def t225602 : CertTree := (.conflictDup 4 7 7 10)
theorem t225602_ok : checkTreeNode 11 72 15 [6,4,13,8,1,11,7,14,2,3] [] [] t225602 = true := by
  decide +kernel
def t225601 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225601_ok : checkTreeNode 11 72 15 [6,4,13,8,1,11,7,0,2,3] [14] [] t225601 = true := by
  decide +kernel
def t225600 : CertTree := (.conflictDup 1 3 7 10)
theorem t225600_ok : checkTreeNode 11 72 15 [6,4,14,11,1,7,9,13,2,3] [] [] t225600 = true := by
  decide +kernel
def t225599 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225599_ok : checkTreeNode 11 72 15 [6,4,0,11,1,7,9,13,2,3] [14] [] t225599 = true := by
  decide +kernel
def t225598 : CertTree := (.conflictDup 5 7 7 9)
theorem t225598_ok : checkTreeNode 11 72 15 [6,4,11,12,1,7,9,14,2,3] [] [] t225598 = true := by
  decide +kernel
def t225597 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225597_ok : checkTreeNode 11 72 15 [6,4,11,12,1,7,9,0,2,3] [14] [] t225597 = true := by
  decide +kernel
def t225596 : CertTree := (.conflictDup 1 3 7 10)
theorem t225596_ok : checkTreeNode 11 72 15 [6,4,14,7,1,11,9,13,2,3] [] [] t225596 = true := by
  decide +kernel
def t225595 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225595_ok : checkTreeNode 11 72 15 [6,4,0,7,1,11,9,13,2,3] [14] [] t225595 = true := by
  decide +kernel
def t225594 : CertTree := (.conflictDup 3 5 7 9)
theorem t225594_ok : checkTreeNode 11 72 15 [6,4,7,14,1,8,12,13,2,3] [] [] t225594 = true := by
  decide +kernel
def t225593 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t225593_ok : checkTreeNode 11 72 15 [6,4,7,0,1,8,12,13,2,3] [14] [] t225593 = true := by
  decide +kernel
def t219900 : CertTree := (.conflictDup 5 7 7 9)
theorem t219900_ok : checkTreeNode 11 72 14 [8,4,7,0,1,9,6,13,2,3] [] [] t219900 = true := by
  decide +kernel
def t219899 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a)] [])
theorem t219899_ok : checkTreeNode 11 72 14 [8,4,7,13,1,9,6,0,2,3] [] [] t219899 = true := by
  decide +kernel
def t219898 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t219898_ok : checkTreeNode 11 72 14 [8,4,7,0,1,9,6,0,2,3] [13] [] t219898 = true := by
  decide +kernel
def t219897 : CertTree := (.dual 2 [(1,p 0xe18c4)] [])
theorem t219897_ok : checkTreeNode 11 72 14 [7,4,0,8,1,13,6,10,2,3] [] [] t219897 = true := by
  decide +kernel
def t219896 : CertTree := (.conflictDup 2 4 6 10)
theorem t219896_ok : checkTreeNode 11 72 14 [7,4,13,8,1,0,6,10,2,3] [] [] t219896 = true := by
  decide +kernel
def t219895 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219895_ok : checkTreeNode 11 72 14 [7,4,0,8,1,0,6,10,2,3] [13] [] t219895 = true := by
  decide +kernel
def t219894 : CertTree := (.conflictDup 5 7 7 9)
theorem t219894_ok : checkTreeNode 11 72 14 [7,4,8,0,1,9,6,13,2,3] [] [] t219894 = true := by
  decide +kernel
def t219893 : CertTree := (.advance 3 5 t225607)
theorem t219893_ok : checkTreeNode 11 72 14 [7,4,8,13,1,9,6,0,2,3] [] [] t219893 = true := by
  dsimp only [t219893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225607_ok]
  decide +kernel
def t219892 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t219892_ok : checkTreeNode 11 72 14 [7,4,8,0,1,9,6,0,2,3] [13] [] t219892 = true := by
  decide +kernel
def t219891 : CertTree := (.branch false t225605 [(3,t225606)])
theorem t219891_ok : checkTreeNode 11 72 14 [7,4,6,0,1,8,12,13,2,3] [] [] t219891 = true := by
  dsimp only [t219891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225605_ok,t225606_ok]
  decide +kernel
def t219890 : CertTree := (.conflictDup 2 5 5 7)
theorem t219890_ok : checkTreeNode 11 72 14 [7,4,6,13,1,8,12,0,2,3] [] [] t219890 = true := by
  decide +kernel
def t219889 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t219889_ok : checkTreeNode 11 72 14 [7,4,6,0,1,8,12,0,2,3] [13] [] t219889 = true := by
  decide +kernel
def t219888 : CertTree := (.conflictDup 5 7 7 9)
theorem t219888_ok : checkTreeNode 11 72 14 [6,4,0,11,1,8,7,13,2,3] [] [] t219888 = true := by
  decide +kernel
def t219887 : CertTree := (.branch false t225603 [(7,t225604)])
theorem t219887_ok : checkTreeNode 11 72 14 [6,4,13,11,1,8,7,0,2,3] [] [] t219887 = true := by
  dsimp only [t219887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225603_ok,t225604_ok]
  decide +kernel
def t219886 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219886_ok : checkTreeNode 11 72 14 [6,4,0,11,1,8,7,0,2,3] [13] [] t219886 = true := by
  decide +kernel
def t219885 : CertTree := (.conflictDup 5 7 7 10)
theorem t219885_ok : checkTreeNode 11 72 14 [6,4,0,8,1,11,7,13,2,3] [] [] t219885 = true := by
  decide +kernel
def t219884 : CertTree := (.branch false t225601 [(7,t225602)])
theorem t219884_ok : checkTreeNode 11 72 14 [6,4,13,8,1,11,7,0,2,3] [] [] t219884 = true := by
  dsimp only [t219884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225601_ok,t225602_ok]
  decide +kernel
def t219883 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219883_ok : checkTreeNode 11 72 14 [6,4,0,8,1,11,7,0,2,3] [13] [] t219883 = true := by
  decide +kernel
def t219882 : CertTree := (.branch false t225599 [(2,t225600)])
theorem t219882_ok : checkTreeNode 11 72 14 [6,4,0,11,1,7,9,13,2,3] [] [] t219882 = true := by
  dsimp only [t219882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225599_ok,t225600_ok]
  decide +kernel
def t219881 : CertTree := (.conflictDup 1 3 4 7)
theorem t219881_ok : checkTreeNode 11 72 14 [6,4,13,11,1,7,9,0,2,3] [] [] t219881 = true := by
  decide +kernel
def t219880 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219880_ok : checkTreeNode 11 72 14 [6,4,0,11,1,7,9,0,2,3] [13] [] t219880 = true := by
  decide +kernel
def t219879 : CertTree := (.branch false t225597 [(7,t225598)])
theorem t219879_ok : checkTreeNode 11 72 14 [6,4,11,12,1,7,9,0,2,3] [] [] t219879 = true := by
  dsimp only [t219879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225597_ok,t225598_ok]
  decide +kernel
def t219878 : CertTree := (.branch false t225595 [(2,t225596)])
theorem t219878_ok : checkTreeNode 11 72 14 [6,4,0,7,1,11,9,13,2,3] [] [] t219878 = true := by
  dsimp only [t219878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225595_ok,t225596_ok]
  decide +kernel
def t219877 : CertTree := (.conflictDup 2 4 5 7)
theorem t219877_ok : checkTreeNode 11 72 14 [6,4,13,7,1,11,9,0,2,3] [] [] t219877 = true := by
  decide +kernel
def t219876 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219876_ok : checkTreeNode 11 72 14 [6,4,0,7,1,11,9,0,2,3] [13] [] t219876 = true := by
  decide +kernel
def t219875 : CertTree := (.branch false t225593 [(3,t225594)])
theorem t219875_ok : checkTreeNode 11 72 14 [6,4,7,0,1,8,12,13,2,3] [] [] t219875 = true := by
  dsimp only [t219875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225593_ok,t225594_ok]
  decide +kernel
def t219874 : CertTree := (.conflictDup 2 4 5 7)
theorem t219874_ok : checkTreeNode 11 72 14 [6,4,7,13,1,8,12,0,2,3] [] [] t219874 = true := by
  decide +kernel
def t219873 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t219873_ok : checkTreeNode 11 72 14 [6,4,7,0,1,8,12,0,2,3] [13] [] t219873 = true := by
  decide +kernel
def t206925 : CertTree := (.branch false t219898 [(3,t219899),(7,t219900)])
theorem t206925_ok : checkTreeNode 11 72 13 [8,4,7,0,1,9,6,0,2,3] [] [] t206925 = true := by
  dsimp only [t206925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219898_ok,t219899_ok,t219900_ok]
  decide +kernel
def t206924 : CertTree := (.branch false t219895 [(2,t219896),(5,t219897)])
theorem t206924_ok : checkTreeNode 11 72 13 [7,4,0,8,1,0,6,10,2,3] [] [] t206924 = true := by
  dsimp only [t206924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219895_ok,t219896_ok,t219897_ok]
  decide +kernel
def t206923 : CertTree := (.branch false t219892 [(3,t219893),(7,t219894)])
theorem t206923_ok : checkTreeNode 11 72 13 [7,4,8,0,1,9,6,0,2,3] [] [] t206923 = true := by
  dsimp only [t206923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219892_ok,t219893_ok,t219894_ok]
  decide +kernel
def t206922 : CertTree := (.conflictDup 0 3 7 10)
theorem t206922_ok : checkTreeNode 11 72 13 [7,4,6,0,1,8,0,12,2,3] [] [] t206922 = true := by
  decide +kernel
def t206921 : CertTree := (.branch false t219889 [(3,t219890),(7,t219891)])
theorem t206921_ok : checkTreeNode 11 72 13 [7,4,6,0,1,8,12,0,2,3] [] [] t206921 = true := by
  dsimp only [t206921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219889_ok,t219890_ok,t219891_ok]
  decide +kernel
def t206920 : CertTree := (.dual 10000 [(294,p 0x1554739839ca),(1471,p 0x1544739839ca),(588,p 0xa9e39cc),(294,p 0x2639ce),(882,p 0x39ce)] [])
theorem t206920_ok : checkTreeNode 11 72 13 [7,4,6,12,1,8,0,0,2,3] [] [] t206920 = true := by
  decide +kernel
def t206919 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t206919_ok : checkTreeNode 11 72 13 [7,4,6,0,1,8,0,0,2,3] [12] [] t206919 = true := by
  decide +kernel
def t206918 : CertTree := (.branch false t219886 [(2,t219887),(7,t219888)])
theorem t206918_ok : checkTreeNode 11 72 13 [6,4,0,11,1,8,7,0,2,3] [] [] t206918 = true := by
  dsimp only [t206918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219886_ok,t219887_ok,t219888_ok]
  decide +kernel
def t206917 : CertTree := (.conflictDup 4 6 7 9)
theorem t206917_ok : checkTreeNode 11 72 13 [6,4,0,8,1,12,7,11,2,3] [] [] t206917 = true := by
  decide +kernel
def t206916 : CertTree := (.conflictDup 1 3 7 10)
theorem t206916_ok : checkTreeNode 11 72 13 [6,4,12,8,1,0,7,11,2,3] [] [] t206916 = true := by
  decide +kernel
def t206915 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206915_ok : checkTreeNode 11 72 13 [6,4,0,8,1,0,7,11,2,3] [12] [] t206915 = true := by
  decide +kernel
def t206914 : CertTree := (.branch false t219883 [(2,t219884),(7,t219885)])
theorem t206914_ok : checkTreeNode 11 72 13 [6,4,0,8,1,11,7,0,2,3] [] [] t206914 = true := by
  dsimp only [t206914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219883_ok,t219884_ok,t219885_ok]
  decide +kernel
def t206913 : CertTree := (.conflictDup 1 5 6 10)
theorem t206913_ok : checkTreeNode 11 72 13 [6,4,11,8,1,0,7,12,2,3] [] [] t206913 = true := by
  decide +kernel
def t206912 : CertTree := (.conflictDup 2 4 5 7)
theorem t206912_ok : checkTreeNode 11 72 13 [6,4,11,8,1,12,7,0,2,3] [] [] t206912 = true := by
  decide +kernel
def t206911 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206911_ok : checkTreeNode 11 72 13 [6,4,11,8,1,0,7,0,2,3] [12] [] t206911 = true := by
  decide +kernel
def t206910 : CertTree := (.branch false t219880 [(2,t219881),(7,t219882)])
theorem t206910_ok : checkTreeNode 11 72 13 [6,4,0,11,1,7,9,0,2,3] [] [] t206910 = true := by
  dsimp only [t206910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219880_ok,t219881_ok,t219882_ok]
  decide +kernel
def t206909 : CertTree := (.conflictDup 4 7 7 10)
theorem t206909_ok : checkTreeNode 11 72 13 [6,4,11,0,1,7,9,12,2,3] [] [] t206909 = true := by
  decide +kernel
def t206908 : CertTree := (.advance 3 5 t219879)
theorem t206908_ok : checkTreeNode 11 72 13 [6,4,11,12,1,7,9,0,2,3] [] [] t206908 = true := by
  dsimp only [t206908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219879_ok]
  decide +kernel
def t206907 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t206907_ok : checkTreeNode 11 72 13 [6,4,11,0,1,7,9,0,2,3] [12] [] t206907 = true := by
  decide +kernel
def t206906 : CertTree := (.conflictDup 4 6 7 9)
theorem t206906_ok : checkTreeNode 11 72 13 [6,4,0,7,1,12,9,11,2,3] [] [] t206906 = true := by
  decide +kernel
def t206905 : CertTree := (.conflictDup 1 3 7 10)
theorem t206905_ok : checkTreeNode 11 72 13 [6,4,12,7,1,0,9,11,2,3] [] [] t206905 = true := by
  decide +kernel
def t206904 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206904_ok : checkTreeNode 11 72 13 [6,4,0,7,1,0,9,11,2,3] [12] [] t206904 = true := by
  decide +kernel
def t206903 : CertTree := (.branch false t219876 [(2,t219877),(7,t219878)])
theorem t206903_ok : checkTreeNode 11 72 13 [6,4,0,7,1,11,9,0,2,3] [] [] t206903 = true := by
  dsimp only [t206903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219876_ok,t219877_ok,t219878_ok]
  decide +kernel
def t206902 : CertTree := (.conflictDup 0 3 7 10)
theorem t206902_ok : checkTreeNode 11 72 13 [6,4,7,0,1,8,0,12,2,3] [] [] t206902 = true := by
  decide +kernel
def t206901 : CertTree := (.branch false t219873 [(3,t219874),(7,t219875)])
theorem t206901_ok : checkTreeNode 11 72 13 [6,4,7,0,1,8,12,0,2,3] [] [] t206901 = true := by
  dsimp only [t206901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219873_ok,t219874_ok,t219875_ok]
  decide +kernel
def t206900 : CertTree := (.dual 1 [(1,p 0x2239ce)] [])
theorem t206900_ok : checkTreeNode 11 72 13 [6,4,7,12,1,8,0,0,2,3] [] [] t206900 = true := by
  decide +kernel
def t206899 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t206899_ok : checkTreeNode 11 72 13 [6,4,7,0,1,8,0,0,2,3] [12] [] t206899 = true := by
  decide +kernel
def t182345 : CertTree := (.advance 0 2 t206925)
theorem t182345_ok : checkTreeNode 11 72 12 [8,4,7,0,1,9,6,0,2,3] [] [] t182345 = true := by
  dsimp only [t182345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206925_ok]
  decide +kernel
def t182344 : CertTree := (.advance 7 9 t206924)
theorem t182344_ok : checkTreeNode 11 72 12 [7,4,0,8,1,0,6,10,2,3] [] [] t182344 = true := by
  dsimp only [t182344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206924_ok]
  decide +kernel
def t182343 : CertTree := (.advance 1 3 t206923)
theorem t182343_ok : checkTreeNode 11 72 12 [7,4,8,0,1,9,6,0,2,3] [] [] t182343 = true := by
  dsimp only [t182343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206923_ok]
  decide +kernel
def t182342 : CertTree := (.branch false t206919 [(3,t206920),(6,t206921),(7,t206922)])
theorem t182342_ok : checkTreeNode 11 72 12 [7,4,6,0,1,8,0,0,2,3] [] [] t182342 = true := by
  dsimp only [t182342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206919_ok,t206920_ok,t206921_ok,t206922_ok]
  decide +kernel
def t182341 : CertTree := (.conflictDup 4 7 7 10)
theorem t182341_ok : checkTreeNode 11 72 12 [6,4,0,0,1,8,7,11,2,3] [] [] t182341 = true := by
  decide +kernel
def t182340 : CertTree := (.advance 3 5 t206918)
theorem t182340_ok : checkTreeNode 11 72 12 [6,4,0,11,1,8,7,0,2,3] [] [] t182340 = true := by
  dsimp only [t182340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206918_ok]
  decide +kernel
def t182339 : CertTree := (.conflictDup 1 3 5 7)
theorem t182339_ok : checkTreeNode 11 72 12 [6,4,11,0,1,8,7,0,2,3] [] [] t182339 = true := by
  decide +kernel
def t182338 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t182338_ok : checkTreeNode 11 72 12 [6,4,0,0,1,8,7,0,2,3] [11] [] t182338 = true := by
  decide +kernel
def t182337 : CertTree := (.branch false t206915 [(2,t206916),(5,t206917)])
theorem t182337_ok : checkTreeNode 11 72 12 [6,4,0,8,1,0,7,11,2,3] [] [] t182337 = true := by
  dsimp only [t182337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206915_ok,t206916_ok,t206917_ok]
  decide +kernel
def t182336 : CertTree := (.advance 4 6 t206914)
theorem t182336_ok : checkTreeNode 11 72 12 [6,4,0,8,1,11,7,0,2,3] [] [] t182336 = true := by
  dsimp only [t182336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206914_ok]
  decide +kernel
def t182335 : CertTree := (.branch false t206911 [(5,t206912),(7,t206913)])
theorem t182335_ok : checkTreeNode 11 72 12 [6,4,11,8,1,0,7,0,2,3] [] [] t182335 = true := by
  dsimp only [t182335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206911_ok,t206912_ok,t206913_ok]
  decide +kernel
def t182334 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t182334_ok : checkTreeNode 11 72 12 [6,4,0,8,1,0,7,0,2,3] [11] [] t182334 = true := by
  decide +kernel
def t182333 : CertTree := (.conflictDup 5 7 7 10)
theorem t182333_ok : checkTreeNode 11 72 12 [6,4,0,0,1,7,9,11,2,3] [] [] t182333 = true := by
  decide +kernel
def t182332 : CertTree := (.advance 3 5 t206910)
theorem t182332_ok : checkTreeNode 11 72 12 [6,4,0,11,1,7,9,0,2,3] [] [] t182332 = true := by
  dsimp only [t182332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206910_ok]
  decide +kernel
def t182331 : CertTree := (.branch false t206907 [(3,t206908),(7,t206909)])
theorem t182331_ok : checkTreeNode 11 72 12 [6,4,11,0,1,7,9,0,2,3] [] [] t182331 = true := by
  dsimp only [t182331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206907_ok,t206908_ok,t206909_ok]
  decide +kernel
def t182330 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t182330_ok : checkTreeNode 11 72 12 [6,4,0,0,1,7,9,0,2,3] [11] [] t182330 = true := by
  decide +kernel
def t182329 : CertTree := (.conflictDup 1 3 7 9)
theorem t182329_ok : checkTreeNode 11 72 12 [6,4,9,0,1,7,0,11,2,3] [] [] t182329 = true := by
  decide +kernel
def t182328 : CertTree := (.conflictDup 0 3 4 7)
theorem t182328_ok : checkTreeNode 11 72 12 [6,4,9,0,1,7,11,0,2,3] [] [] t182328 = true := by
  decide +kernel
def t182327 : CertTree := (.conflictDup 0 3 3 6)
theorem t182327_ok : checkTreeNode 11 72 12 [6,4,9,11,1,7,0,0,2,3] [] [] t182327 = true := by
  decide +kernel
def t182326 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t182326_ok : checkTreeNode 11 72 12 [6,4,9,0,1,7,0,0,2,3] [11] [] t182326 = true := by
  decide +kernel
def t182325 : CertTree := (.branch false t206904 [(2,t206905),(5,t206906)])
theorem t182325_ok : checkTreeNode 11 72 12 [6,4,0,7,1,0,9,11,2,3] [] [] t182325 = true := by
  dsimp only [t182325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206904_ok,t206905_ok,t206906_ok]
  decide +kernel
def t182324 : CertTree := (.advance 4 6 t206903)
theorem t182324_ok : checkTreeNode 11 72 12 [6,4,0,7,1,11,9,0,2,3] [] [] t182324 = true := by
  dsimp only [t182324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206903_ok]
  decide +kernel
def t182323 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t182323_ok : checkTreeNode 11 72 12 [6,4,11,7,1,0,9,0,2,3] [] [] t182323 = true := by
  decide +kernel
def t182322 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t182322_ok : checkTreeNode 11 72 12 [6,4,0,7,1,0,9,0,2,3] [11] [] t182322 = true := by
  decide +kernel
def t182321 : CertTree := (.branch false t206899 [(3,t206900),(6,t206901),(7,t206902)])
theorem t182321_ok : checkTreeNode 11 72 12 [6,4,7,0,1,8,0,0,2,3] [] [] t182321 = true := by
  dsimp only [t182321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206899_ok,t206900_ok,t206901_ok,t206902_ok]
  decide +kernel
def t149234 : CertTree := (.advance 1 3 t182345)
theorem t149234_ok : checkTreeNode 11 72 11 [8,4,7,0,1,9,6,0,2,3] [] [] t149234 = true := by
  dsimp only [t149234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182345_ok]
  decide +kernel
def t149233 : CertTree := (.conflictDup 4 7 7 10)
theorem t149233_ok : checkTreeNode 11 72 11 [7,4,0,0,1,8,6,10,2,3] [] [] t149233 = true := by
  decide +kernel
def t149232 : CertTree := (.conflictDup 0 2 3 5)
theorem t149232_ok : checkTreeNode 11 72 11 [7,4,0,10,1,8,6,0,2,3] [] [] t149232 = true := by
  decide +kernel
def t149231 : CertTree := (.conflictDup 1 3 5 7)
theorem t149231_ok : checkTreeNode 11 72 11 [7,4,10,0,1,8,6,0,2,3] [] [] t149231 = true := by
  decide +kernel
def t149230 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t149230_ok : checkTreeNode 11 72 11 [7,4,0,0,1,8,6,0,2,3] [10] [] t149230 = true := by
  decide +kernel
def t149229 : CertTree := (.advance 0 2 t182344)
theorem t149229_ok : checkTreeNode 11 72 11 [7,4,0,8,1,0,6,10,2,3] [] [] t149229 = true := by
  dsimp only [t149229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182344_ok]
  decide +kernel
def t149228 : CertTree := (.conflictDup 0 2 4 6)
theorem t149228_ok : checkTreeNode 11 72 11 [7,4,0,8,1,10,6,0,2,3] [] [] t149228 = true := by
  decide +kernel
def t149227 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t149227_ok : checkTreeNode 11 72 11 [7,4,10,8,1,0,6,0,2,3] [] [] t149227 = true := by
  decide +kernel
def t149226 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t149226_ok : checkTreeNode 11 72 11 [7,4,0,8,1,0,6,0,2,3] [10] [] t149226 = true := by
  decide +kernel
def t149225 : CertTree := (.advance 0 2 t182343)
theorem t149225_ok : checkTreeNode 11 72 11 [7,4,8,0,1,9,6,0,2,3] [] [] t149225 = true := by
  dsimp only [t149225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182343_ok]
  decide +kernel
def t149224 : CertTree := (.conflictDup 0 2 7 9)
theorem t149224_ok : checkTreeNode 11 72 11 [8,4,9,0,1,6,0,10,2,3] [] [] t149224 = true := by
  decide +kernel
def t149223 : CertTree := (.dual 12 [(1,p 0x15290714830a41478c41862082902)] [])
theorem t149223_ok : checkTreeNode 11 72 11 [8,4,9,0,1,6,10,0,2,3] [] [] t149223 = true := by
  decide +kernel
def t149222 : CertTree := (.dual 16 [(2,p 0x2aa8e730739439c8),(1,p 0x2a39ce),(1,p 0x2239ce)] [])
theorem t149222_ok : checkTreeNode 11 72 11 [8,4,9,10,1,6,0,0,2,3] [] [] t149222 = true := by
  decide +kernel
def t149221 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t149221_ok : checkTreeNode 11 72 11 [8,4,9,0,1,6,0,0,2,3] [10] [] t149221 = true := by
  decide +kernel
def t149220 : CertTree := (.advance 0 2 t182342)
theorem t149220_ok : checkTreeNode 11 72 11 [7,4,6,0,1,8,0,0,2,3] [] [] t149220 = true := by
  dsimp only [t149220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182342_ok]
  decide +kernel
def t149219 : CertTree := (.branch false t182338 [(2,t182339),(3,t182340),(7,t182341)])
theorem t149219_ok : checkTreeNode 11 72 11 [6,4,0,0,1,8,7,0,2,3] [] [] t149219 = true := by
  dsimp only [t149219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182338_ok,t182339_ok,t182340_ok,t182341_ok]
  decide +kernel
def t149218 : CertTree := (.branch false t182334 [(2,t182335),(5,t182336),(7,t182337)])
theorem t149218_ok : checkTreeNode 11 72 11 [6,4,0,8,1,0,7,0,2,3] [] [] t149218 = true := by
  dsimp only [t149218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182334_ok,t182335_ok,t182336_ok,t182337_ok]
  decide +kernel
def t149217 : CertTree := (.branch false t182330 [(2,t182331),(3,t182332),(7,t182333)])
theorem t149217_ok : checkTreeNode 11 72 11 [6,4,0,0,1,7,9,0,2,3] [] [] t149217 = true := by
  dsimp only [t149217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182330_ok,t182331_ok,t182332_ok,t182333_ok]
  decide +kernel
def t149216 : CertTree := (.branch false t182326 [(3,t182327),(6,t182328),(7,t182329)])
theorem t149216_ok : checkTreeNode 11 72 11 [6,4,9,0,1,7,0,0,2,3] [] [] t149216 = true := by
  dsimp only [t149216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182326_ok,t182327_ok,t182328_ok,t182329_ok]
  decide +kernel
def t149215 : CertTree := (.branch false t182322 [(2,t182323),(5,t182324),(7,t182325)])
theorem t149215_ok : checkTreeNode 11 72 11 [6,4,0,7,1,0,9,0,2,3] [] [] t149215 = true := by
  dsimp only [t149215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182322_ok,t182323_ok,t182324_ok,t182325_ok]
  decide +kernel
def t149214 : CertTree := (.advance 1 3 t182321)
theorem t149214_ok : checkTreeNode 11 72 11 [6,4,7,0,1,8,0,0,2,3] [] [] t149214 = true := by
  dsimp only [t149214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182321_ok]
  decide +kernel
def t110055 : CertTree := (.conflictDup 1 3 7 9)
theorem t110055_ok : checkTreeNode 11 72 10 [8,4,7,0,1,0,6,9,2,3] [] [] t110055 = true := by
  decide +kernel
def t110054 : CertTree := (.advance 4 6 t149234)
theorem t110054_ok : checkTreeNode 11 72 10 [8,4,7,0,1,9,6,0,2,3] [] [] t110054 = true := by
  dsimp only [t110054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149234_ok]
  decide +kernel
def t110053 : CertTree := (.dual 9997 [(161,p 0xa94839528c512620630c3184),(1129,p 0x2a520e3c73143988),(323,p 0x29081a318a)] [])
theorem t110053_ok : checkTreeNode 11 72 10 [8,4,7,9,1,0,6,0,2,3] [] [] t110053 = true := by
  decide +kernel
def t110052 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110052_ok : checkTreeNode 11 72 10 [8,4,7,0,1,0,6,0,2,3] [9] [] t110052 = true := by
  decide +kernel
def t110051 : CertTree := (.branch false t149230 [(2,t149231),(3,t149232),(7,t149233)])
theorem t110051_ok : checkTreeNode 11 72 10 [7,4,0,0,1,8,6,0,2,3] [] [] t110051 = true := by
  dsimp only [t110051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149230_ok,t149231_ok,t149232_ok,t149233_ok]
  decide +kernel
def t110050 : CertTree := (.branch false t149226 [(2,t149227),(5,t149228),(7,t149229)])
theorem t110050_ok : checkTreeNode 11 72 10 [7,4,0,8,1,0,6,0,2,3] [] [] t110050 = true := by
  dsimp only [t110050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149226_ok,t149227_ok,t149228_ok,t149229_ok]
  decide +kernel
def t110049 : CertTree := (.conflictDup 0 2 7 9)
theorem t110049_ok : checkTreeNode 11 72 10 [7,4,8,0,1,0,6,9,2,3] [] [] t110049 = true := by
  decide +kernel
def t110048 : CertTree := (.advance 4 6 t149225)
theorem t110048_ok : checkTreeNode 11 72 10 [7,4,8,0,1,9,6,0,2,3] [] [] t110048 = true := by
  dsimp only [t110048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149225_ok]
  decide +kernel
def t110047 : CertTree := (.dual 10002 [(952,p 0x54a41c78e62873103186),(477,p 0x2a520e3c73143188),(476,p 0x29081a318a)] [])
theorem t110047_ok : checkTreeNode 11 72 10 [7,4,8,9,1,0,6,0,2,3] [] [] t110047 = true := by
  decide +kernel
def t110046 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110046_ok : checkTreeNode 11 72 10 [7,4,8,0,1,0,6,0,2,3] [9] [] t110046 = true := by
  decide +kernel
def t110045 : CertTree := (.dual 10003 [(741,p 0x1528e614728f34618828c2),(370,p 0x739c68e18c4)] [])
theorem t110045_ok : checkTreeNode 11 72 10 [8,4,0,0,1,6,0,9,2,3] [] [] t110045 = true := by
  decide +kernel
def t110044 : CertTree := (.dual 10003 [(667,p 0x2a520e290614828f3c618828c2),(666,p 0xa42058e18c4)] [])
theorem t110044_ok : checkTreeNode 11 72 10 [8,4,0,0,1,6,9,0,2,3] [] [] t110044 = true := by
  decide +kernel
def t110043 : CertTree := (.dual 9998 [(833,p 0x2aa92730939439c834618828c2),(834,p 0x4c739c18c6)] [])
theorem t110043_ok : checkTreeNode 11 72 10 [8,4,0,9,1,6,0,0,2,3] [] [] t110043 = true := by
  decide +kernel
def t110042 : CertTree := (.branch false t149221 [(3,t149222),(6,t149223),(7,t149224)])
theorem t110042_ok : checkTreeNode 11 72 10 [8,4,9,0,1,6,0,0,2,3] [] [] t110042 = true := by
  dsimp only [t110042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149221_ok,t149222_ok,t149223_ok,t149224_ok]
  decide +kernel
def t110041 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110041_ok : checkTreeNode 11 72 10 [8,4,0,0,1,6,0,0,2,3] [9] [] t110041 = true := by
  decide +kernel
def t110040 : CertTree := (.dual 9 [(1,p 0x153c731431882c518818c2),(2,p 0xf34631418c6)] [])
theorem t110040_ok : checkTreeNode 11 72 10 [8,4,0,6,1,0,0,9,2,3] [] [] t110040 = true := by
  decide +kernel
def t110039 : CertTree := (.dual 9997 [(161,p 0x2a520e54a314498834618828c2),(1129,p 0x2a520e3c731439882c518818c2),(323,p 0x521034631418c6)] [])
theorem t110039_ok : checkTreeNode 11 72 10 [8,4,0,6,1,0,9,0,2,3] [] [] t110039 = true := by
  decide +kernel
def t110038 : CertTree := (.dual 9998 [(833,p 0x2aa92730939439c834618828c2),(834,p 0x4c739c18c6)] [])
theorem t110038_ok : checkTreeNode 11 72 10 [8,4,0,6,1,9,0,0,2,3] [] [] t110038 = true := by
  decide +kernel
def t110037 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t110037_ok : checkTreeNode 11 72 10 [8,4,9,6,1,0,0,0,2,3] [] [] t110037 = true := by
  decide +kernel
def t110036 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t110036_ok : checkTreeNode 11 72 10 [8,4,0,6,1,0,0,0,2,3] [9] [] t110036 = true := by
  decide +kernel
def t110035 : CertTree := (.conflictDup 0 3 6 9)
theorem t110035_ok : checkTreeNode 11 72 10 [8,4,6,0,1,0,7,9,2,3] [] [] t110035 = true := by
  decide +kernel
def t110034 : CertTree := (.conflictDup 1 3 4 6)
theorem t110034_ok : checkTreeNode 11 72 10 [8,4,6,0,1,9,7,0,2,3] [] [] t110034 = true := by
  decide +kernel
def t110033 : CertTree := (.conflictDup 1 3 3 5)
theorem t110033_ok : checkTreeNode 11 72 10 [8,4,6,9,1,0,7,0,2,3] [] [] t110033 = true := by
  decide +kernel
def t110032 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110032_ok : checkTreeNode 11 72 10 [8,4,6,0,1,0,7,0,2,3] [9] [] t110032 = true := by
  decide +kernel
def t110031 : CertTree := (.conflictDup 0 2 7 9)
theorem t110031_ok : checkTreeNode 11 72 10 [7,4,6,0,1,0,8,9,2,3] [] [] t110031 = true := by
  decide +kernel
def t110030 : CertTree := (.conflictDup 0 3 5 7)
theorem t110030_ok : checkTreeNode 11 72 10 [7,4,6,0,1,9,8,0,2,3] [] [] t110030 = true := by
  decide +kernel
def t110029 : CertTree := (.conflictDup 1 3 3 5)
theorem t110029_ok : checkTreeNode 11 72 10 [7,4,6,9,1,0,8,0,2,3] [] [] t110029 = true := by
  decide +kernel
def t110028 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110028_ok : checkTreeNode 11 72 10 [7,4,6,0,1,0,8,0,2,3] [9] [] t110028 = true := by
  decide +kernel
def t110027 : CertTree := (.advance 1 3 t149220)
theorem t110027_ok : checkTreeNode 11 72 10 [7,4,6,0,1,8,0,0,2,3] [] [] t110027 = true := by
  dsimp only [t110027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149220_ok]
  decide +kernel
def t110026 : CertTree := (.advance 0 2 t149219)
theorem t110026_ok : checkTreeNode 11 72 10 [6,4,0,0,1,8,7,0,2,3] [] [] t110026 = true := by
  dsimp only [t110026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149219_ok]
  decide +kernel
def t110025 : CertTree := (.advance 0 2 t149218)
theorem t110025_ok : checkTreeNode 11 72 10 [6,4,0,8,1,0,7,0,2,3] [] [] t110025 = true := by
  dsimp only [t110025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149218_ok]
  decide +kernel
def t110024 : CertTree := (.conflictDup 0 3 6 9)
theorem t110024_ok : checkTreeNode 11 72 10 [6,4,8,0,1,0,7,9,2,3] [] [] t110024 = true := by
  decide +kernel
def t110023 : CertTree := (.conflictDup 0 2 4 6)
theorem t110023_ok : checkTreeNode 11 72 10 [6,4,8,0,1,9,7,0,2,3] [] [] t110023 = true := by
  decide +kernel
def t110022 : CertTree := (.conflictDup 0 2 3 5)
theorem t110022_ok : checkTreeNode 11 72 10 [6,4,8,9,1,0,7,0,2,3] [] [] t110022 = true := by
  decide +kernel
def t110021 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110021_ok : checkTreeNode 11 72 10 [6,4,8,0,1,0,7,0,2,3] [9] [] t110021 = true := by
  decide +kernel
def t110020 : CertTree := (.dual 2 [(1,p 0x1ce71618c6),(1,p 0x739c18c6)] [])
theorem t110020_ok : checkTreeNode 11 72 10 [6,4,0,0,1,7,0,9,2,3] [] [] t110020 = true := by
  decide +kernel
def t110019 : CertTree := (.advance 0 2 t149217)
theorem t110019_ok : checkTreeNode 11 72 10 [6,4,0,0,1,7,9,0,2,3] [] [] t110019 = true := by
  dsimp only [t110019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149217_ok]
  decide +kernel
def t110018 : CertTree := (.conflictDup 0 2 3 5)
theorem t110018_ok : checkTreeNode 11 72 10 [6,4,0,9,1,7,0,0,2,3] [] [] t110018 = true := by
  decide +kernel
def t110017 : CertTree := (.advance 0 2 t149216)
theorem t110017_ok : checkTreeNode 11 72 10 [6,4,9,0,1,7,0,0,2,3] [] [] t110017 = true := by
  dsimp only [t110017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149216_ok]
  decide +kernel
def t110016 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110016_ok : checkTreeNode 11 72 10 [6,4,0,0,1,7,0,0,2,3] [9] [] t110016 = true := by
  decide +kernel
def t110015 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t110015_ok : checkTreeNode 11 72 10 [6,4,0,7,1,0,0,9,2,3] [] [] t110015 = true := by
  decide +kernel
def t110014 : CertTree := (.advance 0 2 t149215)
theorem t110014_ok : checkTreeNode 11 72 10 [6,4,0,7,1,0,9,0,2,3] [] [] t110014 = true := by
  dsimp only [t110014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149215_ok]
  decide +kernel
def t110013 : CertTree := (.conflictDup 0 2 4 6)
theorem t110013_ok : checkTreeNode 11 72 10 [6,4,0,7,1,9,0,0,2,3] [] [] t110013 = true := by
  decide +kernel
def t110012 : CertTree := (.dual 10002 [(952,p 0xaaa78e62873103186),(477,p 0x5553c73143188),(476,p 0x2a79a318a)] [])
theorem t110012_ok : checkTreeNode 11 72 10 [6,4,9,7,1,0,0,0,2,3] [] [] t110012 = true := by
  decide +kernel
def t110011 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t110011_ok : checkTreeNode 11 72 10 [6,4,0,7,1,0,0,0,2,3] [9] [] t110011 = true := by
  decide +kernel
def t110010 : CertTree := (.conflictDup 1 3 7 9)
theorem t110010_ok : checkTreeNode 11 72 10 [6,4,7,0,1,0,8,9,2,3] [] [] t110010 = true := by
  decide +kernel
def t110009 : CertTree := (.conflictDup 0 3 5 7)
theorem t110009_ok : checkTreeNode 11 72 10 [6,4,7,0,1,9,8,0,2,3] [] [] t110009 = true := by
  decide +kernel
def t110008 : CertTree := (.conflictDup 0 2 3 5)
theorem t110008_ok : checkTreeNode 11 72 10 [6,4,7,9,1,0,8,0,2,3] [] [] t110008 = true := by
  decide +kernel
def t110007 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110007_ok : checkTreeNode 11 72 10 [6,4,7,0,1,0,8,0,2,3] [9] [] t110007 = true := by
  decide +kernel
def t110006 : CertTree := (.advance 0 2 t149214)
theorem t110006_ok : checkTreeNode 11 72 10 [6,4,7,0,1,8,0,0,2,3] [] [] t110006 = true := by
  dsimp only [t110006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149214_ok]
  decide +kernel
def t70395 : CertTree := (.dual 16 [(1,p 0x992628d18830a410b),(3,p 0xd18c50a4205),(3,p 0x3)] [])
theorem t70395_ok : checkTreeNode 11 72 9 [0,4,7,0,1,0,6,8,2,3] [] [] t70395 = true := by
  decide +kernel
def t70394 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830c410d),(715,p 0x128407),(3571,p 0x3)] [])
theorem t70394_ok : checkTreeNode 11 72 9 [0,4,7,0,1,8,6,0,2,3] [] [] t70394 = true := by
  decide +kernel
def t70393 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t70393_ok : checkTreeNode 11 72 9 [0,4,7,8,1,0,6,0,2,3] [] [] t70393 = true := by
  decide +kernel
def t70392 : CertTree := (.branch false t110052 [(3,t110053),(5,t110054),(7,t110055)])
theorem t70392_ok : checkTreeNode 11 72 9 [8,4,7,0,1,0,6,0,2,3] [] [] t70392 = true := by
  dsimp only [t70392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110052_ok,t110053_ok,t110054_ok,t110055_ok]
  decide +kernel
def t70391 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t70391_ok : checkTreeNode 11 72 9 [0,4,7,0,1,0,6,0,2,3] [8] [] t70391 = true := by
  decide +kernel
def t70390 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(1667,p 0x2908)] [])
theorem t70390_ok : checkTreeNode 11 72 9 [7,4,0,0,1,0,6,8,2,3] [] [] t70390 = true := by
  decide +kernel
def t70389 : CertTree := (.advance 4 6 t110051)
theorem t70389_ok : checkTreeNode 11 72 9 [7,4,0,0,1,8,6,0,2,3] [] [] t70389 = true := by
  dsimp only [t70389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110051_ok]
  decide +kernel
def t70388 : CertTree := (.advance 3 5 t110050)
theorem t70388_ok : checkTreeNode 11 72 9 [7,4,0,8,1,0,6,0,2,3] [] [] t70388 = true := by
  dsimp only [t70388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110050_ok]
  decide +kernel
def t70387 : CertTree := (.branch false t110046 [(3,t110047),(5,t110048),(7,t110049)])
theorem t70387_ok : checkTreeNode 11 72 9 [7,4,8,0,1,0,6,0,2,3] [] [] t70387 = true := by
  dsimp only [t70387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110046_ok,t110047_ok,t110048_ok,t110049_ok]
  decide +kernel
def t70386 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70386_ok : checkTreeNode 11 72 9 [7,4,0,0,1,0,6,0,2,3] [8] [] t70386 = true := by
  decide +kernel
def t70385 : CertTree := (.dual 10005 [(556,p 0x2a51cc28e51e68c310d),(555,p 0x1e39cc1ce51a3863107),(556,p 0xf1ce6163863107),(3333,p 0x3)] [])
theorem t70385_ok : checkTreeNode 11 72 9 [0,4,0,0,1,6,0,8,2,3] [] [] t70385 = true := by
  decide +kernel
def t70384 : CertTree := (.dual 9999 [(571,p 0x54a41c520c29051e68c310d),(858,p 0x29081a3863107),(285,p 0x84203863105),(286,p 0x108405),(2857,p 0x3)] [])
theorem t70384_ok : checkTreeNode 11 72 9 [0,4,0,0,1,6,8,0,2,3] [] [] t70384 = true := by
  decide +kernel
def t70383 : CertTree := (.dual 5001 [(326,p 0x55528e610728839068c310b),(109,p 0x55520e60e728739068a3109),(217,p 0x151ce7083185)] [])
theorem t70383_ok : checkTreeNode 11 72 9 [0,4,0,8,1,6,0,0,2,3] [] [] t70383 = true := by
  decide +kernel
def t70382 : CertTree := (.dual 10005 [(556,p 0x55528e614728f18830c410d),(555,p 0xa9e39cc1ce50c4207),(556,p 0x54f1ce60a4207),(3333,p 0x3)] [])
theorem t70382_ok : checkTreeNode 11 72 9 [0,4,8,0,1,6,0,0,2,3] [] [] t70382 = true := by
  decide +kernel
def t70381 : CertTree := (.branch false t110041 [(2,t110042),(3,t110043),(6,t110044),(7,t110045)])
theorem t70381_ok : checkTreeNode 11 72 9 [8,4,0,0,1,6,0,0,2,3] [] [] t70381 = true := by
  dsimp only [t70381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110041_ok,t110042_ok,t110043_ok,t110044_ok,t110045_ok]
  decide +kernel
def t70380 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e68a310b),(2,p 0xaaa41cc1ce51a5883109),(2,p 0x54f1ce6163863107),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t70380_ok : checkTreeNode 11 72 9 [0,4,0,0,1,6,0,0,2,3] [8] [] t70380 = true := by
  decide +kernel
def t70379 : CertTree := (.dual 10003 [(1429,p 0x2a78e628631058a3107),(1428,p 0x78c6305)] [])
theorem t70379_ok : checkTreeNode 11 72 9 [0,4,0,6,1,0,0,8,2,3] [] [] t70379 = true := by
  decide +kernel
def t70378 : CertTree := (.dual 4999 [(156,p 0x54a41ca94628931068c310b),(469,p 0x54a41c78e628631058a3107)] [])
theorem t70378_ok : checkTreeNode 11 72 9 [0,4,0,6,1,0,8,0,2,3] [] [] t70378 = true := by
  decide +kernel
def t70377 : CertTree := (.dual 5001 [(326,p 0x55528e610728839068c310b),(109,p 0x55520e60e728739068a3109),(217,p 0x151ce7083185)] [])
theorem t70377_ok : checkTreeNode 11 72 9 [0,4,0,6,1,8,0,0,2,3] [] [] t70377 = true := by
  decide +kernel
def t70376 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t70376_ok : checkTreeNode 11 72 9 [0,4,8,6,1,0,0,0,2,3] [] [] t70376 = true := by
  decide +kernel
def t70375 : CertTree := (.branch false t110036 [(2,t110037),(5,t110038),(6,t110039),(7,t110040)])
theorem t70375_ok : checkTreeNode 11 72 9 [8,4,0,6,1,0,0,0,2,3] [] [] t70375 = true := by
  dsimp only [t70375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110036_ok,t110037_ok,t110038_ok,t110039_ok,t110040_ok]
  decide +kernel
def t70374 : CertTree := (.dual 30 [(1,p 0xaaaa90628731068a310b),(2,p 0xaaa88e62863105883109),(2,p 0x54f3c63143863107),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t70374_ok : checkTreeNode 11 72 9 [0,4,0,6,1,0,0,0,2,3] [8] [] t70374 = true := by
  decide +kernel
def t70373 : CertTree := (.conflictDup 1 3 7 9)
theorem t70373_ok : checkTreeNode 11 72 9 [0,4,6,0,1,0,7,8,2,3] [] [] t70373 = true := by
  decide +kernel
def t70372 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830c410d),(715,p 0x128407),(3571,p 0x3)] [])
theorem t70372_ok : checkTreeNode 11 72 9 [0,4,6,0,1,8,7,0,2,3] [] [] t70372 = true := by
  decide +kernel
def t70371 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t70371_ok : checkTreeNode 11 72 9 [0,4,6,8,1,0,7,0,2,3] [] [] t70371 = true := by
  decide +kernel
def t70370 : CertTree := (.branch false t110032 [(3,t110033),(5,t110034),(7,t110035)])
theorem t70370_ok : checkTreeNode 11 72 9 [8,4,6,0,1,0,7,0,2,3] [] [] t70370 = true := by
  dsimp only [t70370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110032_ok,t110033_ok,t110034_ok,t110035_ok]
  decide +kernel
def t70369 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t70369_ok : checkTreeNode 11 72 9 [0,4,6,0,1,0,7,0,2,3] [8] [] t70369 = true := by
  decide +kernel
def t70368 : CertTree := (.conflictDup 1 3 7 9)
theorem t70368_ok : checkTreeNode 11 72 9 [7,4,6,0,1,0,0,8,2,3] [] [] t70368 = true := by
  decide +kernel
def t70367 : CertTree := (.branch false t110028 [(3,t110029),(5,t110030),(7,t110031)])
theorem t70367_ok : checkTreeNode 11 72 9 [7,4,6,0,1,0,8,0,2,3] [] [] t70367 = true := by
  dsimp only [t70367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110028_ok,t110029_ok,t110030_ok,t110031_ok]
  decide +kernel
def t70366 : CertTree := (.advance 4 6 t110027)
theorem t70366_ok : checkTreeNode 11 72 9 [7,4,6,0,1,8,0,0,2,3] [] [] t70366 = true := by
  dsimp only [t70366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110027_ok]
  decide +kernel
def t70365 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t70365_ok : checkTreeNode 11 72 9 [7,4,6,8,1,0,0,0,2,3] [] [] t70365 = true := by
  decide +kernel
def t70364 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t70364_ok : checkTreeNode 11 72 9 [7,4,6,0,1,0,0,0,2,3] [8] [] t70364 = true := by
  decide +kernel
def t70363 : CertTree := (.conflictDup 0 2 7 9)
theorem t70363_ok : checkTreeNode 11 72 9 [6,4,0,0,1,0,7,8,2,3] [] [] t70363 = true := by
  decide +kernel
def t70362 : CertTree := (.advance 4 6 t110026)
theorem t70362_ok : checkTreeNode 11 72 9 [6,4,0,0,1,8,7,0,2,3] [] [] t70362 = true := by
  dsimp only [t70362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110026_ok]
  decide +kernel
def t70361 : CertTree := (.advance 3 5 t110025)
theorem t70361_ok : checkTreeNode 11 72 9 [6,4,0,8,1,0,7,0,2,3] [] [] t70361 = true := by
  dsimp only [t70361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110025_ok]
  decide +kernel
def t70360 : CertTree := (.branch false t110021 [(3,t110022),(5,t110023),(7,t110024)])
theorem t70360_ok : checkTreeNode 11 72 9 [6,4,8,0,1,0,7,0,2,3] [] [] t70360 = true := by
  dsimp only [t70360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110021_ok,t110022_ok,t110023_ok,t110024_ok]
  decide +kernel
def t70359 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70359_ok : checkTreeNode 11 72 9 [6,4,0,0,1,0,7,0,2,3] [8] [] t70359 = true := by
  decide +kernel
def t70358 : CertTree := (.branch false t110016 [(2,t110017),(3,t110018),(6,t110019),(7,t110020)])
theorem t70358_ok : checkTreeNode 11 72 9 [6,4,0,0,1,7,0,0,2,3] [] [] t70358 = true := by
  dsimp only [t70358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110016_ok,t110017_ok,t110018_ok,t110019_ok,t110020_ok]
  decide +kernel
def t70357 : CertTree := (.branch false t110011 [(2,t110012),(5,t110013),(6,t110014),(7,t110015)])
theorem t70357_ok : checkTreeNode 11 72 9 [6,4,0,7,1,0,0,0,2,3] [] [] t70357 = true := by
  dsimp only [t70357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110011_ok,t110012_ok,t110013_ok,t110014_ok,t110015_ok]
  decide +kernel
def t70356 : CertTree := (.conflictDup 0 2 7 9)
theorem t70356_ok : checkTreeNode 11 72 9 [6,4,7,0,1,0,0,8,2,3] [] [] t70356 = true := by
  decide +kernel
def t70355 : CertTree := (.branch false t110007 [(3,t110008),(5,t110009),(7,t110010)])
theorem t70355_ok : checkTreeNode 11 72 9 [6,4,7,0,1,0,8,0,2,3] [] [] t70355 = true := by
  dsimp only [t70355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110007_ok,t110008_ok,t110009_ok,t110010_ok]
  decide +kernel
def t70354 : CertTree := (.advance 4 6 t110006)
theorem t70354_ok : checkTreeNode 11 72 9 [6,4,7,0,1,8,0,0,2,3] [] [] t70354 = true := by
  dsimp only [t70354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110006_ok]
  decide +kernel
def t70353 : CertTree := (.dual 9999 [(1333,p 0xaaa78e62873103186),(667,p 0xa9e318c)] [])
theorem t70353_ok : checkTreeNode 11 72 9 [6,4,7,8,1,0,0,0,2,3] [] [] t70353 = true := by
  decide +kernel
def t70352 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t70352_ok : checkTreeNode 11 72 9 [6,4,7,0,1,0,0,0,2,3] [8] [] t70352 = true := by
  decide +kernel
def t38565 : CertTree := (.dual 16 [(1,p 0x1324c51a68a310b),(2,p 0xd18c5163863105),(1,p 0x3463145863185),(1,p 0x63183),(2,p 0x3)] [])
theorem t38565_ok : checkTreeNode 11 72 8 [0,4,0,0,1,0,6,7,2,3] [] [] t38565 = true := by
  decide +kernel
def t38564 : CertTree := (.dual 10005 [(556,p 0x54a41c520c29051e68c310d),(555,p 0x29081a3863107),(556,p 0x2908163863107),(3333,p 0x3)] [])
theorem t38564_ok : checkTreeNode 11 72 8 [0,4,0,0,1,7,6,0,2,3] [] [] t38564 = true := by
  decide +kernel
def t38563 : CertTree := (.dual 9999 [(196,p 0x54a41ca94628831068a310b),(392,p 0x54a41ca90628731068a310b),(588,p 0x54a41c78e628631058a3107),(5295,p 0x3)] [])
theorem t38563_ok : checkTreeNode 11 72 8 [0,4,0,7,1,0,6,0,2,3] [] [] t38563 = true := by
  decide +kernel
def t38562 : CertTree := (.branch false t70391 [(0,t70392),(3,t70393),(5,t70394),(7,t70395)])
theorem t38562_ok : checkTreeNode 11 72 8 [0,4,7,0,1,0,6,0,2,3] [] [] t38562 = true := by
  dsimp only [t38562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70391_ok,t70392_ok,t70393_ok,t70394_ok,t70395_ok]
  decide +kernel
def t38561 : CertTree := (.branch false t70386 [(2,t70387),(3,t70388),(5,t70389),(7,t70390)])
theorem t38561_ok : checkTreeNode 11 72 8 [7,4,0,0,1,0,6,0,2,3] [] [] t38561 = true := by
  dsimp only [t38561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70386_ok,t70387_ok,t70388_ok,t70389_ok,t70390_ok]
  decide +kernel
def t38560 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t38560_ok : checkTreeNode 11 72 8 [0,4,0,0,1,0,6,0,2,3] [7] [] t38560 = true := by
  decide +kernel
def t38559 : CertTree := (.branch false t70380 [(0,t70381),(2,t70382),(3,t70383),(6,t70384),(7,t70385)])
theorem t38559_ok : checkTreeNode 11 72 8 [0,4,0,0,1,6,0,0,2,3] [] [] t38559 = true := by
  dsimp only [t38559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70380_ok,t70381_ok,t70382_ok,t70383_ok,t70384_ok,t70385_ok]
  decide +kernel
def t38558 : CertTree := (.branch false t70374 [(0,t70375),(2,t70376),(5,t70377),(6,t70378),(7,t70379)])
theorem t38558_ok : checkTreeNode 11 72 8 [0,4,0,6,1,0,0,0,2,3] [] [] t38558 = true := by
  dsimp only [t38558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70374_ok,t70375_ok,t70376_ok,t70377_ok,t70378_ok,t70379_ok]
  decide +kernel
def t38557 : CertTree := (.dual 10002 [(556,p 0x2a78e628d14830a4107),(555,p 0x54f1cc50a4207),(1667,p 0x3cd18c50a4205),(1666,p 0xf18c6084205)] [])
theorem t38557_ok : checkTreeNode 11 72 8 [0,4,6,0,1,0,0,7,2,3] [] [] t38557 = true := by
  decide +kernel
def t38556 : CertTree := (.branch false t70369 [(0,t70370),(3,t70371),(5,t70372),(7,t70373)])
theorem t38556_ok : checkTreeNode 11 72 8 [0,4,6,0,1,0,7,0,2,3] [] [] t38556 = true := by
  dsimp only [t38556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70369_ok,t70370_ok,t70371_ok,t70372_ok,t70373_ok]
  decide +kernel
def t38555 : CertTree := (.dual 10003 [(698,p 0x55528e614728f18830c410b),(116,p 0x5531ce60e728d18830a4107),(349,p 0x151ce70a4205),(5465,p 0x3)] [])
theorem t38555_ok : checkTreeNode 11 72 8 [0,4,6,0,1,7,0,0,2,3] [] [] t38555 = true := by
  decide +kernel
def t38554 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t38554_ok : checkTreeNode 11 72 8 [0,4,6,7,1,0,0,0,2,3] [] [] t38554 = true := by
  decide +kernel
def t38553 : CertTree := (.branch false t70364 [(3,t70365),(5,t70366),(6,t70367),(7,t70368)])
theorem t38553_ok : checkTreeNode 11 72 8 [7,4,6,0,1,0,0,0,2,3] [] [] t38553 = true := by
  dsimp only [t38553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70364_ok,t70365_ok,t70366_ok,t70367_ok,t70368_ok]
  decide +kernel
def t38552 : CertTree := (.dual 30 [(1,p 0xaaaa90628f18830a410b),(2,p 0xaaa88e628d1483084109),(2,p 0x153cf18c50a4207),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t38552_ok : checkTreeNode 11 72 8 [0,4,6,0,1,0,0,0,2,3] [7] [] t38552 = true := by
  decide +kernel
def t38551 : CertTree := (.dual 4 [(1,p 0x1334631458e18c4),(1,p 0xf34631458e18c4)] [])
theorem t38551_ok : checkTreeNode 11 72 8 [6,4,0,0,1,0,0,7,2,3] [] [] t38551 = true := by
  decide +kernel
def t38550 : CertTree := (.branch false t70359 [(2,t70360),(3,t70361),(5,t70362),(7,t70363)])
theorem t38550_ok : checkTreeNode 11 72 8 [6,4,0,0,1,0,7,0,2,3] [] [] t38550 = true := by
  dsimp only [t38550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70359_ok,t70360_ok,t70361_ok,t70362_ok,t70363_ok]
  decide +kernel
def t38549 : CertTree := (.advance 4 6 t70358)
theorem t38549_ok : checkTreeNode 11 72 8 [6,4,0,0,1,7,0,0,2,3] [] [] t38549 = true := by
  dsimp only [t38549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70358_ok]
  decide +kernel
def t38548 : CertTree := (.advance 3 5 t70357)
theorem t38548_ok : checkTreeNode 11 72 8 [6,4,0,7,1,0,0,0,2,3] [] [] t38548 = true := by
  dsimp only [t38548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70357_ok]
  decide +kernel
def t38547 : CertTree := (.branch false t70352 [(3,t70353),(5,t70354),(6,t70355),(7,t70356)])
theorem t38547_ok : checkTreeNode 11 72 8 [6,4,7,0,1,0,0,0,2,3] [] [] t38547 = true := by
  dsimp only [t38547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70352_ok,t70353_ok,t70354_ok,t70355_ok,t70356_ok]
  decide +kernel
def t38546 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t38546_ok : checkTreeNode 11 72 8 [6,4,0,0,1,0,0,0,2,3] [7] [] t38546 = true := by
  decide +kernel
def t18494 : CertTree := (.dual 2 [(1,p 0x44d18c5163863105)] [])
theorem t18494_ok : checkTreeNode 11 72 7 [0,4,0,0,1,0,0,6,2,3] [] [] t18494 = true := by
  decide +kernel
def t18493 : CertTree := (.branch false t38560 [(0,t38561),(2,t38562),(3,t38563),(5,t38564),(7,t38565)])
theorem t18493_ok : checkTreeNode 11 72 7 [0,4,0,0,1,0,6,0,2,3] [] [] t18493 = true := by
  dsimp only [t18493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38560_ok,t38561_ok,t38562_ok,t38563_ok,t38564_ok,t38565_ok]
  decide +kernel
def t18492 : CertTree := (.advance 4 6 t38559)
theorem t18492_ok : checkTreeNode 11 72 7 [0,4,0,0,1,6,0,0,2,3] [] [] t18492 = true := by
  dsimp only [t18492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38559_ok]
  decide +kernel
def t18491 : CertTree := (.advance 3 5 t38558)
theorem t18491_ok : checkTreeNode 11 72 7 [0,4,0,6,1,0,0,0,2,3] [] [] t18491 = true := by
  dsimp only [t18491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38558_ok]
  decide +kernel
def t18490 : CertTree := (.branch false t38552 [(0,t38553),(3,t38554),(5,t38555),(6,t38556),(7,t38557)])
theorem t18490_ok : checkTreeNode 11 72 7 [0,4,6,0,1,0,0,0,2,3] [] [] t18490 = true := by
  dsimp only [t18490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38552_ok,t38553_ok,t38554_ok,t38555_ok,t38556_ok,t38557_ok]
  decide +kernel
def t18489 : CertTree := (.branch false t38546 [(2,t38547),(3,t38548),(5,t38549),(6,t38550),(7,t38551)])
theorem t18489_ok : checkTreeNode 11 72 7 [6,4,0,0,1,0,0,0,2,3] [] [] t18489 = true := by
  dsimp only [t18489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38546_ok,t38547_ok,t38548_ok,t38549_ok,t38550_ok,t38551_ok]
  decide +kernel
def t18488 : CertTree := (.dual 30 [(1,p 0x1555520c51e68a310b),(2,p 0x155511cc51a5883109),(2,p 0x153cf18c5163863107),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t18488_ok : checkTreeNode 11 72 7 [0,4,0,0,1,0,0,0,2,3] [6] [] t18488 = true := by
  decide +kernel
def t6738 : CertTree := (.branch false t18488 [(0,t18489),(2,t18490),(3,t18491),(5,t18492),(6,t18493),(7,t18494)])
theorem t6738_ok : checkTreeNode 11 72 6 [0,4,0,0,1,0,0,0,2,3] [] [] t6738 = true := by
  dsimp only [t6738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18488_ok,t18489_ok,t18490_ok,t18491_ok,t18492_ok,t18493_ok,t18494_ok]
  decide +kernel
def t1919 : CertTree := (.advance 8 10 t6738)
theorem t1919_ok : checkTreeNode 11 72 5 [0,4,0,0,1,0,0,0,2,3] [] [] t1919 = true := by
  dsimp only [t1919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6738_ok]
  decide +kernel
end Pure11L72
