import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224039 : CertTree := (.conflictDup 2 4 7 10)
theorem t224039_ok : checkTreeNode 11 72 15 [4,1,14,2,11,12,8,7,3,6] [] [] t224039 = true := by
  decide +kernel
def t224038 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224038_ok : checkTreeNode 11 72 15 [4,1,0,2,11,12,8,7,3,6] [14] [] t224038 = true := by
  decide +kernel
def t224037 : CertTree := (.conflictDup 1 4 7 10)
theorem t224037_ok : checkTreeNode 11 72 15 [4,1,14,2,10,13,7,8,3,6] [] [] t224037 = true := by
  decide +kernel
def t224036 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224036_ok : checkTreeNode 11 72 15 [4,1,0,2,10,13,7,8,3,6] [14] [] t224036 = true := by
  decide +kernel
def t215714 : CertTree := (.conflictDup 1 4 7 10)
theorem t215714_ok : checkTreeNode 11 72 14 [4,1,13,2,12,11,8,7,3,6] [] [] t215714 = true := by
  decide +kernel
def t215713 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215713_ok : checkTreeNode 11 72 14 [4,1,0,2,12,11,8,7,3,6] [13] [] t215713 = true := by
  decide +kernel
def t215712 : CertTree := (.branch false t224038 [(2,t224039)])
theorem t215712_ok : checkTreeNode 11 72 14 [4,1,0,2,11,12,8,7,3,6] [] [] t215712 = true := by
  dsimp only [t215712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224038_ok,t224039_ok]
  decide +kernel
def t215711 : CertTree := (.conflictDup 1 4 7 10)
theorem t215711_ok : checkTreeNode 11 72 14 [4,1,13,2,12,8,11,7,3,6] [] [] t215711 = true := by
  decide +kernel
def t215710 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215710_ok : checkTreeNode 11 72 14 [4,1,0,2,12,8,11,7,3,6] [13] [] t215710 = true := by
  decide +kernel
def t215709 : CertTree := (.branch false t224036 [(2,t224037)])
theorem t215709_ok : checkTreeNode 11 72 14 [4,1,0,2,10,13,7,8,3,6] [] [] t215709 = true := by
  dsimp only [t215709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224036_ok,t224037_ok]
  decide +kernel
def t215708 : CertTree := (.conflictDup 0 3 6 9)
theorem t215708_ok : checkTreeNode 11 72 14 [4,1,13,2,10,0,7,8,3,6] [] [] t215708 = true := by
  decide +kernel
def t215707 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215707_ok : checkTreeNode 11 72 14 [4,1,0,2,10,0,7,8,3,6] [13] [] t215707 = true := by
  decide +kernel
def t215706 : CertTree := (.conflictDup 0 4 7 10)
theorem t215706_ok : checkTreeNode 11 72 14 [4,1,13,2,8,7,12,11,3,6] [] [] t215706 = true := by
  decide +kernel
def t215705 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215705_ok : checkTreeNode 11 72 14 [4,1,0,2,8,7,12,11,3,6] [13] [] t215705 = true := by
  decide +kernel
def t215704 : CertTree := (.conflictDup 2 4 7 9)
theorem t215704_ok : checkTreeNode 11 72 14 [4,1,13,2,9,8,6,12,3,7] [] [] t215704 = true := by
  decide +kernel
def t215703 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215703_ok : checkTreeNode 11 72 14 [4,1,0,2,9,8,6,12,3,7] [13] [] t215703 = true := by
  decide +kernel
def t198943 : CertTree := (.conflictDup 3 6 7 9)
theorem t198943_ok : checkTreeNode 11 72 13 [6,1,0,2,9,4,10,12,3,5] [] [] t198943 = true := by
  decide +kernel
def t198942 : CertTree := (.conflictDup 2 4 5 7)
theorem t198942_ok : checkTreeNode 11 72 13 [6,1,12,2,9,4,10,0,3,5] [] [] t198942 = true := by
  decide +kernel
def t198941 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198941_ok : checkTreeNode 11 72 13 [6,1,0,2,9,4,10,0,3,5] [12] [] t198941 = true := by
  decide +kernel
def t198940 : CertTree := (.branch false t215713 [(2,t215714)])
theorem t198940_ok : checkTreeNode 11 72 13 [4,1,0,2,12,11,8,7,3,6] [] [] t198940 = true := by
  dsimp only [t198940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215713_ok,t215714_ok]
  decide +kernel
def t198939 : CertTree := (.conflictDup 1 4 6 8)
theorem t198939_ok : checkTreeNode 11 72 13 [4,1,12,2,0,11,8,7,3,6] [] [] t198939 = true := by
  decide +kernel
def t198938 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198938_ok : checkTreeNode 11 72 13 [4,1,0,2,0,11,8,7,3,6] [12] [] t198938 = true := by
  decide +kernel
def t198937 : CertTree := (.advance 3 5 t215712)
theorem t198937_ok : checkTreeNode 11 72 13 [4,1,0,2,11,12,8,7,3,6] [] [] t198937 = true := by
  dsimp only [t198937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215712_ok]
  decide +kernel
def t198936 : CertTree := (.conflictDup 1 4 6 8)
theorem t198936_ok : checkTreeNode 11 72 13 [4,1,12,2,11,0,8,7,3,6] [] [] t198936 = true := by
  decide +kernel
def t198935 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198935_ok : checkTreeNode 11 72 13 [4,1,0,2,11,0,8,7,3,6] [12] [] t198935 = true := by
  decide +kernel
def t198934 : CertTree := (.branch false t215710 [(2,t215711)])
theorem t198934_ok : checkTreeNode 11 72 13 [4,1,0,2,12,8,11,7,3,6] [] [] t198934 = true := by
  dsimp only [t198934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215710_ok,t215711_ok]
  decide +kernel
def t198933 : CertTree := (.conflictDup 0 4 5 7)
theorem t198933_ok : checkTreeNode 11 72 13 [4,1,12,2,0,8,11,7,3,6] [] [] t198933 = true := by
  decide +kernel
def t198932 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198932_ok : checkTreeNode 11 72 13 [4,1,0,2,0,8,11,7,3,6] [12] [] t198932 = true := by
  decide +kernel
def t198931 : CertTree := (.conflictDup 4 6 6 8)
theorem t198931_ok : checkTreeNode 11 72 13 [4,1,0,2,11,8,12,7,3,6] [] [] t198931 = true := by
  decide +kernel
def t198930 : CertTree := (.conflictDup 0 4 4 6)
theorem t198930_ok : checkTreeNode 11 72 13 [4,1,12,2,11,8,0,7,3,6] [] [] t198930 = true := by
  decide +kernel
def t198929 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t198929_ok : checkTreeNode 11 72 13 [4,1,0,2,11,8,0,7,3,6] [12] [] t198929 = true := by
  decide +kernel
def t198928 : CertTree := (.branch false t215707 [(2,t215708),(5,t215709)])
theorem t198928_ok : checkTreeNode 11 72 13 [4,1,0,2,10,0,7,8,3,6] [] [] t198928 = true := by
  dsimp only [t198928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215707_ok,t215708_ok,t215709_ok]
  decide +kernel
def t198927 : CertTree := (.conflictDup 4 6 7 10)
theorem t198927_ok : checkTreeNode 11 72 13 [4,1,0,2,8,12,7,11,3,6] [] [] t198927 = true := by
  decide +kernel
def t198926 : CertTree := (.conflictDup 2 4 7 9)
theorem t198926_ok : checkTreeNode 11 72 13 [4,1,12,2,8,0,7,11,3,6] [] [] t198926 = true := by
  decide +kernel
def t198925 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198925_ok : checkTreeNode 11 72 13 [4,1,0,2,8,0,7,11,3,6] [12] [] t198925 = true := by
  decide +kernel
def t198924 : CertTree := (.conflictDup 3 6 7 10)
theorem t198924_ok : checkTreeNode 11 72 13 [4,1,0,2,8,11,7,12,3,6] [] [] t198924 = true := by
  decide +kernel
def t198923 : CertTree := (.conflictDup 0 4 4 6)
theorem t198923_ok : checkTreeNode 11 72 13 [4,1,12,2,8,11,7,0,3,6] [] [] t198923 = true := by
  decide +kernel
def t198922 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198922_ok : checkTreeNode 11 72 13 [4,1,0,2,8,11,7,0,3,6] [12] [] t198922 = true := by
  decide +kernel
def t198921 : CertTree := (.branch false t215705 [(2,t215706)])
theorem t198921_ok : checkTreeNode 11 72 13 [4,1,0,2,8,7,12,11,3,6] [] [] t198921 = true := by
  dsimp only [t198921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215705_ok,t215706_ok]
  decide +kernel
def t198920 : CertTree := (.conflictDup 2 4 7 9)
theorem t198920_ok : checkTreeNode 11 72 13 [4,1,12,2,8,7,0,11,3,6] [] [] t198920 = true := by
  decide +kernel
def t198919 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t198919_ok : checkTreeNode 11 72 13 [4,1,0,2,8,7,0,11,3,6] [12] [] t198919 = true := by
  decide +kernel
def t198918 : CertTree := (.conflictDup 4 6 7 9)
theorem t198918_ok : checkTreeNode 11 72 13 [4,1,0,2,8,7,11,12,3,6] [] [] t198918 = true := by
  decide +kernel
def t198917 : CertTree := (.conflictDup 1 4 4 6)
theorem t198917_ok : checkTreeNode 11 72 13 [4,1,12,2,8,7,11,0,3,6] [] [] t198917 = true := by
  decide +kernel
def t198916 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198916_ok : checkTreeNode 11 72 13 [4,1,0,2,8,7,11,0,3,6] [12] [] t198916 = true := by
  decide +kernel
def t198915 : CertTree := (.conflictDup 4 6 6 9)
theorem t198915_ok : checkTreeNode 11 72 13 [4,1,0,2,12,8,11,6,3,7] [] [] t198915 = true := by
  decide +kernel
def t198914 : CertTree := (.conflictDup 0 3 6 8)
theorem t198914_ok : checkTreeNode 11 72 13 [4,1,12,2,0,8,11,6,3,7] [] [] t198914 = true := by
  decide +kernel
def t198913 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198913_ok : checkTreeNode 11 72 13 [4,1,0,2,0,8,11,6,3,7] [12] [] t198913 = true := by
  decide +kernel
def t198912 : CertTree := (.conflictDup 3 6 6 9)
theorem t198912_ok : checkTreeNode 11 72 13 [4,1,0,2,11,8,12,6,3,7] [] [] t198912 = true := by
  decide +kernel
def t198911 : CertTree := (.conflictDup 0 4 4 6)
theorem t198911_ok : checkTreeNode 11 72 13 [4,1,12,2,11,8,0,6,3,7] [] [] t198911 = true := by
  decide +kernel
def t198910 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t198910_ok : checkTreeNode 11 72 13 [4,1,0,2,11,8,0,6,3,7] [12] [] t198910 = true := by
  decide +kernel
def t198909 : CertTree := (.branch false t215703 [(2,t215704)])
theorem t198909_ok : checkTreeNode 11 72 13 [4,1,0,2,9,8,6,12,3,7] [] [] t198909 = true := by
  dsimp only [t198909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215703_ok,t215704_ok]
  decide +kernel
def t198908 : CertTree := (.conflictDup 2 4 5 7)
theorem t198908_ok : checkTreeNode 11 72 13 [4,1,12,2,9,8,6,0,3,7] [] [] t198908 = true := by
  decide +kernel
def t198907 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198907_ok : checkTreeNode 11 72 13 [4,1,0,2,9,8,6,0,3,7] [12] [] t198907 = true := by
  decide +kernel
def t198906 : CertTree := (.conflictDup 4 6 7 9)
theorem t198906_ok : checkTreeNode 11 72 13 [4,1,0,2,9,6,8,12,3,7] [] [] t198906 = true := by
  decide +kernel
def t198905 : CertTree := (.conflictDup 2 4 5 7)
theorem t198905_ok : checkTreeNode 11 72 13 [4,1,12,2,9,6,8,0,3,7] [] [] t198905 = true := by
  decide +kernel
def t198904 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198904_ok : checkTreeNode 11 72 13 [4,1,0,2,9,6,8,0,3,7] [12] [] t198904 = true := by
  decide +kernel
def t171498 : CertTree := (.conflictDup 3 6 7 10)
theorem t171498_ok : checkTreeNode 11 72 12 [6,1,0,2,11,4,10,9,3,5] [] [] t171498 = true := by
  decide +kernel
def t171497 : CertTree := (.conflictDup 1 3 7 9)
theorem t171497_ok : checkTreeNode 11 72 12 [6,1,11,2,0,4,10,9,3,5] [] [] t171497 = true := by
  decide +kernel
def t171496 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171496_ok : checkTreeNode 11 72 12 [6,1,0,2,0,4,10,9,3,5] [11] [] t171496 = true := by
  decide +kernel
def t171495 : CertTree := (.conflictDup 4 6 7 9)
theorem t171495_ok : checkTreeNode 11 72 12 [6,1,0,2,10,4,9,11,3,5] [] [] t171495 = true := by
  decide +kernel
def t171494 : CertTree := (.conflictDup 2 4 5 7)
theorem t171494_ok : checkTreeNode 11 72 12 [6,1,11,2,10,4,9,0,3,5] [] [] t171494 = true := by
  decide +kernel
def t171493 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171493_ok : checkTreeNode 11 72 12 [6,1,0,2,10,4,9,0,3,5] [11] [] t171493 = true := by
  decide +kernel
def t171492 : CertTree := (.branch false t198941 [(2,t198942),(7,t198943)])
theorem t171492_ok : checkTreeNode 11 72 12 [6,1,0,2,9,4,10,0,3,5] [] [] t171492 = true := by
  dsimp only [t171492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198941_ok,t198942_ok,t198943_ok]
  decide +kernel
def t171491 : CertTree := (.branch false t198938 [(2,t198939),(4,t198940)])
theorem t171491_ok : checkTreeNode 11 72 12 [4,1,0,2,0,11,8,7,3,6] [] [] t171491 = true := by
  dsimp only [t171491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198938_ok,t198939_ok,t198940_ok]
  decide +kernel
def t171490 : CertTree := (.branch false t198935 [(2,t198936),(5,t198937)])
theorem t171490_ok : checkTreeNode 11 72 12 [4,1,0,2,11,0,8,7,3,6] [] [] t171490 = true := by
  dsimp only [t171490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198935_ok,t198936_ok,t198937_ok]
  decide +kernel
def t171489 : CertTree := (.conflictDup 0 3 7 10)
theorem t171489_ok : checkTreeNode 11 72 12 [4,1,11,2,0,0,8,7,3,6] [] [] t171489 = true := by
  decide +kernel
def t171488 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t171488_ok : checkTreeNode 11 72 12 [4,1,0,2,0,0,8,7,3,6] [11] [] t171488 = true := by
  decide +kernel
def t171487 : CertTree := (.branch false t198932 [(2,t198933),(4,t198934)])
theorem t171487_ok : checkTreeNode 11 72 12 [4,1,0,2,0,8,11,7,3,6] [] [] t171487 = true := by
  dsimp only [t171487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198932_ok,t198933_ok,t198934_ok]
  decide +kernel
def t171486 : CertTree := (.branch false t198929 [(2,t198930),(6,t198931)])
theorem t171486_ok : checkTreeNode 11 72 12 [4,1,0,2,11,8,0,7,3,6] [] [] t171486 = true := by
  dsimp only [t171486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198929_ok,t198930_ok,t198931_ok]
  decide +kernel
def t171485 : CertTree := (.conflictDup 0 3 7 10)
theorem t171485_ok : checkTreeNode 11 72 12 [4,1,11,2,0,8,0,7,3,6] [] [] t171485 = true := by
  decide +kernel
def t171484 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t171484_ok : checkTreeNode 11 72 12 [4,1,0,2,0,8,0,7,3,6] [11] [] t171484 = true := by
  decide +kernel
def t171483 : CertTree := (.advance 3 5 t198928)
theorem t171483_ok : checkTreeNode 11 72 12 [4,1,0,2,10,0,7,8,3,6] [] [] t171483 = true := by
  dsimp only [t171483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198928_ok]
  decide +kernel
def t171482 : CertTree := (.conflictDup 4 6 7 10)
theorem t171482_ok : checkTreeNode 11 72 12 [4,1,0,2,11,8,7,10,3,6] [] [] t171482 = true := by
  decide +kernel
def t171481 : CertTree := (.conflictDup 2 4 7 9)
theorem t171481_ok : checkTreeNode 11 72 12 [4,1,11,2,0,8,7,10,3,6] [] [] t171481 = true := by
  decide +kernel
def t171480 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171480_ok : checkTreeNode 11 72 12 [4,1,0,2,0,8,7,10,3,6] [11] [] t171480 = true := by
  decide +kernel
def t171479 : CertTree := (.conflictDup 3 6 7 10)
theorem t171479_ok : checkTreeNode 11 72 12 [4,1,0,2,10,8,7,11,3,6] [] [] t171479 = true := by
  decide +kernel
def t171478 : CertTree := (.conflictDup 0 4 4 6)
theorem t171478_ok : checkTreeNode 11 72 12 [4,1,11,2,10,8,7,0,3,6] [] [] t171478 = true := by
  decide +kernel
def t171477 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171477_ok : checkTreeNode 11 72 12 [4,1,0,2,10,8,7,0,3,6] [11] [] t171477 = true := by
  decide +kernel
def t171476 : CertTree := (.branch false t198925 [(2,t198926),(5,t198927)])
theorem t171476_ok : checkTreeNode 11 72 12 [4,1,0,2,8,0,7,11,3,6] [] [] t171476 = true := by
  dsimp only [t171476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198925_ok,t198926_ok,t198927_ok]
  decide +kernel
def t171475 : CertTree := (.branch false t198922 [(2,t198923),(7,t198924)])
theorem t171475_ok : checkTreeNode 11 72 12 [4,1,0,2,8,11,7,0,3,6] [] [] t171475 = true := by
  dsimp only [t171475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198922_ok,t198923_ok,t198924_ok]
  decide +kernel
def t171474 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t171474_ok : checkTreeNode 11 72 12 [4,1,11,2,8,0,7,0,3,6] [] [] t171474 = true := by
  decide +kernel
def t171473 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t171473_ok : checkTreeNode 11 72 12 [4,1,0,2,8,0,7,0,3,6] [11] [] t171473 = true := by
  decide +kernel
def t171472 : CertTree := (.conflictDup 3 5 7 9)
theorem t171472_ok : checkTreeNode 11 72 12 [4,1,0,2,11,7,8,10,3,6] [] [] t171472 = true := by
  decide +kernel
def t171471 : CertTree := (.conflictDup 2 4 7 9)
theorem t171471_ok : checkTreeNode 11 72 12 [4,1,11,2,0,7,8,10,3,6] [] [] t171471 = true := by
  decide +kernel
def t171470 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171470_ok : checkTreeNode 11 72 12 [4,1,0,2,0,7,8,10,3,6] [11] [] t171470 = true := by
  decide +kernel
def t171469 : CertTree := (.conflictDup 3 6 6 8)
theorem t171469_ok : checkTreeNode 11 72 12 [4,1,0,2,10,7,8,11,3,6] [] [] t171469 = true := by
  decide +kernel
def t171468 : CertTree := (.conflictDup 1 3 3 5)
theorem t171468_ok : checkTreeNode 11 72 12 [4,1,11,2,10,7,8,0,3,6] [] [] t171468 = true := by
  decide +kernel
def t171467 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171467_ok : checkTreeNode 11 72 12 [4,1,0,2,10,7,8,0,3,6] [11] [] t171467 = true := by
  decide +kernel
def t171466 : CertTree := (.branch false t198919 [(2,t198920),(6,t198921)])
theorem t171466_ok : checkTreeNode 11 72 12 [4,1,0,2,8,7,0,11,3,6] [] [] t171466 = true := by
  dsimp only [t171466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198919_ok,t198920_ok,t198921_ok]
  decide +kernel
def t171465 : CertTree := (.branch false t198916 [(2,t198917),(7,t198918)])
theorem t171465_ok : checkTreeNode 11 72 12 [4,1,0,2,8,7,11,0,3,6] [] [] t171465 = true := by
  dsimp only [t171465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198916_ok,t198917_ok,t198918_ok]
  decide +kernel
def t171464 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t171464_ok : checkTreeNode 11 72 12 [4,1,11,2,8,7,0,0,3,6] [] [] t171464 = true := by
  decide +kernel
def t171463 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t171463_ok : checkTreeNode 11 72 12 [4,1,0,2,8,7,0,0,3,6] [11] [] t171463 = true := by
  decide +kernel
def t171462 : CertTree := (.branch false t198913 [(2,t198914),(4,t198915)])
theorem t171462_ok : checkTreeNode 11 72 12 [4,1,0,2,0,8,11,6,3,7] [] [] t171462 = true := by
  dsimp only [t171462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198913_ok,t198914_ok,t198915_ok]
  decide +kernel
def t171461 : CertTree := (.branch false t198910 [(2,t198911),(6,t198912)])
theorem t171461_ok : checkTreeNode 11 72 12 [4,1,0,2,11,8,0,6,3,7] [] [] t171461 = true := by
  dsimp only [t171461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198910_ok,t198911_ok,t198912_ok]
  decide +kernel
def t171460 : CertTree := (.conflictDup 0 3 7 10)
theorem t171460_ok : checkTreeNode 11 72 12 [4,1,11,2,0,8,0,6,3,7] [] [] t171460 = true := by
  decide +kernel
def t171459 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t171459_ok : checkTreeNode 11 72 12 [4,1,0,2,0,8,0,6,3,7] [11] [] t171459 = true := by
  decide +kernel
def t171458 : CertTree := (.branch false t198907 [(2,t198908),(7,t198909)])
theorem t171458_ok : checkTreeNode 11 72 12 [4,1,0,2,9,8,6,0,3,7] [] [] t171458 = true := by
  dsimp only [t171458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198907_ok,t198908_ok,t198909_ok]
  decide +kernel
def t171457 : CertTree := (.branch false t198904 [(2,t198905),(7,t198906)])
theorem t171457_ok : checkTreeNode 11 72 12 [4,1,0,2,9,6,8,0,3,7] [] [] t171457 = true := by
  dsimp only [t171457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198904_ok,t198905_ok,t198906_ok]
  decide +kernel
def t136039 : CertTree := (.branch false t171496 [(2,t171497),(4,t171498)])
theorem t136039_ok : checkTreeNode 11 72 11 [6,1,0,2,0,4,10,9,3,5] [] [] t136039 = true := by
  dsimp only [t136039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171496_ok,t171497_ok,t171498_ok]
  decide +kernel
def t136038 : CertTree := (.conflictDup 3 5 7 9)
theorem t136038_ok : checkTreeNode 11 72 11 [6,1,0,2,10,4,0,9,3,5] [] [] t136038 = true := by
  decide +kernel
def t136037 : CertTree := (.conflictDup 0 3 7 10)
theorem t136037_ok : checkTreeNode 11 72 11 [6,1,10,2,0,4,0,9,3,5] [] [] t136037 = true := by
  decide +kernel
def t136036 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t136036_ok : checkTreeNode 11 72 11 [6,1,0,2,0,4,0,9,3,5] [10] [] t136036 = true := by
  decide +kernel
def t136035 : CertTree := (.conflictDup 5 7 7 9)
theorem t136035_ok : checkTreeNode 11 72 11 [6,1,0,2,0,4,9,10,3,5] [] [] t136035 = true := by
  decide +kernel
def t136034 : CertTree := (.branch false t171493 [(2,t171494),(7,t171495)])
theorem t136034_ok : checkTreeNode 11 72 11 [6,1,0,2,10,4,9,0,3,5] [] [] t136034 = true := by
  dsimp only [t136034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171493_ok,t171494_ok,t171495_ok]
  decide +kernel
def t136033 : CertTree := (.conflictDup 1 4 5 7)
theorem t136033_ok : checkTreeNode 11 72 11 [6,1,10,2,0,4,9,0,3,5] [] [] t136033 = true := by
  decide +kernel
def t136032 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t136032_ok : checkTreeNode 11 72 11 [6,1,0,2,0,4,9,0,3,5] [10] [] t136032 = true := by
  decide +kernel
def t136031 : CertTree := (.conflictDup 4 6 7 9)
theorem t136031_ok : checkTreeNode 11 72 11 [6,1,0,2,9,4,0,10,3,5] [] [] t136031 = true := by
  decide +kernel
def t136030 : CertTree := (.advance 3 5 t171492)
theorem t136030_ok : checkTreeNode 11 72 11 [6,1,0,2,9,4,10,0,3,5] [] [] t136030 = true := by
  dsimp only [t136030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171492_ok]
  decide +kernel
def t136029 : CertTree := (.conflictDup 1 4 4 6)
theorem t136029_ok : checkTreeNode 11 72 11 [6,1,10,2,9,4,0,0,3,5] [] [] t136029 = true := by
  decide +kernel
def t136028 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t136028_ok : checkTreeNode 11 72 11 [6,1,0,2,9,4,0,0,3,5] [10] [] t136028 = true := by
  decide +kernel
def t136027 : CertTree := (.branch false t171488 [(2,t171489),(4,t171490),(5,t171491)])
theorem t136027_ok : checkTreeNode 11 72 11 [4,1,0,2,0,0,8,7,3,6] [] [] t136027 = true := by
  dsimp only [t136027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171488_ok,t171489_ok,t171490_ok,t171491_ok]
  decide +kernel
def t136026 : CertTree := (.branch false t171484 [(2,t171485),(4,t171486),(6,t171487)])
theorem t136026_ok : checkTreeNode 11 72 11 [4,1,0,2,0,8,0,7,3,6] [] [] t136026 = true := by
  dsimp only [t136026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171484_ok,t171485_ok,t171486_ok,t171487_ok]
  decide +kernel
def t136025 : CertTree := (.conflictDup 5 7 7 10)
theorem t136025_ok : checkTreeNode 11 72 11 [4,1,0,2,0,10,7,8,3,6] [] [] t136025 = true := by
  decide +kernel
def t136024 : CertTree := (.advance 7 9 t171483)
theorem t136024_ok : checkTreeNode 11 72 11 [4,1,0,2,10,0,7,8,3,6] [] [] t136024 = true := by
  dsimp only [t136024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171483_ok]
  decide +kernel
def t136023 : CertTree := (.conflictDup 0 4 7 10)
theorem t136023_ok : checkTreeNode 11 72 11 [4,1,10,2,0,0,7,8,3,6] [] [] t136023 = true := by
  decide +kernel
def t136022 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t136022_ok : checkTreeNode 11 72 11 [4,1,0,2,0,0,7,8,3,6] [10] [] t136022 = true := by
  decide +kernel
def t136021 : CertTree := (.branch false t171480 [(2,t171481),(4,t171482)])
theorem t136021_ok : checkTreeNode 11 72 11 [4,1,0,2,0,8,7,10,3,6] [] [] t136021 = true := by
  dsimp only [t136021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171480_ok,t171481_ok,t171482_ok]
  decide +kernel
def t136020 : CertTree := (.branch false t171477 [(2,t171478),(7,t171479)])
theorem t136020_ok : checkTreeNode 11 72 11 [4,1,0,2,10,8,7,0,3,6] [] [] t136020 = true := by
  dsimp only [t136020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171477_ok,t171478_ok,t171479_ok]
  decide +kernel
def t136019 : CertTree := (.conflictDup 0 3 5 7)
theorem t136019_ok : checkTreeNode 11 72 11 [4,1,10,2,0,8,7,0,3,6] [] [] t136019 = true := by
  decide +kernel
def t136018 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t136018_ok : checkTreeNode 11 72 11 [4,1,0,2,0,8,7,0,3,6] [10] [] t136018 = true := by
  decide +kernel
def t136017 : CertTree := (.branch false t171473 [(2,t171474),(5,t171475),(7,t171476)])
theorem t136017_ok : checkTreeNode 11 72 11 [4,1,0,2,8,0,7,0,3,6] [] [] t136017 = true := by
  dsimp only [t136017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171473_ok,t171474_ok,t171475_ok,t171476_ok]
  decide +kernel
def t136016 : CertTree := (.conflictDup 5 7 7 10)
theorem t136016_ok : checkTreeNode 11 72 11 [4,1,0,2,0,7,10,8,3,6] [] [] t136016 = true := by
  decide +kernel
def t136015 : CertTree := (.conflictDup 4 6 7 10)
theorem t136015_ok : checkTreeNode 11 72 11 [4,1,0,2,10,7,0,8,3,6] [] [] t136015 = true := by
  decide +kernel
def t136014 : CertTree := (.conflictDup 0 4 7 10)
theorem t136014_ok : checkTreeNode 11 72 11 [4,1,10,2,0,7,0,8,3,6] [] [] t136014 = true := by
  decide +kernel
def t136013 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t136013_ok : checkTreeNode 11 72 11 [4,1,0,2,0,7,0,8,3,6] [10] [] t136013 = true := by
  decide +kernel
def t136012 : CertTree := (.branch false t171470 [(2,t171471),(4,t171472)])
theorem t136012_ok : checkTreeNode 11 72 11 [4,1,0,2,0,7,8,10,3,6] [] [] t136012 = true := by
  dsimp only [t136012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171470_ok,t171471_ok,t171472_ok]
  decide +kernel
def t136011 : CertTree := (.branch false t171467 [(2,t171468),(7,t171469)])
theorem t136011_ok : checkTreeNode 11 72 11 [4,1,0,2,10,7,8,0,3,6] [] [] t136011 = true := by
  dsimp only [t136011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171467_ok,t171468_ok,t171469_ok]
  decide +kernel
def t136010 : CertTree := (.conflictDup 0 3 5 7)
theorem t136010_ok : checkTreeNode 11 72 11 [4,1,10,2,0,7,8,0,3,6] [] [] t136010 = true := by
  decide +kernel
def t136009 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t136009_ok : checkTreeNode 11 72 11 [4,1,0,2,0,7,8,0,3,6] [10] [] t136009 = true := by
  decide +kernel
def t136008 : CertTree := (.branch false t171463 [(2,t171464),(6,t171465),(7,t171466)])
theorem t136008_ok : checkTreeNode 11 72 11 [4,1,0,2,8,7,0,0,3,6] [] [] t136008 = true := by
  dsimp only [t136008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171463_ok,t171464_ok,t171465_ok,t171466_ok]
  decide +kernel
def t136007 : CertTree := (.branch false t171459 [(2,t171460),(4,t171461),(6,t171462)])
theorem t136007_ok : checkTreeNode 11 72 11 [4,1,0,2,0,8,0,6,3,7] [] [] t136007 = true := by
  dsimp only [t136007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171459_ok,t171460_ok,t171461_ok,t171462_ok]
  decide +kernel
def t136006 : CertTree := (.conflictDup 5 7 7 10)
theorem t136006_ok : checkTreeNode 11 72 11 [4,1,0,2,0,7,10,6,3,8] [] [] t136006 = true := by
  decide +kernel
def t136005 : CertTree := (.conflictDup 4 6 7 10)
theorem t136005_ok : checkTreeNode 11 72 11 [4,1,0,2,10,7,0,6,3,8] [] [] t136005 = true := by
  decide +kernel
def t136004 : CertTree := (.conflictDup 1 3 8 10)
theorem t136004_ok : checkTreeNode 11 72 11 [4,1,10,2,0,7,0,6,3,8] [] [] t136004 = true := by
  decide +kernel
def t136003 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t136003_ok : checkTreeNode 11 72 11 [4,1,0,2,0,7,0,6,3,8] [10] [] t136003 = true := by
  decide +kernel
def t136002 : CertTree := (.advance 3 5 t171458)
theorem t136002_ok : checkTreeNode 11 72 11 [4,1,0,2,9,8,6,0,3,7] [] [] t136002 = true := by
  dsimp only [t136002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171458_ok]
  decide +kernel
def t136001 : CertTree := (.advance 3 5 t171457)
theorem t136001_ok : checkTreeNode 11 72 11 [4,1,0,2,9,6,8,0,3,7] [] [] t136001 = true := by
  dsimp only [t136001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171457_ok]
  decide +kernel
def t97214 : CertTree := (.branch false t136036 [(2,t136037),(4,t136038),(6,t136039)])
theorem t97214_ok : checkTreeNode 11 72 10 [6,1,0,2,0,4,0,9,3,5] [] [] t97214 = true := by
  dsimp only [t97214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136036_ok,t136037_ok,t136038_ok,t136039_ok]
  decide +kernel
def t97213 : CertTree := (.branch false t136032 [(2,t136033),(4,t136034),(7,t136035)])
theorem t97213_ok : checkTreeNode 11 72 10 [6,1,0,2,0,4,9,0,3,5] [] [] t97213 = true := by
  dsimp only [t97213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136032_ok,t136033_ok,t136034_ok,t136035_ok]
  decide +kernel
def t97212 : CertTree := (.branch false t136028 [(2,t136029),(6,t136030),(7,t136031)])
theorem t97212_ok : checkTreeNode 11 72 10 [6,1,0,2,9,4,0,0,3,5] [] [] t97212 = true := by
  dsimp only [t97212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136028_ok,t136029_ok,t136030_ok,t136031_ok]
  decide +kernel
def t97211 : CertTree := (.dual 2 [(2,p 0x44739c294a)] [])
theorem t97211_ok : checkTreeNode 11 72 10 [6,1,9,2,0,4,0,0,3,5] [] [] t97211 = true := by
  decide +kernel
def t97210 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97210_ok : checkTreeNode 11 72 10 [6,1,0,2,0,4,0,0,3,5] [9] [] t97210 = true := by
  decide +kernel
def t97209 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t97209_ok : checkTreeNode 11 72 10 [5,1,0,2,0,4,9,8,3,7] [] [] t97209 = true := by
  decide +kernel
def t97208 : CertTree := (.conflictDup 3 5 7 9)
theorem t97208_ok : checkTreeNode 11 72 10 [5,1,0,2,9,4,0,8,3,7] [] [] t97208 = true := by
  decide +kernel
def t97207 : CertTree := (.conflictDup 1 3 8 10)
theorem t97207_ok : checkTreeNode 11 72 10 [5,1,9,2,0,4,0,8,3,7] [] [] t97207 = true := by
  decide +kernel
def t97206 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97206_ok : checkTreeNode 11 72 10 [5,1,0,2,0,4,0,8,3,7] [9] [] t97206 = true := by
  decide +kernel
def t97205 : CertTree := (.advance 7 9 t136027)
theorem t97205_ok : checkTreeNode 11 72 10 [4,1,0,2,0,0,8,7,3,6] [] [] t97205 = true := by
  dsimp only [t97205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136027_ok]
  decide +kernel
def t97204 : CertTree := (.advance 7 9 t136026)
theorem t97204_ok : checkTreeNode 11 72 10 [4,1,0,2,0,8,0,7,3,6] [] [] t97204 = true := by
  dsimp only [t97204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136026_ok]
  decide +kernel
def t97203 : CertTree := (.branch false t136022 [(2,t136023),(4,t136024),(5,t136025)])
theorem t97203_ok : checkTreeNode 11 72 10 [4,1,0,2,0,0,7,8,3,6] [] [] t97203 = true := by
  dsimp only [t97203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136022_ok,t136023_ok,t136024_ok,t136025_ok]
  decide +kernel
def t97202 : CertTree := (.branch false t136018 [(2,t136019),(4,t136020),(7,t136021)])
theorem t97202_ok : checkTreeNode 11 72 10 [4,1,0,2,0,8,7,0,3,6] [] [] t97202 = true := by
  dsimp only [t97202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136018_ok,t136019_ok,t136020_ok,t136021_ok]
  decide +kernel
def t97201 : CertTree := (.advance 3 5 t136017)
theorem t97201_ok : checkTreeNode 11 72 10 [4,1,0,2,8,0,7,0,3,6] [] [] t97201 = true := by
  dsimp only [t97201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136017_ok]
  decide +kernel
def t97200 : CertTree := (.branch false t136013 [(2,t136014),(4,t136015),(6,t136016)])
theorem t97200_ok : checkTreeNode 11 72 10 [4,1,0,2,0,7,0,8,3,6] [] [] t97200 = true := by
  dsimp only [t97200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136013_ok,t136014_ok,t136015_ok,t136016_ok]
  decide +kernel
def t97199 : CertTree := (.branch false t136009 [(2,t136010),(4,t136011),(7,t136012)])
theorem t97199_ok : checkTreeNode 11 72 10 [4,1,0,2,0,7,8,0,3,6] [] [] t97199 = true := by
  dsimp only [t97199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136009_ok,t136010_ok,t136011_ok,t136012_ok]
  decide +kernel
def t97198 : CertTree := (.advance 3 5 t136008)
theorem t97198_ok : checkTreeNode 11 72 10 [4,1,0,2,8,7,0,0,3,6] [] [] t97198 = true := by
  dsimp only [t97198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136008_ok]
  decide +kernel
def t97197 : CertTree := (.advance 8 10 t136007)
theorem t97197_ok : checkTreeNode 11 72 10 [4,1,0,2,0,8,0,6,3,7] [] [] t97197 = true := by
  dsimp only [t97197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136007_ok]
  decide +kernel
def t97196 : CertTree := (.branch false t136003 [(2,t136004),(4,t136005),(6,t136006)])
theorem t97196_ok : checkTreeNode 11 72 10 [4,1,0,2,0,7,0,6,3,8] [] [] t97196 = true := by
  dsimp only [t97196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136003_ok,t136004_ok,t136005_ok,t136006_ok]
  decide +kernel
def t97195 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t97195_ok : checkTreeNode 11 72 10 [4,1,0,2,0,9,6,8,3,7] [] [] t97195 = true := by
  decide +kernel
def t97194 : CertTree := (.conflictDup 3 5 7 9)
theorem t97194_ok : checkTreeNode 11 72 10 [4,1,0,2,9,0,6,8,3,7] [] [] t97194 = true := by
  decide +kernel
def t97193 : CertTree := (.conflictDup 1 3 8 10)
theorem t97193_ok : checkTreeNode 11 72 10 [4,1,9,2,0,0,6,8,3,7] [] [] t97193 = true := by
  decide +kernel
def t97192 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97192_ok : checkTreeNode 11 72 10 [4,1,0,2,0,0,6,8,3,7] [9] [] t97192 = true := by
  decide +kernel
def t97191 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t97191_ok : checkTreeNode 11 72 10 [4,1,0,2,0,8,6,9,3,7] [] [] t97191 = true := by
  decide +kernel
def t97190 : CertTree := (.advance 8 10 t136002)
theorem t97190_ok : checkTreeNode 11 72 10 [4,1,0,2,9,8,6,0,3,7] [] [] t97190 = true := by
  dsimp only [t97190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136002_ok]
  decide +kernel
def t97189 : CertTree := (.conflictDup 1 3 8 10)
theorem t97189_ok : checkTreeNode 11 72 10 [4,1,9,2,0,8,6,0,3,7] [] [] t97189 = true := by
  decide +kernel
def t97188 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t97188_ok : checkTreeNode 11 72 10 [4,1,0,2,0,8,6,0,3,7] [9] [] t97188 = true := by
  decide +kernel
def t97187 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t97187_ok : checkTreeNode 11 72 10 [4,1,0,2,0,6,9,8,3,7] [] [] t97187 = true := by
  decide +kernel
def t97186 : CertTree := (.conflictDup 3 5 7 9)
theorem t97186_ok : checkTreeNode 11 72 10 [4,1,0,2,9,6,0,8,3,7] [] [] t97186 = true := by
  decide +kernel
def t97185 : CertTree := (.conflictDup 1 3 8 10)
theorem t97185_ok : checkTreeNode 11 72 10 [4,1,9,2,0,6,0,8,3,7] [] [] t97185 = true := by
  decide +kernel
def t97184 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97184_ok : checkTreeNode 11 72 10 [4,1,0,2,0,6,0,8,3,7] [9] [] t97184 = true := by
  decide +kernel
def t97183 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t97183_ok : checkTreeNode 11 72 10 [4,1,0,2,0,6,8,9,3,7] [] [] t97183 = true := by
  decide +kernel
def t97182 : CertTree := (.advance 8 10 t136001)
theorem t97182_ok : checkTreeNode 11 72 10 [4,1,0,2,9,6,8,0,3,7] [] [] t97182 = true := by
  dsimp only [t97182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136001_ok]
  decide +kernel
def t97181 : CertTree := (.conflictDup 1 3 8 10)
theorem t97181_ok : checkTreeNode 11 72 10 [4,1,9,2,0,6,8,0,3,7] [] [] t97181 = true := by
  decide +kernel
def t97180 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t97180_ok : checkTreeNode 11 72 10 [4,1,0,2,0,6,8,0,3,7] [9] [] t97180 = true := by
  decide +kernel
def t97179 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t97179_ok : checkTreeNode 11 72 10 [4,1,0,2,0,6,9,7,3,8] [] [] t97179 = true := by
  decide +kernel
def t97178 : CertTree := (.conflictDup 3 5 8 10)
theorem t97178_ok : checkTreeNode 11 72 10 [4,1,0,2,9,6,0,7,3,8] [] [] t97178 = true := by
  decide +kernel
def t97177 : CertTree := (.conflictDup 2 4 8 10)
theorem t97177_ok : checkTreeNode 11 72 10 [4,1,9,2,0,6,0,7,3,8] [] [] t97177 = true := by
  decide +kernel
def t97176 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97176_ok : checkTreeNode 11 72 10 [4,1,0,2,0,6,0,7,3,8] [9] [] t97176 = true := by
  decide +kernel
def t59535 : CertTree := (.branch false t97210 [(2,t97211),(4,t97212),(6,t97213),(7,t97214)])
theorem t59535_ok : checkTreeNode 11 72 9 [6,1,0,2,0,4,0,0,3,5] [] [] t59535 = true := by
  dsimp only [t59535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97210_ok,t97211_ok,t97212_ok,t97213_ok,t97214_ok]
  decide +kernel
def t59534 : CertTree := (.branch false t97206 [(2,t97207),(4,t97208),(6,t97209)])
theorem t59534_ok : checkTreeNode 11 72 9 [5,1,0,2,0,4,0,8,3,7] [] [] t59534 = true := by
  dsimp only [t59534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97206_ok,t97207_ok,t97208_ok,t97209_ok]
  decide +kernel
def t59533 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t59533_ok : checkTreeNode 11 72 9 [5,1,0,2,0,4,8,0,3,7] [] [] t59533 = true := by
  decide +kernel
def t59532 : CertTree := (.conflictDup 3 5 8 10)
theorem t59532_ok : checkTreeNode 11 72 9 [5,1,0,2,8,4,0,0,3,7] [] [] t59532 = true := by
  decide +kernel
def t59531 : CertTree := (.conflictDup 2 4 8 10)
theorem t59531_ok : checkTreeNode 11 72 9 [5,1,8,2,0,4,0,0,3,7] [] [] t59531 = true := by
  decide +kernel
def t59530 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59530_ok : checkTreeNode 11 72 9 [5,1,0,2,0,4,0,0,3,7] [8] [] t59530 = true := by
  decide +kernel
def t59529 : CertTree := (.advance 8 10 t97205)
theorem t59529_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,8,7,3,6] [] [] t59529 = true := by
  dsimp only [t59529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97205_ok]
  decide +kernel
def t59528 : CertTree := (.advance 8 10 t97204)
theorem t59528_ok : checkTreeNode 11 72 9 [4,1,0,2,0,8,0,7,3,6] [] [] t59528 = true := by
  dsimp only [t59528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97204_ok]
  decide +kernel
def t59527 : CertTree := (.conflictDup 3 5 7 9)
theorem t59527_ok : checkTreeNode 11 72 9 [4,1,0,2,8,0,0,7,3,6] [] [] t59527 = true := by
  decide +kernel
def t59526 : CertTree := (.conflictDup 1 3 8 10)
theorem t59526_ok : checkTreeNode 11 72 9 [4,1,8,2,0,0,0,7,3,6] [] [] t59526 = true := by
  decide +kernel
def t59525 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59525_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,0,7,3,6] [8] [] t59525 = true := by
  decide +kernel
def t59524 : CertTree := (.advance 8 10 t97203)
theorem t59524_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,7,8,3,6] [] [] t59524 = true := by
  dsimp only [t59524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97203_ok]
  decide +kernel
def t59523 : CertTree := (.advance 8 10 t97202)
theorem t59523_ok : checkTreeNode 11 72 9 [4,1,0,2,0,8,7,0,3,6] [] [] t59523 = true := by
  dsimp only [t59523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97202_ok]
  decide +kernel
def t59522 : CertTree := (.advance 8 10 t97201)
theorem t59522_ok : checkTreeNode 11 72 9 [4,1,0,2,8,0,7,0,3,6] [] [] t59522 = true := by
  dsimp only [t59522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97201_ok]
  decide +kernel
def t59521 : CertTree := (.conflictDup 1 3 8 10)
theorem t59521_ok : checkTreeNode 11 72 9 [4,1,8,2,0,0,7,0,3,6] [] [] t59521 = true := by
  decide +kernel
def t59520 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t59520_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,7,0,3,6] [8] [] t59520 = true := by
  decide +kernel
def t59519 : CertTree := (.advance 8 10 t97200)
theorem t59519_ok : checkTreeNode 11 72 9 [4,1,0,2,0,7,0,8,3,6] [] [] t59519 = true := by
  dsimp only [t59519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97200_ok]
  decide +kernel
def t59518 : CertTree := (.advance 8 10 t97199)
theorem t59518_ok : checkTreeNode 11 72 9 [4,1,0,2,0,7,8,0,3,6] [] [] t59518 = true := by
  dsimp only [t59518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97199_ok]
  decide +kernel
def t59517 : CertTree := (.advance 8 10 t97198)
theorem t59517_ok : checkTreeNode 11 72 9 [4,1,0,2,8,7,0,0,3,6] [] [] t59517 = true := by
  dsimp only [t59517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97198_ok]
  decide +kernel
def t59516 : CertTree := (.conflictDup 1 3 8 10)
theorem t59516_ok : checkTreeNode 11 72 9 [4,1,8,2,0,7,0,0,3,6] [] [] t59516 = true := by
  decide +kernel
def t59515 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59515_ok : checkTreeNode 11 72 9 [4,1,0,2,0,7,0,0,3,6] [8] [] t59515 = true := by
  decide +kernel
def t59514 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x6962948)] [])
theorem t59514_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,8,6,3,7] [] [] t59514 = true := by
  decide +kernel
def t59513 : CertTree := (.advance 7 9 t97197)
theorem t59513_ok : checkTreeNode 11 72 9 [4,1,0,2,0,8,0,6,3,7] [] [] t59513 = true := by
  dsimp only [t59513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97197_ok]
  decide +kernel
def t59512 : CertTree := (.conflictDup 3 5 8 10)
theorem t59512_ok : checkTreeNode 11 72 9 [4,1,0,2,8,0,0,6,3,7] [] [] t59512 = true := by
  decide +kernel
def t59511 : CertTree := (.conflictDup 2 4 8 10)
theorem t59511_ok : checkTreeNode 11 72 9 [4,1,8,2,0,0,0,6,3,7] [] [] t59511 = true := by
  decide +kernel
def t59510 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59510_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,0,6,3,7] [8] [] t59510 = true := by
  decide +kernel
def t59509 : CertTree := (.advance 7 9 t97196)
theorem t59509_ok : checkTreeNode 11 72 9 [4,1,0,2,0,7,0,6,3,8] [] [] t59509 = true := by
  dsimp only [t59509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97196_ok]
  decide +kernel
def t59508 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t59508_ok : checkTreeNode 11 72 9 [4,1,0,2,0,7,8,6,3,0] [] [] t59508 = true := by
  decide +kernel
def t59507 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t59507_ok : checkTreeNode 11 72 9 [4,1,0,2,8,7,0,6,3,0] [] [] t59507 = true := by
  decide +kernel
def t59506 : CertTree := (.conflictDup 1 3 7 9)
theorem t59506_ok : checkTreeNode 11 72 9 [4,1,8,2,0,7,0,6,3,0] [] [] t59506 = true := by
  decide +kernel
def t59505 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t59505_ok : checkTreeNode 11 72 9 [4,1,0,2,0,7,0,6,3,0] [8] [] t59505 = true := by
  decide +kernel
def t59504 : CertTree := (.branch false t97192 [(2,t97193),(4,t97194),(5,t97195)])
theorem t59504_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,6,8,3,7] [] [] t59504 = true := by
  dsimp only [t59504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97192_ok,t97193_ok,t97194_ok,t97195_ok]
  decide +kernel
def t59503 : CertTree := (.branch false t97188 [(2,t97189),(4,t97190),(7,t97191)])
theorem t59503_ok : checkTreeNode 11 72 9 [4,1,0,2,0,8,6,0,3,7] [] [] t59503 = true := by
  dsimp only [t59503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97188_ok,t97189_ok,t97190_ok,t97191_ok]
  decide +kernel
def t59502 : CertTree := (.conflictDup 3 5 8 10)
theorem t59502_ok : checkTreeNode 11 72 9 [4,1,0,2,8,0,6,0,3,7] [] [] t59502 = true := by
  decide +kernel
def t59501 : CertTree := (.conflictDup 2 4 8 10)
theorem t59501_ok : checkTreeNode 11 72 9 [4,1,8,2,0,0,6,0,3,7] [] [] t59501 = true := by
  decide +kernel
def t59500 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t59500_ok : checkTreeNode 11 72 9 [4,1,0,2,0,0,6,0,3,7] [8] [] t59500 = true := by
  decide +kernel
def t59499 : CertTree := (.branch false t97184 [(2,t97185),(4,t97186),(6,t97187)])
theorem t59499_ok : checkTreeNode 11 72 9 [4,1,0,2,0,6,0,8,3,7] [] [] t59499 = true := by
  dsimp only [t59499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97184_ok,t97185_ok,t97186_ok,t97187_ok]
  decide +kernel
def t59498 : CertTree := (.branch false t97180 [(2,t97181),(4,t97182),(7,t97183)])
theorem t59498_ok : checkTreeNode 11 72 9 [4,1,0,2,0,6,8,0,3,7] [] [] t59498 = true := by
  dsimp only [t59498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97180_ok,t97181_ok,t97182_ok,t97183_ok]
  decide +kernel
def t59497 : CertTree := (.conflictDup 3 5 8 10)
theorem t59497_ok : checkTreeNode 11 72 9 [4,1,0,2,8,6,0,0,3,7] [] [] t59497 = true := by
  decide +kernel
def t59496 : CertTree := (.conflictDup 2 4 8 10)
theorem t59496_ok : checkTreeNode 11 72 9 [4,1,8,2,0,6,0,0,3,7] [] [] t59496 = true := by
  decide +kernel
def t59495 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59495_ok : checkTreeNode 11 72 9 [4,1,0,2,0,6,0,0,3,7] [8] [] t59495 = true := by
  decide +kernel
def t59494 : CertTree := (.branch false t97176 [(2,t97177),(4,t97178),(6,t97179)])
theorem t59494_ok : checkTreeNode 11 72 9 [4,1,0,2,0,6,0,7,3,8] [] [] t59494 = true := by
  dsimp only [t59494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97176_ok,t97177_ok,t97178_ok,t97179_ok]
  decide +kernel
def t59493 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t59493_ok : checkTreeNode 11 72 9 [4,1,0,2,0,6,8,7,3,0] [] [] t59493 = true := by
  decide +kernel
def t59492 : CertTree := (.conflictDup 3 5 7 9)
theorem t59492_ok : checkTreeNode 11 72 9 [4,1,0,2,8,6,0,7,3,0] [] [] t59492 = true := by
  decide +kernel
def t59491 : CertTree := (.conflictDup 2 4 7 9)
theorem t59491_ok : checkTreeNode 11 72 9 [4,1,8,2,0,6,0,7,3,0] [] [] t59491 = true := by
  decide +kernel
def t59490 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t59490_ok : checkTreeNode 11 72 9 [4,1,0,2,0,6,0,7,3,0] [8] [] t59490 = true := by
  decide +kernel
def t30306 : CertTree := (.advance 8 10 t59535)
theorem t30306_ok : checkTreeNode 11 72 8 [6,1,0,2,0,4,0,0,3,5] [] [] t30306 = true := by
  dsimp only [t30306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59535_ok]
  decide +kernel
def t30305 : CertTree := (.branch false t59530 [(2,t59531),(4,t59532),(6,t59533),(7,t59534)])
theorem t30305_ok : checkTreeNode 11 72 8 [5,1,0,2,0,4,0,0,3,7] [] [] t30305 = true := by
  dsimp only [t30305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59530_ok,t59531_ok,t59532_ok,t59533_ok,t59534_ok]
  decide +kernel
def t30304 : CertTree := (.dual 17 [(1,p 0x15294914a41528e622414834618828c2),(1,p 0x15294914a41320e61a314824418820c2)] [])
theorem t30304_ok : checkTreeNode 11 72 8 [5,1,0,2,0,4,0,7,3,0] [] [] t30304 = true := by
  decide +kernel
def t30303 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e39482c518820c2)] [])
theorem t30303_ok : checkTreeNode 11 72 8 [5,1,0,2,0,4,7,0,3,0] [] [] t30303 = true := by
  decide +kernel
def t30302 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t30302_ok : checkTreeNode 11 72 8 [5,1,0,2,7,4,0,0,3,0] [] [] t30302 = true := by
  decide +kernel
def t30301 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30301_ok : checkTreeNode 11 72 8 [5,1,7,2,0,4,0,0,3,0] [] [] t30301 = true := by
  decide +kernel
def t30300 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30300_ok : checkTreeNode 11 72 8 [5,1,0,2,0,4,0,0,3,0] [7] [] t30300 = true := by
  decide +kernel
def t30299 : CertTree := (.branch false t59525 [(2,t59526),(4,t59527),(5,t59528),(6,t59529)])
theorem t30299_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,0,7,3,6] [] [] t30299 = true := by
  dsimp only [t30299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59525_ok,t59526_ok,t59527_ok,t59528_ok,t59529_ok]
  decide +kernel
def t30298 : CertTree := (.branch false t59520 [(2,t59521),(4,t59522),(5,t59523),(7,t59524)])
theorem t30298_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,7,0,3,6] [] [] t30298 = true := by
  dsimp only [t30298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59520_ok,t59521_ok,t59522_ok,t59523_ok,t59524_ok]
  decide +kernel
def t30297 : CertTree := (.branch false t59515 [(2,t59516),(4,t59517),(6,t59518),(7,t59519)])
theorem t30297_ok : checkTreeNode 11 72 8 [4,1,0,2,0,7,0,0,3,6] [] [] t30297 = true := by
  dsimp only [t30297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59515_ok,t59516_ok,t59517_ok,t59518_ok,t59519_ok]
  decide +kernel
def t30296 : CertTree := (.conflictDup 3 5 8 10)
theorem t30296_ok : checkTreeNode 11 72 8 [4,1,0,2,7,0,0,0,3,6] [] [] t30296 = true := by
  decide +kernel
def t30295 : CertTree := (.conflictDup 2 4 8 10)
theorem t30295_ok : checkTreeNode 11 72 8 [4,1,7,2,0,0,0,0,3,6] [] [] t30295 = true := by
  decide +kernel
def t30294 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t30294_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,0,0,3,6] [7] [] t30294 = true := by
  decide +kernel
def t30293 : CertTree := (.branch false t59510 [(2,t59511),(4,t59512),(5,t59513),(6,t59514)])
theorem t30293_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,0,6,3,7] [] [] t30293 = true := by
  dsimp only [t30293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59510_ok,t59511_ok,t59512_ok,t59513_ok,t59514_ok]
  decide +kernel
def t30292 : CertTree := (.dual 8 [(1,p 0x15294914a40a51c99e39482c518820c2)] [])
theorem t30292_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,7,6,3,0] [] [] t30292 = true := by
  decide +kernel
def t30291 : CertTree := (.branch false t59505 [(2,t59506),(4,t59507),(6,t59508),(9,t59509)])
theorem t30291_ok : checkTreeNode 11 72 8 [4,1,0,2,0,7,0,6,3,0] [] [] t30291 = true := by
  dsimp only [t30291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59505_ok,t59506_ok,t59507_ok,t59508_ok,t59509_ok]
  decide +kernel
def t30290 : CertTree := (.conflictDup 3 5 7 9)
theorem t30290_ok : checkTreeNode 11 72 8 [4,1,0,2,7,0,0,6,3,0] [] [] t30290 = true := by
  decide +kernel
def t30289 : CertTree := (.conflictDup 2 4 7 9)
theorem t30289_ok : checkTreeNode 11 72 8 [4,1,7,2,0,0,0,6,3,0] [] [] t30289 = true := by
  decide +kernel
def t30288 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t30288_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,0,6,3,0] [7] [] t30288 = true := by
  decide +kernel
def t30287 : CertTree := (.branch false t59500 [(2,t59501),(4,t59502),(5,t59503),(7,t59504)])
theorem t30287_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,6,0,3,7] [] [] t30287 = true := by
  dsimp only [t30287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59500_ok,t59501_ok,t59502_ok,t59503_ok,t59504_ok]
  decide +kernel
def t30286 : CertTree := (.dual 8 [(1,p 0x15294914a40a51c99e39482c518820c2)] [])
theorem t30286_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,6,7,3,0] [] [] t30286 = true := by
  decide +kernel
def t30285 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e39482c518820c2)] [])
theorem t30285_ok : checkTreeNode 11 72 8 [4,1,0,2,0,7,6,0,3,0] [] [] t30285 = true := by
  decide +kernel
def t30284 : CertTree := (.dual 9 [(1,p 0x1529492a520e44731439882c518828c2),(2,p 0x14a508420318c)] [])
theorem t30284_ok : checkTreeNode 11 72 8 [4,1,0,2,7,0,6,0,3,0] [] [] t30284 = true := by
  decide +kernel
def t30283 : CertTree := (.dual 30 [(1,p 0x1529492a520e5511ca40c51852882942),(2,p 0x54a524a9483913c62902946),(2,p 0xa94a48a42079a2948),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t30283_ok : checkTreeNode 11 72 8 [4,1,7,2,0,0,6,0,3,0] [] [] t30283 = true := by
  decide +kernel
def t30282 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t30282_ok : checkTreeNode 11 72 8 [4,1,0,2,0,0,6,0,3,0] [7] [] t30282 = true := by
  decide +kernel
def t30281 : CertTree := (.branch false t59495 [(2,t59496),(4,t59497),(6,t59498),(7,t59499)])
theorem t30281_ok : checkTreeNode 11 72 8 [4,1,0,2,0,6,0,0,3,7] [] [] t30281 = true := by
  dsimp only [t30281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59495_ok,t59496_ok,t59497_ok,t59498_ok,t59499_ok]
  decide +kernel
def t30280 : CertTree := (.branch false t59490 [(2,t59491),(4,t59492),(6,t59493),(9,t59494)])
theorem t30280_ok : checkTreeNode 11 72 8 [4,1,0,2,0,6,0,7,3,0] [] [] t30280 = true := by
  dsimp only [t30280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59490_ok,t59491_ok,t59492_ok,t59493_ok,t59494_ok]
  decide +kernel
def t30279 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e39482c518820c2)] [])
theorem t30279_ok : checkTreeNode 11 72 8 [4,1,0,2,0,6,7,0,3,0] [] [] t30279 = true := by
  decide +kernel
def t30278 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t30278_ok : checkTreeNode 11 72 8 [4,1,0,2,7,6,0,0,3,0] [] [] t30278 = true := by
  decide +kernel
def t30277 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30277_ok : checkTreeNode 11 72 8 [4,1,7,2,0,6,0,0,3,0] [] [] t30277 = true := by
  decide +kernel
def t30276 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30276_ok : checkTreeNode 11 72 8 [4,1,0,2,0,6,0,0,3,0] [7] [] t30276 = true := by
  decide +kernel
def t12472 : CertTree := (.dual 10002 [(625,p 0x2a51cc44729068c3109),(313,p 0x2a49cc3462904883109),(468,p 0x1e39cc3462904883105),(2657,p 0x5)] [])
theorem t12472_ok : checkTreeNode 11 72 7 [0,1,0,2,0,4,0,6,3,5] [] [] t12472 = true := by
  decide +kernel
def t12471 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c729058a3109),(666,p 0x54a41c420c3c72905883109),(4667,p 0x3)] [])
theorem t12471_ok : checkTreeNode 11 72 7 [0,1,0,2,0,4,6,0,3,5] [] [] t12471 = true := by
  decide +kernel
def t12470 : CertTree := (.conflictDup 3 5 8 10)
theorem t12470_ok : checkTreeNode 11 72 7 [0,1,0,2,6,4,0,0,3,5] [] [] t12470 = true := by
  decide +kernel
def t12469 : CertTree := (.conflictDup 2 4 8 10)
theorem t12469_ok : checkTreeNode 11 72 7 [0,1,6,2,0,4,0,0,3,5] [] [] t12469 = true := by
  decide +kernel
def t12468 : CertTree := (.advance 0 2 t30306)
theorem t12468_ok : checkTreeNode 11 72 7 [6,1,0,2,0,4,0,0,3,5] [] [] t12468 = true := by
  dsimp only [t12468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30306_ok]
  decide +kernel
def t12467 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t12467_ok : checkTreeNode 11 72 7 [0,1,0,2,0,4,0,0,3,5] [6] [] t12467 = true := by
  decide +kernel
def t12466 : CertTree := (.branch false t30300 [(2,t30301),(4,t30302),(6,t30303),(7,t30304),(9,t30305)])
theorem t12466_ok : checkTreeNode 11 72 7 [5,1,0,2,0,4,0,0,3,0] [] [] t12466 = true := by
  dsimp only [t12466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30300_ok,t30301_ok,t30302_ok,t30303_ok,t30304_ok,t30305_ok]
  decide +kernel
def t12465 : CertTree := (.branch false t30294 [(2,t30295),(4,t30296),(5,t30297),(6,t30298),(7,t30299)])
theorem t12465_ok : checkTreeNode 11 72 7 [4,1,0,2,0,0,0,0,3,6] [] [] t12465 = true := by
  dsimp only [t12465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30294_ok,t30295_ok,t30296_ok,t30297_ok,t30298_ok,t30299_ok]
  decide +kernel
def t12464 : CertTree := (.branch false t30288 [(2,t30289),(4,t30290),(5,t30291),(6,t30292),(9,t30293)])
theorem t12464_ok : checkTreeNode 11 72 7 [4,1,0,2,0,0,0,6,3,0] [] [] t12464 = true := by
  dsimp only [t12464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30288_ok,t30289_ok,t30290_ok,t30291_ok,t30292_ok,t30293_ok]
  decide +kernel
def t12463 : CertTree := (.branch false t30282 [(2,t30283),(4,t30284),(5,t30285),(7,t30286),(9,t30287)])
theorem t12463_ok : checkTreeNode 11 72 7 [4,1,0,2,0,0,6,0,3,0] [] [] t12463 = true := by
  dsimp only [t12463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30282_ok,t30283_ok,t30284_ok,t30285_ok,t30286_ok,t30287_ok]
  decide +kernel
def t12462 : CertTree := (.branch false t30276 [(2,t30277),(4,t30278),(6,t30279),(7,t30280),(9,t30281)])
theorem t12462_ok : checkTreeNode 11 72 7 [4,1,0,2,0,6,0,0,3,0] [] [] t12462 = true := by
  dsimp only [t12462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30276_ok,t30277_ok,t30278_ok,t30279_ok,t30280_ok,t30281_ok]
  decide +kernel
def t12461 : CertTree := (.dual 9 [(1,p 0x2a52925533c731439882c518828c2),(1,p 0x54a52499e318c),(2,p 0x54a52489e318c)] [])
theorem t12461_ok : checkTreeNode 11 72 7 [4,1,0,2,6,0,0,0,3,0] [] [] t12461 = true := by
  decide +kernel
def t12460 : CertTree := (.dual 30 [(1,p 0x2a52925555511ca40c51852882942),(2,p 0xa94a4955513c62902946),(2,p 0x54a524a9e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t12460_ok : checkTreeNode 11 72 7 [4,1,6,2,0,0,0,0,3,0] [] [] t12460 = true := by
  decide +kernel
def t12459 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394834518828c2),(2,p 0x54a524aaa89e31482c418820c2),(2,p 0x54a524a9e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t12459_ok : checkTreeNode 11 72 7 [4,1,0,2,0,0,0,0,3,0] [6] [] t12459 = true := by
  decide +kernel
def t3903 : CertTree := (.branch false t12467 [(0,t12468),(2,t12469),(4,t12470),(6,t12471),(7,t12472)])
theorem t3903_ok : checkTreeNode 11 72 6 [0,1,0,2,0,4,0,0,3,5] [] [] t3903 = true := by
  dsimp only [t3903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12467_ok,t12468_ok,t12469_ok,t12470_ok,t12471_ok,t12472_ok]
  decide +kernel
def t3902 : CertTree := (.dual 10006 [(455,p 0x2a529229482a51cc44829068c310d),(909,p 0x2a529229482641cc3462904883107),(1818,p 0x14a505),(909,p 0x14a503)] [])
theorem t3902_ok : checkTreeNode 11 72 6 [0,1,0,2,0,4,0,5,3,0] [] [] t3902 = true := by
  decide +kernel
def t3901 : CertTree := (.dual 8 [(1,p 0x2a529254a41c4a0c3c729058a3109),(2,p 0xa94a485)] [])
theorem t3901_ok : checkTreeNode 11 72 6 [0,1,0,2,0,4,5,0,3,0] [] [] t3901 = true := by
  decide +kernel
def t3900 : CertTree := (.dual 2 [(1,p 0xa94a4933c73983863105)] [])
theorem t3900_ok : checkTreeNode 11 72 6 [0,1,0,2,5,4,0,0,3,0] [] [] t3900 = true := by
  decide +kernel
def t3899 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a30a510b),(2,p 0x1529492aa90730f18a40a5189),(2,p 0xa94a4953c739868a5207),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t3899_ok : checkTreeNode 11 72 6 [0,1,5,2,0,4,0,0,3,0] [] [] t3899 = true := by
  decide +kernel
def t3898 : CertTree := (.advance 0 2 t12466)
theorem t3898_ok : checkTreeNode 11 72 6 [5,1,0,2,0,4,0,0,3,0] [] [] t3898 = true := by
  dsimp only [t3898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12466_ok]
  decide +kernel
def t3897 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44729068a310b),(2,p 0x54a524aaa41cc3c62905883109),(2,p 0x54a524a9e39cc3452903863107),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t3897_ok : checkTreeNode 11 72 6 [0,1,0,2,0,4,0,0,3,0] [5] [] t3897 = true := by
  decide +kernel
def t3896 : CertTree := (.branch false t12459 [(2,t12460),(4,t12461),(5,t12462),(6,t12463),(7,t12464),(9,t12465)])
theorem t3896_ok : checkTreeNode 11 72 6 [4,1,0,2,0,0,0,0,3,0] [] [] t3896 = true := by
  dsimp only [t3896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12459_ok,t12460_ok,t12461_ok,t12462_ok,t12463_ok,t12464_ok,t12465_ok]
  decide +kernel
def t886 : CertTree := (.dual 9999 [(667,p 0x54a524a9483933c729058a3109),(666,p 0x54a524a9483913c72905883109),(4667,p 0x14a503)] [])
theorem t886_ok : checkTreeNode 11 72 5 [0,1,0,2,0,0,4,0,3,0] [] [] t886 = true := by
  decide +kernel
def t885 : CertTree := (.branch false t3897 [(0,t3898),(2,t3899),(4,t3900),(6,t3901),(7,t3902),(9,t3903)])
theorem t885_ok : checkTreeNode 11 72 5 [0,1,0,2,0,4,0,0,3,0] [] [] t885 = true := by
  dsimp only [t885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3897_ok,t3898_ok,t3899_ok,t3900_ok,t3901_ok,t3902_ok,t3903_ok]
  decide +kernel
def t884 : CertTree := (.dual 10002 [(370,p 0x54a524aaa990628831068c310d),(618,p 0x54a524aaa88e628731058a310b),(61,p 0xa94a4933cd18c50c6205),(247,p 0x1529492678c6305),(432,p 0x1529492278c6305),(247,p 0x54a52488e7385),(62,p 0x152949108405),(617,p 0x294a108405),(679,p 0x14a505)] [])
theorem t884_ok : checkTreeNode 11 72 5 [0,1,0,2,4,0,0,0,3,0] [] [] t884 = true := by
  decide +kernel
def t883 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394818a30a510b),(2,p 0x2a529255544f18a40a5189),(2,p 0x1529492a79e68a5207),(1,p 0x1529491e68a5285),(9,p 0x14a503)] [])
theorem t883_ok : checkTreeNode 11 72 5 [0,1,4,2,0,0,0,0,3,0] [] [] t883 = true := by
  decide +kernel
def t882 : CertTree := (.advance 0 2 t3896)
theorem t882_ok : checkTreeNode 11 72 5 [4,1,0,2,0,0,0,0,3,0] [] [] t882 = true := by
  dsimp only [t882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3896_ok]
  decide +kernel
end Pure11L72
