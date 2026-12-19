import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227909 : CertTree := (.conflictDup 1 3 7 10)
theorem t227909_ok : checkTreeNode 11 72 16 [7,1,15,6,4,9,12,11,3,2] [] [] t227909 = true := by
  decide +kernel
def t227908 : CertTree := (.dual 7 [(1,p 0x2c518818c2)] [])
theorem t227908_ok : checkTreeNode 11 72 16 [7,1,0,6,4,9,12,11,3,2] [15] [] t227908 = true := by
  decide +kernel
def t227907 : CertTree := (.conflictDup 0 3 6 10)
theorem t227907_ok : checkTreeNode 11 72 16 [6,1,15,12,4,10,9,8,3,2] [] [] t227907 = true := by
  decide +kernel
def t227906 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227906_ok : checkTreeNode 11 72 16 [6,1,0,12,4,10,9,8,3,2] [15] [] t227906 = true := by
  decide +kernel
def t227905 : CertTree := (.conflictDup 0 3 6 10)
theorem t227905_ok : checkTreeNode 11 72 16 [6,1,15,10,4,12,9,8,3,2] [] [] t227905 = true := by
  decide +kernel
def t227904 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t227904_ok : checkTreeNode 11 72 16 [6,1,0,10,4,12,9,8,3,2] [15] [] t227904 = true := by
  decide +kernel
def t224733 : CertTree := (.conflictDup 1 5 6 8)
theorem t224733_ok : checkTreeNode 11 72 15 [8,1,14,6,4,7,12,13,3,2] [] [] t224733 = true := by
  decide +kernel
def t224732 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224732_ok : checkTreeNode 11 72 15 [8,1,0,6,4,7,12,13,3,2] [14] [] t224732 = true := by
  decide +kernel
def t224731 : CertTree := (.branch false t227908 [(2,t227909)])
theorem t224731_ok : checkTreeNode 11 72 15 [7,1,0,6,4,9,12,11,3,2] [] [] t224731 = true := by
  dsimp only [t224731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227908_ok,t227909_ok]
  decide +kernel
def t224730 : CertTree := (.conflictDup 1 3 7 9)
theorem t224730_ok : checkTreeNode 11 72 15 [7,1,14,6,4,9,11,12,3,2] [] [] t224730 = true := by
  decide +kernel
def t224729 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t224729_ok : checkTreeNode 11 72 15 [7,1,0,6,4,9,11,12,3,2] [14] [] t224729 = true := by
  decide +kernel
def t224728 : CertTree := (.branch false t227906 [(2,t227907)])
theorem t224728_ok : checkTreeNode 11 72 15 [6,1,0,12,4,10,9,8,3,2] [] [] t224728 = true := by
  dsimp only [t224728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227906_ok,t227907_ok]
  decide +kernel
def t224727 : CertTree := (.branch false t227904 [(2,t227905)])
theorem t224727_ok : checkTreeNode 11 72 15 [6,1,0,10,4,12,9,8,3,2] [] [] t224727 = true := by
  dsimp only [t224727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227904_ok,t227905_ok]
  decide +kernel
def t217539 : CertTree := (.branch false t224732 [(2,t224733)])
theorem t217539_ok : checkTreeNode 11 72 14 [8,1,0,6,4,7,12,13,3,2] [] [] t217539 = true := by
  dsimp only [t217539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224732_ok,t224733_ok]
  decide +kernel
def t217538 : CertTree := (.conflictDup 2 4 5 7)
theorem t217538_ok : checkTreeNode 11 72 14 [8,1,13,6,4,7,12,0,3,2] [] [] t217538 = true := by
  decide +kernel
def t217537 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217537_ok : checkTreeNode 11 72 14 [8,1,0,6,4,7,12,0,3,2] [13] [] t217537 = true := by
  decide +kernel
def t217536 : CertTree := (.conflictDup 3 6 6 9)
theorem t217536_ok : checkTreeNode 11 72 14 [7,1,0,6,4,13,11,9,3,2] [] [] t217536 = true := by
  decide +kernel
def t217535 : CertTree := (.conflictDup 1 3 7 10)
theorem t217535_ok : checkTreeNode 11 72 14 [7,1,13,6,4,0,11,9,3,2] [] [] t217535 = true := by
  decide +kernel
def t217534 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t217534_ok : checkTreeNode 11 72 14 [7,1,0,6,4,0,11,9,3,2] [13] [] t217534 = true := by
  decide +kernel
def t217533 : CertTree := (.advance 7 9 t224731)
theorem t217533_ok : checkTreeNode 11 72 14 [7,1,0,6,4,9,12,11,3,2] [] [] t217533 = true := by
  dsimp only [t217533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224731_ok]
  decide +kernel
def t217532 : CertTree := (.branch false t224729 [(2,t224730)])
theorem t217532_ok : checkTreeNode 11 72 14 [7,1,0,6,4,9,11,12,3,2] [] [] t217532 = true := by
  dsimp only [t217532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224729_ok,t224730_ok]
  decide +kernel
def t217531 : CertTree := (.conflictDup 0 3 7 9)
theorem t217531_ok : checkTreeNode 11 72 14 [9,1,6,0,4,8,11,13,3,2] [] [] t217531 = true := by
  decide +kernel
def t217530 : CertTree := (.conflictDup 2 4 5 7)
theorem t217530_ok : checkTreeNode 11 72 14 [9,1,6,13,4,8,11,0,3,2] [] [] t217530 = true := by
  decide +kernel
def t217529 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t217529_ok : checkTreeNode 11 72 14 [9,1,6,0,4,8,11,0,3,2] [13] [] t217529 = true := by
  decide +kernel
def t217528 : CertTree := (.conflictDup 2 4 7 10)
theorem t217528_ok : checkTreeNode 11 72 14 [8,1,6,12,4,10,11,13,3,2] [] [] t217528 = true := by
  decide +kernel
def t217527 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t217527_ok : checkTreeNode 11 72 14 [8,1,6,12,4,10,11,0,3,2] [13] [] t217527 = true := by
  decide +kernel
def t217526 : CertTree := (.advance 4 6 t224728)
theorem t217526_ok : checkTreeNode 11 72 14 [6,1,0,12,4,10,9,8,3,2] [] [] t217526 = true := by
  dsimp only [t217526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224728_ok]
  decide +kernel
def t217525 : CertTree := (.advance 3 5 t224727)
theorem t217525_ok : checkTreeNode 11 72 14 [6,1,0,10,4,12,9,8,3,2] [] [] t217525 = true := by
  dsimp only [t217525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224727_ok]
  decide +kernel
def t217524 : CertTree := (.conflictDup 0 3 7 9)
theorem t217524_ok : checkTreeNode 11 72 14 [6,1,9,0,4,8,11,13,3,2] [] [] t217524 = true := by
  decide +kernel
def t217523 : CertTree := (.conflictDup 1 4 4 7)
theorem t217523_ok : checkTreeNode 11 72 14 [6,1,9,13,4,8,11,0,3,2] [] [] t217523 = true := by
  decide +kernel
def t217522 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t217522_ok : checkTreeNode 11 72 14 [6,1,9,0,4,8,11,0,3,2] [13] [] t217522 = true := by
  decide +kernel
def t217521 : CertTree := (.conflictDup 0 3 7 9)
theorem t217521_ok : checkTreeNode 11 72 14 [6,1,9,11,4,8,0,13,3,2] [] [] t217521 = true := by
  decide +kernel
def t217520 : CertTree := (.conflictDup 1 4 5 7)
theorem t217520_ok : checkTreeNode 11 72 14 [6,1,9,11,4,8,13,0,3,2] [] [] t217520 = true := by
  decide +kernel
def t217519 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t217519_ok : checkTreeNode 11 72 14 [6,1,9,11,4,8,0,0,3,2] [13] [] t217519 = true := by
  decide +kernel
def t217518 : CertTree := (.conflictDup 2 4 7 10)
theorem t217518_ok : checkTreeNode 11 72 14 [6,1,10,8,4,0,9,13,3,2] [] [] t217518 = true := by
  decide +kernel
def t217517 : CertTree := (.conflictDup 2 5 5 7)
theorem t217517_ok : checkTreeNode 11 72 14 [6,1,10,8,4,13,9,0,3,2] [] [] t217517 = true := by
  decide +kernel
def t217516 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t217516_ok : checkTreeNode 11 72 14 [6,1,10,8,4,0,9,0,3,2] [13] [] t217516 = true := by
  decide +kernel
def t202944 : CertTree := (.conflictDup 4 6 7 10)
theorem t202944_ok : checkTreeNode 11 72 13 [8,1,0,6,4,12,7,11,3,2] [] [] t202944 = true := by
  decide +kernel
def t202943 : CertTree := (.conflictDup 1 5 6 10)
theorem t202943_ok : checkTreeNode 11 72 13 [8,1,12,6,4,0,7,11,3,2] [] [] t202943 = true := by
  decide +kernel
def t202942 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202942_ok : checkTreeNode 11 72 13 [8,1,0,6,4,0,7,11,3,2] [12] [] t202942 = true := by
  decide +kernel
def t202941 : CertTree := (.conflictDup 4 6 7 9)
theorem t202941_ok : checkTreeNode 11 72 13 [8,1,0,6,4,11,7,12,3,2] [] [] t202941 = true := by
  decide +kernel
def t202940 : CertTree := (.conflictDup 2 4 5 7)
theorem t202940_ok : checkTreeNode 11 72 13 [8,1,12,6,4,11,7,0,3,2] [] [] t202940 = true := by
  decide +kernel
def t202939 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202939_ok : checkTreeNode 11 72 13 [8,1,0,6,4,11,7,0,3,2] [12] [] t202939 = true := by
  decide +kernel
def t202938 : CertTree := (.conflictDup 3 6 7 10)
theorem t202938_ok : checkTreeNode 11 72 13 [8,1,0,6,4,7,0,12,3,2] [] [] t202938 = true := by
  decide +kernel
def t202937 : CertTree := (.branch false t217537 [(2,t217538),(7,t217539)])
theorem t202937_ok : checkTreeNode 11 72 13 [8,1,0,6,4,7,12,0,3,2] [] [] t202937 = true := by
  dsimp only [t202937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217537_ok,t217538_ok,t217539_ok]
  decide +kernel
def t202936 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t202936_ok : checkTreeNode 11 72 13 [8,1,12,6,4,7,0,0,3,2] [] [] t202936 = true := by
  decide +kernel
def t202935 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t202935_ok : checkTreeNode 11 72 13 [8,1,0,6,4,7,0,0,3,2] [12] [] t202935 = true := by
  decide +kernel
def t202934 : CertTree := (.branch false t217534 [(2,t217535),(5,t217536)])
theorem t202934_ok : checkTreeNode 11 72 13 [7,1,0,6,4,0,11,9,3,2] [] [] t202934 = true := by
  dsimp only [t202934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217534_ok,t217535_ok,t217536_ok]
  decide +kernel
def t202933 : CertTree := (.conflictDup 4 6 7 10)
theorem t202933_ok : checkTreeNode 11 72 13 [7,1,0,6,4,12,9,11,3,2] [] [] t202933 = true := by
  decide +kernel
def t202932 : CertTree := (.conflictDup 1 5 6 9)
theorem t202932_ok : checkTreeNode 11 72 13 [7,1,12,6,4,0,9,11,3,2] [] [] t202932 = true := by
  decide +kernel
def t202931 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202931_ok : checkTreeNode 11 72 13 [7,1,0,6,4,0,9,11,3,2] [12] [] t202931 = true := by
  decide +kernel
def t202930 : CertTree := (.conflictDup 4 6 7 9)
theorem t202930_ok : checkTreeNode 11 72 13 [7,1,0,6,4,11,9,12,3,2] [] [] t202930 = true := by
  decide +kernel
def t202929 : CertTree := (.conflictDup 0 3 5 7)
theorem t202929_ok : checkTreeNode 11 72 13 [7,1,12,6,4,11,9,0,3,2] [] [] t202929 = true := by
  decide +kernel
def t202928 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202928_ok : checkTreeNode 11 72 13 [7,1,0,6,4,11,9,0,3,2] [12] [] t202928 = true := by
  decide +kernel
def t202927 : CertTree := (.advance 4 6 t217533)
theorem t202927_ok : checkTreeNode 11 72 13 [7,1,0,6,4,9,12,11,3,2] [] [] t202927 = true := by
  dsimp only [t202927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217533_ok]
  decide +kernel
def t202926 : CertTree := (.conflictDup 1 3 4 6)
theorem t202926_ok : checkTreeNode 11 72 13 [7,1,12,6,4,9,0,11,3,2] [] [] t202926 = true := by
  decide +kernel
def t202925 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t202925_ok : checkTreeNode 11 72 13 [7,1,0,6,4,9,0,11,3,2] [12] [] t202925 = true := by
  decide +kernel
def t202924 : CertTree := (.advance 4 6 t217532)
theorem t202924_ok : checkTreeNode 11 72 13 [7,1,0,6,4,9,11,12,3,2] [] [] t202924 = true := by
  dsimp only [t202924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217532_ok]
  decide +kernel
def t202923 : CertTree := (.conflictDup 0 3 5 7)
theorem t202923_ok : checkTreeNode 11 72 13 [7,1,12,6,4,9,11,0,3,2] [] [] t202923 = true := by
  decide +kernel
def t202922 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202922_ok : checkTreeNode 11 72 13 [7,1,0,6,4,9,11,0,3,2] [12] [] t202922 = true := by
  decide +kernel
def t202921 : CertTree := (.conflictDup 4 6 7 9)
theorem t202921_ok : checkTreeNode 11 72 13 [9,1,6,0,4,11,8,12,3,2] [] [] t202921 = true := by
  decide +kernel
def t202920 : CertTree := (.conflictDup 1 4 5 7)
theorem t202920_ok : checkTreeNode 11 72 13 [9,1,6,12,4,11,8,0,3,2] [] [] t202920 = true := by
  decide +kernel
def t202919 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t202919_ok : checkTreeNode 11 72 13 [9,1,6,0,4,11,8,0,3,2] [12] [] t202919 = true := by
  decide +kernel
def t202918 : CertTree := (.branch false t217529 [(3,t217530),(7,t217531)])
theorem t202918_ok : checkTreeNode 11 72 13 [9,1,6,0,4,8,11,0,3,2] [] [] t202918 = true := by
  dsimp only [t202918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217529_ok,t217530_ok,t217531_ok]
  decide +kernel
def t202917 : CertTree := (.conflictDup 4 6 7 10)
theorem t202917_ok : checkTreeNode 11 72 13 [8,1,6,0,4,12,10,11,3,2] [] [] t202917 = true := by
  decide +kernel
def t202916 : CertTree := (.conflictDup 3 5 7 10)
theorem t202916_ok : checkTreeNode 11 72 13 [8,1,6,12,4,0,10,11,3,2] [] [] t202916 = true := by
  decide +kernel
def t202915 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202915_ok : checkTreeNode 11 72 13 [8,1,6,0,4,0,10,11,3,2] [12] [] t202915 = true := by
  decide +kernel
def t202914 : CertTree := (.conflictDup 0 3 7 9)
theorem t202914_ok : checkTreeNode 11 72 13 [8,1,6,0,4,10,11,12,3,2] [] [] t202914 = true := by
  decide +kernel
def t202913 : CertTree := (.branch false t217527 [(7,t217528)])
theorem t202913_ok : checkTreeNode 11 72 13 [8,1,6,12,4,10,11,0,3,2] [] [] t202913 = true := by
  dsimp only [t202913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217527_ok,t217528_ok]
  decide +kernel
def t202912 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t202912_ok : checkTreeNode 11 72 13 [8,1,6,0,4,10,11,0,3,2] [12] [] t202912 = true := by
  decide +kernel
def t202911 : CertTree := (.advance 7 10 t217526)
theorem t202911_ok : checkTreeNode 11 72 13 [6,1,0,12,4,10,9,8,3,2] [] [] t202911 = true := by
  dsimp only [t202911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217526_ok]
  decide +kernel
def t202910 : CertTree := (.conflictDup 1 3 7 10)
theorem t202910_ok : checkTreeNode 11 72 13 [6,1,12,0,4,10,9,8,3,2] [] [] t202910 = true := by
  decide +kernel
def t202909 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t202909_ok : checkTreeNode 11 72 13 [6,1,0,0,4,10,9,8,3,2] [12] [] t202909 = true := by
  decide +kernel
def t202908 : CertTree := (.advance 7 10 t217525)
theorem t202908_ok : checkTreeNode 11 72 13 [6,1,0,10,4,12,9,8,3,2] [] [] t202908 = true := by
  dsimp only [t202908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217525_ok]
  decide +kernel
def t202907 : CertTree := (.conflictDup 1 3 7 10)
theorem t202907_ok : checkTreeNode 11 72 13 [6,1,12,10,4,0,9,8,3,2] [] [] t202907 = true := by
  decide +kernel
def t202906 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202906_ok : checkTreeNode 11 72 13 [6,1,0,10,4,0,9,8,3,2] [12] [] t202906 = true := by
  decide +kernel
def t202905 : CertTree := (.conflictDup 0 3 7 10)
theorem t202905_ok : checkTreeNode 11 72 13 [6,1,10,9,4,0,8,12,3,2] [] [] t202905 = true := by
  decide +kernel
def t202904 : CertTree := (.conflictDup 1 4 5 7)
theorem t202904_ok : checkTreeNode 11 72 13 [6,1,10,9,4,12,8,0,3,2] [] [] t202904 = true := by
  decide +kernel
def t202903 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t202903_ok : checkTreeNode 11 72 13 [6,1,10,9,4,0,8,0,3,2] [12] [] t202903 = true := by
  decide +kernel
def t202902 : CertTree := (.conflictDup 4 6 7 9)
theorem t202902_ok : checkTreeNode 11 72 13 [6,1,9,0,4,11,8,12,3,2] [] [] t202902 = true := by
  decide +kernel
def t202901 : CertTree := (.conflictDup 0 3 3 5)
theorem t202901_ok : checkTreeNode 11 72 13 [6,1,9,12,4,11,8,0,3,2] [] [] t202901 = true := by
  decide +kernel
def t202900 : CertTree := (.dual 3 [(1,p 0x2908162106)] [])
theorem t202900_ok : checkTreeNode 11 72 13 [6,1,9,0,4,11,8,0,3,2] [12] [] t202900 = true := by
  decide +kernel
def t202899 : CertTree := (.conflictDup 3 5 7 9)
theorem t202899_ok : checkTreeNode 11 72 13 [6,1,9,11,4,0,8,12,3,2] [] [] t202899 = true := by
  decide +kernel
def t202898 : CertTree := (.conflictDup 2 4 5 7)
theorem t202898_ok : checkTreeNode 11 72 13 [6,1,9,11,4,12,8,0,3,2] [] [] t202898 = true := by
  decide +kernel
def t202897 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t202897_ok : checkTreeNode 11 72 13 [6,1,9,11,4,0,8,0,3,2] [12] [] t202897 = true := by
  decide +kernel
def t202896 : CertTree := (.branch false t217522 [(3,t217523),(7,t217524)])
theorem t202896_ok : checkTreeNode 11 72 13 [6,1,9,0,4,8,11,0,3,2] [] [] t202896 = true := by
  dsimp only [t202896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217522_ok,t217523_ok,t217524_ok]
  decide +kernel
def t202895 : CertTree := (.branch false t217519 [(6,t217520),(7,t217521)])
theorem t202895_ok : checkTreeNode 11 72 13 [6,1,9,11,4,8,0,0,3,2] [] [] t202895 = true := by
  dsimp only [t202895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217519_ok,t217520_ok,t217521_ok]
  decide +kernel
def t202894 : CertTree := (.branch false t217516 [(5,t217517),(7,t217518)])
theorem t202894_ok : checkTreeNode 11 72 13 [6,1,10,8,4,0,9,0,3,2] [] [] t202894 = true := by
  dsimp only [t202894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217516_ok,t217517_ok,t217518_ok]
  decide +kernel
def t202893 : CertTree := (.conflictDup 4 6 7 10)
theorem t202893_ok : checkTreeNode 11 72 13 [6,1,8,0,4,12,10,11,3,2] [] [] t202893 = true := by
  decide +kernel
def t202892 : CertTree := (.conflictDup 3 5 7 10)
theorem t202892_ok : checkTreeNode 11 72 13 [6,1,8,12,4,0,10,11,3,2] [] [] t202892 = true := by
  decide +kernel
def t202891 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202891_ok : checkTreeNode 11 72 13 [6,1,8,0,4,0,10,11,3,2] [12] [] t202891 = true := by
  decide +kernel
def t202890 : CertTree := (.conflictDup 0 3 7 9)
theorem t202890_ok : checkTreeNode 11 72 13 [6,1,8,0,4,10,11,12,3,2] [] [] t202890 = true := by
  decide +kernel
def t202889 : CertTree := (.conflictDup 1 4 5 7)
theorem t202889_ok : checkTreeNode 11 72 13 [6,1,8,12,4,10,11,0,3,2] [] [] t202889 = true := by
  decide +kernel
def t202888 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t202888_ok : checkTreeNode 11 72 13 [6,1,8,0,4,10,11,0,3,2] [12] [] t202888 = true := by
  decide +kernel
def t202887 : CertTree := (.conflictDup 0 3 7 9)
theorem t202887_ok : checkTreeNode 11 72 13 [6,1,8,10,4,0,11,12,3,2] [] [] t202887 = true := by
  decide +kernel
def t202886 : CertTree := (.conflictDup 1 5 5 7)
theorem t202886_ok : checkTreeNode 11 72 13 [6,1,8,10,4,12,11,0,3,2] [] [] t202886 = true := by
  decide +kernel
def t202885 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t202885_ok : checkTreeNode 11 72 13 [6,1,8,10,4,0,11,0,3,2] [12] [] t202885 = true := by
  decide +kernel
def t176762 : CertTree := (.branch false t202942 [(2,t202943),(5,t202944)])
theorem t176762_ok : checkTreeNode 11 72 12 [8,1,0,6,4,0,7,11,3,2] [] [] t176762 = true := by
  dsimp only [t176762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202942_ok,t202943_ok,t202944_ok]
  decide +kernel
def t176761 : CertTree := (.branch false t202939 [(2,t202940),(7,t202941)])
theorem t176761_ok : checkTreeNode 11 72 12 [8,1,0,6,4,11,7,0,3,2] [] [] t176761 = true := by
  dsimp only [t176761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202939_ok,t202940_ok,t202941_ok]
  decide +kernel
def t176760 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t176760_ok : checkTreeNode 11 72 12 [8,1,11,6,4,0,7,0,3,2] [] [] t176760 = true := by
  decide +kernel
def t176759 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t176759_ok : checkTreeNode 11 72 12 [8,1,0,6,4,0,7,0,3,2] [11] [] t176759 = true := by
  decide +kernel
def t176758 : CertTree := (.branch false t202935 [(2,t202936),(6,t202937),(7,t202938)])
theorem t176758_ok : checkTreeNode 11 72 12 [8,1,0,6,4,7,0,0,3,2] [] [] t176758 = true := by
  dsimp only [t176758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202935_ok,t202936_ok,t202937_ok,t202938_ok]
  decide +kernel
def t176757 : CertTree := (.advance 7 9 t202934)
theorem t176757_ok : checkTreeNode 11 72 12 [7,1,0,6,4,0,11,9,3,2] [] [] t176757 = true := by
  dsimp only [t176757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202934_ok]
  decide +kernel
def t176756 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4),(1,p 0x39ce)] [])
theorem t176756_ok : checkTreeNode 11 72 12 [7,1,0,6,4,11,0,9,3,2] [] [] t176756 = true := by
  decide +kernel
def t176755 : CertTree := (.conflictDup 1 3 7 9)
theorem t176755_ok : checkTreeNode 11 72 12 [7,1,11,6,4,0,0,9,3,2] [] [] t176755 = true := by
  decide +kernel
def t176754 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t176754_ok : checkTreeNode 11 72 12 [7,1,0,6,4,0,0,9,3,2] [11] [] t176754 = true := by
  decide +kernel
def t176753 : CertTree := (.branch false t202931 [(2,t202932),(5,t202933)])
theorem t176753_ok : checkTreeNode 11 72 12 [7,1,0,6,4,0,9,11,3,2] [] [] t176753 = true := by
  dsimp only [t176753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202931_ok,t202932_ok,t202933_ok]
  decide +kernel
def t176752 : CertTree := (.branch false t202928 [(2,t202929),(7,t202930)])
theorem t176752_ok : checkTreeNode 11 72 12 [7,1,0,6,4,11,9,0,3,2] [] [] t176752 = true := by
  dsimp only [t176752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202928_ok,t202929_ok,t202930_ok]
  decide +kernel
def t176751 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t176751_ok : checkTreeNode 11 72 12 [7,1,11,6,4,0,9,0,3,2] [] [] t176751 = true := by
  decide +kernel
def t176750 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t176750_ok : checkTreeNode 11 72 12 [7,1,0,6,4,0,9,0,3,2] [11] [] t176750 = true := by
  decide +kernel
def t176749 : CertTree := (.branch false t202925 [(2,t202926),(6,t202927)])
theorem t176749_ok : checkTreeNode 11 72 12 [7,1,0,6,4,9,0,11,3,2] [] [] t176749 = true := by
  dsimp only [t176749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202925_ok,t202926_ok,t202927_ok]
  decide +kernel
def t176748 : CertTree := (.branch false t202922 [(2,t202923),(7,t202924)])
theorem t176748_ok : checkTreeNode 11 72 12 [7,1,0,6,4,9,11,0,3,2] [] [] t176748 = true := by
  dsimp only [t176748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202922_ok,t202923_ok,t202924_ok]
  decide +kernel
def t176747 : CertTree := (.conflictDup 0 3 3 6)
theorem t176747_ok : checkTreeNode 11 72 12 [7,1,11,6,4,9,0,0,3,2] [] [] t176747 = true := by
  decide +kernel
def t176746 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t176746_ok : checkTreeNode 11 72 12 [7,1,0,6,4,9,0,0,3,2] [11] [] t176746 = true := by
  decide +kernel
def t176745 : CertTree := (.conflictDup 0 3 7 10)
theorem t176745_ok : checkTreeNode 11 72 12 [9,1,6,0,4,0,8,11,3,2] [] [] t176745 = true := by
  decide +kernel
def t176744 : CertTree := (.branch false t202919 [(3,t202920),(7,t202921)])
theorem t176744_ok : checkTreeNode 11 72 12 [9,1,6,0,4,11,8,0,3,2] [] [] t176744 = true := by
  dsimp only [t176744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202919_ok,t202920_ok,t202921_ok]
  decide +kernel
def t176743 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t176743_ok : checkTreeNode 11 72 12 [9,1,6,11,4,0,8,0,3,2] [] [] t176743 = true := by
  decide +kernel
def t176742 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t176742_ok : checkTreeNode 11 72 12 [9,1,6,0,4,0,8,0,3,2] [11] [] t176742 = true := by
  decide +kernel
def t176741 : CertTree := (.conflictDup 0 3 7 10)
theorem t176741_ok : checkTreeNode 11 72 12 [9,1,6,0,4,8,0,11,3,2] [] [] t176741 = true := by
  decide +kernel
def t176740 : CertTree := (.advance 4 6 t202918)
theorem t176740_ok : checkTreeNode 11 72 12 [9,1,6,0,4,8,11,0,3,2] [] [] t176740 = true := by
  dsimp only [t176740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202918_ok]
  decide +kernel
def t176739 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t176739_ok : checkTreeNode 11 72 12 [9,1,6,11,4,8,0,0,3,2] [] [] t176739 = true := by
  decide +kernel
def t176738 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t176738_ok : checkTreeNode 11 72 12 [9,1,6,0,4,8,0,0,3,2] [11] [] t176738 = true := by
  decide +kernel
def t176737 : CertTree := (.branch false t202915 [(3,t202916),(5,t202917)])
theorem t176737_ok : checkTreeNode 11 72 12 [8,1,6,0,4,0,10,11,3,2] [] [] t176737 = true := by
  dsimp only [t176737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202915_ok,t202916_ok,t202917_ok]
  decide +kernel
def t176736 : CertTree := (.conflictDup 0 3 4 6)
theorem t176736_ok : checkTreeNode 11 72 12 [8,1,6,0,4,11,10,0,3,2] [] [] t176736 = true := by
  decide +kernel
def t176735 : CertTree := (.conflictDup 0 3 3 5)
theorem t176735_ok : checkTreeNode 11 72 12 [8,1,6,11,4,0,10,0,3,2] [] [] t176735 = true := by
  decide +kernel
def t176734 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t176734_ok : checkTreeNode 11 72 12 [8,1,6,0,4,0,10,0,3,2] [11] [] t176734 = true := by
  decide +kernel
def t176733 : CertTree := (.conflictDup 4 6 7 9)
theorem t176733_ok : checkTreeNode 11 72 12 [8,1,6,0,4,10,0,11,3,2] [] [] t176733 = true := by
  decide +kernel
def t176732 : CertTree := (.branch false t202912 [(3,t202913),(7,t202914)])
theorem t176732_ok : checkTreeNode 11 72 12 [8,1,6,0,4,10,11,0,3,2] [] [] t176732 = true := by
  dsimp only [t176732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202912_ok,t202913_ok,t202914_ok]
  decide +kernel
def t176731 : CertTree := (.conflictDup 0 3 3 5)
theorem t176731_ok : checkTreeNode 11 72 12 [8,1,6,11,4,10,0,0,3,2] [] [] t176731 = true := by
  decide +kernel
def t176730 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t176730_ok : checkTreeNode 11 72 12 [8,1,6,0,4,10,0,0,3,2] [11] [] t176730 = true := by
  decide +kernel
def t176729 : CertTree := (.branch false t202909 [(2,t202910),(3,t202911)])
theorem t176729_ok : checkTreeNode 11 72 12 [6,1,0,0,4,10,9,8,3,2] [] [] t176729 = true := by
  dsimp only [t176729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202909_ok,t202910_ok,t202911_ok]
  decide +kernel
def t176728 : CertTree := (.branch false t202906 [(2,t202907),(5,t202908)])
theorem t176728_ok : checkTreeNode 11 72 12 [6,1,0,10,4,0,9,8,3,2] [] [] t176728 = true := by
  dsimp only [t176728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202906_ok,t202907_ok,t202908_ok]
  decide +kernel
def t176727 : CertTree := (.conflictDup 3 5 7 9)
theorem t176727_ok : checkTreeNode 11 72 12 [6,1,0,10,4,9,8,11,3,2] [] [] t176727 = true := by
  decide +kernel
def t176726 : CertTree := (.conflictDup 2 4 4 7)
theorem t176726_ok : checkTreeNode 11 72 12 [6,1,11,10,4,9,8,0,3,2] [] [] t176726 = true := by
  decide +kernel
def t176725 : CertTree := (.dual 5 [(1,p 0x2a4a0e24418818c2)] [])
theorem t176725_ok : checkTreeNode 11 72 12 [6,1,0,10,4,9,8,0,3,2] [11] [] t176725 = true := by
  decide +kernel
def t176724 : CertTree := (.conflictDup 4 6 7 9)
theorem t176724_ok : checkTreeNode 11 72 12 [6,1,0,9,4,10,8,11,3,2] [] [] t176724 = true := by
  decide +kernel
def t176723 : CertTree := (.conflictDup 0 3 5 7)
theorem t176723_ok : checkTreeNode 11 72 12 [6,1,11,9,4,10,8,0,3,2] [] [] t176723 = true := by
  decide +kernel
def t176722 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t176722_ok : checkTreeNode 11 72 12 [6,1,0,9,4,10,8,0,3,2] [11] [] t176722 = true := by
  decide +kernel
def t176721 : CertTree := (.branch false t202903 [(5,t202904),(7,t202905)])
theorem t176721_ok : checkTreeNode 11 72 12 [6,1,10,9,4,0,8,0,3,2] [] [] t176721 = true := by
  dsimp only [t176721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202903_ok,t202904_ok,t202905_ok]
  decide +kernel
def t176720 : CertTree := (.conflictDup 0 3 7 10)
theorem t176720_ok : checkTreeNode 11 72 12 [6,1,9,0,4,0,8,11,3,2] [] [] t176720 = true := by
  decide +kernel
def t176719 : CertTree := (.branch false t202900 [(3,t202901),(7,t202902)])
theorem t176719_ok : checkTreeNode 11 72 12 [6,1,9,0,4,11,8,0,3,2] [] [] t176719 = true := by
  dsimp only [t176719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202900_ok,t202901_ok,t202902_ok]
  decide +kernel
def t176718 : CertTree := (.branch false t202897 [(5,t202898),(7,t202899)])
theorem t176718_ok : checkTreeNode 11 72 12 [6,1,9,11,4,0,8,0,3,2] [] [] t176718 = true := by
  dsimp only [t176718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202897_ok,t202898_ok,t202899_ok]
  decide +kernel
def t176717 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t176717_ok : checkTreeNode 11 72 12 [6,1,9,0,4,0,8,0,3,2] [11] [] t176717 = true := by
  decide +kernel
def t176716 : CertTree := (.conflictDup 3 5 7 10)
theorem t176716_ok : checkTreeNode 11 72 12 [6,1,0,11,4,8,9,10,3,2] [] [] t176716 = true := by
  decide +kernel
def t176715 : CertTree := (.conflictDup 1 3 4 6)
theorem t176715_ok : checkTreeNode 11 72 12 [6,1,11,0,4,8,9,10,3,2] [] [] t176715 = true := by
  decide +kernel
def t176714 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t176714_ok : checkTreeNode 11 72 12 [6,1,0,0,4,8,9,10,3,2] [11] [] t176714 = true := by
  decide +kernel
def t176713 : CertTree := (.conflictDup 3 5 7 9)
theorem t176713_ok : checkTreeNode 11 72 12 [6,1,0,10,4,8,9,11,3,2] [] [] t176713 = true := by
  decide +kernel
def t176712 : CertTree := (.conflictDup 2 4 4 7)
theorem t176712_ok : checkTreeNode 11 72 12 [6,1,11,10,4,8,9,0,3,2] [] [] t176712 = true := by
  decide +kernel
def t176711 : CertTree := (.dual 9999 [(3333,p 0x52101c318818c2)] [])
theorem t176711_ok : checkTreeNode 11 72 12 [6,1,0,10,4,8,9,0,3,2] [11] [] t176711 = true := by
  decide +kernel
def t176710 : CertTree := (.conflictDup 3 6 6 8)
theorem t176710_ok : checkTreeNode 11 72 12 [6,1,0,9,4,8,10,11,3,2] [] [] t176710 = true := by
  decide +kernel
def t176709 : CertTree := (.conflictDup 0 3 5 7)
theorem t176709_ok : checkTreeNode 11 72 12 [6,1,11,9,4,8,10,0,3,2] [] [] t176709 = true := by
  decide +kernel
def t176708 : CertTree := (.dual 9999 [(3333,p 0x52101c318818c2)] [])
theorem t176708_ok : checkTreeNode 11 72 12 [6,1,0,9,4,8,10,0,3,2] [11] [] t176708 = true := by
  decide +kernel
def t176707 : CertTree := (.conflictDup 0 3 7 10)
theorem t176707_ok : checkTreeNode 11 72 12 [6,1,9,0,4,8,0,11,3,2] [] [] t176707 = true := by
  decide +kernel
def t176706 : CertTree := (.advance 4 6 t202896)
theorem t176706_ok : checkTreeNode 11 72 12 [6,1,9,0,4,8,11,0,3,2] [] [] t176706 = true := by
  dsimp only [t176706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202896_ok]
  decide +kernel
def t176705 : CertTree := (.advance 4 6 t202895)
theorem t176705_ok : checkTreeNode 11 72 12 [6,1,9,11,4,8,0,0,3,2] [] [] t176705 = true := by
  dsimp only [t176705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202895_ok]
  decide +kernel
def t176704 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t176704_ok : checkTreeNode 11 72 12 [6,1,9,0,4,8,0,0,3,2] [11] [] t176704 = true := by
  decide +kernel
def t176703 : CertTree := (.conflictDup 4 6 7 10)
theorem t176703_ok : checkTreeNode 11 72 12 [6,1,0,8,4,11,9,10,3,2] [] [] t176703 = true := by
  decide +kernel
def t176702 : CertTree := (.conflictDup 1 5 6 10)
theorem t176702_ok : checkTreeNode 11 72 12 [6,1,11,8,4,0,9,10,3,2] [] [] t176702 = true := by
  decide +kernel
def t176701 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t176701_ok : checkTreeNode 11 72 12 [6,1,0,8,4,0,9,10,3,2] [11] [] t176701 = true := by
  decide +kernel
def t176700 : CertTree := (.conflictDup 4 6 7 9)
theorem t176700_ok : checkTreeNode 11 72 12 [6,1,0,8,4,10,9,11,3,2] [] [] t176700 = true := by
  decide +kernel
def t176699 : CertTree := (.conflictDup 2 4 5 7)
theorem t176699_ok : checkTreeNode 11 72 12 [6,1,11,8,4,10,9,0,3,2] [] [] t176699 = true := by
  decide +kernel
def t176698 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t176698_ok : checkTreeNode 11 72 12 [6,1,0,8,4,10,9,0,3,2] [11] [] t176698 = true := by
  decide +kernel
def t176697 : CertTree := (.advance 3 5 t202894)
theorem t176697_ok : checkTreeNode 11 72 12 [6,1,10,8,4,0,9,0,3,2] [] [] t176697 = true := by
  dsimp only [t176697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202894_ok]
  decide +kernel
def t176696 : CertTree := (.conflictDup 3 6 6 8)
theorem t176696_ok : checkTreeNode 11 72 12 [6,1,0,8,4,9,10,11,3,2] [] [] t176696 = true := by
  decide +kernel
def t176695 : CertTree := (.conflictDup 2 4 5 7)
theorem t176695_ok : checkTreeNode 11 72 12 [6,1,11,8,4,9,10,0,3,2] [] [] t176695 = true := by
  decide +kernel
def t176694 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t176694_ok : checkTreeNode 11 72 12 [6,1,0,8,4,9,10,0,3,2] [11] [] t176694 = true := by
  decide +kernel
def t176693 : CertTree := (.branch false t202891 [(3,t202892),(5,t202893)])
theorem t176693_ok : checkTreeNode 11 72 12 [6,1,8,0,4,0,10,11,3,2] [] [] t176693 = true := by
  dsimp only [t176693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202891_ok,t202892_ok,t202893_ok]
  decide +kernel
def t176692 : CertTree := (.conflictDup 0 3 4 6)
theorem t176692_ok : checkTreeNode 11 72 12 [6,1,8,0,4,11,10,0,3,2] [] [] t176692 = true := by
  decide +kernel
def t176691 : CertTree := (.conflictDup 0 3 3 5)
theorem t176691_ok : checkTreeNode 11 72 12 [6,1,8,11,4,0,10,0,3,2] [] [] t176691 = true := by
  decide +kernel
def t176690 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t176690_ok : checkTreeNode 11 72 12 [6,1,8,0,4,0,10,0,3,2] [11] [] t176690 = true := by
  decide +kernel
def t176689 : CertTree := (.conflictDup 4 6 7 9)
theorem t176689_ok : checkTreeNode 11 72 12 [6,1,8,0,4,10,0,11,3,2] [] [] t176689 = true := by
  decide +kernel
def t176688 : CertTree := (.branch false t202888 [(3,t202889),(7,t202890)])
theorem t176688_ok : checkTreeNode 11 72 12 [6,1,8,0,4,10,11,0,3,2] [] [] t176688 = true := by
  dsimp only [t176688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202888_ok,t202889_ok,t202890_ok]
  decide +kernel
def t176687 : CertTree := (.conflictDup 0 3 3 5)
theorem t176687_ok : checkTreeNode 11 72 12 [6,1,8,11,4,10,0,0,3,2] [] [] t176687 = true := by
  decide +kernel
def t176686 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t176686_ok : checkTreeNode 11 72 12 [6,1,8,0,4,10,0,0,3,2] [11] [] t176686 = true := by
  decide +kernel
def t176685 : CertTree := (.conflictDup 3 5 7 9)
theorem t176685_ok : checkTreeNode 11 72 12 [6,1,8,10,4,0,0,11,3,2] [] [] t176685 = true := by
  decide +kernel
def t176684 : CertTree := (.branch false t202885 [(5,t202886),(7,t202887)])
theorem t176684_ok : checkTreeNode 11 72 12 [6,1,8,10,4,0,11,0,3,2] [] [] t176684 = true := by
  dsimp only [t176684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202885_ok,t202886_ok,t202887_ok]
  decide +kernel
def t176683 : CertTree := (.conflictDup 0 3 4 6)
theorem t176683_ok : checkTreeNode 11 72 12 [6,1,8,10,4,11,0,0,3,2] [] [] t176683 = true := by
  decide +kernel
def t176682 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t176682_ok : checkTreeNode 11 72 12 [6,1,8,10,4,0,0,0,3,2] [11] [] t176682 = true := by
  decide +kernel
def t142355 : CertTree := (.branch false t176759 [(2,t176760),(5,t176761),(7,t176762)])
theorem t142355_ok : checkTreeNode 11 72 11 [8,1,0,6,4,0,7,0,3,2] [] [] t142355 = true := by
  dsimp only [t142355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176759_ok,t176760_ok,t176761_ok,t176762_ok]
  decide +kernel
def t142354 : CertTree := (.advance 4 6 t176758)
theorem t142354_ok : checkTreeNode 11 72 11 [8,1,0,6,4,7,0,0,3,2] [] [] t142354 = true := by
  dsimp only [t142354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176758_ok]
  decide +kernel
def t142353 : CertTree := (.branch false t176754 [(2,t176755),(5,t176756),(6,t176757)])
theorem t142353_ok : checkTreeNode 11 72 11 [7,1,0,6,4,0,0,9,3,2] [] [] t142353 = true := by
  dsimp only [t142353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176754_ok,t176755_ok,t176756_ok,t176757_ok]
  decide +kernel
def t142352 : CertTree := (.branch false t176750 [(2,t176751),(5,t176752),(7,t176753)])
theorem t142352_ok : checkTreeNode 11 72 11 [7,1,0,6,4,0,9,0,3,2] [] [] t142352 = true := by
  dsimp only [t142352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176750_ok,t176751_ok,t176752_ok,t176753_ok]
  decide +kernel
def t142351 : CertTree := (.branch false t176746 [(2,t176747),(6,t176748),(7,t176749)])
theorem t142351_ok : checkTreeNode 11 72 11 [7,1,0,6,4,9,0,0,3,2] [] [] t142351 = true := by
  dsimp only [t142351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176746_ok,t176747_ok,t176748_ok,t176749_ok]
  decide +kernel
def t142350 : CertTree := (.conflictDup 4 6 7 9)
theorem t142350_ok : checkTreeNode 11 72 11 [0,1,6,0,4,9,8,10,3,2] [] [] t142350 = true := by
  decide +kernel
def t142349 : CertTree := (.conflictDup 1 4 5 7)
theorem t142349_ok : checkTreeNode 11 72 11 [0,1,6,10,4,9,8,0,3,2] [] [] t142349 = true := by
  decide +kernel
def t142348 : CertTree := (.conflictDup 0 3 5 7)
theorem t142348_ok : checkTreeNode 11 72 11 [10,1,6,0,4,9,8,0,3,2] [] [] t142348 = true := by
  decide +kernel
def t142347 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f18830a410b),(2,p 0x15290710830d1483084109),(2,p 0x29080a4207),(1,p 0x84205),(9,p 0x3)] [])
theorem t142347_ok : checkTreeNode 11 72 11 [0,1,6,0,4,9,8,0,3,2] [10] [] t142347 = true := by
  decide +kernel
def t142346 : CertTree := (.branch false t176742 [(3,t176743),(5,t176744),(7,t176745)])
theorem t142346_ok : checkTreeNode 11 72 11 [9,1,6,0,4,0,8,0,3,2] [] [] t142346 = true := by
  dsimp only [t142346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176742_ok,t176743_ok,t176744_ok,t176745_ok]
  decide +kernel
def t142345 : CertTree := (.dual 10000 [(294,p 0xb14830a4109),(1471,p 0xb1083084107),(588,p 0x91083084107),(294,p 0x84207),(882,p 0x5)] [])
theorem t142345_ok : checkTreeNode 11 72 11 [0,1,6,0,4,8,9,10,3,2] [] [] t142345 = true := by
  decide +kernel
def t142344 : CertTree := (.conflictDup 1 4 5 7)
theorem t142344_ok : checkTreeNode 11 72 11 [0,1,6,10,4,8,9,0,3,2] [] [] t142344 = true := by
  decide +kernel
def t142343 : CertTree := (.conflictDup 0 3 5 7)
theorem t142343_ok : checkTreeNode 11 72 11 [10,1,6,0,4,8,9,0,3,2] [] [] t142343 = true := by
  decide +kernel
def t142342 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f18830a410b),(2,p 0x15290710830d1483084109),(2,p 0x29080a4207),(1,p 0x84205),(9,p 0x3)] [])
theorem t142342_ok : checkTreeNode 11 72 11 [0,1,6,0,4,8,9,0,3,2] [10] [] t142342 = true := by
  decide +kernel
def t142341 : CertTree := (.branch false t176738 [(3,t176739),(6,t176740),(7,t176741)])
theorem t142341_ok : checkTreeNode 11 72 11 [9,1,6,0,4,8,0,0,3,2] [] [] t142341 = true := by
  dsimp only [t142341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176738_ok,t176739_ok,t176740_ok,t176741_ok]
  decide +kernel
def t142340 : CertTree := (.conflictDup 0 3 7 10)
theorem t142340_ok : checkTreeNode 11 72 11 [8,1,6,0,4,0,0,10,3,2] [] [] t142340 = true := by
  decide +kernel
def t142339 : CertTree := (.branch false t176734 [(3,t176735),(5,t176736),(7,t176737)])
theorem t142339_ok : checkTreeNode 11 72 11 [8,1,6,0,4,0,10,0,3,2] [] [] t142339 = true := by
  dsimp only [t142339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176734_ok,t176735_ok,t176736_ok,t176737_ok]
  decide +kernel
def t142338 : CertTree := (.branch false t176730 [(3,t176731),(6,t176732),(7,t176733)])
theorem t142338_ok : checkTreeNode 11 72 11 [8,1,6,0,4,10,0,0,3,2] [] [] t142338 = true := by
  dsimp only [t142338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176730_ok,t176731_ok,t176732_ok,t176733_ok]
  decide +kernel
def t142337 : CertTree := (.dual 10000 [(3333,p 0x2a79a318a),(3334,p 0x1e318c)] [])
theorem t142337_ok : checkTreeNode 11 72 11 [8,1,6,10,4,0,0,0,3,2] [] [] t142337 = true := by
  decide +kernel
def t142336 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t142336_ok : checkTreeNode 11 72 11 [8,1,6,0,4,0,0,0,3,2] [10] [] t142336 = true := by
  decide +kernel
def t142335 : CertTree := (.advance 7 9 t176729)
theorem t142335_ok : checkTreeNode 11 72 11 [6,1,0,0,4,10,9,8,3,2] [] [] t142335 = true := by
  dsimp only [t142335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176729_ok]
  decide +kernel
def t142334 : CertTree := (.advance 7 9 t176728)
theorem t142334_ok : checkTreeNode 11 72 11 [6,1,0,10,4,0,9,8,3,2] [] [] t142334 = true := by
  dsimp only [t142334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176728_ok]
  decide +kernel
def t142333 : CertTree := (.conflictDup 1 3 7 9)
theorem t142333_ok : checkTreeNode 11 72 11 [6,1,10,0,4,0,9,8,3,2] [] [] t142333 = true := by
  decide +kernel
def t142332 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t142332_ok : checkTreeNode 11 72 11 [6,1,0,0,4,0,9,8,3,2] [10] [] t142332 = true := by
  decide +kernel
def t142331 : CertTree := (.conflictDup 4 6 7 10)
theorem t142331_ok : checkTreeNode 11 72 11 [6,1,0,0,4,10,8,9,3,2] [] [] t142331 = true := by
  decide +kernel
def t142330 : CertTree := (.conflictDup 3 5 7 10)
theorem t142330_ok : checkTreeNode 11 72 11 [6,1,0,10,4,0,8,9,3,2] [] [] t142330 = true := by
  decide +kernel
def t142329 : CertTree := (.conflictDup 0 3 6 8)
theorem t142329_ok : checkTreeNode 11 72 11 [6,1,10,0,4,0,8,9,3,2] [] [] t142329 = true := by
  decide +kernel
def t142328 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t142328_ok : checkTreeNode 11 72 11 [6,1,0,0,4,0,8,9,3,2] [10] [] t142328 = true := by
  decide +kernel
def t142327 : CertTree := (.conflictDup 4 6 7 9)
theorem t142327_ok : checkTreeNode 11 72 11 [6,1,0,0,4,9,8,10,3,2] [] [] t142327 = true := by
  decide +kernel
def t142326 : CertTree := (.branch false t176725 [(2,t176726),(7,t176727)])
theorem t142326_ok : checkTreeNode 11 72 11 [6,1,0,10,4,9,8,0,3,2] [] [] t142326 = true := by
  dsimp only [t142326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176725_ok,t176726_ok,t176727_ok]
  decide +kernel
def t142325 : CertTree := (.conflictDup 0 3 5 7)
theorem t142325_ok : checkTreeNode 11 72 11 [6,1,10,0,4,9,8,0,3,2] [] [] t142325 = true := by
  decide +kernel
def t142324 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t142324_ok : checkTreeNode 11 72 11 [6,1,0,0,4,9,8,0,3,2] [10] [] t142324 = true := by
  decide +kernel
def t142323 : CertTree := (.conflictDup 3 5 7 9)
theorem t142323_ok : checkTreeNode 11 72 11 [6,1,0,9,4,0,8,10,3,2] [] [] t142323 = true := by
  decide +kernel
def t142322 : CertTree := (.branch false t176722 [(2,t176723),(7,t176724)])
theorem t142322_ok : checkTreeNode 11 72 11 [6,1,0,9,4,10,8,0,3,2] [] [] t142322 = true := by
  dsimp only [t142322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176722_ok,t176723_ok,t176724_ok]
  decide +kernel
def t142321 : CertTree := (.advance 1 3 t176721)
theorem t142321_ok : checkTreeNode 11 72 11 [6,1,10,9,4,0,8,0,3,2] [] [] t142321 = true := by
  dsimp only [t142321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176721_ok]
  decide +kernel
def t142320 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t142320_ok : checkTreeNode 11 72 11 [6,1,0,9,4,0,8,0,3,2] [10] [] t142320 = true := by
  decide +kernel
def t142319 : CertTree := (.branch false t176717 [(3,t176718),(5,t176719),(7,t176720)])
theorem t142319_ok : checkTreeNode 11 72 11 [6,1,9,0,4,0,8,0,3,2] [] [] t142319 = true := by
  dsimp only [t142319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176717_ok,t176718_ok,t176719_ok,t176720_ok]
  decide +kernel
def t142318 : CertTree := (.branch false t176714 [(2,t176715),(3,t176716)])
theorem t142318_ok : checkTreeNode 11 72 11 [6,1,0,0,4,8,9,10,3,2] [] [] t142318 = true := by
  dsimp only [t142318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176714_ok,t176715_ok,t176716_ok]
  decide +kernel
def t142317 : CertTree := (.branch false t176711 [(2,t176712),(7,t176713)])
theorem t142317_ok : checkTreeNode 11 72 11 [6,1,0,10,4,8,9,0,3,2] [] [] t142317 = true := by
  dsimp only [t142317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176711_ok,t176712_ok,t176713_ok]
  decide +kernel
def t142316 : CertTree := (.conflictDup 0 3 5 7)
theorem t142316_ok : checkTreeNode 11 72 11 [6,1,10,0,4,8,9,0,3,2] [] [] t142316 = true := by
  decide +kernel
def t142315 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t142315_ok : checkTreeNode 11 72 11 [6,1,0,0,4,8,9,0,3,2] [10] [] t142315 = true := by
  decide +kernel
def t142314 : CertTree := (.conflictDup 3 5 7 9)
theorem t142314_ok : checkTreeNode 11 72 11 [6,1,0,9,4,8,0,10,3,2] [] [] t142314 = true := by
  decide +kernel
def t142313 : CertTree := (.branch false t176708 [(2,t176709),(7,t176710)])
theorem t142313_ok : checkTreeNode 11 72 11 [6,1,0,9,4,8,10,0,3,2] [] [] t142313 = true := by
  dsimp only [t142313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176708_ok,t176709_ok,t176710_ok]
  decide +kernel
def t142312 : CertTree := (.dual 2 [(2,p 0x2239ce)] [])
theorem t142312_ok : checkTreeNode 11 72 11 [6,1,10,9,4,8,0,0,3,2] [] [] t142312 = true := by
  decide +kernel
def t142311 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t142311_ok : checkTreeNode 11 72 11 [6,1,0,9,4,8,0,0,3,2] [10] [] t142311 = true := by
  decide +kernel
def t142310 : CertTree := (.branch false t176704 [(3,t176705),(6,t176706),(7,t176707)])
theorem t142310_ok : checkTreeNode 11 72 11 [6,1,9,0,4,8,0,0,3,2] [] [] t142310 = true := by
  dsimp only [t142310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176704_ok,t176705_ok,t176706_ok,t176707_ok]
  decide +kernel
def t142309 : CertTree := (.branch false t176701 [(2,t176702),(5,t176703)])
theorem t142309_ok : checkTreeNode 11 72 11 [6,1,0,8,4,0,9,10,3,2] [] [] t142309 = true := by
  dsimp only [t142309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176701_ok,t176702_ok,t176703_ok]
  decide +kernel
def t142308 : CertTree := (.branch false t176698 [(2,t176699),(7,t176700)])
theorem t142308_ok : checkTreeNode 11 72 11 [6,1,0,8,4,10,9,0,3,2] [] [] t142308 = true := by
  dsimp only [t142308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176698_ok,t176699_ok,t176700_ok]
  decide +kernel
def t142307 : CertTree := (.advance 1 3 t176697)
theorem t142307_ok : checkTreeNode 11 72 11 [6,1,10,8,4,0,9,0,3,2] [] [] t142307 = true := by
  dsimp only [t142307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176697_ok]
  decide +kernel
def t142306 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t142306_ok : checkTreeNode 11 72 11 [6,1,0,8,4,0,9,0,3,2] [10] [] t142306 = true := by
  decide +kernel
def t142305 : CertTree := (.conflictDup 4 6 7 9)
theorem t142305_ok : checkTreeNode 11 72 11 [6,1,0,8,4,9,0,10,3,2] [] [] t142305 = true := by
  decide +kernel
def t142304 : CertTree := (.branch false t176694 [(2,t176695),(7,t176696)])
theorem t142304_ok : checkTreeNode 11 72 11 [6,1,0,8,4,9,10,0,3,2] [] [] t142304 = true := by
  dsimp only [t142304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176694_ok,t176695_ok,t176696_ok]
  decide +kernel
def t142303 : CertTree := (.dual 5 [(1,p 0x1544739839ca),(1,p 0x2239ce)] [])
theorem t142303_ok : checkTreeNode 11 72 11 [6,1,10,8,4,9,0,0,3,2] [] [] t142303 = true := by
  decide +kernel
def t142302 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t142302_ok : checkTreeNode 11 72 11 [6,1,0,8,4,9,0,0,3,2] [10] [] t142302 = true := by
  decide +kernel
def t142301 : CertTree := (.conflictDup 0 3 7 10)
theorem t142301_ok : checkTreeNode 11 72 11 [6,1,8,0,4,0,0,10,3,2] [] [] t142301 = true := by
  decide +kernel
def t142300 : CertTree := (.branch false t176690 [(3,t176691),(5,t176692),(7,t176693)])
theorem t142300_ok : checkTreeNode 11 72 11 [6,1,8,0,4,0,10,0,3,2] [] [] t142300 = true := by
  dsimp only [t142300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176690_ok,t176691_ok,t176692_ok,t176693_ok]
  decide +kernel
def t142299 : CertTree := (.branch false t176686 [(3,t176687),(6,t176688),(7,t176689)])
theorem t142299_ok : checkTreeNode 11 72 11 [6,1,8,0,4,10,0,0,3,2] [] [] t142299 = true := by
  dsimp only [t142299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176686_ok,t176687_ok,t176688_ok,t176689_ok]
  decide +kernel
def t142298 : CertTree := (.branch false t176682 [(5,t176683),(6,t176684),(7,t176685)])
theorem t142298_ok : checkTreeNode 11 72 11 [6,1,8,10,4,0,0,0,3,2] [] [] t142298 = true := by
  dsimp only [t142298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176682_ok,t176683_ok,t176684_ok,t176685_ok]
  decide +kernel
def t142297 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t142297_ok : checkTreeNode 11 72 11 [6,1,8,0,4,0,0,0,3,2] [10] [] t142297 = true := by
  decide +kernel
def t102905 : CertTree := (.advance 3 5 t142355)
theorem t102905_ok : checkTreeNode 11 72 10 [8,1,0,6,4,0,7,0,3,2] [] [] t102905 = true := by
  dsimp only [t102905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142355_ok]
  decide +kernel
def t102904 : CertTree := (.advance 3 5 t142354)
theorem t102904_ok : checkTreeNode 11 72 10 [8,1,0,6,4,7,0,0,3,2] [] [] t102904 = true := by
  dsimp only [t102904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142354_ok]
  decide +kernel
def t102903 : CertTree := (.advance 3 5 t142353)
theorem t102903_ok : checkTreeNode 11 72 10 [7,1,0,6,4,0,0,9,3,2] [] [] t102903 = true := by
  dsimp only [t102903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142353_ok]
  decide +kernel
def t102902 : CertTree := (.advance 3 5 t142352)
theorem t102902_ok : checkTreeNode 11 72 10 [7,1,0,6,4,0,9,0,3,2] [] [] t102902 = true := by
  dsimp only [t102902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142352_ok]
  decide +kernel
def t102901 : CertTree := (.advance 3 5 t142351)
theorem t102901_ok : checkTreeNode 11 72 10 [7,1,0,6,4,9,0,0,3,2] [] [] t102901 = true := by
  dsimp only [t102901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142351_ok]
  decide +kernel
def t102900 : CertTree := (.conflictDup 1 3 3 5)
theorem t102900_ok : checkTreeNode 11 72 10 [7,1,9,6,4,0,0,0,3,2] [] [] t102900 = true := by
  decide +kernel
def t102899 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t102899_ok : checkTreeNode 11 72 10 [7,1,0,6,4,0,0,0,3,2] [9] [] t102899 = true := by
  decide +kernel
def t102898 : CertTree := (.dual 10000 [(294,p 0x78e628b14830a4109),(1471,p 0x78e628b1083084107),(588,p 0x78c62891083084107),(294,p 0x18c6084207),(882,p 0xc6305)] [])
theorem t102898_ok : checkTreeNode 11 72 10 [0,1,6,0,4,0,8,9,3,2] [] [] t102898 = true := by
  decide +kernel
def t102897 : CertTree := (.branch false t142347 [(0,t142348),(3,t142349),(7,t142350)])
theorem t102897_ok : checkTreeNode 11 72 10 [0,1,6,0,4,9,8,0,3,2] [] [] t102897 = true := by
  dsimp only [t102897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142347_ok,t142348_ok,t142349_ok,t142350_ok]
  decide +kernel
def t102896 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t102896_ok : checkTreeNode 11 72 10 [0,1,6,9,4,0,8,0,3,2] [] [] t102896 = true := by
  decide +kernel
def t102895 : CertTree := (.advance 0 2 t142346)
theorem t102895_ok : checkTreeNode 11 72 10 [9,1,6,0,4,0,8,0,3,2] [] [] t102895 = true := by
  dsimp only [t102895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142346_ok]
  decide +kernel
def t102894 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t102894_ok : checkTreeNode 11 72 10 [0,1,6,0,4,0,8,0,3,2] [9] [] t102894 = true := by
  decide +kernel
def t102893 : CertTree := (.conflictDup 4 6 7 9)
theorem t102893_ok : checkTreeNode 11 72 10 [0,1,6,0,4,8,0,9,3,2] [] [] t102893 = true := by
  decide +kernel
def t102892 : CertTree := (.branch false t142342 [(0,t142343),(3,t142344),(7,t142345)])
theorem t102892_ok : checkTreeNode 11 72 10 [0,1,6,0,4,8,9,0,3,2] [] [] t102892 = true := by
  dsimp only [t102892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142342_ok,t142343_ok,t142344_ok,t142345_ok]
  decide +kernel
def t102891 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t102891_ok : checkTreeNode 11 72 10 [0,1,6,9,4,8,0,0,3,2] [] [] t102891 = true := by
  decide +kernel
def t102890 : CertTree := (.advance 0 2 t142341)
theorem t102890_ok : checkTreeNode 11 72 10 [9,1,6,0,4,8,0,0,3,2] [] [] t102890 = true := by
  dsimp only [t102890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142341_ok]
  decide +kernel
def t102889 : CertTree := (.dual 30 [(1,p 0x55528e610728f18830a410b),(2,p 0x55520e60e728d1483084109),(2,p 0x54f1ce60a4207),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t102889_ok : checkTreeNode 11 72 10 [0,1,6,0,4,8,0,0,3,2] [9] [] t102889 = true := by
  decide +kernel
def t102888 : CertTree := (.branch false t142336 [(3,t142337),(5,t142338),(6,t142339),(7,t142340)])
theorem t102888_ok : checkTreeNode 11 72 10 [8,1,6,0,4,0,0,0,3,2] [] [] t102888 = true := by
  dsimp only [t102888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142336_ok,t142337_ok,t142338_ok,t142339_ok,t142340_ok]
  decide +kernel
def t102887 : CertTree := (.branch false t142332 [(2,t142333),(3,t142334),(5,t142335)])
theorem t102887_ok : checkTreeNode 11 72 10 [6,1,0,0,4,0,9,8,3,2] [] [] t102887 = true := by
  dsimp only [t102887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142332_ok,t142333_ok,t142334_ok,t142335_ok]
  decide +kernel
def t102886 : CertTree := (.conflictDup 4 6 7 10)
theorem t102886_ok : checkTreeNode 11 72 10 [6,1,0,0,4,9,0,8,3,2] [] [] t102886 = true := by
  decide +kernel
def t102885 : CertTree := (.conflictDup 3 5 7 10)
theorem t102885_ok : checkTreeNode 11 72 10 [6,1,0,9,4,0,0,8,3,2] [] [] t102885 = true := by
  decide +kernel
def t102884 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t102884_ok : checkTreeNode 11 72 10 [6,1,9,0,4,0,0,8,3,2] [] [] t102884 = true := by
  decide +kernel
def t102883 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t102883_ok : checkTreeNode 11 72 10 [6,1,0,0,4,0,0,8,3,2] [9] [] t102883 = true := by
  decide +kernel
def t102882 : CertTree := (.branch false t142328 [(2,t142329),(3,t142330),(5,t142331)])
theorem t102882_ok : checkTreeNode 11 72 10 [6,1,0,0,4,0,8,9,3,2] [] [] t102882 = true := by
  dsimp only [t102882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142328_ok,t142329_ok,t142330_ok,t142331_ok]
  decide +kernel
def t102881 : CertTree := (.branch false t142324 [(2,t142325),(3,t142326),(7,t142327)])
theorem t102881_ok : checkTreeNode 11 72 10 [6,1,0,0,4,9,8,0,3,2] [] [] t102881 = true := by
  dsimp only [t102881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142324_ok,t142325_ok,t142326_ok,t142327_ok]
  decide +kernel
def t102880 : CertTree := (.branch false t142320 [(2,t142321),(5,t142322),(7,t142323)])
theorem t102880_ok : checkTreeNode 11 72 10 [6,1,0,9,4,0,8,0,3,2] [] [] t102880 = true := by
  dsimp only [t102880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142320_ok,t142321_ok,t142322_ok,t142323_ok]
  decide +kernel
def t102879 : CertTree := (.advance 1 3 t142319)
theorem t102879_ok : checkTreeNode 11 72 10 [6,1,9,0,4,0,8,0,3,2] [] [] t102879 = true := by
  dsimp only [t102879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142319_ok]
  decide +kernel
def t102878 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t102878_ok : checkTreeNode 11 72 10 [6,1,0,0,4,0,8,0,3,2] [9] [] t102878 = true := by
  decide +kernel
def t102877 : CertTree := (.conflictDup 4 6 7 9)
theorem t102877_ok : checkTreeNode 11 72 10 [6,1,0,0,4,8,0,9,3,2] [] [] t102877 = true := by
  decide +kernel
def t102876 : CertTree := (.branch false t142315 [(2,t142316),(3,t142317),(7,t142318)])
theorem t102876_ok : checkTreeNode 11 72 10 [6,1,0,0,4,8,9,0,3,2] [] [] t102876 = true := by
  dsimp only [t102876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142315_ok,t142316_ok,t142317_ok,t142318_ok]
  decide +kernel
def t102875 : CertTree := (.branch false t142311 [(2,t142312),(6,t142313),(7,t142314)])
theorem t102875_ok : checkTreeNode 11 72 10 [6,1,0,9,4,8,0,0,3,2] [] [] t102875 = true := by
  dsimp only [t102875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142311_ok,t142312_ok,t142313_ok,t142314_ok]
  decide +kernel
def t102874 : CertTree := (.advance 1 3 t142310)
theorem t102874_ok : checkTreeNode 11 72 10 [6,1,9,0,4,8,0,0,3,2] [] [] t102874 = true := by
  dsimp only [t102874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142310_ok]
  decide +kernel
def t102873 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t102873_ok : checkTreeNode 11 72 10 [6,1,0,0,4,8,0,0,3,2] [9] [] t102873 = true := by
  decide +kernel
def t102872 : CertTree := (.conflictDup 3 5 7 9)
theorem t102872_ok : checkTreeNode 11 72 10 [6,1,0,8,4,0,0,9,3,2] [] [] t102872 = true := by
  decide +kernel
def t102871 : CertTree := (.branch false t142306 [(2,t142307),(5,t142308),(7,t142309)])
theorem t102871_ok : checkTreeNode 11 72 10 [6,1,0,8,4,0,9,0,3,2] [] [] t102871 = true := by
  dsimp only [t102871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142306_ok,t142307_ok,t142308_ok,t142309_ok]
  decide +kernel
def t102870 : CertTree := (.branch false t142302 [(2,t142303),(6,t142304),(7,t142305)])
theorem t102870_ok : checkTreeNode 11 72 10 [6,1,0,8,4,9,0,0,3,2] [] [] t102870 = true := by
  dsimp only [t102870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142302_ok,t142303_ok,t142304_ok,t142305_ok]
  decide +kernel
def t102869 : CertTree := (.dual 10000 [(3333,p 0x2a79a318a),(3334,p 0x1e318c),(3333,p 0x39ce)] [])
theorem t102869_ok : checkTreeNode 11 72 10 [6,1,9,8,4,0,0,0,3,2] [] [] t102869 = true := by
  decide +kernel
def t102868 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t102868_ok : checkTreeNode 11 72 10 [6,1,0,8,4,0,0,0,3,2] [9] [] t102868 = true := by
  decide +kernel
def t102867 : CertTree := (.branch false t142297 [(3,t142298),(5,t142299),(6,t142300),(7,t142301)])
theorem t102867_ok : checkTreeNode 11 72 10 [6,1,8,0,4,0,0,0,3,2] [] [] t102867 = true := by
  dsimp only [t102867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142297_ok,t142298_ok,t142299_ok,t142300_ok,t142301_ok]
  decide +kernel
def t63675 : CertTree := (.dual 9 [(1,p 0x88e628631058a3107),(1,p 0x3c63143863105),(2,p 0x5)] [])
theorem t63675_ok : checkTreeNode 11 72 9 [0,1,0,6,4,0,7,8,3,2] [] [] t63675 = true := by
  decide +kernel
def t63674 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t63674_ok : checkTreeNode 11 72 9 [0,1,0,6,4,8,7,0,3,2] [] [] t63674 = true := by
  decide +kernel
def t63673 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63673_ok : checkTreeNode 11 72 9 [0,1,8,6,4,0,7,0,3,2] [] [] t63673 = true := by
  decide +kernel
def t63672 : CertTree := (.advance 0 2 t102905)
theorem t63672_ok : checkTreeNode 11 72 9 [8,1,0,6,4,0,7,0,3,2] [] [] t63672 = true := by
  dsimp only [t63672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102905_ok]
  decide +kernel
def t63671 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63671_ok : checkTreeNode 11 72 9 [0,1,0,6,4,0,7,0,3,2] [8] [] t63671 = true := by
  decide +kernel
def t63670 : CertTree := (.conflictDup 4 6 7 9)
theorem t63670_ok : checkTreeNode 11 72 9 [0,1,0,6,4,7,0,8,3,2] [] [] t63670 = true := by
  decide +kernel
def t63669 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941078e310d),(2857,p 0x5)] [])
theorem t63669_ok : checkTreeNode 11 72 9 [0,1,0,6,4,7,8,0,3,2] [] [] t63669 = true := by
  decide +kernel
def t63668 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t63668_ok : checkTreeNode 11 72 9 [0,1,8,6,4,7,0,0,3,2] [] [] t63668 = true := by
  decide +kernel
def t63667 : CertTree := (.advance 0 2 t102904)
theorem t63667_ok : checkTreeNode 11 72 9 [8,1,0,6,4,7,0,0,3,2] [] [] t63667 = true := by
  dsimp only [t63667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102904_ok]
  decide +kernel
def t63666 : CertTree := (.dual 30 [(1,p 0x55528e610728739068a310b),(2,p 0x2aa9073073945883109),(2,p 0x153c73983863107),(1,p 0xe7385),(9,p 0x3)] [])
theorem t63666_ok : checkTreeNode 11 72 9 [0,1,0,6,4,7,0,0,3,2] [8] [] t63666 = true := by
  decide +kernel
def t63665 : CertTree := (.branch false t102899 [(2,t102900),(5,t102901),(6,t102902),(7,t102903)])
theorem t63665_ok : checkTreeNode 11 72 9 [7,1,0,6,4,0,0,0,3,2] [] [] t63665 = true := by
  dsimp only [t63665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102899_ok,t102900_ok,t102901_ok,t102902_ok,t102903_ok]
  decide +kernel
def t63664 : CertTree := (.dual 11 [(1,p 0x2a78e628d14830a4107),(2,p 0x3cd18c5084205),(2,p 0xf18c6084205)] [])
theorem t63664_ok : checkTreeNode 11 72 9 [0,1,6,0,4,0,0,8,3,2] [] [] t63664 = true := by
  decide +kernel
def t63663 : CertTree := (.branch false t102894 [(0,t102895),(3,t102896),(5,t102897),(7,t102898)])
theorem t63663_ok : checkTreeNode 11 72 9 [0,1,6,0,4,0,8,0,3,2] [] [] t63663 = true := by
  dsimp only [t63663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102894_ok,t102895_ok,t102896_ok,t102897_ok,t102898_ok]
  decide +kernel
def t63662 : CertTree := (.branch false t102889 [(0,t102890),(3,t102891),(6,t102892),(7,t102893)])
theorem t63662_ok : checkTreeNode 11 72 9 [0,1,6,0,4,8,0,0,3,2] [] [] t63662 = true := by
  dsimp only [t63662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102889_ok,t102890_ok,t102891_ok,t102892_ok,t102893_ok]
  decide +kernel
def t63661 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t63661_ok : checkTreeNode 11 72 9 [0,1,6,8,4,0,0,0,3,2] [] [] t63661 = true := by
  decide +kernel
def t63660 : CertTree := (.advance 0 2 t102888)
theorem t63660_ok : checkTreeNode 11 72 9 [8,1,6,0,4,0,0,0,3,2] [] [] t63660 = true := by
  dsimp only [t63660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102888_ok]
  decide +kernel
def t63659 : CertTree := (.dual 30 [(1,p 0xaaaa90628f18830a410b),(2,p 0xaaa88e628d1483084109),(2,p 0x153cf18c50a4207),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t63659_ok : checkTreeNode 11 72 9 [0,1,6,0,4,0,0,0,3,2] [8] [] t63659 = true := by
  decide +kernel
def t63658 : CertTree := (.branch false t102883 [(2,t102884),(3,t102885),(5,t102886),(6,t102887)])
theorem t63658_ok : checkTreeNode 11 72 9 [6,1,0,0,4,0,0,8,3,2] [] [] t63658 = true := by
  dsimp only [t63658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102883_ok,t102884_ok,t102885_ok,t102886_ok,t102887_ok]
  decide +kernel
def t63657 : CertTree := (.branch false t102878 [(2,t102879),(3,t102880),(5,t102881),(7,t102882)])
theorem t63657_ok : checkTreeNode 11 72 9 [6,1,0,0,4,0,8,0,3,2] [] [] t63657 = true := by
  dsimp only [t63657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102878_ok,t102879_ok,t102880_ok,t102881_ok,t102882_ok]
  decide +kernel
def t63656 : CertTree := (.branch false t102873 [(2,t102874),(3,t102875),(6,t102876),(7,t102877)])
theorem t63656_ok : checkTreeNode 11 72 9 [6,1,0,0,4,8,0,0,3,2] [] [] t63656 = true := by
  dsimp only [t63656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102873_ok,t102874_ok,t102875_ok,t102876_ok,t102877_ok]
  decide +kernel
def t63655 : CertTree := (.branch false t102868 [(2,t102869),(5,t102870),(6,t102871),(7,t102872)])
theorem t63655_ok : checkTreeNode 11 72 9 [6,1,0,8,4,0,0,0,3,2] [] [] t63655 = true := by
  dsimp only [t63655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102868_ok,t102869_ok,t102870_ok,t102871_ok,t102872_ok]
  decide +kernel
def t63654 : CertTree := (.advance 1 3 t102867)
theorem t63654_ok : checkTreeNode 11 72 9 [6,1,8,0,4,0,0,0,3,2] [] [] t63654 = true := by
  dsimp only [t63654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102867_ok]
  decide +kernel
def t63653 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t63653_ok : checkTreeNode 11 72 9 [6,1,0,0,4,0,0,0,3,2] [8] [] t63653 = true := by
  decide +kernel
def t32483 : CertTree := (.conflictDup 3 5 7 9)
theorem t32483_ok : checkTreeNode 11 72 8 [0,1,0,6,4,0,0,7,3,2] [] [] t32483 = true := by
  decide +kernel
def t32482 : CertTree := (.branch false t63671 [(0,t63672),(2,t63673),(5,t63674),(7,t63675)])
theorem t32482_ok : checkTreeNode 11 72 8 [0,1,0,6,4,0,7,0,3,2] [] [] t32482 = true := by
  dsimp only [t32482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63671_ok,t63672_ok,t63673_ok,t63674_ok,t63675_ok]
  decide +kernel
def t32481 : CertTree := (.branch false t63666 [(0,t63667),(2,t63668),(6,t63669),(7,t63670)])
theorem t32481_ok : checkTreeNode 11 72 8 [0,1,0,6,4,7,0,0,3,2] [] [] t32481 = true := by
  dsimp only [t32481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63666_ok,t63667_ok,t63668_ok,t63669_ok,t63670_ok]
  decide +kernel
def t32480 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t32480_ok : checkTreeNode 11 72 8 [0,1,7,6,4,0,0,0,3,2] [] [] t32480 = true := by
  decide +kernel
def t32479 : CertTree := (.advance 0 2 t63665)
theorem t32479_ok : checkTreeNode 11 72 8 [7,1,0,6,4,0,0,0,3,2] [] [] t32479 = true := by
  dsimp only [t32479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63665_ok]
  decide +kernel
def t32478 : CertTree := (.dual 30 [(1,p 0xaaaa90628731068a310b),(2,p 0xaaa88e62863105883109),(2,p 0x54f3c63143863107),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t32478_ok : checkTreeNode 11 72 8 [0,1,0,6,4,0,0,0,3,2] [7] [] t32478 = true := by
  decide +kernel
def t32477 : CertTree := (.branch false t63659 [(0,t63660),(3,t63661),(5,t63662),(6,t63663),(7,t63664)])
theorem t32477_ok : checkTreeNode 11 72 8 [0,1,6,0,4,0,0,0,3,2] [] [] t32477 = true := by
  dsimp only [t32477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63659_ok,t63660_ok,t63661_ok,t63662_ok,t63663_ok,t63664_ok]
  decide +kernel
def t32476 : CertTree := (.branch false t63653 [(2,t63654),(3,t63655),(5,t63656),(6,t63657),(7,t63658)])
theorem t32476_ok : checkTreeNode 11 72 8 [6,1,0,0,4,0,0,0,3,2] [] [] t32476 = true := by
  dsimp only [t32476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63653_ok,t63654_ok,t63655_ok,t63656_ok,t63657_ok,t63658_ok]
  decide +kernel
def t13782 : CertTree := (.branch false t32478 [(0,t32479),(2,t32480),(5,t32481),(6,t32482),(7,t32483)])
theorem t13782_ok : checkTreeNode 11 72 7 [0,1,0,6,4,0,0,0,3,2] [] [] t13782 = true := by
  dsimp only [t13782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32478_ok,t32479_ok,t32480_ok,t32481_ok,t32482_ok,t32483_ok]
  decide +kernel
def t13781 : CertTree := (.advance 1 3 t32477)
theorem t13781_ok : checkTreeNode 11 72 7 [0,1,6,0,4,0,0,0,3,2] [] [] t13781 = true := by
  dsimp only [t13781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32477_ok]
  decide +kernel
def t13780 : CertTree := (.advance 0 2 t32476)
theorem t13780_ok : checkTreeNode 11 72 7 [6,1,0,0,4,0,0,0,3,2] [] [] t13780 = true := by
  dsimp only [t13780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32476_ok]
  decide +kernel
end Pure11L72
