import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229521 : CertTree := (.conflictDup 2 5 6 10)
theorem t229521_ok : checkTreeNode 11 72 17 [3,1,10,9,12,5,16,7,6,2] [] [] t229521 = true := by
  decide +kernel
def t229520 : CertTree := (.dual 1 [] [])
theorem t229520_ok : checkTreeNode 11 72 17 [3,1,10,9,12,5,0,7,6,2] [16] [] t229520 = true := by
  decide +kernel
def t227783 : CertTree := (.branch false t229520 [(6,t229521)])
theorem t227783_ok : checkTreeNode 11 72 16 [3,1,10,9,12,5,0,7,6,2] [] [] t227783 = true := by
  dsimp only [t227783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229520_ok,t229521_ok]
  decide +kernel
def t227782 : CertTree := (.conflictDup 0 4 7 10)
theorem t227782_ok : checkTreeNode 11 72 16 [3,1,10,9,13,5,7,15,6,2] [] [] t227782 = true := by
  decide +kernel
def t227781 : CertTree := (.dual 1 [] [])
theorem t227781_ok : checkTreeNode 11 72 16 [3,1,10,9,13,5,7,0,6,2] [15] [] t227781 = true := by
  decide +kernel
def t227780 : CertTree := (.conflictDup 0 4 7 10)
theorem t227780_ok : checkTreeNode 11 72 16 [3,1,10,9,7,5,13,15,6,2] [] [] t227780 = true := by
  decide +kernel
def t227779 : CertTree := (.dual 1 [] [])
theorem t227779_ok : checkTreeNode 11 72 16 [3,1,10,9,7,5,13,0,6,2] [15] [] t227779 = true := by
  decide +kernel
def t224479 : CertTree := (.conflictDup 5 7 8 10)
theorem t224479_ok : checkTreeNode 11 72 15 [3,1,6,12,9,11,5,8,14,2] [] [] t224479 = true := by
  decide +kernel
def t224478 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t224478_ok : checkTreeNode 11 72 15 [3,1,6,12,9,11,5,8,0,2] [14] [] t224478 = true := by
  decide +kernel
def t224477 : CertTree := (.advance 7 10 t227783)
theorem t224477_ok : checkTreeNode 11 72 15 [3,1,10,9,12,5,0,7,6,2] [] [] t224477 = true := by
  dsimp only [t224477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227783_ok]
  decide +kernel
def t224476 : CertTree := (.branch false t227781 [(7,t227782)])
theorem t224476_ok : checkTreeNode 11 72 15 [3,1,10,9,13,5,7,0,6,2] [] [] t224476 = true := by
  dsimp only [t224476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227781_ok,t227782_ok]
  decide +kernel
def t224475 : CertTree := (.branch false t227779 [(7,t227780)])
theorem t224475_ok : checkTreeNode 11 72 15 [3,1,10,9,7,5,13,0,6,2] [] [] t224475 = true := by
  dsimp only [t224475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227779_ok,t227780_ok]
  decide +kernel
def t216912 : CertTree := (.branch false t224478 [(8,t224479)])
theorem t216912_ok : checkTreeNode 11 72 14 [3,1,6,12,9,11,5,8,0,2] [] [] t216912 = true := by
  dsimp only [t216912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224478_ok,t224479_ok]
  decide +kernel
def t216911 : CertTree := (.advance 0 3 t224477)
theorem t216911_ok : checkTreeNode 11 72 14 [3,1,10,9,12,5,0,7,6,2] [] [] t216911 = true := by
  dsimp only [t216911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224477_ok]
  decide +kernel
def t216910 : CertTree := (.conflictDup 4 7 7 10)
theorem t216910_ok : checkTreeNode 11 72 14 [3,1,0,10,9,5,7,13,6,2] [11] [] t216910 = true := by
  decide +kernel
def t216909 : CertTree := (.conflictDup 1 3 4 6)
theorem t216909_ok : checkTreeNode 11 72 14 [3,1,13,10,9,5,7,0,6,2] [11] [] t216909 = true := by
  decide +kernel
def t216908 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216908_ok : checkTreeNode 11 72 14 [3,1,0,10,9,5,7,0,6,2] [13,11] [] t216908 = true := by
  decide +kernel
def t216907 : CertTree := (.conflictDup 3 5 7 9)
theorem t216907_ok : checkTreeNode 11 72 14 [3,1,0,9,10,5,7,13,6,2] [11] [] t216907 = true := by
  decide +kernel
def t216906 : CertTree := (.conflictDup 2 4 4 7)
theorem t216906_ok : checkTreeNode 11 72 14 [3,1,13,9,10,5,7,0,6,2] [11] [] t216906 = true := by
  decide +kernel
def t216905 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216905_ok : checkTreeNode 11 72 14 [3,1,0,9,10,5,7,0,6,2] [13,11] [] t216905 = true := by
  decide +kernel
def t216904 : CertTree := (.conflictDup 2 4 7 9)
theorem t216904_ok : checkTreeNode 11 72 14 [3,1,10,9,0,5,7,13,6,2] [] [] t216904 = true := by
  decide +kernel
def t216903 : CertTree := (.advance 0 3 t224476)
theorem t216903_ok : checkTreeNode 11 72 14 [3,1,10,9,13,5,7,0,6,2] [] [] t216903 = true := by
  dsimp only [t216903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224476_ok]
  decide +kernel
def t216902 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216902_ok : checkTreeNode 11 72 14 [3,1,10,9,0,5,7,0,6,2] [13] [] t216902 = true := by
  decide +kernel
def t216901 : CertTree := (.conflictDup 3 5 6 8)
theorem t216901_ok : checkTreeNode 11 72 14 [3,1,0,9,11,5,7,13,6,2] [10] [] t216901 = true := by
  decide +kernel
def t216900 : CertTree := (.conflictDup 1 4 4 7)
theorem t216900_ok : checkTreeNode 11 72 14 [3,1,13,9,11,5,7,0,6,2] [10] [] t216900 = true := by
  decide +kernel
def t216899 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216899_ok : checkTreeNode 11 72 14 [3,1,0,9,11,5,7,0,6,2] [13,10] [] t216899 = true := by
  decide +kernel
def t216898 : CertTree := (.conflictDup 4 7 7 10)
theorem t216898_ok : checkTreeNode 11 72 14 [3,1,0,10,7,5,9,13,6,2] [11] [] t216898 = true := by
  decide +kernel
def t216897 : CertTree := (.conflictDup 1 3 5 7)
theorem t216897_ok : checkTreeNode 11 72 14 [3,1,13,10,7,5,9,0,6,2] [11] [] t216897 = true := by
  decide +kernel
def t216896 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216896_ok : checkTreeNode 11 72 14 [3,1,0,10,7,5,9,0,6,2] [13,11] [] t216896 = true := by
  decide +kernel
def t216895 : CertTree := (.conflictDup 3 6 7 10)
theorem t216895_ok : checkTreeNode 11 72 14 [3,1,0,9,7,5,10,13,6,2] [11] [] t216895 = true := by
  decide +kernel
def t216894 : CertTree := (.conflictDup 2 4 4 7)
theorem t216894_ok : checkTreeNode 11 72 14 [3,1,13,9,7,5,10,0,6,2] [11] [] t216894 = true := by
  decide +kernel
def t216893 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216893_ok : checkTreeNode 11 72 14 [3,1,0,9,7,5,10,0,6,2] [13,11] [] t216893 = true := by
  decide +kernel
def t216892 : CertTree := (.conflictDup 3 6 7 10)
theorem t216892_ok : checkTreeNode 11 72 14 [3,1,10,9,7,5,0,13,6,2] [] [] t216892 = true := by
  decide +kernel
def t216891 : CertTree := (.advance 0 3 t224475)
theorem t216891_ok : checkTreeNode 11 72 14 [3,1,10,9,7,5,13,0,6,2] [] [] t216891 = true := by
  dsimp only [t216891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224475_ok]
  decide +kernel
def t216890 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t216890_ok : checkTreeNode 11 72 14 [3,1,10,9,7,5,0,0,6,2] [13] [] t216890 = true := by
  decide +kernel
def t216889 : CertTree := (.conflictDup 2 4 7 10)
theorem t216889_ok : checkTreeNode 11 72 14 [3,1,13,7,10,5,9,12,6,2] [11] [] t216889 = true := by
  decide +kernel
def t216888 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216888_ok : checkTreeNode 11 72 14 [3,1,0,7,10,5,9,12,6,2] [13,11] [] t216888 = true := by
  decide +kernel
def t216887 : CertTree := (.conflictDup 2 4 7 10)
theorem t216887_ok : checkTreeNode 11 72 14 [3,1,13,7,9,5,10,12,6,2] [11] [] t216887 = true := by
  decide +kernel
def t216886 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216886_ok : checkTreeNode 11 72 14 [3,1,0,7,9,5,10,12,6,2] [13,11] [] t216886 = true := by
  decide +kernel
def t201358 : CertTree := (.conflictDup 4 6 7 9)
theorem t201358_ok : checkTreeNode 11 72 13 [3,1,6,0,9,11,5,8,12,2] [] [] t201358 = true := by
  decide +kernel
def t201357 : CertTree := (.advance 6 8 t216912)
theorem t201357_ok : checkTreeNode 11 72 13 [3,1,6,12,9,11,5,8,0,2] [] [] t201357 = true := by
  dsimp only [t201357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216912_ok]
  decide +kernel
def t201356 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t201356_ok : checkTreeNode 11 72 13 [3,1,6,0,9,11,5,8,0,2] [12] [] t201356 = true := by
  decide +kernel
def t201355 : CertTree := (.conflictDup 3 5 7 9)
theorem t201355_ok : checkTreeNode 11 72 13 [3,1,6,11,9,0,5,8,12,2] [] [] t201355 = true := by
  decide +kernel
def t201354 : CertTree := (.conflictDup 2 4 5 7)
theorem t201354_ok : checkTreeNode 11 72 13 [3,1,6,11,9,12,5,8,0,2] [] [] t201354 = true := by
  decide +kernel
def t201353 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t201353_ok : checkTreeNode 11 72 13 [3,1,6,11,9,0,5,8,0,2] [12] [] t201353 = true := by
  decide +kernel
def t201352 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t201352_ok : checkTreeNode 11 72 13 [3,1,6,0,9,8,5,11,12,2] [] [] t201352 = true := by
  decide +kernel
def t201351 : CertTree := (.conflictDup 0 4 4 7)
theorem t201351_ok : checkTreeNode 11 72 13 [3,1,6,12,9,8,5,11,0,2] [] [] t201351 = true := by
  decide +kernel
def t201350 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t201350_ok : checkTreeNode 11 72 13 [3,1,6,0,9,8,5,11,0,2] [12] [] t201350 = true := by
  decide +kernel
def t201349 : CertTree := (.conflictDup 6 8 8 10)
theorem t201349_ok : checkTreeNode 11 72 13 [3,1,6,0,8,11,5,9,12,2] [] [] t201349 = true := by
  decide +kernel
def t201348 : CertTree := (.conflictDup 1 4 4 6)
theorem t201348_ok : checkTreeNode 11 72 13 [3,1,6,12,8,11,5,9,0,2] [] [] t201348 = true := by
  decide +kernel
def t201347 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t201347_ok : checkTreeNode 11 72 13 [3,1,6,0,8,11,5,9,0,2] [12] [] t201347 = true := by
  decide +kernel
def t201346 : CertTree := (.conflictDup 6 8 8 10)
theorem t201346_ok : checkTreeNode 11 72 13 [3,1,6,11,8,0,5,9,12,2] [] [] t201346 = true := by
  decide +kernel
def t201345 : CertTree := (.conflictDup 1 5 5 8)
theorem t201345_ok : checkTreeNode 11 72 13 [3,1,6,11,8,12,5,9,0,2] [] [] t201345 = true := by
  decide +kernel
def t201344 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t201344_ok : checkTreeNode 11 72 13 [3,1,6,11,8,0,5,9,0,2] [12] [] t201344 = true := by
  decide +kernel
def t201343 : CertTree := (.conflictDup 5 7 8 10)
theorem t201343_ok : checkTreeNode 11 72 13 [3,1,6,0,8,9,5,11,12,2] [] [] t201343 = true := by
  decide +kernel
def t201342 : CertTree := (.conflictDup 0 4 4 7)
theorem t201342_ok : checkTreeNode 11 72 13 [3,1,6,12,8,9,5,11,0,2] [] [] t201342 = true := by
  decide +kernel
def t201341 : CertTree := (.dual 2 [(1,p 0x2929122106)] [])
theorem t201341_ok : checkTreeNode 11 72 13 [3,1,6,0,8,9,5,11,0,2] [12] [] t201341 = true := by
  decide +kernel
def t201340 : CertTree := (.conflictDup 2 4 6 8)
theorem t201340_ok : checkTreeNode 11 72 13 [3,1,10,9,0,5,12,7,6,2] [] [] t201340 = true := by
  decide +kernel
def t201339 : CertTree := (.advance 7 9 t216911)
theorem t201339_ok : checkTreeNode 11 72 13 [3,1,10,9,12,5,0,7,6,2] [] [] t201339 = true := by
  dsimp only [t201339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216911_ok]
  decide +kernel
def t201338 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t201338_ok : checkTreeNode 11 72 13 [3,1,10,9,0,5,0,7,6,2] [12] [] t201338 = true := by
  decide +kernel
def t201337 : CertTree := (.branch false t216908 [(2,t216909),(7,t216910)])
theorem t201337_ok : checkTreeNode 11 72 13 [3,1,0,10,9,5,7,0,6,2] [11] [] t201337 = true := by
  dsimp only [t201337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216908_ok,t216909_ok,t216910_ok]
  decide +kernel
def t201336 : CertTree := (.branch false t216905 [(2,t216906),(7,t216907)])
theorem t201336_ok : checkTreeNode 11 72 13 [3,1,0,9,10,5,7,0,6,2] [11] [] t201336 = true := by
  dsimp only [t201336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216905_ok,t216906_ok,t216907_ok]
  decide +kernel
def t201335 : CertTree := (.branch false t216902 [(4,t216903),(7,t216904)])
theorem t201335_ok : checkTreeNode 11 72 13 [3,1,10,9,0,5,7,0,6,2] [] [] t201335 = true := by
  dsimp only [t201335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216902_ok,t216903_ok,t216904_ok]
  decide +kernel
def t201334 : CertTree := (.branch false t216899 [(2,t216900),(7,t216901)])
theorem t201334_ok : checkTreeNode 11 72 13 [3,1,0,9,11,5,7,0,6,2] [10] [] t201334 = true := by
  dsimp only [t201334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216899_ok,t216900_ok,t216901_ok]
  decide +kernel
def t201333 : CertTree := (.branch false t216896 [(2,t216897),(7,t216898)])
theorem t201333_ok : checkTreeNode 11 72 13 [3,1,0,10,7,5,9,0,6,2] [11] [] t201333 = true := by
  dsimp only [t201333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216896_ok,t216897_ok,t216898_ok]
  decide +kernel
def t201332 : CertTree := (.branch false t216893 [(2,t216894),(7,t216895)])
theorem t201332_ok : checkTreeNode 11 72 13 [3,1,0,9,7,5,10,0,6,2] [11] [] t201332 = true := by
  dsimp only [t201332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216893_ok,t216894_ok,t216895_ok]
  decide +kernel
def t201331 : CertTree := (.branch false t216890 [(6,t216891),(7,t216892)])
theorem t201331_ok : checkTreeNode 11 72 13 [3,1,10,9,7,5,0,0,6,2] [] [] t201331 = true := by
  dsimp only [t201331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216890_ok,t216891_ok,t216892_ok]
  decide +kernel
def t201330 : CertTree := (.conflictDup 5 7 7 10)
theorem t201330_ok : checkTreeNode 11 72 13 [3,1,0,7,11,5,12,9,6,2] [10] [] t201330 = true := by
  decide +kernel
def t201329 : CertTree := (.conflictDup 0 3 4 6)
theorem t201329_ok : checkTreeNode 11 72 13 [3,1,12,7,11,5,0,9,6,2] [10] [] t201329 = true := by
  decide +kernel
def t201328 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t201328_ok : checkTreeNode 11 72 13 [3,1,0,7,11,5,0,9,6,2] [12,10] [] t201328 = true := by
  decide +kernel
def t201327 : CertTree := (.branch false t216888 [(2,t216889)])
theorem t201327_ok : checkTreeNode 11 72 13 [3,1,0,7,10,5,9,12,6,2] [11] [] t201327 = true := by
  dsimp only [t201327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216888_ok,t216889_ok]
  decide +kernel
def t201326 : CertTree := (.dual 11 [(1,p 0x54a41c4a0c),(3,p 0x4210)] [])
theorem t201326_ok : checkTreeNode 11 72 13 [3,1,12,7,10,5,9,0,6,2] [11] [] t201326 = true := by
  decide +kernel
def t201325 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201325_ok : checkTreeNode 11 72 13 [3,1,0,7,10,5,9,0,6,2] [12,11] [] t201325 = true := by
  decide +kernel
def t201324 : CertTree := (.conflictDup 3 5 7 9)
theorem t201324_ok : checkTreeNode 11 72 13 [3,1,0,7,11,5,9,12,6,2] [10] [] t201324 = true := by
  decide +kernel
def t201323 : CertTree := (.conflictDup 0 3 4 6)
theorem t201323_ok : checkTreeNode 11 72 13 [3,1,12,7,11,5,9,0,6,2] [10] [] t201323 = true := by
  decide +kernel
def t201322 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201322_ok : checkTreeNode 11 72 13 [3,1,0,7,11,5,9,0,6,2] [12,10] [] t201322 = true := by
  decide +kernel
def t201321 : CertTree := (.branch false t216886 [(2,t216887)])
theorem t201321_ok : checkTreeNode 11 72 13 [3,1,0,7,9,5,10,12,6,2] [11] [] t201321 = true := by
  dsimp only [t201321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216886_ok,t216887_ok]
  decide +kernel
def t201320 : CertTree := (.conflictDup 0 3 3 5)
theorem t201320_ok : checkTreeNode 11 72 13 [3,1,12,7,9,5,10,0,6,2] [11] [] t201320 = true := by
  decide +kernel
def t201319 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201319_ok : checkTreeNode 11 72 13 [3,1,0,7,9,5,10,0,6,2] [12,11] [] t201319 = true := by
  decide +kernel
def t201318 : CertTree := (.conflictDup 5 7 7 9)
theorem t201318_ok : checkTreeNode 11 72 13 [3,1,0,7,9,5,12,11,6,2] [10] [] t201318 = true := by
  decide +kernel
def t201317 : CertTree := (.conflictDup 2 4 7 10)
theorem t201317_ok : checkTreeNode 11 72 13 [3,1,12,7,9,5,0,11,6,2] [10] [] t201317 = true := by
  decide +kernel
def t201316 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t201316_ok : checkTreeNode 11 72 13 [3,1,0,7,9,5,0,11,6,2] [12,10] [] t201316 = true := by
  decide +kernel
def t201315 : CertTree := (.conflictDup 3 5 7 9)
theorem t201315_ok : checkTreeNode 11 72 13 [3,1,0,7,11,5,10,12,6,2] [9] [] t201315 = true := by
  decide +kernel
def t201314 : CertTree := (.conflictDup 0 3 4 6)
theorem t201314_ok : checkTreeNode 11 72 13 [3,1,12,7,11,5,10,0,6,2] [9] [] t201314 = true := by
  decide +kernel
def t201313 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201313_ok : checkTreeNode 11 72 13 [3,1,0,7,11,5,10,0,6,2] [12,9] [] t201313 = true := by
  decide +kernel
def t174813 : CertTree := (.conflictDup 6 8 8 10)
theorem t174813_ok : checkTreeNode 11 72 12 [3,1,6,0,9,0,5,8,11,2] [] [] t174813 = true := by
  decide +kernel
def t174812 : CertTree := (.branch false t201356 [(3,t201357),(8,t201358)])
theorem t174812_ok : checkTreeNode 11 72 12 [3,1,6,0,9,11,5,8,0,2] [] [] t174812 = true := by
  dsimp only [t174812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201356_ok,t201357_ok,t201358_ok]
  decide +kernel
def t174811 : CertTree := (.branch false t201353 [(5,t201354),(8,t201355)])
theorem t174811_ok : checkTreeNode 11 72 12 [3,1,6,11,9,0,5,8,0,2] [] [] t174811 = true := by
  dsimp only [t174811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201353_ok,t201354_ok,t201355_ok]
  decide +kernel
def t174810 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t174810_ok : checkTreeNode 11 72 12 [3,1,6,0,9,0,5,8,0,2] [11] [] t174810 = true := by
  decide +kernel
def t174809 : CertTree := (.conflictDup 5 7 8 10)
theorem t174809_ok : checkTreeNode 11 72 12 [3,1,6,0,9,8,5,0,11,2] [] [] t174809 = true := by
  decide +kernel
def t174808 : CertTree := (.branch false t201350 [(3,t201351),(8,t201352)])
theorem t174808_ok : checkTreeNode 11 72 12 [3,1,6,0,9,8,5,11,0,2] [] [] t174808 = true := by
  dsimp only [t174808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201350_ok,t201351_ok,t201352_ok]
  decide +kernel
def t174807 : CertTree := (.conflictDup 2 4 4 6)
theorem t174807_ok : checkTreeNode 11 72 12 [3,1,6,11,9,8,5,0,0,2] [] [] t174807 = true := by
  decide +kernel
def t174806 : CertTree := (.dual 2 [(1,p 0xa4a42108)] [])
theorem t174806_ok : checkTreeNode 11 72 12 [3,1,6,0,9,8,5,0,0,2] [11] [] t174806 = true := by
  decide +kernel
def t174805 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t174805_ok : checkTreeNode 11 72 12 [3,1,6,0,8,0,5,9,11,2] [] [] t174805 = true := by
  decide +kernel
def t174804 : CertTree := (.branch false t201347 [(3,t201348),(8,t201349)])
theorem t174804_ok : checkTreeNode 11 72 12 [3,1,6,0,8,11,5,9,0,2] [] [] t174804 = true := by
  dsimp only [t174804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201347_ok,t201348_ok,t201349_ok]
  decide +kernel
def t174803 : CertTree := (.branch false t201344 [(5,t201345),(8,t201346)])
theorem t174803_ok : checkTreeNode 11 72 12 [3,1,6,11,8,0,5,9,0,2] [] [] t174803 = true := by
  dsimp only [t174803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201344_ok,t201345_ok,t201346_ok]
  decide +kernel
def t174802 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t174802_ok : checkTreeNode 11 72 12 [3,1,6,0,8,0,5,9,0,2] [11] [] t174802 = true := by
  decide +kernel
def t174801 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t174801_ok : checkTreeNode 11 72 12 [3,1,6,0,8,9,5,0,11,2] [] [] t174801 = true := by
  decide +kernel
def t174800 : CertTree := (.branch false t201341 [(3,t201342),(8,t201343)])
theorem t174800_ok : checkTreeNode 11 72 12 [3,1,6,0,8,9,5,11,0,2] [] [] t174800 = true := by
  dsimp only [t174800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201341_ok,t201342_ok,t201343_ok]
  decide +kernel
def t174799 : CertTree := (.conflictDup 2 4 4 6)
theorem t174799_ok : checkTreeNode 11 72 12 [3,1,6,11,8,9,5,0,0,2] [] [] t174799 = true := by
  decide +kernel
def t174798 : CertTree := (.dual 10000 [(667,p 0x555290710830841468a41852082902),(666,p 0xaaa4a0e2c520c2904),(1334,p 0x2a4210)] [])
theorem t174798_ok : checkTreeNode 11 72 12 [3,1,6,0,8,9,5,0,0,2] [11] [] t174798 = true := by
  decide +kernel
def t174797 : CertTree := (.conflictDup 4 6 6 8)
theorem t174797_ok : checkTreeNode 11 72 12 [3,1,0,10,11,5,9,7,6,2] [] [] t174797 = true := by
  decide +kernel
def t174796 : CertTree := (.conflictDup 0 3 7 10)
theorem t174796_ok : checkTreeNode 11 72 12 [3,1,11,10,0,5,9,7,6,2] [] [] t174796 = true := by
  decide +kernel
def t174795 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t174795_ok : checkTreeNode 11 72 12 [3,1,0,10,0,5,9,7,6,2] [11] [] t174795 = true := by
  decide +kernel
def t174794 : CertTree := (.conflictDup 3 6 6 9)
theorem t174794_ok : checkTreeNode 11 72 12 [3,1,0,10,9,5,11,7,6,2] [] [] t174794 = true := by
  decide +kernel
def t174793 : CertTree := (.conflictDup 0 3 7 10)
theorem t174793_ok : checkTreeNode 11 72 12 [3,1,11,10,9,5,0,7,6,2] [] [] t174793 = true := by
  decide +kernel
def t174792 : CertTree := (.dual 3 [(1,p 0x1e39cc1c318818c2)] [])
theorem t174792_ok : checkTreeNode 11 72 12 [3,1,0,10,9,5,0,7,6,2] [11] [] t174792 = true := by
  decide +kernel
def t174791 : CertTree := (.branch false t201338 [(4,t201339),(6,t201340)])
theorem t174791_ok : checkTreeNode 11 72 12 [3,1,10,9,0,5,0,7,6,2] [] [] t174791 = true := by
  dsimp only [t174791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201338_ok,t201339_ok,t201340_ok]
  decide +kernel
def t174790 : CertTree := (.conflictDup 4 6 6 8)
theorem t174790_ok : checkTreeNode 11 72 12 [3,1,0,10,11,5,7,9,6,2] [] [] t174790 = true := by
  decide +kernel
def t174789 : CertTree := (.conflictDup 0 3 7 9)
theorem t174789_ok : checkTreeNode 11 72 12 [3,1,11,10,0,5,7,9,6,2] [] [] t174789 = true := by
  decide +kernel
def t174788 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t174788_ok : checkTreeNode 11 72 12 [3,1,0,10,0,5,7,9,6,2] [11] [] t174788 = true := by
  decide +kernel
def t174787 : CertTree := (.conflictDup 3 6 6 10)
theorem t174787_ok : checkTreeNode 11 72 12 [3,1,0,11,9,5,7,10,6,2] [] [] t174787 = true := by
  decide +kernel
def t174786 : CertTree := (.conflictDup 1 3 5 7)
theorem t174786_ok : checkTreeNode 11 72 12 [3,1,11,0,9,5,7,10,6,2] [] [] t174786 = true := by
  decide +kernel
def t174785 : CertTree := (.dual 2 [(1,p 0x48e18c4),(1,p 0x2108)] [])
theorem t174785_ok : checkTreeNode 11 72 12 [3,1,0,0,9,5,7,10,6,2] [11] [] t174785 = true := by
  decide +kernel
def t174784 : CertTree := (.conflictDup 3 5 7 10)
theorem t174784_ok : checkTreeNode 11 72 12 [3,1,0,10,9,5,7,11,6,2] [] [] t174784 = true := by
  decide +kernel
def t174783 : CertTree := (.conflictDup 1 3 5 7)
theorem t174783_ok : checkTreeNode 11 72 12 [3,1,11,10,9,5,7,0,6,2] [] [] t174783 = true := by
  decide +kernel
def t174782 : CertTree := (.advance 5 7 t201337)
theorem t174782_ok : checkTreeNode 11 72 12 [3,1,0,10,9,5,7,0,6,2] [11] [] t174782 = true := by
  dsimp only [t174782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201337_ok]
  decide +kernel
def t174781 : CertTree := (.conflictDup 4 6 7 9)
theorem t174781_ok : checkTreeNode 11 72 12 [3,1,0,9,11,5,7,10,6,2] [] [] t174781 = true := by
  decide +kernel
def t174780 : CertTree := (.conflictDup 1 3 5 7)
theorem t174780_ok : checkTreeNode 11 72 12 [3,1,11,9,0,5,7,10,6,2] [] [] t174780 = true := by
  decide +kernel
def t174779 : CertTree := (.dual 6 [(1,p 0x1e294824418820c2)] [])
theorem t174779_ok : checkTreeNode 11 72 12 [3,1,0,9,0,5,7,10,6,2] [11] [] t174779 = true := by
  decide +kernel
def t174778 : CertTree := (.conflictDup 3 5 7 10)
theorem t174778_ok : checkTreeNode 11 72 12 [3,1,0,9,10,5,7,11,6,2] [] [] t174778 = true := by
  decide +kernel
def t174777 : CertTree := (.conflictDup 1 3 5 7)
theorem t174777_ok : checkTreeNode 11 72 12 [3,1,11,9,10,5,7,0,6,2] [] [] t174777 = true := by
  decide +kernel
def t174776 : CertTree := (.advance 5 7 t201336)
theorem t174776_ok : checkTreeNode 11 72 12 [3,1,0,9,10,5,7,0,6,2] [11] [] t174776 = true := by
  dsimp only [t174776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201336_ok]
  decide +kernel
def t174775 : CertTree := (.advance 5 7 t201335)
theorem t174775_ok : checkTreeNode 11 72 12 [3,1,10,9,0,5,7,0,6,2] [] [] t174775 = true := by
  dsimp only [t174775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201335_ok]
  decide +kernel
def t174774 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t174774_ok : checkTreeNode 11 72 12 [3,1,0,9,0,5,7,11,6,2] [10] [] t174774 = true := by
  decide +kernel
def t174773 : CertTree := (.advance 5 7 t201334)
theorem t174773_ok : checkTreeNode 11 72 12 [3,1,0,9,11,5,7,0,6,2] [10] [] t174773 = true := by
  dsimp only [t174773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201334_ok]
  decide +kernel
def t174772 : CertTree := (.conflictDup 1 3 5 7)
theorem t174772_ok : checkTreeNode 11 72 12 [3,1,11,9,0,5,7,0,6,2] [10] [] t174772 = true := by
  decide +kernel
def t174771 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t174771_ok : checkTreeNode 11 72 12 [3,1,0,9,0,5,7,0,6,2] [11,10] [] t174771 = true := by
  decide +kernel
def t174770 : CertTree := (.conflictDup 3 5 7 10)
theorem t174770_ok : checkTreeNode 11 72 12 [3,1,0,11,7,5,9,10,6,2] [] [] t174770 = true := by
  decide +kernel
def t174769 : CertTree := (.conflictDup 1 3 4 6)
theorem t174769_ok : checkTreeNode 11 72 12 [3,1,11,0,7,5,9,10,6,2] [] [] t174769 = true := by
  decide +kernel
def t174768 : CertTree := (.dual 2 [(1,p 0x48e18c4),(1,p 0x2108)] [])
theorem t174768_ok : checkTreeNode 11 72 12 [3,1,0,0,7,5,9,10,6,2] [11] [] t174768 = true := by
  decide +kernel
def t174767 : CertTree := (.conflictDup 3 5 7 9)
theorem t174767_ok : checkTreeNode 11 72 12 [3,1,0,10,7,5,9,11,6,2] [] [] t174767 = true := by
  decide +kernel
def t174766 : CertTree := (.conflictDup 2 4 4 7)
theorem t174766_ok : checkTreeNode 11 72 12 [3,1,11,10,7,5,9,0,6,2] [] [] t174766 = true := by
  decide +kernel
def t174765 : CertTree := (.advance 4 6 t201333)
theorem t174765_ok : checkTreeNode 11 72 12 [3,1,0,10,7,5,9,0,6,2] [11] [] t174765 = true := by
  dsimp only [t174765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201333_ok]
  decide +kernel
def t174764 : CertTree := (.conflictDup 3 6 6 8)
theorem t174764_ok : checkTreeNode 11 72 12 [3,1,0,9,7,5,10,11,6,2] [] [] t174764 = true := by
  decide +kernel
def t174763 : CertTree := (.conflictDup 0 3 5 7)
theorem t174763_ok : checkTreeNode 11 72 12 [3,1,11,9,7,5,10,0,6,2] [] [] t174763 = true := by
  decide +kernel
def t174762 : CertTree := (.advance 4 6 t201332)
theorem t174762_ok : checkTreeNode 11 72 12 [3,1,0,9,7,5,10,0,6,2] [11] [] t174762 = true := by
  dsimp only [t174762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201332_ok]
  decide +kernel
def t174761 : CertTree := (.advance 4 6 t201331)
theorem t174761_ok : checkTreeNode 11 72 12 [3,1,10,9,7,5,0,0,6,2] [] [] t174761 = true := by
  dsimp only [t174761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201331_ok]
  decide +kernel
def t174760 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t174760_ok : checkTreeNode 11 72 12 [3,1,0,7,0,5,11,9,6,2] [10] [] t174760 = true := by
  decide +kernel
def t174759 : CertTree := (.branch false t201328 [(2,t201329),(6,t201330)])
theorem t174759_ok : checkTreeNode 11 72 12 [3,1,0,7,11,5,0,9,6,2] [10] [] t174759 = true := by
  dsimp only [t174759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201328_ok,t201329_ok,t201330_ok]
  decide +kernel
def t174758 : CertTree := (.conflictDup 0 3 7 9)
theorem t174758_ok : checkTreeNode 11 72 12 [3,1,11,7,0,5,0,9,6,2] [10] [] t174758 = true := by
  decide +kernel
def t174757 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t174757_ok : checkTreeNode 11 72 12 [3,1,0,7,0,5,0,9,6,2] [11,10] [] t174757 = true := by
  decide +kernel
def t174756 : CertTree := (.conflictDup 3 5 7 10)
theorem t174756_ok : checkTreeNode 11 72 12 [3,1,0,7,11,5,9,10,6,2] [] [] t174756 = true := by
  decide +kernel
def t174755 : CertTree := (.conflictDup 2 4 7 10)
theorem t174755_ok : checkTreeNode 11 72 12 [3,1,11,7,0,5,9,10,6,2] [] [] t174755 = true := by
  decide +kernel
def t174754 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t174754_ok : checkTreeNode 11 72 12 [3,1,0,7,0,5,9,10,6,2] [11] [] t174754 = true := by
  decide +kernel
def t174753 : CertTree := (.conflictDup 3 5 7 9)
theorem t174753_ok : checkTreeNode 11 72 12 [3,1,0,7,10,5,9,11,6,2] [] [] t174753 = true := by
  decide +kernel
def t174752 : CertTree := (.conflictDup 0 3 4 6)
theorem t174752_ok : checkTreeNode 11 72 12 [3,1,11,7,10,5,9,0,6,2] [] [] t174752 = true := by
  decide +kernel
def t174751 : CertTree := (.branch false t201325 [(2,t201326),(7,t201327)])
theorem t174751_ok : checkTreeNode 11 72 12 [3,1,0,7,10,5,9,0,6,2] [11] [] t174751 = true := by
  dsimp only [t174751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201325_ok,t201326_ok,t201327_ok]
  decide +kernel
def t174750 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t174750_ok : checkTreeNode 11 72 12 [3,1,0,7,0,5,9,11,6,2] [10] [] t174750 = true := by
  decide +kernel
def t174749 : CertTree := (.branch false t201322 [(2,t201323),(7,t201324)])
theorem t174749_ok : checkTreeNode 11 72 12 [3,1,0,7,11,5,9,0,6,2] [10] [] t174749 = true := by
  dsimp only [t174749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201322_ok,t201323_ok,t201324_ok]
  decide +kernel
def t174748 : CertTree := (.dual 4 [(1,p 0x1521071a2948)] [])
theorem t174748_ok : checkTreeNode 11 72 12 [3,1,11,7,0,5,9,0,6,2] [10] [] t174748 = true := by
  decide +kernel
def t174747 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t174747_ok : checkTreeNode 11 72 12 [3,1,0,7,0,5,9,0,6,2] [11,10] [] t174747 = true := by
  decide +kernel
def t174746 : CertTree := (.conflictDup 3 6 6 8)
theorem t174746_ok : checkTreeNode 11 72 12 [3,1,0,7,9,5,10,11,6,2] [] [] t174746 = true := by
  decide +kernel
def t174745 : CertTree := (.conflictDup 0 3 5 7)
theorem t174745_ok : checkTreeNode 11 72 12 [3,1,11,7,9,5,10,0,6,2] [] [] t174745 = true := by
  decide +kernel
def t174744 : CertTree := (.branch false t201319 [(2,t201320),(7,t201321)])
theorem t174744_ok : checkTreeNode 11 72 12 [3,1,0,7,9,5,10,0,6,2] [11] [] t174744 = true := by
  dsimp only [t174744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201319_ok,t201320_ok,t201321_ok]
  decide +kernel
def t174743 : CertTree := (.branch false t201316 [(2,t201317),(6,t201318)])
theorem t174743_ok : checkTreeNode 11 72 12 [3,1,0,7,9,5,0,11,6,2] [10] [] t174743 = true := by
  dsimp only [t174743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201316_ok,t201317_ok,t201318_ok]
  decide +kernel
def t174742 : CertTree := (.conflictDup 3 5 5 7)
theorem t174742_ok : checkTreeNode 11 72 12 [3,1,0,7,9,5,11,0,6,2] [10] [] t174742 = true := by
  decide +kernel
def t174741 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t174741_ok : checkTreeNode 11 72 12 [3,1,11,7,9,5,0,0,6,2] [10] [] t174741 = true := by
  decide +kernel
def t174740 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t174740_ok : checkTreeNode 11 72 12 [3,1,0,7,9,5,0,0,6,2] [11,10] [] t174740 = true := by
  decide +kernel
def t174739 : CertTree := (.conflictDup 1 4 7 9)
theorem t174739_ok : checkTreeNode 11 72 12 [3,1,9,7,0,5,0,11,6,2] [] [] t174739 = true := by
  decide +kernel
def t174738 : CertTree := (.conflictDup 2 4 5 7)
theorem t174738_ok : checkTreeNode 11 72 12 [3,1,9,7,0,5,11,0,6,2] [] [] t174738 = true := by
  decide +kernel
def t174737 : CertTree := (.conflictDup 2 4 4 6)
theorem t174737_ok : checkTreeNode 11 72 12 [3,1,9,7,11,5,0,0,6,2] [] [] t174737 = true := by
  decide +kernel
def t174736 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t174736_ok : checkTreeNode 11 72 12 [3,1,9,7,0,5,0,0,6,2] [11] [] t174736 = true := by
  decide +kernel
def t174735 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t174735_ok : checkTreeNode 11 72 12 [3,1,0,7,0,5,10,11,6,2] [9] [] t174735 = true := by
  decide +kernel
def t174734 : CertTree := (.branch false t201313 [(2,t201314),(7,t201315)])
theorem t174734_ok : checkTreeNode 11 72 12 [3,1,0,7,11,5,10,0,6,2] [9] [] t174734 = true := by
  dsimp only [t174734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201313_ok,t201314_ok,t201315_ok]
  decide +kernel
def t174733 : CertTree := (.conflictDup 0 3 5 7)
theorem t174733_ok : checkTreeNode 11 72 12 [3,1,11,7,0,5,10,0,6,2] [9] [] t174733 = true := by
  decide +kernel
def t174732 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t174732_ok : checkTreeNode 11 72 12 [3,1,0,7,0,5,10,0,6,2] [11,9] [] t174732 = true := by
  decide +kernel
def t140139 : CertTree := (.branch false t174810 [(3,t174811),(5,t174812),(8,t174813)])
theorem t140139_ok : checkTreeNode 11 72 11 [3,1,6,0,9,0,5,8,0,2] [] [] t140139 = true := by
  dsimp only [t140139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174810_ok,t174811_ok,t174812_ok,t174813_ok]
  decide +kernel
def t140138 : CertTree := (.branch false t174806 [(3,t174807),(7,t174808),(8,t174809)])
theorem t140138_ok : checkTreeNode 11 72 11 [3,1,6,0,9,8,5,0,0,2] [] [] t140138 = true := by
  dsimp only [t140138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174806_ok,t174807_ok,t174808_ok,t174809_ok]
  decide +kernel
def t140137 : CertTree := (.branch false t174802 [(3,t174803),(5,t174804),(8,t174805)])
theorem t140137_ok : checkTreeNode 11 72 11 [3,1,6,0,8,0,5,9,0,2] [] [] t140137 = true := by
  dsimp only [t140137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174802_ok,t174803_ok,t174804_ok,t174805_ok]
  decide +kernel
def t140136 : CertTree := (.branch false t174798 [(3,t174799),(7,t174800),(8,t174801)])
theorem t140136_ok : checkTreeNode 11 72 11 [3,1,6,0,8,9,5,0,0,2] [] [] t140136 = true := by
  dsimp only [t140136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174798_ok,t174799_ok,t174800_ok,t174801_ok]
  decide +kernel
def t140135 : CertTree := (.conflictDup 4 6 7 10)
theorem t140135_ok : checkTreeNode 11 72 11 [3,1,0,0,10,5,9,7,6,2] [] [] t140135 = true := by
  decide +kernel
def t140134 : CertTree := (.branch false t174795 [(2,t174796),(4,t174797)])
theorem t140134_ok : checkTreeNode 11 72 11 [3,1,0,10,0,5,9,7,6,2] [] [] t140134 = true := by
  dsimp only [t140134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174795_ok,t174796_ok,t174797_ok]
  decide +kernel
def t140133 : CertTree := (.conflictDup 0 3 5 7)
theorem t140133_ok : checkTreeNode 11 72 11 [3,1,10,0,0,5,9,7,6,2] [] [] t140133 = true := by
  decide +kernel
def t140132 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t140132_ok : checkTreeNode 11 72 11 [3,1,0,0,0,5,9,7,6,2] [10] [] t140132 = true := by
  decide +kernel
def t140131 : CertTree := (.conflictDup 5 7 7 10)
theorem t140131_ok : checkTreeNode 11 72 11 [3,1,0,0,9,5,10,7,6,2] [] [] t140131 = true := by
  decide +kernel
def t140130 : CertTree := (.branch false t174792 [(2,t174793),(6,t174794)])
theorem t140130_ok : checkTreeNode 11 72 11 [3,1,0,10,9,5,0,7,6,2] [] [] t140130 = true := by
  dsimp only [t140130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174792_ok,t174793_ok,t174794_ok]
  decide +kernel
def t140129 : CertTree := (.conflictDup 0 3 4 6)
theorem t140129_ok : checkTreeNode 11 72 11 [3,1,10,0,9,5,0,7,6,2] [] [] t140129 = true := by
  decide +kernel
def t140128 : CertTree := (.dual 2 [(1,p 0x3c739848e18c4)] [])
theorem t140128_ok : checkTreeNode 11 72 11 [3,1,0,0,9,5,0,7,6,2] [10] [] t140128 = true := by
  decide +kernel
def t140127 : CertTree := (.conflictDup 5 7 7 10)
theorem t140127_ok : checkTreeNode 11 72 11 [3,1,0,9,0,5,10,7,6,2] [] [] t140127 = true := by
  decide +kernel
def t140126 : CertTree := (.conflictDup 4 6 7 10)
theorem t140126_ok : checkTreeNode 11 72 11 [3,1,0,9,10,5,0,7,6,2] [] [] t140126 = true := by
  decide +kernel
def t140125 : CertTree := (.advance 1 3 t174791)
theorem t140125_ok : checkTreeNode 11 72 11 [3,1,10,9,0,5,0,7,6,2] [] [] t140125 = true := by
  dsimp only [t140125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174791_ok]
  decide +kernel
def t140124 : CertTree := (.dual 3 [(1,p 0x447398314a1c318818c2)] [])
theorem t140124_ok : checkTreeNode 11 72 11 [3,1,0,9,0,5,0,7,6,2] [10] [] t140124 = true := by
  decide +kernel
def t140123 : CertTree := (.conflictDup 4 6 7 9)
theorem t140123_ok : checkTreeNode 11 72 11 [3,1,0,0,10,5,7,9,6,2] [] [] t140123 = true := by
  decide +kernel
def t140122 : CertTree := (.branch false t174788 [(2,t174789),(4,t174790)])
theorem t140122_ok : checkTreeNode 11 72 11 [3,1,0,10,0,5,7,9,6,2] [] [] t140122 = true := by
  dsimp only [t140122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174788_ok,t174789_ok,t174790_ok]
  decide +kernel
def t140121 : CertTree := (.dual 10000 [(3333,p 0x6922106),(3334,p 0x162108)] [])
theorem t140121_ok : checkTreeNode 11 72 11 [3,1,10,0,0,5,7,9,6,2] [] [] t140121 = true := by
  decide +kernel
def t140120 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t140120_ok : checkTreeNode 11 72 11 [3,1,0,0,0,5,7,9,6,2] [10] [] t140120 = true := by
  decide +kernel
def t140119 : CertTree := (.branch false t174785 [(2,t174786),(3,t174787)])
theorem t140119_ok : checkTreeNode 11 72 11 [3,1,0,0,9,5,7,10,6,2] [] [] t140119 = true := by
  dsimp only [t140119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174785_ok,t174786_ok,t174787_ok]
  decide +kernel
def t140118 : CertTree := (.branch false t174782 [(2,t174783),(7,t174784)])
theorem t140118_ok : checkTreeNode 11 72 11 [3,1,0,10,9,5,7,0,6,2] [] [] t140118 = true := by
  dsimp only [t140118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174782_ok,t174783_ok,t174784_ok]
  decide +kernel
def t140117 : CertTree := (.conflictDup 0 3 4 6)
theorem t140117_ok : checkTreeNode 11 72 11 [3,1,10,0,9,5,7,0,6,2] [] [] t140117 = true := by
  decide +kernel
def t140116 : CertTree := (.dual 5 [(1,p 0xa90838b1c318818c2),(1,p 0x842048e18c4)] [])
theorem t140116_ok : checkTreeNode 11 72 11 [3,1,0,0,9,5,7,0,6,2] [10] [] t140116 = true := by
  decide +kernel
def t140115 : CertTree := (.branch false t174779 [(2,t174780),(4,t174781)])
theorem t140115_ok : checkTreeNode 11 72 11 [3,1,0,9,0,5,7,10,6,2] [] [] t140115 = true := by
  dsimp only [t140115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174779_ok,t174780_ok,t174781_ok]
  decide +kernel
def t140114 : CertTree := (.branch false t174776 [(2,t174777),(7,t174778)])
theorem t140114_ok : checkTreeNode 11 72 11 [3,1,0,9,10,5,7,0,6,2] [] [] t140114 = true := by
  dsimp only [t140114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174776_ok,t174777_ok,t174778_ok]
  decide +kernel
def t140113 : CertTree := (.advance 1 3 t174775)
theorem t140113_ok : checkTreeNode 11 72 11 [3,1,10,9,0,5,7,0,6,2] [] [] t140113 = true := by
  dsimp only [t140113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174775_ok]
  decide +kernel
def t140112 : CertTree := (.branch false t174771 [(2,t174772),(4,t174773),(7,t174774)])
theorem t140112_ok : checkTreeNode 11 72 11 [3,1,0,9,0,5,7,0,6,2] [10] [] t140112 = true := by
  dsimp only [t140112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174771_ok,t174772_ok,t174773_ok,t174774_ok]
  decide +kernel
def t140111 : CertTree := (.conflictDup 5 7 7 9)
theorem t140111_ok : checkTreeNode 11 72 11 [3,1,0,0,7,5,10,9,6,2] [] [] t140111 = true := by
  decide +kernel
def t140110 : CertTree := (.conflictDup 3 5 7 10)
theorem t140110_ok : checkTreeNode 11 72 11 [3,1,0,10,7,5,0,9,6,2] [] [] t140110 = true := by
  decide +kernel
def t140109 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t140109_ok : checkTreeNode 11 72 11 [3,1,10,0,7,5,0,9,6,2] [] [] t140109 = true := by
  decide +kernel
def t140108 : CertTree := (.dual 2 [(1,p 0x3c739848e18c4)] [])
theorem t140108_ok : checkTreeNode 11 72 11 [3,1,0,0,7,5,0,9,6,2] [10] [] t140108 = true := by
  decide +kernel
def t140107 : CertTree := (.branch false t174768 [(2,t174769),(3,t174770)])
theorem t140107_ok : checkTreeNode 11 72 11 [3,1,0,0,7,5,9,10,6,2] [] [] t140107 = true := by
  dsimp only [t140107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174768_ok,t174769_ok,t174770_ok]
  decide +kernel
def t140106 : CertTree := (.branch false t174765 [(2,t174766),(7,t174767)])
theorem t140106_ok : checkTreeNode 11 72 11 [3,1,0,10,7,5,9,0,6,2] [] [] t140106 = true := by
  dsimp only [t140106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174765_ok,t174766_ok,t174767_ok]
  decide +kernel
def t140105 : CertTree := (.conflictDup 0 3 5 7)
theorem t140105_ok : checkTreeNode 11 72 11 [3,1,10,0,7,5,9,0,6,2] [] [] t140105 = true := by
  decide +kernel
def t140104 : CertTree := (.dual 9 [(2,p 0xa90838b1c318818c2),(1,p 0x10840b1c318818c2)] [])
theorem t140104_ok : checkTreeNode 11 72 11 [3,1,0,0,7,5,9,0,6,2] [10] [] t140104 = true := by
  decide +kernel
def t140103 : CertTree := (.conflictDup 3 5 7 9)
theorem t140103_ok : checkTreeNode 11 72 11 [3,1,0,9,7,5,0,10,6,2] [] [] t140103 = true := by
  decide +kernel
def t140102 : CertTree := (.branch false t174762 [(2,t174763),(7,t174764)])
theorem t140102_ok : checkTreeNode 11 72 11 [3,1,0,9,7,5,10,0,6,2] [] [] t140102 = true := by
  dsimp only [t140102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174762_ok,t174763_ok,t174764_ok]
  decide +kernel
def t140101 : CertTree := (.advance 1 3 t174761)
theorem t140101_ok : checkTreeNode 11 72 11 [3,1,10,9,7,5,0,0,6,2] [] [] t140101 = true := by
  dsimp only [t140101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174761_ok]
  decide +kernel
def t140100 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t140100_ok : checkTreeNode 11 72 11 [3,1,0,9,7,5,0,0,6,2] [10] [] t140100 = true := by
  decide +kernel
def t140099 : CertTree := (.conflictDup 5 7 7 9)
theorem t140099_ok : checkTreeNode 11 72 11 [3,1,0,7,0,5,10,9,6,2] [] [] t140099 = true := by
  decide +kernel
def t140098 : CertTree := (.conflictDup 3 5 7 10)
theorem t140098_ok : checkTreeNode 11 72 11 [3,1,0,7,10,5,0,9,6,2] [] [] t140098 = true := by
  decide +kernel
def t140097 : CertTree := (.conflictDup 2 4 7 10)
theorem t140097_ok : checkTreeNode 11 72 11 [3,1,10,7,0,5,0,9,6,2] [] [] t140097 = true := by
  decide +kernel
def t140096 : CertTree := (.branch false t174757 [(2,t174758),(4,t174759),(6,t174760)])
theorem t140096_ok : checkTreeNode 11 72 11 [3,1,0,7,0,5,0,9,6,2] [10] [] t140096 = true := by
  dsimp only [t140096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174757_ok,t174758_ok,t174759_ok,t174760_ok]
  decide +kernel
def t140095 : CertTree := (.branch false t174754 [(2,t174755),(4,t174756)])
theorem t140095_ok : checkTreeNode 11 72 11 [3,1,0,7,0,5,9,10,6,2] [] [] t140095 = true := by
  dsimp only [t140095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174754_ok,t174755_ok,t174756_ok]
  decide +kernel
def t140094 : CertTree := (.branch false t174751 [(2,t174752),(7,t174753)])
theorem t140094_ok : checkTreeNode 11 72 11 [3,1,0,7,10,5,9,0,6,2] [] [] t140094 = true := by
  dsimp only [t140094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174751_ok,t174752_ok,t174753_ok]
  decide +kernel
def t140093 : CertTree := (.conflictDup 0 3 5 7)
theorem t140093_ok : checkTreeNode 11 72 11 [3,1,10,7,0,5,9,0,6,2] [] [] t140093 = true := by
  decide +kernel
def t140092 : CertTree := (.branch false t174747 [(2,t174748),(4,t174749),(7,t174750)])
theorem t140092_ok : checkTreeNode 11 72 11 [3,1,0,7,0,5,9,0,6,2] [10] [] t140092 = true := by
  dsimp only [t140092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174747_ok,t174748_ok,t174749_ok,t174750_ok]
  decide +kernel
def t140091 : CertTree := (.conflictDup 3 5 7 9)
theorem t140091_ok : checkTreeNode 11 72 11 [3,1,0,7,9,5,0,10,6,2] [] [] t140091 = true := by
  decide +kernel
def t140090 : CertTree := (.branch false t174744 [(2,t174745),(7,t174746)])
theorem t140090_ok : checkTreeNode 11 72 11 [3,1,0,7,9,5,10,0,6,2] [] [] t140090 = true := by
  dsimp only [t140090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174744_ok,t174745_ok,t174746_ok]
  decide +kernel
def t140089 : CertTree := (.conflictDup 0 3 4 6)
theorem t140089_ok : checkTreeNode 11 72 11 [3,1,10,7,9,5,0,0,6,2] [] [] t140089 = true := by
  decide +kernel
def t140088 : CertTree := (.branch false t174740 [(2,t174741),(6,t174742),(7,t174743)])
theorem t140088_ok : checkTreeNode 11 72 11 [3,1,0,7,9,5,0,0,6,2] [10] [] t140088 = true := by
  dsimp only [t140088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174740_ok,t174741_ok,t174742_ok,t174743_ok]
  decide +kernel
def t140087 : CertTree := (.branch false t174736 [(4,t174737),(6,t174738),(7,t174739)])
theorem t140087_ok : checkTreeNode 11 72 11 [3,1,9,7,0,5,0,0,6,2] [] [] t140087 = true := by
  dsimp only [t140087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174736_ok,t174737_ok,t174738_ok,t174739_ok]
  decide +kernel
def t140086 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t140086_ok : checkTreeNode 11 72 11 [3,1,0,7,0,5,0,10,6,2] [9] [] t140086 = true := by
  decide +kernel
def t140085 : CertTree := (.branch false t174732 [(2,t174733),(4,t174734),(7,t174735)])
theorem t140085_ok : checkTreeNode 11 72 11 [3,1,0,7,0,5,10,0,6,2] [9] [] t140085 = true := by
  dsimp only [t140085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174732_ok,t174733_ok,t174734_ok,t174735_ok]
  decide +kernel
def t140084 : CertTree := (.dual 5 [(1,p 0xaa239cc24418818c2),(1,p 0x2239ce)] [])
theorem t140084_ok : checkTreeNode 11 72 11 [3,1,0,7,10,5,0,0,6,2] [9] [] t140084 = true := by
  decide +kernel
def t140083 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t140083_ok : checkTreeNode 11 72 11 [3,1,10,7,0,5,0,0,6,2] [9] [] t140083 = true := by
  decide +kernel
def t140082 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t140082_ok : checkTreeNode 11 72 11 [3,1,0,7,0,5,0,0,6,2] [10,9] [] t140082 = true := by
  decide +kernel
def t100981 : CertTree := (.dual 1 [(1,p 0x6962108)] [])
theorem t100981_ok : checkTreeNode 11 72 10 [3,1,6,0,0,0,5,8,9,2] [] [] t100981 = true := by
  decide +kernel
def t100980 : CertTree := (.dual 2 [(1,p 0x2929162108),(1,p 0x162108)] [])
theorem t100980_ok : checkTreeNode 11 72 10 [3,1,6,0,0,9,5,8,0,2] [] [] t100980 = true := by
  decide +kernel
def t100979 : CertTree := (.advance 0 3 t140139)
theorem t100979_ok : checkTreeNode 11 72 10 [3,1,6,0,9,0,5,8,0,2] [] [] t100979 = true := by
  dsimp only [t100979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140139_ok]
  decide +kernel
def t100978 : CertTree := (.dual 2 [(1,p 0x29291a294a),(1,p 0x1a294a)] [])
theorem t100978_ok : checkTreeNode 11 72 10 [3,1,6,9,0,0,5,8,0,2] [] [] t100978 = true := by
  decide +kernel
def t100977 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t100977_ok : checkTreeNode 11 72 10 [3,1,6,0,0,0,5,8,0,2] [9] [] t100977 = true := by
  decide +kernel
def t100976 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t100976_ok : checkTreeNode 11 72 10 [3,1,6,0,0,8,5,0,9,2] [] [] t100976 = true := by
  decide +kernel
def t100975 : CertTree := (.dual 2 [(1,p 0x2929162108),(1,p 0x162108)] [])
theorem t100975_ok : checkTreeNode 11 72 10 [3,1,6,0,0,8,5,9,0,2] [] [] t100975 = true := by
  decide +kernel
def t100974 : CertTree := (.advance 0 3 t140138)
theorem t100974_ok : checkTreeNode 11 72 10 [3,1,6,0,9,8,5,0,0,2] [] [] t100974 = true := by
  dsimp only [t100974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140138_ok]
  decide +kernel
def t100973 : CertTree := (.dual 4 [(1,p 0x55121071a2948),(1,p 0x548420294a)] [])
theorem t100973_ok : checkTreeNode 11 72 10 [3,1,6,9,0,8,5,0,0,2] [] [] t100973 = true := by
  decide +kernel
def t100972 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t100972_ok : checkTreeNode 11 72 10 [3,1,6,0,0,8,5,0,0,2] [9] [] t100972 = true := by
  decide +kernel
def t100971 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t100971_ok : checkTreeNode 11 72 10 [3,1,6,0,8,0,5,0,9,2] [] [] t100971 = true := by
  decide +kernel
def t100970 : CertTree := (.advance 0 3 t140137)
theorem t100970_ok : checkTreeNode 11 72 10 [3,1,6,0,8,0,5,9,0,2] [] [] t100970 = true := by
  dsimp only [t100970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140137_ok]
  decide +kernel
def t100969 : CertTree := (.advance 0 3 t140136)
theorem t100969_ok : checkTreeNode 11 72 10 [3,1,6,0,8,9,5,0,0,2] [] [] t100969 = true := by
  dsimp only [t100969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140136_ok]
  decide +kernel
def t100968 : CertTree := (.dual 4 [(1,p 0x55121071e318a),(1,p 0x1544841c318c)] [])
theorem t100968_ok : checkTreeNode 11 72 10 [3,1,6,9,8,0,5,0,0,2] [] [] t100968 = true := by
  decide +kernel
def t100967 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t100967_ok : checkTreeNode 11 72 10 [3,1,6,0,8,0,5,0,0,2] [9] [] t100967 = true := by
  decide +kernel
def t100966 : CertTree := (.branch false t140132 [(2,t140133),(3,t140134),(4,t140135)])
theorem t100966_ok : checkTreeNode 11 72 10 [3,1,0,0,0,5,9,7,6,2] [] [] t100966 = true := by
  dsimp only [t100966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140132_ok,t140133_ok,t140134_ok,t140135_ok]
  decide +kernel
def t100965 : CertTree := (.branch false t140128 [(2,t140129),(3,t140130),(6,t140131)])
theorem t100965_ok : checkTreeNode 11 72 10 [3,1,0,0,9,5,0,7,6,2] [] [] t100965 = true := by
  dsimp only [t100965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140128_ok,t140129_ok,t140130_ok,t140131_ok]
  decide +kernel
def t100964 : CertTree := (.branch false t140124 [(2,t140125),(4,t140126),(6,t140127)])
theorem t100964_ok : checkTreeNode 11 72 10 [3,1,0,9,0,5,0,7,6,2] [] [] t100964 = true := by
  dsimp only [t100964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140124_ok,t140125_ok,t140126_ok,t140127_ok]
  decide +kernel
def t100963 : CertTree := (.conflictDup 0 3 7 9)
theorem t100963_ok : checkTreeNode 11 72 10 [3,1,9,0,0,5,0,7,6,2] [] [] t100963 = true := by
  decide +kernel
def t100962 : CertTree := (.dual 9 [(1,p 0x2241cc34b1c318818c2),(1,p 0x1e39cc34b1c318818c2),(1,p 0x1e39cc3491c318818c2),(1,p 0x1ce7162108)] [])
theorem t100962_ok : checkTreeNode 11 72 10 [3,1,0,0,0,5,0,7,6,2] [9] [] t100962 = true := by
  decide +kernel
def t100961 : CertTree := (.branch false t140120 [(2,t140121),(3,t140122),(4,t140123)])
theorem t100961_ok : checkTreeNode 11 72 10 [3,1,0,0,0,5,7,9,6,2] [] [] t100961 = true := by
  dsimp only [t100961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140120_ok,t140121_ok,t140122_ok,t140123_ok]
  decide +kernel
def t100960 : CertTree := (.branch false t140116 [(2,t140117),(3,t140118),(7,t140119)])
theorem t100960_ok : checkTreeNode 11 72 10 [3,1,0,0,9,5,7,0,6,2] [] [] t100960 = true := by
  dsimp only [t100960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140116_ok,t140117_ok,t140118_ok,t140119_ok]
  decide +kernel
def t100959 : CertTree := (.branch false t140112 [(2,t140113),(4,t140114),(7,t140115)])
theorem t100959_ok : checkTreeNode 11 72 10 [3,1,0,9,0,5,7,0,6,2] [] [] t100959 = true := by
  dsimp only [t100959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140112_ok,t140113_ok,t140114_ok,t140115_ok]
  decide +kernel
def t100958 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t100958_ok : checkTreeNode 11 72 10 [3,1,9,0,0,5,7,0,6,2] [] [] t100958 = true := by
  decide +kernel
def t100957 : CertTree := (.dual 9999 [(833,p 0x54a41c4a0c3cd24418820c2),(2500,p 0x21081a48e18c4),(834,p 0x2108162108)] [])
theorem t100957_ok : checkTreeNode 11 72 10 [3,1,0,0,0,5,7,0,6,2] [9] [] t100957 = true := by
  decide +kernel
def t100956 : CertTree := (.branch false t140108 [(2,t140109),(3,t140110),(6,t140111)])
theorem t100956_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,0,9,6,2] [] [] t100956 = true := by
  dsimp only [t100956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140108_ok,t140109_ok,t140110_ok,t140111_ok]
  decide +kernel
def t100955 : CertTree := (.branch false t140104 [(2,t140105),(3,t140106),(7,t140107)])
theorem t100955_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,9,0,6,2] [] [] t100955 = true := by
  dsimp only [t100955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140104_ok,t140105_ok,t140106_ok,t140107_ok]
  decide +kernel
def t100954 : CertTree := (.branch false t140100 [(2,t140101),(6,t140102),(7,t140103)])
theorem t100954_ok : checkTreeNode 11 72 10 [3,1,0,9,7,5,0,0,6,2] [] [] t100954 = true := by
  dsimp only [t100954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140100_ok,t140101_ok,t140102_ok,t140103_ok]
  decide +kernel
def t100953 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t100953_ok : checkTreeNode 11 72 10 [3,1,9,0,7,5,0,0,6,2] [] [] t100953 = true := by
  decide +kernel
def t100952 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t100952_ok : checkTreeNode 11 72 10 [3,1,0,0,7,5,0,0,6,2] [9] [] t100952 = true := by
  decide +kernel
def t100951 : CertTree := (.branch false t140096 [(2,t140097),(4,t140098),(6,t140099)])
theorem t100951_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,0,9,6,2] [] [] t100951 = true := by
  dsimp only [t100951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140096_ok,t140097_ok,t140098_ok,t140099_ok]
  decide +kernel
def t100950 : CertTree := (.branch false t140092 [(2,t140093),(4,t140094),(7,t140095)])
theorem t100950_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,9,0,6,2] [] [] t100950 = true := by
  dsimp only [t100950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140092_ok,t140093_ok,t140094_ok,t140095_ok]
  decide +kernel
def t100949 : CertTree := (.branch false t140088 [(2,t140089),(6,t140090),(7,t140091)])
theorem t100949_ok : checkTreeNode 11 72 10 [3,1,0,7,9,5,0,0,6,2] [] [] t100949 = true := by
  dsimp only [t100949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140088_ok,t140089_ok,t140090_ok,t140091_ok]
  decide +kernel
def t100948 : CertTree := (.advance 1 3 t140087)
theorem t100948_ok : checkTreeNode 11 72 10 [3,1,9,7,0,5,0,0,6,2] [] [] t100948 = true := by
  dsimp only [t100948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140087_ok]
  decide +kernel
def t100947 : CertTree := (.branch false t140082 [(2,t140083),(4,t140084),(6,t140085),(7,t140086)])
theorem t100947_ok : checkTreeNode 11 72 10 [3,1,0,7,0,5,0,0,6,2] [9] [] t100947 = true := by
  dsimp only [t100947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140082_ok,t140083_ok,t140084_ok,t140085_ok,t140086_ok]
  decide +kernel
def t62328 : CertTree := (.conflictDup 0 3 8 10)
theorem t62328_ok : checkTreeNode 11 72 9 [3,1,6,0,0,0,5,0,8,2] [] [] t62328 = true := by
  decide +kernel
def t62327 : CertTree := (.branch false t100977 [(3,t100978),(4,t100979),(5,t100980),(8,t100981)])
theorem t62327_ok : checkTreeNode 11 72 9 [3,1,6,0,0,0,5,8,0,2] [] [] t62327 = true := by
  dsimp only [t62327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100977_ok,t100978_ok,t100979_ok,t100980_ok,t100981_ok]
  decide +kernel
def t62326 : CertTree := (.branch false t100972 [(3,t100973),(4,t100974),(7,t100975),(8,t100976)])
theorem t62326_ok : checkTreeNode 11 72 9 [3,1,6,0,0,8,5,0,0,2] [] [] t62326 = true := by
  dsimp only [t62326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100972_ok,t100973_ok,t100974_ok,t100975_ok,t100976_ok]
  decide +kernel
def t62325 : CertTree := (.branch false t100967 [(3,t100968),(5,t100969),(7,t100970),(8,t100971)])
theorem t62325_ok : checkTreeNode 11 72 9 [3,1,6,0,8,0,5,0,0,2] [] [] t62325 = true := by
  dsimp only [t62325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100967_ok,t100968_ok,t100969_ok,t100970_ok,t100971_ok]
  decide +kernel
def t62324 : CertTree := (.dual 2 [(1,p 0x55121071e294a)] [])
theorem t62324_ok : checkTreeNode 11 72 9 [3,1,6,8,0,0,5,0,0,2] [] [] t62324 = true := by
  decide +kernel
def t62323 : CertTree := (.dual 30 [(1,p 0x1554a41caa278c41852082902),(2,p 0x1554a41c89e68a41842082102),(2,p 0x54a42079a2908),(1,p 0xa4a46962108)] [])
theorem t62323_ok : checkTreeNode 11 72 9 [3,1,6,0,0,0,5,0,0,2] [8] [] t62323 = true := by
  decide +kernel
def t62322 : CertTree := (.branch false t100962 [(2,t100963),(3,t100964),(4,t100965),(6,t100966)])
theorem t62322_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,0,7,6,2] [] [] t62322 = true := by
  dsimp only [t62322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100962_ok,t100963_ok,t100964_ok,t100965_ok,t100966_ok]
  decide +kernel
def t62321 : CertTree := (.branch false t100957 [(2,t100958),(3,t100959),(4,t100960),(7,t100961)])
theorem t62321_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,7,0,6,2] [] [] t62321 = true := by
  dsimp only [t62321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100957_ok,t100958_ok,t100959_ok,t100960_ok,t100961_ok]
  decide +kernel
def t62320 : CertTree := (.branch false t100952 [(2,t100953),(3,t100954),(6,t100955),(7,t100956)])
theorem t62320_ok : checkTreeNode 11 72 9 [3,1,0,0,7,5,0,0,6,2] [] [] t62320 = true := by
  dsimp only [t62320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100952_ok,t100953_ok,t100954_ok,t100955_ok,t100956_ok]
  decide +kernel
def t62319 : CertTree := (.branch false t100947 [(2,t100948),(4,t100949),(6,t100950),(7,t100951)])
theorem t62319_ok : checkTreeNode 11 72 9 [3,1,0,7,0,5,0,0,6,2] [] [] t62319 = true := by
  dsimp only [t62319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100947_ok,t100948_ok,t100949_ok,t100950_ok,t100951_ok]
  decide +kernel
def t31840 : CertTree := (.branch false t62323 [(3,t62324),(4,t62325),(5,t62326),(7,t62327),(8,t62328)])
theorem t31840_ok : checkTreeNode 11 72 8 [3,1,6,0,0,0,5,0,0,2] [] [] t31840 = true := by
  dsimp only [t31840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62323_ok,t62324_ok,t62325_ok,t62326_ok,t62327_ok,t62328_ok]
  decide +kernel
def t31839 : CertTree := (.advance 8 10 t62322)
theorem t31839_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,0,7,6,2] [] [] t31839 = true := by
  dsimp only [t31839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62322_ok]
  decide +kernel
def t31838 : CertTree := (.advance 8 10 t62321)
theorem t31838_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,7,0,6,2] [] [] t31838 = true := by
  dsimp only [t31838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62321_ok]
  decide +kernel
def t31837 : CertTree := (.advance 8 10 t62320)
theorem t31837_ok : checkTreeNode 11 72 8 [3,1,0,0,7,5,0,0,6,2] [] [] t31837 = true := by
  dsimp only [t31837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62320_ok]
  decide +kernel
def t31836 : CertTree := (.advance 8 10 t62319)
theorem t31836_ok : checkTreeNode 11 72 8 [3,1,0,7,0,5,0,0,6,2] [] [] t31836 = true := by
  dsimp only [t31836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62319_ok]
  decide +kernel
def t31835 : CertTree := (.conflictDup 1 3 8 10)
theorem t31835_ok : checkTreeNode 11 72 8 [3,1,7,0,0,5,0,0,6,2] [] [] t31835 = true := by
  decide +kernel
def t31834 : CertTree := (.dual 10 [(1,p 0xaaa41cc3cd2c418820c2),(1,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t31834_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,0,0,6,2] [7] [] t31834 = true := by
  decide +kernel
def t13338 : CertTree := (.advance 1 3 t31840)
theorem t13338_ok : checkTreeNode 11 72 7 [3,1,6,0,0,0,5,0,0,2] [] [] t13338 = true := by
  dsimp only [t13338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31840_ok]
  decide +kernel
def t13337 : CertTree := (.dual 10001 [(417,p 0x2aa9483913cf2c418820c2),(416,p 0x2aa9483913cd2c418820c2),(417,p 0x2aa9483913cd24418820c2),(417,p 0x2a890838f34b1c318818c2),(416,p 0x1521081e59218c6),(834,p 0x94a4294a)] [])
theorem t13337_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,5,0,0,2] [6] [] t13337 = true := by
  decide +kernel
def t13336 : CertTree := (.branch false t31834 [(2,t31835),(3,t31836),(4,t31837),(6,t31838),(7,t31839)])
theorem t13336_ok : checkTreeNode 11 72 7 [3,1,0,0,0,5,0,0,6,2] [] [] t13336 = true := by
  dsimp only [t13336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31834_ok,t31835_ok,t31836_ok,t31837_ok,t31838_ok,t31839_ok]
  decide +kernel
end Pure11L72
