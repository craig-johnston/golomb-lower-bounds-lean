import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227675 : CertTree := (.conflictDup 2 5 6 9)
theorem t227675_ok : checkTreeNode 11 72 16 [6,1,15,4,5,12,14,2,8,3] [] [] t227675 = true := by
  decide +kernel
def t227674 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227674_ok : checkTreeNode 11 72 16 [6,1,0,4,5,12,14,2,8,3] [15] [] t227674 = true := by
  decide +kernel
def t224270 : CertTree := (.branch false t227674 [(2,t227675)])
theorem t224270_ok : checkTreeNode 11 72 15 [6,1,0,4,5,12,14,2,8,3] [] [] t224270 = true := by
  dsimp only [t224270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227674_ok,t227675_ok]
  decide +kernel
def t224269 : CertTree := (.conflictDup 0 3 3 6)
theorem t224269_ok : checkTreeNode 11 72 15 [6,1,14,4,5,12,0,2,8,3] [] [] t224269 = true := by
  decide +kernel
def t224268 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t224268_ok : checkTreeNode 11 72 15 [6,1,0,4,5,12,0,2,8,3] [14] [] t224268 = true := by
  decide +kernel
def t216412 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t216412_ok : checkTreeNode 11 72 14 [5,1,8,0,4,7,10,2,13,3] [] [] t216412 = true := by
  decide +kernel
def t216411 : CertTree := (.conflictDup 3 5 5 7)
theorem t216411_ok : checkTreeNode 11 72 14 [5,1,8,13,4,7,10,2,0,3] [] [] t216411 = true := by
  decide +kernel
def t216410 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t216410_ok : checkTreeNode 11 72 14 [5,1,8,0,4,7,10,2,0,3] [13] [] t216410 = true := by
  decide +kernel
def t216409 : CertTree := (.branch false t224268 [(2,t224269),(6,t224270)])
theorem t216409_ok : checkTreeNode 11 72 14 [6,1,0,4,5,12,0,2,8,3] [] [] t216409 = true := by
  dsimp only [t216409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224268_ok,t224269_ok,t224270_ok]
  decide +kernel
def t216408 : CertTree := (.conflictDup 3 5 6 8)
theorem t216408_ok : checkTreeNode 11 72 14 [5,1,0,4,11,8,13,2,7,3] [] [] t216408 = true := by
  decide +kernel
def t216407 : CertTree := (.conflictDup 0 3 4 6)
theorem t216407_ok : checkTreeNode 11 72 14 [5,1,13,4,11,8,0,2,7,3] [] [] t216407 = true := by
  decide +kernel
def t216406 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t216406_ok : checkTreeNode 11 72 14 [5,1,0,4,11,8,0,2,7,3] [13] [] t216406 = true := by
  decide +kernel
def t200233 : CertTree := (.branch false t216410 [(3,t216411),(8,t216412)])
theorem t200233_ok : checkTreeNode 11 72 13 [5,1,8,0,4,7,10,2,0,3] [] [] t200233 = true := by
  dsimp only [t200233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216410_ok,t216411_ok,t216412_ok]
  decide +kernel
def t200232 : CertTree := (.conflictDup 4 6 7 9)
theorem t200232_ok : checkTreeNode 11 72 13 [5,1,7,0,4,10,9,2,12,3] [] [] t200232 = true := by
  decide +kernel
def t200231 : CertTree := (.conflictDup 2 4 5 7)
theorem t200231_ok : checkTreeNode 11 72 13 [5,1,7,12,4,10,9,2,0,3] [] [] t200231 = true := by
  decide +kernel
def t200230 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t200230_ok : checkTreeNode 11 72 13 [5,1,7,0,4,10,9,2,0,3] [12] [] t200230 = true := by
  decide +kernel
def t200229 : CertTree := (.dual 2 [(1,p 0x18c60e18c4),(1,p 0x318c)] [])
theorem t200229_ok : checkTreeNode 11 72 13 [6,1,0,4,5,0,12,2,8,3] [] [] t200229 = true := by
  decide +kernel
def t200228 : CertTree := (.advance 7 10 t216409)
theorem t200228_ok : checkTreeNode 11 72 13 [6,1,0,4,5,12,0,2,8,3] [] [] t200228 = true := by
  dsimp only [t200228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216409_ok]
  decide +kernel
def t200227 : CertTree := (.conflictDup 1 3 7 10)
theorem t200227_ok : checkTreeNode 11 72 13 [6,1,12,4,5,0,0,2,8,3] [] [] t200227 = true := by
  decide +kernel
def t200226 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t200226_ok : checkTreeNode 11 72 13 [6,1,0,4,5,0,0,2,8,3] [12] [] t200226 = true := by
  decide +kernel
def t200225 : CertTree := (.branch false t216406 [(2,t216407),(6,t216408)])
theorem t200225_ok : checkTreeNode 11 72 13 [5,1,0,4,11,8,0,2,7,3] [] [] t200225 = true := by
  dsimp only [t200225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216406_ok,t216407_ok,t216408_ok]
  decide +kernel
def t173196 : CertTree := (.advance 6 8 t200233)
theorem t173196_ok : checkTreeNode 11 72 12 [5,1,8,0,4,7,10,2,0,3] [] [] t173196 = true := by
  dsimp only [t173196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200233_ok]
  decide +kernel
def t173195 : CertTree := (.branch false t200230 [(3,t200231),(8,t200232)])
theorem t173195_ok : checkTreeNode 11 72 12 [5,1,7,0,4,10,9,2,0,3] [] [] t173195 = true := by
  dsimp only [t173195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200230_ok,t200231_ok,t200232_ok]
  decide +kernel
def t173194 : CertTree := (.branch false t200226 [(2,t200227),(5,t200228),(6,t200229)])
theorem t173194_ok : checkTreeNode 11 72 12 [6,1,0,4,5,0,0,2,8,3] [] [] t173194 = true := by
  dsimp only [t173194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200226_ok,t200227_ok,t200228_ok,t200229_ok]
  decide +kernel
def t173193 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t173193_ok : checkTreeNode 11 72 12 [5,1,0,4,0,8,11,2,7,3] [] [] t173193 = true := by
  decide +kernel
def t173192 : CertTree := (.advance 7 10 t200225)
theorem t173192_ok : checkTreeNode 11 72 12 [5,1,0,4,11,8,0,2,7,3] [] [] t173192 = true := by
  dsimp only [t173192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200225_ok]
  decide +kernel
def t173191 : CertTree := (.conflictDup 1 3 7 10)
theorem t173191_ok : checkTreeNode 11 72 12 [5,1,11,4,0,8,0,2,7,3] [] [] t173191 = true := by
  decide +kernel
def t173190 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173190_ok : checkTreeNode 11 72 12 [5,1,0,4,0,8,0,2,7,3] [11] [] t173190 = true := by
  decide +kernel
def t138422 : CertTree := (.conflictDup 3 5 7 9)
theorem t138422_ok : checkTreeNode 11 72 11 [6,1,0,8,4,5,0,2,10,3] [] [] t138422 = true := by
  decide +kernel
def t138421 : CertTree := (.conflictDup 3 5 6 8)
theorem t138421_ok : checkTreeNode 11 72 11 [6,1,0,8,4,5,10,2,0,3] [] [] t138421 = true := by
  decide +kernel
def t138420 : CertTree := (.conflictDup 0 3 3 6)
theorem t138420_ok : checkTreeNode 11 72 11 [6,1,10,8,4,5,0,2,0,3] [] [] t138420 = true := by
  decide +kernel
def t138419 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t138419_ok : checkTreeNode 11 72 11 [6,1,0,8,4,5,0,2,0,3] [10] [] t138419 = true := by
  decide +kernel
def t138418 : CertTree := (.conflictDup 4 6 7 9)
theorem t138418_ok : checkTreeNode 11 72 11 [6,1,0,5,4,8,0,2,10,3] [] [] t138418 = true := by
  decide +kernel
def t138417 : CertTree := (.conflictDup 4 6 6 8)
theorem t138417_ok : checkTreeNode 11 72 11 [6,1,0,5,4,8,10,2,0,3] [] [] t138417 = true := by
  decide +kernel
def t138416 : CertTree := (.conflictDup 0 3 3 6)
theorem t138416_ok : checkTreeNode 11 72 11 [6,1,10,5,4,8,0,2,0,3] [] [] t138416 = true := by
  decide +kernel
def t138415 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t138415_ok : checkTreeNode 11 72 11 [6,1,0,5,4,8,0,2,0,3] [10] [] t138415 = true := by
  decide +kernel
def t138414 : CertTree := (.conflictDup 3 5 7 9)
theorem t138414_ok : checkTreeNode 11 72 11 [5,1,0,8,4,0,7,2,10,3] [] [] t138414 = true := by
  decide +kernel
def t138413 : CertTree := (.dual 9 [(1,p 0xa94940a49c524c2c518828c2)] [])
theorem t138413_ok : checkTreeNode 11 72 11 [5,1,0,8,4,10,7,2,0,3] [] [] t138413 = true := by
  decide +kernel
def t138412 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t138412_ok : checkTreeNode 11 72 11 [5,1,10,8,4,0,7,2,0,3] [] [] t138412 = true := by
  decide +kernel
def t138411 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t138411_ok : checkTreeNode 11 72 11 [5,1,0,8,4,0,7,2,0,3] [10] [] t138411 = true := by
  decide +kernel
def t138410 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t138410_ok : checkTreeNode 11 72 11 [5,1,8,0,4,7,0,2,10,3] [] [] t138410 = true := by
  decide +kernel
def t138409 : CertTree := (.advance 4 6 t173196)
theorem t138409_ok : checkTreeNode 11 72 11 [5,1,8,0,4,7,10,2,0,3] [] [] t138409 = true := by
  dsimp only [t138409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173196_ok]
  decide +kernel
def t138408 : CertTree := (.conflictDup 0 3 3 5)
theorem t138408_ok : checkTreeNode 11 72 11 [5,1,8,10,4,7,0,2,0,3] [] [] t138408 = true := by
  decide +kernel
def t138407 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t138407_ok : checkTreeNode 11 72 11 [5,1,8,0,4,7,0,2,0,3] [10] [] t138407 = true := by
  decide +kernel
def t138406 : CertTree := (.conflictDup 0 3 8 10)
theorem t138406_ok : checkTreeNode 11 72 11 [5,1,7,0,4,0,9,2,10,3] [] [] t138406 = true := by
  decide +kernel
def t138405 : CertTree := (.advance 6 8 t173195)
theorem t138405_ok : checkTreeNode 11 72 11 [5,1,7,0,4,10,9,2,0,3] [] [] t138405 = true := by
  dsimp only [t138405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173195_ok]
  decide +kernel
def t138404 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t138404_ok : checkTreeNode 11 72 11 [5,1,7,10,4,0,9,2,0,3] [] [] t138404 = true := by
  decide +kernel
def t138403 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t138403_ok : checkTreeNode 11 72 11 [5,1,7,0,4,0,9,2,0,3] [10] [] t138403 = true := by
  decide +kernel
def t138402 : CertTree := (.advance 8 10 t173194)
theorem t138402_ok : checkTreeNode 11 72 11 [6,1,0,4,5,0,0,2,8,3] [] [] t138402 = true := by
  dsimp only [t138402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173194_ok]
  decide +kernel
def t138401 : CertTree := (.conflictDup 4 6 8 10)
theorem t138401_ok : checkTreeNode 11 72 11 [6,1,0,4,5,8,0,2,10,3] [] [] t138401 = true := by
  decide +kernel
def t138400 : CertTree := (.dual 16 [(1,p 0xa94940a49c524c34518828c2),(1,p 0xa94940a49c524c24418820c2)] [])
theorem t138400_ok : checkTreeNode 11 72 11 [6,1,0,4,5,8,10,2,0,3] [] [] t138400 = true := by
  decide +kernel
def t138399 : CertTree := (.conflictDup 0 3 3 6)
theorem t138399_ok : checkTreeNode 11 72 11 [6,1,10,4,5,8,0,2,0,3] [] [] t138399 = true := by
  decide +kernel
def t138398 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t138398_ok : checkTreeNode 11 72 11 [6,1,0,4,5,8,0,2,0,3] [10] [] t138398 = true := by
  decide +kernel
def t138397 : CertTree := (.branch false t173190 [(2,t173191),(4,t173192),(6,t173193)])
theorem t138397_ok : checkTreeNode 11 72 11 [5,1,0,4,0,8,0,2,7,3] [] [] t138397 = true := by
  dsimp only [t138397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173190_ok,t173191_ok,t173192_ok,t173193_ok]
  decide +kernel
def t138396 : CertTree := (.conflictDup 5 7 7 10)
theorem t138396_ok : checkTreeNode 11 72 11 [5,1,0,4,0,8,7,2,10,3] [] [] t138396 = true := by
  decide +kernel
def t138395 : CertTree := (.dual 16 [(1,p 0xa94940a49c524c34518828c2),(1,p 0xa94940a49c524c24418820c2)] [])
theorem t138395_ok : checkTreeNode 11 72 11 [5,1,0,4,10,8,7,2,0,3] [] [] t138395 = true := by
  decide +kernel
def t138394 : CertTree := (.conflictDup 1 4 5 7)
theorem t138394_ok : checkTreeNode 11 72 11 [5,1,10,4,0,8,7,2,0,3] [] [] t138394 = true := by
  decide +kernel
def t138393 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t138393_ok : checkTreeNode 11 72 11 [5,1,0,4,0,8,7,2,0,3] [10] [] t138393 = true := by
  decide +kernel
def t138392 : CertTree := (.conflictDup 3 5 7 9)
theorem t138392_ok : checkTreeNode 11 72 11 [5,1,0,4,8,0,7,2,10,3] [] [] t138392 = true := by
  decide +kernel
def t138391 : CertTree := (.dual 9 [(1,p 0xa94940a49c524c2c518828c2)] [])
theorem t138391_ok : checkTreeNode 11 72 11 [5,1,0,4,8,10,7,2,0,3] [] [] t138391 = true := by
  decide +kernel
def t138390 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t138390_ok : checkTreeNode 11 72 11 [5,1,10,4,8,0,7,2,0,3] [] [] t138390 = true := by
  decide +kernel
def t138389 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t138389_ok : checkTreeNode 11 72 11 [5,1,0,4,8,0,7,2,0,3] [10] [] t138389 = true := by
  decide +kernel
def t99649 : CertTree := (.branch false t138419 [(2,t138420),(6,t138421),(8,t138422)])
theorem t99649_ok : checkTreeNode 11 72 10 [6,1,0,8,4,5,0,2,0,3] [] [] t99649 = true := by
  dsimp only [t99649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138419_ok,t138420_ok,t138421_ok,t138422_ok]
  decide +kernel
def t99648 : CertTree := (.branch false t138415 [(2,t138416),(6,t138417),(8,t138418)])
theorem t99648_ok : checkTreeNode 11 72 10 [6,1,0,5,4,8,0,2,0,3] [] [] t99648 = true := by
  dsimp only [t99648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138415_ok,t138416_ok,t138417_ok,t138418_ok]
  decide +kernel
def t99647 : CertTree := (.branch false t138411 [(2,t138412),(5,t138413),(8,t138414)])
theorem t99647_ok : checkTreeNode 11 72 10 [5,1,0,8,4,0,7,2,0,3] [] [] t99647 = true := by
  dsimp only [t99647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138411_ok,t138412_ok,t138413_ok,t138414_ok]
  decide +kernel
def t99646 : CertTree := (.conflictDup 3 5 8 10)
theorem t99646_ok : checkTreeNode 11 72 10 [5,1,0,8,4,7,0,2,9,3] [] [] t99646 = true := by
  decide +kernel
def t99645 : CertTree := (.conflictDup 4 6 6 8)
theorem t99645_ok : checkTreeNode 11 72 10 [5,1,0,8,4,7,9,2,0,3] [] [] t99645 = true := by
  decide +kernel
def t99644 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t99644_ok : checkTreeNode 11 72 10 [5,1,9,8,4,7,0,2,0,3] [] [] t99644 = true := by
  decide +kernel
def t99643 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99643_ok : checkTreeNode 11 72 10 [5,1,0,8,4,7,0,2,0,3] [9] [] t99643 = true := by
  decide +kernel
def t99642 : CertTree := (.branch false t138407 [(3,t138408),(6,t138409),(8,t138410)])
theorem t99642_ok : checkTreeNode 11 72 10 [5,1,8,0,4,7,0,2,0,3] [] [] t99642 = true := by
  dsimp only [t99642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138407_ok,t138408_ok,t138409_ok,t138410_ok]
  decide +kernel
def t99641 : CertTree := (.conflictDup 3 5 7 9)
theorem t99641_ok : checkTreeNode 11 72 10 [5,1,0,7,4,0,8,2,9,3] [] [] t99641 = true := by
  decide +kernel
def t99640 : CertTree := (.dual 10000 [(909,p 0x15292814938a498524a34618828c2),(455,p 0x5252)] [])
theorem t99640_ok : checkTreeNode 11 72 10 [5,1,0,7,4,9,8,2,0,3] [] [] t99640 = true := by
  decide +kernel
def t99639 : CertTree := (.conflictDup 1 3 6 8)
theorem t99639_ok : checkTreeNode 11 72 10 [5,1,9,7,4,0,8,2,0,3] [] [] t99639 = true := by
  decide +kernel
def t99638 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t99638_ok : checkTreeNode 11 72 10 [5,1,0,7,4,0,8,2,0,3] [9] [] t99638 = true := by
  decide +kernel
def t99637 : CertTree := (.conflictDup 4 6 8 10)
theorem t99637_ok : checkTreeNode 11 72 10 [5,1,0,7,4,8,0,2,9,3] [] [] t99637 = true := by
  decide +kernel
def t99636 : CertTree := (.conflictDup 3 5 6 8)
theorem t99636_ok : checkTreeNode 11 72 10 [5,1,0,7,4,8,9,2,0,3] [] [] t99636 = true := by
  decide +kernel
def t99635 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t99635_ok : checkTreeNode 11 72 10 [5,1,9,7,4,8,0,2,0,3] [] [] t99635 = true := by
  decide +kernel
def t99634 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99634_ok : checkTreeNode 11 72 10 [5,1,0,7,4,8,0,2,0,3] [9] [] t99634 = true := by
  decide +kernel
def t99633 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t99633_ok : checkTreeNode 11 72 10 [5,1,7,0,4,0,0,2,9,3] [] [] t99633 = true := by
  decide +kernel
def t99632 : CertTree := (.branch false t138403 [(3,t138404),(5,t138405),(8,t138406)])
theorem t99632_ok : checkTreeNode 11 72 10 [5,1,7,0,4,0,9,2,0,3] [] [] t99632 = true := by
  dsimp only [t99632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138403_ok,t138404_ok,t138405_ok,t138406_ok]
  decide +kernel
def t99631 : CertTree := (.conflictDup 0 3 4 6)
theorem t99631_ok : checkTreeNode 11 72 10 [5,1,7,0,4,9,0,2,0,3] [] [] t99631 = true := by
  decide +kernel
def t99630 : CertTree := (.conflictDup 0 3 3 5)
theorem t99630_ok : checkTreeNode 11 72 10 [5,1,7,9,4,0,0,2,0,3] [] [] t99630 = true := by
  decide +kernel
def t99629 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t99629_ok : checkTreeNode 11 72 10 [5,1,7,0,4,0,0,2,0,3] [9] [] t99629 = true := by
  decide +kernel
def t99628 : CertTree := (.conflictDup 6 8 8 10)
theorem t99628_ok : checkTreeNode 11 72 10 [6,1,0,4,0,5,9,2,8,3] [] [] t99628 = true := by
  decide +kernel
def t99627 : CertTree := (.conflictDup 3 5 7 10)
theorem t99627_ok : checkTreeNode 11 72 10 [6,1,0,4,9,5,0,2,8,3] [] [] t99627 = true := by
  decide +kernel
def t99626 : CertTree := (.conflictDup 2 4 7 10)
theorem t99626_ok : checkTreeNode 11 72 10 [6,1,9,4,0,5,0,2,8,3] [] [] t99626 = true := by
  decide +kernel
def t99625 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99625_ok : checkTreeNode 11 72 10 [6,1,0,4,0,5,0,2,8,3] [9] [] t99625 = true := by
  decide +kernel
def t99624 : CertTree := (.conflictDup 3 5 8 10)
theorem t99624_ok : checkTreeNode 11 72 10 [6,1,0,4,8,5,0,2,9,3] [] [] t99624 = true := by
  decide +kernel
def t99623 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t99623_ok : checkTreeNode 11 72 10 [6,1,0,4,8,5,9,2,0,3] [] [] t99623 = true := by
  decide +kernel
def t99622 : CertTree := (.conflictDup 2 4 4 6)
theorem t99622_ok : checkTreeNode 11 72 10 [6,1,9,4,8,5,0,2,0,3] [] [] t99622 = true := by
  decide +kernel
def t99621 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99621_ok : checkTreeNode 11 72 10 [6,1,0,4,8,5,0,2,0,3] [9] [] t99621 = true := by
  decide +kernel
def t99620 : CertTree := (.advance 7 9 t138402)
theorem t99620_ok : checkTreeNode 11 72 10 [6,1,0,4,5,0,0,2,8,3] [] [] t99620 = true := by
  dsimp only [t99620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138402_ok]
  decide +kernel
def t99619 : CertTree := (.branch false t138398 [(2,t138399),(6,t138400),(8,t138401)])
theorem t99619_ok : checkTreeNode 11 72 10 [6,1,0,4,5,8,0,2,0,3] [] [] t99619 = true := by
  dsimp only [t99619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138398_ok,t138399_ok,t138400_ok,t138401_ok]
  decide +kernel
def t99618 : CertTree := (.advance 8 10 t138397)
theorem t99618_ok : checkTreeNode 11 72 10 [5,1,0,4,0,8,0,2,7,3] [] [] t99618 = true := by
  dsimp only [t99618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138397_ok]
  decide +kernel
def t99617 : CertTree := (.branch false t138393 [(2,t138394),(4,t138395),(8,t138396)])
theorem t99617_ok : checkTreeNode 11 72 10 [5,1,0,4,0,8,7,2,0,3] [] [] t99617 = true := by
  dsimp only [t99617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138393_ok,t138394_ok,t138395_ok,t138396_ok]
  decide +kernel
def t99616 : CertTree := (.branch false t138389 [(2,t138390),(5,t138391),(8,t138392)])
theorem t99616_ok : checkTreeNode 11 72 10 [5,1,0,4,8,0,7,2,0,3] [] [] t99616 = true := by
  dsimp only [t99616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138389_ok,t138390_ok,t138391_ok,t138392_ok]
  decide +kernel
def t99615 : CertTree := (.conflictDup 6 8 8 10)
theorem t99615_ok : checkTreeNode 11 72 10 [5,1,0,4,0,7,9,2,8,3] [] [] t99615 = true := by
  decide +kernel
def t99614 : CertTree := (.conflictDup 3 5 7 10)
theorem t99614_ok : checkTreeNode 11 72 10 [5,1,0,4,9,7,0,2,8,3] [] [] t99614 = true := by
  decide +kernel
def t99613 : CertTree := (.conflictDup 2 4 7 10)
theorem t99613_ok : checkTreeNode 11 72 10 [5,1,9,4,0,7,0,2,8,3] [] [] t99613 = true := by
  decide +kernel
def t99612 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99612_ok : checkTreeNode 11 72 10 [5,1,0,4,0,7,0,2,8,3] [9] [] t99612 = true := by
  decide +kernel
def t99611 : CertTree := (.dual 10001 [(263,p 0x2239482c518820c2),(790,p 0x22394824418820c2),(526,p 0x1e294824418820c2)] [])
theorem t99611_ok : checkTreeNode 11 72 10 [5,1,0,4,0,7,8,2,9,3] [] [] t99611 = true := by
  decide +kernel
def t99610 : CertTree := (.dual 10001 [(263,p 0xa94940a49c4a4c2c518820c2),(790,p 0xa94940a49c4a4c24418820c2),(526,p 0x54a4a04a4e24418820c2)] [])
theorem t99610_ok : checkTreeNode 11 72 10 [5,1,0,4,9,7,8,2,0,3] [] [] t99610 = true := by
  decide +kernel
def t99609 : CertTree := (.conflictDup 1 3 6 8)
theorem t99609_ok : checkTreeNode 11 72 10 [5,1,9,4,0,7,8,2,0,3] [] [] t99609 = true := by
  decide +kernel
def t99608 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t99608_ok : checkTreeNode 11 72 10 [5,1,0,4,0,7,8,2,0,3] [9] [] t99608 = true := by
  decide +kernel
def t99607 : CertTree := (.conflictDup 3 5 8 10)
theorem t99607_ok : checkTreeNode 11 72 10 [5,1,0,4,8,7,0,2,9,3] [] [] t99607 = true := by
  decide +kernel
def t99606 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t99606_ok : checkTreeNode 11 72 10 [5,1,0,4,8,7,9,2,0,3] [] [] t99606 = true := by
  decide +kernel
def t99605 : CertTree := (.conflictDup 0 3 4 6)
theorem t99605_ok : checkTreeNode 11 72 10 [5,1,9,4,8,7,0,2,0,3] [] [] t99605 = true := by
  decide +kernel
def t99604 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99604_ok : checkTreeNode 11 72 10 [5,1,0,4,8,7,0,2,0,3] [9] [] t99604 = true := by
  decide +kernel
def t99603 : CertTree := (.conflictDup 3 5 7 9)
theorem t99603_ok : checkTreeNode 11 72 10 [5,1,0,4,7,0,8,2,9,3] [] [] t99603 = true := by
  decide +kernel
def t99602 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t99602_ok : checkTreeNode 11 72 10 [5,1,0,4,7,9,8,2,0,3] [] [] t99602 = true := by
  decide +kernel
def t99601 : CertTree := (.conflictDup 1 3 6 8)
theorem t99601_ok : checkTreeNode 11 72 10 [5,1,9,4,7,0,8,2,0,3] [] [] t99601 = true := by
  decide +kernel
def t99600 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t99600_ok : checkTreeNode 11 72 10 [5,1,0,4,7,0,8,2,0,3] [9] [] t99600 = true := by
  decide +kernel
def t99599 : CertTree := (.conflictDup 3 5 7 9)
theorem t99599_ok : checkTreeNode 11 72 10 [5,1,0,4,7,8,0,2,9,3] [] [] t99599 = true := by
  decide +kernel
def t99598 : CertTree := (.conflictDup 3 5 6 8)
theorem t99598_ok : checkTreeNode 11 72 10 [5,1,0,4,7,8,9,2,0,3] [] [] t99598 = true := by
  decide +kernel
def t99597 : CertTree := (.conflictDup 0 3 4 6)
theorem t99597_ok : checkTreeNode 11 72 10 [5,1,9,4,7,8,0,2,0,3] [] [] t99597 = true := by
  decide +kernel
def t99596 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99596_ok : checkTreeNode 11 72 10 [5,1,0,4,7,8,0,2,0,3] [9] [] t99596 = true := by
  decide +kernel
def t61433 : CertTree := (.dual 2 [(1,p 0x839c58e18c4)] [])
theorem t61433_ok : checkTreeNode 11 72 9 [6,1,0,0,4,5,0,2,8,3] [] [] t61433 = true := by
  decide +kernel
def t61432 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t61432_ok : checkTreeNode 11 72 9 [6,1,0,0,4,5,8,2,0,3] [] [] t61432 = true := by
  decide +kernel
def t61431 : CertTree := (.advance 4 6 t99649)
theorem t61431_ok : checkTreeNode 11 72 9 [6,1,0,8,4,5,0,2,0,3] [] [] t61431 = true := by
  dsimp only [t61431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99649_ok]
  decide +kernel
def t61430 : CertTree := (.conflictDup 1 3 4 6)
theorem t61430_ok : checkTreeNode 11 72 9 [6,1,8,0,4,5,0,2,0,3] [] [] t61430 = true := by
  decide +kernel
def t61429 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t61429_ok : checkTreeNode 11 72 9 [6,1,0,0,4,5,0,2,0,3] [8] [] t61429 = true := by
  decide +kernel
def t61428 : CertTree := (.dual 2 [(1,p 0x44d18c50e18c4)] [])
theorem t61428_ok : checkTreeNode 11 72 9 [6,1,0,5,4,0,0,2,8,3] [] [] t61428 = true := by
  decide +kernel
def t61427 : CertTree := (.dual 10000 [(278,p 0x54a4a0524e54931441882c518828c2),(833,p 0x54a4a0524e44831439882c518828c2),(2500,p 0x4a52)] [])
theorem t61427_ok : checkTreeNode 11 72 9 [6,1,0,5,4,0,8,2,0,3] [] [] t61427 = true := by
  decide +kernel
def t61426 : CertTree := (.advance 3 5 t99648)
theorem t61426_ok : checkTreeNode 11 72 9 [6,1,0,5,4,8,0,2,0,3] [] [] t61426 = true := by
  dsimp only [t61426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99648_ok]
  decide +kernel
def t61425 : CertTree := (.conflictDup 1 3 3 5)
theorem t61425_ok : checkTreeNode 11 72 9 [6,1,8,5,4,0,0,2,0,3] [] [] t61425 = true := by
  decide +kernel
def t61424 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t61424_ok : checkTreeNode 11 72 9 [6,1,0,5,4,0,0,2,0,3] [8] [] t61424 = true := by
  decide +kernel
def t61423 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t61423_ok : checkTreeNode 11 72 9 [5,1,0,0,4,0,7,2,8,3] [] [] t61423 = true := by
  decide +kernel
def t61422 : CertTree := (.dual 10006 [(556,p 0x54a4a0524e292614929134618830c2),(1111,p 0xa94940b1c318818c2)] [])
theorem t61422_ok : checkTreeNode 11 72 9 [5,1,0,0,4,8,7,2,0,3] [] [] t61422 = true := by
  decide +kernel
def t61421 : CertTree := (.advance 6 8 t99647)
theorem t61421_ok : checkTreeNode 11 72 9 [5,1,0,8,4,0,7,2,0,3] [] [] t61421 = true := by
  dsimp only [t61421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99647_ok]
  decide +kernel
def t61420 : CertTree := (.conflictDup 1 3 6 8)
theorem t61420_ok : checkTreeNode 11 72 9 [5,1,8,0,4,0,7,2,0,3] [] [] t61420 = true := by
  decide +kernel
def t61419 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t61419_ok : checkTreeNode 11 72 9 [5,1,0,0,4,0,7,2,0,3] [8] [] t61419 = true := by
  decide +kernel
def t61418 : CertTree := (.conflictDup 4 6 8 10)
theorem t61418_ok : checkTreeNode 11 72 9 [5,1,0,0,4,7,0,2,8,3] [] [] t61418 = true := by
  decide +kernel
def t61417 : CertTree := (.dual 10006 [(556,p 0x54a4a0524e292614929134618830c2),(1111,p 0xa94940b1c318818c2)] [])
theorem t61417_ok : checkTreeNode 11 72 9 [5,1,0,0,4,7,8,2,0,3] [] [] t61417 = true := by
  decide +kernel
def t61416 : CertTree := (.branch false t99643 [(2,t99644),(6,t99645),(8,t99646)])
theorem t61416_ok : checkTreeNode 11 72 9 [5,1,0,8,4,7,0,2,0,3] [] [] t61416 = true := by
  dsimp only [t61416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99643_ok,t99644_ok,t99645_ok,t99646_ok]
  decide +kernel
def t61415 : CertTree := (.advance 1 3 t99642)
theorem t61415_ok : checkTreeNode 11 72 9 [5,1,8,0,4,7,0,2,0,3] [] [] t61415 = true := by
  dsimp only [t61415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99642_ok]
  decide +kernel
def t61414 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t61414_ok : checkTreeNode 11 72 9 [5,1,0,0,4,7,0,2,0,3] [8] [] t61414 = true := by
  decide +kernel
def t61413 : CertTree := (.conflictDup 3 5 8 10)
theorem t61413_ok : checkTreeNode 11 72 9 [5,1,0,7,4,0,0,2,8,3] [] [] t61413 = true := by
  decide +kernel
def t61412 : CertTree := (.branch false t99638 [(2,t99639),(5,t99640),(8,t99641)])
theorem t61412_ok : checkTreeNode 11 72 9 [5,1,0,7,4,0,8,2,0,3] [] [] t61412 = true := by
  dsimp only [t61412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99638_ok,t99639_ok,t99640_ok,t99641_ok]
  decide +kernel
def t61411 : CertTree := (.branch false t99634 [(2,t99635),(6,t99636),(8,t99637)])
theorem t61411_ok : checkTreeNode 11 72 9 [5,1,0,7,4,8,0,2,0,3] [] [] t61411 = true := by
  dsimp only [t61411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99634_ok,t99635_ok,t99636_ok,t99637_ok]
  decide +kernel
def t61410 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t61410_ok : checkTreeNode 11 72 9 [5,1,8,7,4,0,0,2,0,3] [] [] t61410 = true := by
  decide +kernel
def t61409 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t61409_ok : checkTreeNode 11 72 9 [5,1,0,7,4,0,0,2,0,3] [8] [] t61409 = true := by
  decide +kernel
def t61408 : CertTree := (.branch false t99629 [(3,t99630),(5,t99631),(6,t99632),(8,t99633)])
theorem t61408_ok : checkTreeNode 11 72 9 [5,1,7,0,4,0,0,2,0,3] [] [] t61408 = true := by
  dsimp only [t61408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99629_ok,t99630_ok,t99631_ok,t99632_ok,t99633_ok]
  decide +kernel
def t61407 : CertTree := (.branch false t99625 [(2,t99626),(4,t99627),(6,t99628)])
theorem t61407_ok : checkTreeNode 11 72 9 [6,1,0,4,0,5,0,2,8,3] [] [] t61407 = true := by
  dsimp only [t61407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99625_ok,t99626_ok,t99627_ok,t99628_ok]
  decide +kernel
def t61406 : CertTree := (.dual 40 [(2,p 0x54a4a0524e25262239482c518820c2),(3,p 0x54a4a0524e252622314824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t61406_ok : checkTreeNode 11 72 9 [6,1,0,4,0,5,8,2,0,3] [] [] t61406 = true := by
  decide +kernel
def t61405 : CertTree := (.branch false t99621 [(2,t99622),(6,t99623),(8,t99624)])
theorem t61405_ok : checkTreeNode 11 72 9 [6,1,0,4,8,5,0,2,0,3] [] [] t61405 = true := by
  dsimp only [t61405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99621_ok,t99622_ok,t99623_ok,t99624_ok]
  decide +kernel
def t61404 : CertTree := (.dual 9 [(1,p 0x2a52504c839868c520528c2944),(1,p 0xa94941120e61a2948)] [])
theorem t61404_ok : checkTreeNode 11 72 9 [6,1,8,4,0,5,0,2,0,3] [] [] t61404 = true := by
  decide +kernel
def t61403 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t61403_ok : checkTreeNode 11 72 9 [6,1,0,4,0,5,0,2,0,3] [8] [] t61403 = true := by
  decide +kernel
def t61402 : CertTree := (.advance 3 5 t99620)
theorem t61402_ok : checkTreeNode 11 72 9 [6,1,0,4,5,0,0,2,8,3] [] [] t61402 = true := by
  dsimp only [t61402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99620_ok]
  decide +kernel
def t61401 : CertTree := (.dual 10000 [(278,p 0x54a4a0524e54931441882c518828c2),(833,p 0x54a4a0524e44831439882c518828c2),(2500,p 0x4a52)] [])
theorem t61401_ok : checkTreeNode 11 72 9 [6,1,0,4,5,0,8,2,0,3] [] [] t61401 = true := by
  decide +kernel
def t61400 : CertTree := (.advance 3 5 t99619)
theorem t61400_ok : checkTreeNode 11 72 9 [6,1,0,4,5,8,0,2,0,3] [] [] t61400 = true := by
  dsimp only [t61400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99619_ok]
  decide +kernel
def t61399 : CertTree := (.conflictDup 1 3 3 5)
theorem t61399_ok : checkTreeNode 11 72 9 [6,1,8,4,5,0,0,2,0,3] [] [] t61399 = true := by
  decide +kernel
def t61398 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t61398_ok : checkTreeNode 11 72 9 [6,1,0,4,5,0,0,2,0,3] [8] [] t61398 = true := by
  decide +kernel
def t61397 : CertTree := (.conflictDup 6 8 8 10)
theorem t61397_ok : checkTreeNode 11 72 9 [5,1,0,4,0,0,8,2,7,3] [] [] t61397 = true := by
  decide +kernel
def t61396 : CertTree := (.advance 7 9 t99618)
theorem t61396_ok : checkTreeNode 11 72 9 [5,1,0,4,0,8,0,2,7,3] [] [] t61396 = true := by
  dsimp only [t61396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99618_ok]
  decide +kernel
def t61395 : CertTree := (.conflictDup 3 5 7 10)
theorem t61395_ok : checkTreeNode 11 72 9 [5,1,0,4,8,0,0,2,7,3] [] [] t61395 = true := by
  decide +kernel
def t61394 : CertTree := (.conflictDup 2 4 7 10)
theorem t61394_ok : checkTreeNode 11 72 9 [5,1,8,4,0,0,0,2,7,3] [] [] t61394 = true := by
  decide +kernel
def t61393 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t61393_ok : checkTreeNode 11 72 9 [5,1,0,4,0,0,0,2,7,3] [8] [] t61393 = true := by
  decide +kernel
def t61392 : CertTree := (.dual 10002 [(1667,p 0x89a294824418820c2),(3333,p 0x1a294a),(1667,p 0x294a)] [])
theorem t61392_ok : checkTreeNode 11 72 9 [5,1,0,4,0,0,7,2,8,3] [] [] t61392 = true := by
  decide +kernel
def t61391 : CertTree := (.advance 6 8 t99617)
theorem t61391_ok : checkTreeNode 11 72 9 [5,1,0,4,0,8,7,2,0,3] [] [] t61391 = true := by
  dsimp only [t61391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99617_ok]
  decide +kernel
def t61390 : CertTree := (.advance 6 8 t99616)
theorem t61390_ok : checkTreeNode 11 72 9 [5,1,0,4,8,0,7,2,0,3] [] [] t61390 = true := by
  dsimp only [t61390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99616_ok]
  decide +kernel
def t61389 : CertTree := (.conflictDup 1 3 6 8)
theorem t61389_ok : checkTreeNode 11 72 9 [5,1,8,4,0,0,7,2,0,3] [] [] t61389 = true := by
  decide +kernel
def t61388 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t61388_ok : checkTreeNode 11 72 9 [5,1,0,4,0,0,7,2,0,3] [8] [] t61388 = true := by
  decide +kernel
def t61387 : CertTree := (.branch false t99612 [(2,t99613),(4,t99614),(6,t99615)])
theorem t61387_ok : checkTreeNode 11 72 9 [5,1,0,4,0,7,0,2,8,3] [] [] t61387 = true := by
  dsimp only [t61387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99612_ok,t99613_ok,t99614_ok,t99615_ok]
  decide +kernel
def t61386 : CertTree := (.branch false t99608 [(2,t99609),(4,t99610),(8,t99611)])
theorem t61386_ok : checkTreeNode 11 72 9 [5,1,0,4,0,7,8,2,0,3] [] [] t61386 = true := by
  dsimp only [t61386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99608_ok,t99609_ok,t99610_ok,t99611_ok]
  decide +kernel
def t61385 : CertTree := (.branch false t99604 [(2,t99605),(6,t99606),(8,t99607)])
theorem t61385_ok : checkTreeNode 11 72 9 [5,1,0,4,8,7,0,2,0,3] [] [] t61385 = true := by
  dsimp only [t61385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99604_ok,t99605_ok,t99606_ok,t99607_ok]
  decide +kernel
def t61384 : CertTree := (.dual 9 [(1,p 0x2a52504c839868c520528c2944),(1,p 0xa94941120e61a2948)] [])
theorem t61384_ok : checkTreeNode 11 72 9 [5,1,8,4,0,7,0,2,0,3] [] [] t61384 = true := by
  decide +kernel
def t61383 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t61383_ok : checkTreeNode 11 72 9 [5,1,0,4,0,7,0,2,0,3] [8] [] t61383 = true := by
  decide +kernel
def t61382 : CertTree := (.conflictDup 3 5 8 10)
theorem t61382_ok : checkTreeNode 11 72 9 [5,1,0,4,7,0,0,2,8,3] [] [] t61382 = true := by
  decide +kernel
def t61381 : CertTree := (.branch false t99600 [(2,t99601),(5,t99602),(8,t99603)])
theorem t61381_ok : checkTreeNode 11 72 9 [5,1,0,4,7,0,8,2,0,3] [] [] t61381 = true := by
  dsimp only [t61381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99600_ok,t99601_ok,t99602_ok,t99603_ok]
  decide +kernel
def t61380 : CertTree := (.branch false t99596 [(2,t99597),(6,t99598),(8,t99599)])
theorem t61380_ok : checkTreeNode 11 72 9 [5,1,0,4,7,8,0,2,0,3] [] [] t61380 = true := by
  dsimp only [t61380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99596_ok,t99597_ok,t99598_ok,t99599_ok]
  decide +kernel
def t61379 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t61379_ok : checkTreeNode 11 72 9 [5,1,8,4,7,0,0,2,0,3] [] [] t61379 = true := by
  decide +kernel
def t61378 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t61378_ok : checkTreeNode 11 72 9 [5,1,0,4,7,0,0,2,0,3] [8] [] t61378 = true := by
  decide +kernel
def t31341 : CertTree := (.branch false t61429 [(2,t61430),(3,t61431),(6,t61432),(8,t61433)])
theorem t31341_ok : checkTreeNode 11 72 8 [6,1,0,0,4,5,0,2,0,3] [] [] t31341 = true := by
  dsimp only [t31341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61429_ok,t61430_ok,t61431_ok,t61432_ok,t61433_ok]
  decide +kernel
def t31340 : CertTree := (.branch false t61424 [(2,t61425),(5,t61426),(6,t61427),(8,t61428)])
theorem t31340_ok : checkTreeNode 11 72 8 [6,1,0,5,4,0,0,2,0,3] [] [] t31340 = true := by
  dsimp only [t31340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61424_ok,t61425_ok,t61426_ok,t61427_ok,t61428_ok]
  decide +kernel
def t31339 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t31339_ok : checkTreeNode 11 72 8 [5,1,0,0,4,0,0,2,7,3] [] [] t31339 = true := by
  decide +kernel
def t31338 : CertTree := (.branch false t61419 [(2,t61420),(3,t61421),(5,t61422),(8,t61423)])
theorem t31338_ok : checkTreeNode 11 72 8 [5,1,0,0,4,0,7,2,0,3] [] [] t31338 = true := by
  dsimp only [t31338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61419_ok,t61420_ok,t61421_ok,t61422_ok,t61423_ok]
  decide +kernel
def t31337 : CertTree := (.branch false t61414 [(2,t61415),(3,t61416),(6,t61417),(8,t61418)])
theorem t31337_ok : checkTreeNode 11 72 8 [5,1,0,0,4,7,0,2,0,3] [] [] t31337 = true := by
  dsimp only [t31337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61414_ok,t61415_ok,t61416_ok,t61417_ok,t61418_ok]
  decide +kernel
def t31336 : CertTree := (.branch false t61409 [(2,t61410),(5,t61411),(6,t61412),(8,t61413)])
theorem t31336_ok : checkTreeNode 11 72 8 [5,1,0,7,4,0,0,2,0,3] [] [] t31336 = true := by
  dsimp only [t31336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61409_ok,t61410_ok,t61411_ok,t61412_ok,t61413_ok]
  decide +kernel
def t31335 : CertTree := (.advance 1 3 t61408)
theorem t31335_ok : checkTreeNode 11 72 8 [5,1,7,0,4,0,0,2,0,3] [] [] t31335 = true := by
  dsimp only [t31335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61408_ok]
  decide +kernel
def t31334 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t31334_ok : checkTreeNode 11 72 8 [5,1,0,0,4,0,0,2,0,3] [7] [] t31334 = true := by
  decide +kernel
def t31333 : CertTree := (.branch false t61403 [(2,t61404),(4,t61405),(6,t61406),(8,t61407)])
theorem t31333_ok : checkTreeNode 11 72 8 [6,1,0,4,0,5,0,2,0,3] [] [] t31333 = true := by
  dsimp only [t31333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61403_ok,t61404_ok,t61405_ok,t61406_ok,t61407_ok]
  decide +kernel
def t31332 : CertTree := (.branch false t61398 [(2,t61399),(5,t61400),(6,t61401),(8,t61402)])
theorem t31332_ok : checkTreeNode 11 72 8 [6,1,0,4,5,0,0,2,0,3] [] [] t31332 = true := by
  dsimp only [t31332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61398_ok,t61399_ok,t61400_ok,t61401_ok,t61402_ok]
  decide +kernel
def t31331 : CertTree := (.branch false t61393 [(2,t61394),(4,t61395),(5,t61396),(6,t61397)])
theorem t31331_ok : checkTreeNode 11 72 8 [5,1,0,4,0,0,0,2,7,3] [] [] t31331 = true := by
  dsimp only [t31331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61393_ok,t61394_ok,t61395_ok,t61396_ok,t61397_ok]
  decide +kernel
def t31330 : CertTree := (.branch false t61388 [(2,t61389),(4,t61390),(5,t61391),(8,t61392)])
theorem t31330_ok : checkTreeNode 11 72 8 [5,1,0,4,0,0,7,2,0,3] [] [] t31330 = true := by
  dsimp only [t31330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61388_ok,t61389_ok,t61390_ok,t61391_ok,t61392_ok]
  decide +kernel
def t31329 : CertTree := (.branch false t61383 [(2,t61384),(4,t61385),(6,t61386),(8,t61387)])
theorem t31329_ok : checkTreeNode 11 72 8 [5,1,0,4,0,7,0,2,0,3] [] [] t31329 = true := by
  dsimp only [t31329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61383_ok,t61384_ok,t61385_ok,t61386_ok,t61387_ok]
  decide +kernel
def t31328 : CertTree := (.branch false t61378 [(2,t61379),(5,t61380),(6,t61381),(8,t61382)])
theorem t31328_ok : checkTreeNode 11 72 8 [5,1,0,4,7,0,0,2,0,3] [] [] t31328 = true := by
  dsimp only [t31328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61378_ok,t61379_ok,t61380_ok,t61381_ok,t61382_ok]
  decide +kernel
def t31327 : CertTree := (.dual 10001 [(1667,p 0x2a52504513462902946),(833,p 0x152928227962948)] [])
theorem t31327_ok : checkTreeNode 11 72 8 [5,1,7,4,0,0,0,2,0,3] [] [] t31327 = true := by
  decide +kernel
def t31326 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t31326_ok : checkTreeNode 11 72 8 [5,1,0,4,0,0,0,2,0,3] [7] [] t31326 = true := by
  decide +kernel
def t13165 : CertTree := (.conflictDup 4 6 8 10)
theorem t13165_ok : checkTreeNode 11 72 7 [0,1,0,0,4,5,0,2,6,3] [] [] t13165 = true := by
  decide +kernel
def t13164 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t13164_ok : checkTreeNode 11 72 7 [0,1,0,0,4,5,6,2,0,3] [] [] t13164 = true := by
  decide +kernel
def t13163 : CertTree := (.dual 10003 [(748,p 0xa94941528e612728839068c310d),(93,p 0x2a525044739868c310b),(724,p 0xa949405)] [])
theorem t13163_ok : checkTreeNode 11 72 7 [0,1,0,6,4,5,0,2,0,3] [] [] t13163 = true := by
  decide +kernel
def t13162 : CertTree := (.dual 9999 [(833,p 0xa94941524e610728d18830c410b),(834,p 0xa9494111ce6084207),(277,p 0xa929405),(2778,p 0x3)] [])
theorem t13162_ok : checkTreeNode 11 72 7 [0,1,6,0,4,5,0,2,0,3] [] [] t13162 = true := by
  decide +kernel
def t13161 : CertTree := (.advance 0 2 t31341)
theorem t13161_ok : checkTreeNode 11 72 7 [6,1,0,0,4,5,0,2,0,3] [] [] t13161 = true := by
  dsimp only [t13161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31341_ok]
  decide +kernel
def t13160 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e68a310b),(2,p 0x1529282a41cc1ce51a5883109),(2,p 0xa94940f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t13160_ok : checkTreeNode 11 72 7 [0,1,0,0,4,5,0,2,0,3] [6] [] t13160 = true := by
  decide +kernel
def t13159 : CertTree := (.conflictDup 3 5 8 10)
theorem t13159_ok : checkTreeNode 11 72 7 [0,1,0,5,4,0,0,2,6,3] [] [] t13159 = true := by
  decide +kernel
def t13158 : CertTree := (.dual 10000 [(1111,p 0xa94940a49c890628731058a310b),(370,p 0x1525280c6305),(741,p 0x29290c6305),(371,p 0x149485)] [])
theorem t13158_ok : checkTreeNode 11 72 7 [0,1,0,5,4,0,6,2,0,3] [] [] t13158 = true := by
  decide +kernel
def t13157 : CertTree := (.dual 10003 [(748,p 0xa94941528e612728839068c310d),(93,p 0x2a525044739868c310b),(724,p 0xa949405)] [])
theorem t13157_ok : checkTreeNode 11 72 7 [0,1,0,5,4,6,0,2,0,3] [] [] t13157 = true := by
  decide +kernel
def t13156 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13156_ok : checkTreeNode 11 72 7 [0,1,6,5,4,0,0,2,0,3] [] [] t13156 = true := by
  decide +kernel
def t13155 : CertTree := (.advance 0 2 t31340)
theorem t13155_ok : checkTreeNode 11 72 7 [6,1,0,5,4,0,0,2,0,3] [] [] t13155 = true := by
  dsimp only [t13155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31340_ok]
  decide +kernel
def t13154 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731068a310b),(2,p 0x1529282a88e62863105883109),(2,p 0xa94940f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13154_ok : checkTreeNode 11 72 7 [0,1,0,5,4,0,0,2,0,3] [6] [] t13154 = true := by
  decide +kernel
def t13153 : CertTree := (.branch false t31334 [(2,t31335),(3,t31336),(5,t31337),(6,t31338),(8,t31339)])
theorem t13153_ok : checkTreeNode 11 72 7 [5,1,0,0,4,0,0,2,0,3] [] [] t13153 = true := by
  dsimp only [t13153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31334_ok,t31335_ok,t31336_ok,t31337_ok,t31338_ok,t31339_ok]
  decide +kernel
def t13152 : CertTree := (.dual 10 [(1,p 0x2641cc3462904883109),(1,p 0x2641cc3462904883105),(2,p 0xa5285)] [])
theorem t13152_ok : checkTreeNode 11 72 7 [0,1,0,4,0,5,0,2,6,3] [] [] t13152 = true := by
  decide +kernel
def t13151 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t13151_ok : checkTreeNode 11 72 7 [0,1,0,4,0,5,6,2,0,3] [] [] t13151 = true := by
  decide +kernel
def t13150 : CertTree := (.dual 10003 [(748,p 0xa94941528e612728839068c310d),(93,p 0x2a525044739868c310b),(724,p 0xa949405)] [])
theorem t13150_ok : checkTreeNode 11 72 7 [0,1,0,4,6,5,0,2,0,3] [] [] t13150 = true := by
  decide +kernel
def t13149 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t13149_ok : checkTreeNode 11 72 7 [0,1,6,4,0,5,0,2,0,3] [] [] t13149 = true := by
  decide +kernel
def t13148 : CertTree := (.advance 0 2 t31333)
theorem t13148_ok : checkTreeNode 11 72 7 [6,1,0,4,0,5,0,2,0,3] [] [] t13148 = true := by
  dsimp only [t13148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31333_ok]
  decide +kernel
def t13147 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t13147_ok : checkTreeNode 11 72 7 [0,1,0,4,0,5,0,2,0,3] [6] [] t13147 = true := by
  decide +kernel
def t13146 : CertTree := (.conflictDup 3 5 8 10)
theorem t13146_ok : checkTreeNode 11 72 7 [0,1,0,4,5,0,0,2,6,3] [] [] t13146 = true := by
  decide +kernel
def t13145 : CertTree := (.dual 10000 [(1111,p 0xa94940a49c890628731058a310b),(370,p 0x1525280c6305),(741,p 0x29290c6305),(371,p 0x149485)] [])
theorem t13145_ok : checkTreeNode 11 72 7 [0,1,0,4,5,0,6,2,0,3] [] [] t13145 = true := by
  decide +kernel
def t13144 : CertTree := (.dual 10000 [(756,p 0xa94941528e612728839068c310d),(84,p 0xa94940839c68c310b),(715,p 0xa949405)] [])
theorem t13144_ok : checkTreeNode 11 72 7 [0,1,0,4,5,6,0,2,0,3] [] [] t13144 = true := by
  decide +kernel
def t13143 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13143_ok : checkTreeNode 11 72 7 [0,1,6,4,5,0,0,2,0,3] [] [] t13143 = true := by
  decide +kernel
def t13142 : CertTree := (.advance 0 2 t31332)
theorem t13142_ok : checkTreeNode 11 72 7 [6,1,0,4,5,0,0,2,0,3] [] [] t13142 = true := by
  dsimp only [t13142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31332_ok]
  decide +kernel
def t13141 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731068a310b),(2,p 0x1529282a88e62863105883109),(2,p 0xa94940f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13141_ok : checkTreeNode 11 72 7 [0,1,0,4,5,0,0,2,0,3] [6] [] t13141 = true := by
  decide +kernel
def t13140 : CertTree := (.branch false t31326 [(2,t31327),(4,t31328),(5,t31329),(6,t31330),(8,t31331)])
theorem t13140_ok : checkTreeNode 11 72 7 [5,1,0,4,0,0,0,2,0,3] [] [] t13140 = true := by
  dsimp only [t13140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31326_ok,t31327_ok,t31328_ok,t31329_ok,t31330_ok,t31331_ok]
  decide +kernel
def t4236 : CertTree := (.dual 2 [(1,p 0x44d18c5163863105)] [])
theorem t4236_ok : checkTreeNode 11 72 6 [0,1,0,0,4,0,0,2,5,3] [] [] t4236 = true := by
  decide +kernel
def t4235 : CertTree := (.dual 10000 [(667,p 0x15292814939320c51e58a3109),(666,p 0x15292814939120c51658a3107),(1334,p 0x129485),(1333,p 0x5)] [])
theorem t4235_ok : checkTreeNode 11 72 6 [0,1,0,0,4,0,5,2,0,3] [] [] t4235 = true := by
  decide +kernel
def t4234 : CertTree := (.branch false t13160 [(0,t13161),(2,t13162),(3,t13163),(6,t13164),(8,t13165)])
theorem t4234_ok : checkTreeNode 11 72 6 [0,1,0,0,4,5,0,2,0,3] [] [] t4234 = true := by
  dsimp only [t4234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13160_ok,t13161_ok,t13162_ok,t13163_ok,t13164_ok,t13165_ok]
  decide +kernel
def t4233 : CertTree := (.branch false t13154 [(0,t13155),(2,t13156),(5,t13157),(6,t13158),(8,t13159)])
theorem t4233_ok : checkTreeNode 11 72 6 [0,1,0,5,4,0,0,2,0,3] [] [] t4233 = true := by
  dsimp only [t4233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13154_ok,t13155_ok,t13156_ok,t13157_ok,t13158_ok,t13159_ok]
  decide +kernel
def t4232 : CertTree := (.dual 10000 [(333,p 0x1529282a890628d18830c410b),(667,p 0x1529282a890628d14830a4109),(1000,p 0x2a525044d18c5084207),(333,p 0xc6305),(2000,p 0x3)] [])
theorem t4232_ok : checkTreeNode 11 72 6 [0,1,5,0,4,0,0,2,0,3] [] [] t4232 = true := by
  decide +kernel
def t4231 : CertTree := (.advance 0 2 t13153)
theorem t4231_ok : checkTreeNode 11 72 6 [5,1,0,0,4,0,0,2,0,3] [] [] t4231 = true := by
  dsimp only [t4231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13153_ok]
  decide +kernel
def t4230 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e68a310b),(2,p 0x2a52505511cc51a5883109),(2,p 0x2a52503cf18c5163863107),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t4230_ok : checkTreeNode 11 72 6 [0,1,0,0,4,0,0,2,0,3] [5] [] t4230 = true := by
  decide +kernel
def t4229 : CertTree := (.dual 10002 [(1667,p 0x5513462904883109),(1666,p 0x1a58a5205)] [])
theorem t4229_ok : checkTreeNode 11 72 6 [0,1,0,4,0,0,0,2,5,3] [] [] t4229 = true := by
  decide +kernel
def t4228 : CertTree := (.dual 9999 [(485,p 0x15292814939544829058a310b),(389,p 0x1529281493913c62905883109),(582,p 0x1529281493913452904883107),(292,p 0x94a458a5205)] [])
theorem t4228_ok : checkTreeNode 11 72 6 [0,1,0,4,0,0,5,2,0,3] [] [] t4228 = true := by
  decide +kernel
def t4227 : CertTree := (.branch false t13147 [(0,t13148),(2,t13149),(4,t13150),(6,t13151),(8,t13152)])
theorem t4227_ok : checkTreeNode 11 72 6 [0,1,0,4,0,5,0,2,0,3] [] [] t4227 = true := by
  dsimp only [t4227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13147_ok,t13148_ok,t13149_ok,t13150_ok,t13151_ok,t13152_ok]
  decide +kernel
def t4226 : CertTree := (.branch false t13141 [(0,t13142),(2,t13143),(5,t13144),(6,t13145),(8,t13146)])
theorem t4226_ok : checkTreeNode 11 72 6 [0,1,0,4,5,0,0,2,0,3] [] [] t4226 = true := by
  dsimp only [t4226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13141_ok,t13142_ok,t13143_ok,t13144_ok,t13145_ok,t13146_ok]
  decide +kernel
def t4225 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a30a510b),(2,p 0xa94941544f18a40a5189),(2,p 0x54a4a079e68a5207),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t4225_ok : checkTreeNode 11 72 6 [0,1,5,4,0,0,0,2,0,3] [] [] t4225 = true := by
  decide +kernel
def t4224 : CertTree := (.advance 0 2 t13140)
theorem t4224_ok : checkTreeNode 11 72 6 [5,1,0,4,0,0,0,2,0,3] [] [] t4224 = true := by
  dsimp only [t4224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13140_ok]
  decide +kernel
def t4223 : CertTree := (.dual 30 [(1,p 0x2a525055544729068a310b),(2,p 0x2a52505513c62905883109),(2,p 0x2a52503cf3452903863107),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t4223_ok : checkTreeNode 11 72 6 [0,1,0,4,0,0,0,2,0,3] [5] [] t4223 = true := by
  decide +kernel
def t1041 : CertTree := (.branch false t4230 [(0,t4231),(2,t4232),(3,t4233),(5,t4234),(6,t4235),(8,t4236)])
theorem t1041_ok : checkTreeNode 11 72 5 [0,1,0,0,4,0,0,2,0,3] [] [] t1041 = true := by
  dsimp only [t1041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4230_ok,t4231_ok,t4232_ok,t4233_ok,t4234_ok,t4235_ok,t4236_ok]
  decide +kernel
def t1040 : CertTree := (.branch false t4223 [(0,t4224),(2,t4225),(4,t4226),(5,t4227),(6,t4228),(8,t4229)])
theorem t1040_ok : checkTreeNode 11 72 5 [0,1,0,4,0,0,0,2,0,3] [] [] t1040 = true := by
  dsimp only [t1040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4223_ok,t4224_ok,t4225_ok,t4226_ok,t4227_ok,t4228_ok,t4229_ok]
  decide +kernel
end Pure11L72
