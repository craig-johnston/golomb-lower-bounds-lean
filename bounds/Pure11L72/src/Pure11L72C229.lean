import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229556 : CertTree := (.conflictDup 3 7 7 9)
theorem t229556_ok : checkTreeNode 11 72 17 [5,1,13,10,8,4,3,16,9,2] [] [] t229556 = true := by
  decide +kernel
def t229555 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t229555_ok : checkTreeNode 11 72 17 [5,1,13,10,8,4,3,0,9,2] [16] [] t229555 = true := by
  decide +kernel
def t227887 : CertTree := (.branch false t229555 [(7,t229556)])
theorem t227887_ok : checkTreeNode 11 72 16 [5,1,13,10,8,4,3,0,9,2] [] [] t227887 = true := by
  dsimp only [t227887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229555_ok,t229556_ok]
  decide +kernel
def t224682 : CertTree := (.advance 4 7 t227887)
theorem t224682_ok : checkTreeNode 11 72 15 [5,1,13,10,8,4,3,0,9,2] [] [] t224682 = true := by
  dsimp only [t224682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227887_ok]
  decide +kernel
def t224681 : CertTree := (.conflictDup 3 7 7 10)
theorem t224681_ok : checkTreeNode 11 72 15 [5,1,9,8,12,4,3,14,11,2] [] [] t224681 = true := by
  decide +kernel
def t224680 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224680_ok : checkTreeNode 11 72 15 [5,1,9,8,12,4,3,0,11,2] [14] [] t224680 = true := by
  decide +kernel
def t217407 : CertTree := (.conflictDup 1 4 7 9)
theorem t217407_ok : checkTreeNode 11 72 14 [5,1,11,9,0,4,3,13,8,2] [] [] t217407 = true := by
  decide +kernel
def t217406 : CertTree := (.conflictDup 2 4 4 7)
theorem t217406_ok : checkTreeNode 11 72 14 [5,1,11,9,13,4,3,0,8,2] [] [] t217406 = true := by
  decide +kernel
def t217405 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t217405_ok : checkTreeNode 11 72 14 [5,1,11,9,0,4,3,0,8,2] [13] [] t217405 = true := by
  decide +kernel
def t217404 : CertTree := (.conflictDup 3 6 7 9)
theorem t217404_ok : checkTreeNode 11 72 14 [5,1,0,10,8,4,3,13,9,2] [] [] t217404 = true := by
  decide +kernel
def t217403 : CertTree := (.advance 1 3 t224682)
theorem t217403_ok : checkTreeNode 11 72 14 [5,1,13,10,8,4,3,0,9,2] [] [] t217403 = true := by
  dsimp only [t217403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224682_ok]
  decide +kernel
def t217402 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217402_ok : checkTreeNode 11 72 14 [5,1,0,10,8,4,3,0,9,2] [13] [] t217402 = true := by
  decide +kernel
def t217401 : CertTree := (.conflictDup 2 4 7 9)
theorem t217401_ok : checkTreeNode 11 72 14 [5,1,13,8,10,4,3,12,9,2] [] [] t217401 = true := by
  decide +kernel
def t217400 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217400_ok : checkTreeNode 11 72 14 [5,1,0,8,10,4,3,12,9,2] [13] [] t217400 = true := by
  decide +kernel
def t217399 : CertTree := (.branch false t224680 [(7,t224681)])
theorem t217399_ok : checkTreeNode 11 72 14 [5,1,9,8,12,4,3,0,11,2] [] [] t217399 = true := by
  dsimp only [t217399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224680_ok,t224681_ok]
  decide +kernel
def t202713 : CertTree := (.conflictDup 5 7 8 10)
theorem t202713_ok : checkTreeNode 11 72 13 [5,1,9,0,8,11,3,4,12,2] [] [] t202713 = true := by
  decide +kernel
def t202712 : CertTree := (.conflictDup 1 4 4 7)
theorem t202712_ok : checkTreeNode 11 72 13 [5,1,9,12,8,11,3,4,0,2] [] [] t202712 = true := by
  decide +kernel
def t202711 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202711_ok : checkTreeNode 11 72 13 [5,1,9,0,8,11,3,4,0,2] [12] [] t202711 = true := by
  decide +kernel
def t202710 : CertTree := (.conflictDup 3 5 7 9)
theorem t202710_ok : checkTreeNode 11 72 13 [5,1,0,11,9,4,3,12,8,2] [] [] t202710 = true := by
  decide +kernel
def t202709 : CertTree := (.conflictDup 1 3 4 6)
theorem t202709_ok : checkTreeNode 11 72 13 [5,1,12,11,9,4,3,0,8,2] [] [] t202709 = true := by
  decide +kernel
def t202708 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202708_ok : checkTreeNode 11 72 13 [5,1,0,11,9,4,3,0,8,2] [12] [] t202708 = true := by
  decide +kernel
def t202707 : CertTree := (.conflictDup 3 5 7 10)
theorem t202707_ok : checkTreeNode 11 72 13 [5,1,0,9,12,4,3,11,8,2] [] [] t202707 = true := by
  decide +kernel
def t202706 : CertTree := (.conflictDup 2 4 7 10)
theorem t202706_ok : checkTreeNode 11 72 13 [5,1,12,9,0,4,3,11,8,2] [] [] t202706 = true := by
  decide +kernel
def t202705 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202705_ok : checkTreeNode 11 72 13 [5,1,0,9,0,4,3,11,8,2] [12] [] t202705 = true := by
  decide +kernel
def t202704 : CertTree := (.conflictDup 3 5 7 9)
theorem t202704_ok : checkTreeNode 11 72 13 [5,1,0,9,11,4,3,12,8,2] [] [] t202704 = true := by
  decide +kernel
def t202703 : CertTree := (.conflictDup 0 3 4 7)
theorem t202703_ok : checkTreeNode 11 72 13 [5,1,12,9,11,4,3,0,8,2] [] [] t202703 = true := by
  decide +kernel
def t202702 : CertTree := (.dual 9998 [(833,p 0x54a41c520c24418820c2),(2500,p 0x21080e18c4)] [])
theorem t202702_ok : checkTreeNode 11 72 13 [5,1,0,9,11,4,3,0,8,2] [12] [] t202702 = true := by
  decide +kernel
def t202701 : CertTree := (.branch false t217405 [(4,t217406),(7,t217407)])
theorem t202701_ok : checkTreeNode 11 72 13 [5,1,11,9,0,4,3,0,8,2] [] [] t202701 = true := by
  dsimp only [t202701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217405_ok,t217406_ok,t217407_ok]
  decide +kernel
def t202700 : CertTree := (.branch false t217402 [(2,t217403),(7,t217404)])
theorem t202700_ok : checkTreeNode 11 72 13 [5,1,0,10,8,4,3,0,9,2] [] [] t202700 = true := by
  dsimp only [t202700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217402_ok,t217403_ok,t217404_ok]
  decide +kernel
def t202699 : CertTree := (.branch false t217400 [(2,t217401)])
theorem t202699_ok : checkTreeNode 11 72 13 [5,1,0,8,10,4,3,12,9,2] [] [] t202699 = true := by
  dsimp only [t202699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217400_ok,t217401_ok]
  decide +kernel
def t202698 : CertTree := (.conflictDup 0 3 3 5)
theorem t202698_ok : checkTreeNode 11 72 13 [5,1,12,8,10,4,3,0,9,2] [] [] t202698 = true := by
  decide +kernel
def t202697 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202697_ok : checkTreeNode 11 72 13 [5,1,0,8,10,4,3,0,9,2] [12] [] t202697 = true := by
  decide +kernel
def t202696 : CertTree := (.conflictDup 0 4 7 9)
theorem t202696_ok : checkTreeNode 11 72 13 [5,1,9,8,0,4,3,12,11,2] [] [] t202696 = true := by
  decide +kernel
def t202695 : CertTree := (.advance 8 10 t217399)
theorem t202695_ok : checkTreeNode 11 72 13 [5,1,9,8,12,4,3,0,11,2] [] [] t202695 = true := by
  dsimp only [t202695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217399_ok]
  decide +kernel
def t202694 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t202694_ok : checkTreeNode 11 72 13 [5,1,9,8,0,4,3,0,11,2] [12] [] t202694 = true := by
  decide +kernel
def t202693 : CertTree := (.conflictDup 1 4 5 8)
theorem t202693_ok : checkTreeNode 11 72 13 [5,1,8,10,0,4,3,12,11,2] [] [] t202693 = true := by
  decide +kernel
def t202692 : CertTree := (.conflictDup 1 4 4 7)
theorem t202692_ok : checkTreeNode 11 72 13 [5,1,8,10,12,4,3,0,11,2] [] [] t202692 = true := by
  decide +kernel
def t202691 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t202691_ok : checkTreeNode 11 72 13 [5,1,8,10,0,4,3,0,11,2] [12] [] t202691 = true := by
  decide +kernel
def t176409 : CertTree := (.conflictDup 0 3 7 9)
theorem t176409_ok : checkTreeNode 11 72 12 [5,1,9,0,8,0,3,4,11,2] [] [] t176409 = true := by
  decide +kernel
def t176408 : CertTree := (.branch false t202711 [(3,t202712),(8,t202713)])
theorem t176408_ok : checkTreeNode 11 72 12 [5,1,9,0,8,11,3,4,0,2] [] [] t176408 = true := by
  dsimp only [t176408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202711_ok,t202712_ok,t202713_ok]
  decide +kernel
def t176407 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t176407_ok : checkTreeNode 11 72 12 [5,1,9,11,8,0,3,4,0,2] [] [] t176407 = true := by
  decide +kernel
def t176406 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t176406_ok : checkTreeNode 11 72 12 [5,1,9,0,8,0,3,4,0,2] [11] [] t176406 = true := by
  decide +kernel
def t176405 : CertTree := (.dual 10002 [(1429,p 0xf24418818c2),(1428,p 0x48e18c4)] [])
theorem t176405_ok : checkTreeNode 11 72 12 [5,1,0,0,9,4,3,11,8,2] [] [] t176405 = true := by
  decide +kernel
def t176404 : CertTree := (.branch false t202708 [(2,t202709),(7,t202710)])
theorem t176404_ok : checkTreeNode 11 72 12 [5,1,0,11,9,4,3,0,8,2] [] [] t176404 = true := by
  dsimp only [t176404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202708_ok,t202709_ok,t202710_ok]
  decide +kernel
def t176403 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t176403_ok : checkTreeNode 11 72 12 [5,1,11,0,9,4,3,0,8,2] [] [] t176403 = true := by
  decide +kernel
def t176402 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t176402_ok : checkTreeNode 11 72 12 [5,1,0,0,9,4,3,0,8,2] [11] [] t176402 = true := by
  decide +kernel
def t176401 : CertTree := (.branch false t202705 [(2,t202706),(4,t202707)])
theorem t176401_ok : checkTreeNode 11 72 12 [5,1,0,9,0,4,3,11,8,2] [] [] t176401 = true := by
  dsimp only [t176401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202705_ok,t202706_ok,t202707_ok]
  decide +kernel
def t176400 : CertTree := (.branch false t202702 [(2,t202703),(7,t202704)])
theorem t176400_ok : checkTreeNode 11 72 12 [5,1,0,9,11,4,3,0,8,2] [] [] t176400 = true := by
  dsimp only [t176400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202702_ok,t202703_ok,t202704_ok]
  decide +kernel
def t176399 : CertTree := (.advance 1 3 t202701)
theorem t176399_ok : checkTreeNode 11 72 12 [5,1,11,9,0,4,3,0,8,2] [] [] t176399 = true := by
  dsimp only [t176399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202701_ok]
  decide +kernel
def t176398 : CertTree := (.dual 10 [(1,p 0x2a520e25061e394824418820c2),(2,p 0x421018a50e18c4)] [])
theorem t176398_ok : checkTreeNode 11 72 12 [5,1,0,9,0,4,3,0,8,2] [11] [] t176398 = true := by
  decide +kernel
def t176397 : CertTree := (.advance 4 6 t202700)
theorem t176397_ok : checkTreeNode 11 72 12 [5,1,0,10,8,4,3,0,9,2] [] [] t176397 = true := by
  dsimp only [t176397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202700_ok]
  decide +kernel
def t176396 : CertTree := (.branch false t202697 [(2,t202698),(7,t202699)])
theorem t176396_ok : checkTreeNode 11 72 12 [5,1,0,8,10,4,3,0,9,2] [] [] t176396 = true := by
  dsimp only [t176396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202697_ok,t202698_ok,t202699_ok]
  decide +kernel
def t176395 : CertTree := (.conflictDup 3 6 7 9)
theorem t176395_ok : checkTreeNode 11 72 12 [5,1,0,8,9,4,3,11,10,2] [] [] t176395 = true := by
  decide +kernel
def t176394 : CertTree := (.conflictDup 1 3 8 10)
theorem t176394_ok : checkTreeNode 11 72 12 [5,1,11,8,9,4,3,0,10,2] [] [] t176394 = true := by
  decide +kernel
def t176393 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176393_ok : checkTreeNode 11 72 12 [5,1,0,8,9,4,3,0,10,2] [11] [] t176393 = true := by
  decide +kernel
def t176392 : CertTree := (.branch false t202694 [(4,t202695),(7,t202696)])
theorem t176392_ok : checkTreeNode 11 72 12 [5,1,9,8,0,4,3,0,11,2] [] [] t176392 = true := by
  dsimp only [t176392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202694_ok,t202695_ok,t202696_ok]
  decide +kernel
def t176391 : CertTree := (.conflictDup 1 4 5 8)
theorem t176391_ok : checkTreeNode 11 72 12 [5,1,9,8,0,4,3,11,0,2] [] [] t176391 = true := by
  decide +kernel
def t176390 : CertTree := (.conflictDup 1 4 4 7)
theorem t176390_ok : checkTreeNode 11 72 12 [5,1,9,8,11,4,3,0,0,2] [] [] t176390 = true := by
  decide +kernel
def t176389 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t176389_ok : checkTreeNode 11 72 12 [5,1,9,8,0,4,3,0,0,2] [11] [] t176389 = true := by
  decide +kernel
def t176388 : CertTree := (.branch false t202691 [(4,t202692),(7,t202693)])
theorem t176388_ok : checkTreeNode 11 72 12 [5,1,8,10,0,4,3,0,11,2] [] [] t176388 = true := by
  dsimp only [t176388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202691_ok,t202692_ok,t202693_ok]
  decide +kernel
def t176387 : CertTree := (.conflictDup 0 3 6 8)
theorem t176387_ok : checkTreeNode 11 72 12 [5,1,8,10,0,4,3,11,0,2] [] [] t176387 = true := by
  decide +kernel
def t176386 : CertTree := (.conflictDup 2 4 4 7)
theorem t176386_ok : checkTreeNode 11 72 12 [5,1,8,10,11,4,3,0,0,2] [] [] t176386 = true := by
  decide +kernel
def t176385 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t176385_ok : checkTreeNode 11 72 12 [5,1,8,10,0,4,3,0,0,2] [11] [] t176385 = true := by
  decide +kernel
def t141967 : CertTree := (.conflictDup 5 7 8 10)
theorem t141967_ok : checkTreeNode 11 72 11 [5,1,0,0,8,9,3,4,10,2] [] [] t141967 = true := by
  decide +kernel
def t141966 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t141966_ok : checkTreeNode 11 72 11 [5,1,0,10,8,9,3,4,0,2] [] [] t141966 = true := by
  decide +kernel
def t141965 : CertTree := (.conflictDup 0 3 5 8)
theorem t141965_ok : checkTreeNode 11 72 11 [5,1,10,0,8,9,3,4,0,2] [] [] t141965 = true := by
  decide +kernel
def t141964 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t141964_ok : checkTreeNode 11 72 11 [5,1,0,0,8,9,3,4,0,2] [10] [] t141964 = true := by
  decide +kernel
def t141963 : CertTree := (.conflictDup 3 5 6 9)
theorem t141963_ok : checkTreeNode 11 72 11 [5,1,0,9,8,0,3,4,10,2] [] [] t141963 = true := by
  decide +kernel
def t141962 : CertTree := (.conflictDup 3 5 5 8)
theorem t141962_ok : checkTreeNode 11 72 11 [5,1,0,9,8,10,3,4,0,2] [] [] t141962 = true := by
  decide +kernel
def t141961 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e4483143188),(834,p 0x2a5250292722398a)] [])
theorem t141961_ok : checkTreeNode 11 72 11 [5,1,10,9,8,0,3,4,0,2] [] [] t141961 = true := by
  decide +kernel
def t141960 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t141960_ok : checkTreeNode 11 72 11 [5,1,0,9,8,0,3,4,0,2] [10] [] t141960 = true := by
  decide +kernel
def t141959 : CertTree := (.branch false t176406 [(3,t176407),(5,t176408),(8,t176409)])
theorem t141959_ok : checkTreeNode 11 72 11 [5,1,9,0,8,0,3,4,0,2] [] [] t141959 = true := by
  dsimp only [t141959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176406_ok,t176407_ok,t176408_ok,t176409_ok]
  decide +kernel
def t141958 : CertTree := (.conflictDup 5 7 8 10)
theorem t141958_ok : checkTreeNode 11 72 11 [5,1,0,8,0,9,3,4,10,2] [] [] t141958 = true := by
  decide +kernel
def t141957 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t141957_ok : checkTreeNode 11 72 11 [5,1,0,8,10,9,3,4,0,2] [] [] t141957 = true := by
  decide +kernel
def t141956 : CertTree := (.conflictDup 0 3 5 8)
theorem t141956_ok : checkTreeNode 11 72 11 [5,1,10,8,0,9,3,4,0,2] [] [] t141956 = true := by
  decide +kernel
def t141955 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t141955_ok : checkTreeNode 11 72 11 [5,1,0,8,0,9,3,4,0,2] [10] [] t141955 = true := by
  decide +kernel
def t141954 : CertTree := (.conflictDup 3 5 6 9)
theorem t141954_ok : checkTreeNode 11 72 11 [5,1,0,8,9,0,3,4,10,2] [] [] t141954 = true := by
  decide +kernel
def t141953 : CertTree := (.conflictDup 3 5 5 8)
theorem t141953_ok : checkTreeNode 11 72 11 [5,1,0,8,9,10,3,4,0,2] [] [] t141953 = true := by
  decide +kernel
def t141952 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t141952_ok : checkTreeNode 11 72 11 [5,1,10,8,9,0,3,4,0,2] [] [] t141952 = true := by
  decide +kernel
def t141951 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t141951_ok : checkTreeNode 11 72 11 [5,1,0,8,9,0,3,4,0,2] [10] [] t141951 = true := by
  decide +kernel
def t141950 : CertTree := (.branch false t176402 [(2,t176403),(3,t176404),(7,t176405)])
theorem t141950_ok : checkTreeNode 11 72 11 [5,1,0,0,9,4,3,0,8,2] [] [] t141950 = true := by
  dsimp only [t141950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176402_ok,t176403_ok,t176404_ok,t176405_ok]
  decide +kernel
def t141949 : CertTree := (.branch false t176398 [(2,t176399),(4,t176400),(7,t176401)])
theorem t141949_ok : checkTreeNode 11 72 11 [5,1,0,9,0,4,3,0,8,2] [] [] t141949 = true := by
  dsimp only [t141949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176398_ok,t176399_ok,t176400_ok,t176401_ok]
  decide +kernel
def t141948 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(714,p 0x14a50e18c4),(2143,p 0x294a)] [])
theorem t141948_ok : checkTreeNode 11 72 11 [5,1,0,9,0,4,3,8,10,2] [] [] t141948 = true := by
  decide +kernel
def t141947 : CertTree := (.dual 16 [(1,p 0xa94940a49c524c34518828c2),(1,p 0xa94940a49c524c24418820c2)] [])
theorem t141947_ok : checkTreeNode 11 72 11 [5,1,0,9,10,4,3,8,0,2] [] [] t141947 = true := by
  decide +kernel
def t141946 : CertTree := (.conflictDup 1 3 6 8)
theorem t141946_ok : checkTreeNode 11 72 11 [5,1,10,9,0,4,3,8,0,2] [] [] t141946 = true := by
  decide +kernel
def t141945 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t141945_ok : checkTreeNode 11 72 11 [5,1,0,9,0,4,3,8,0,2] [10] [] t141945 = true := by
  decide +kernel
def t141944 : CertTree := (.dual 11 [(1,p 0xd24418818c2),(2,p 0xb1c318818c2)] [])
theorem t141944_ok : checkTreeNode 11 72 11 [5,1,0,0,8,4,3,10,9,2] [] [] t141944 = true := by
  decide +kernel
def t141943 : CertTree := (.advance 8 10 t176397)
theorem t141943_ok : checkTreeNode 11 72 11 [5,1,0,10,8,4,3,0,9,2] [] [] t141943 = true := by
  dsimp only [t141943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176397_ok]
  decide +kernel
def t141942 : CertTree := (.conflictDup 1 3 8 10)
theorem t141942_ok : checkTreeNode 11 72 11 [5,1,10,0,8,4,3,0,9,2] [] [] t141942 = true := by
  decide +kernel
def t141941 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t141941_ok : checkTreeNode 11 72 11 [5,1,0,0,8,4,3,0,9,2] [10] [] t141941 = true := by
  decide +kernel
def t141940 : CertTree := (.conflictDup 4 6 8 10)
theorem t141940_ok : checkTreeNode 11 72 11 [5,1,0,9,8,4,3,0,10,2] [] [] t141940 = true := by
  decide +kernel
def t141939 : CertTree := (.conflictDup 3 5 5 8)
theorem t141939_ok : checkTreeNode 11 72 11 [5,1,0,9,8,4,3,10,0,2] [] [] t141939 = true := by
  decide +kernel
def t141938 : CertTree := (.dual 4 [(2,p 0xaa2420e)] [])
theorem t141938_ok : checkTreeNode 11 72 11 [5,1,10,9,8,4,3,0,0,2] [] [] t141938 = true := by
  decide +kernel
def t141937 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t141937_ok : checkTreeNode 11 72 11 [5,1,0,9,8,4,3,0,0,2] [10] [] t141937 = true := by
  decide +kernel
def t141936 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t141936_ok : checkTreeNode 11 72 11 [5,1,0,8,0,4,3,10,9,2] [] [] t141936 = true := by
  decide +kernel
def t141935 : CertTree := (.advance 8 10 t176396)
theorem t141935_ok : checkTreeNode 11 72 11 [5,1,0,8,10,4,3,0,9,2] [] [] t141935 = true := by
  dsimp only [t141935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176396_ok]
  decide +kernel
def t141934 : CertTree := (.conflictDup 1 3 8 10)
theorem t141934_ok : checkTreeNode 11 72 11 [5,1,10,8,0,4,3,0,9,2] [] [] t141934 = true := by
  decide +kernel
def t141933 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(714,p 0x14a50e18c4),(2143,p 0x294a)] [])
theorem t141933_ok : checkTreeNode 11 72 11 [5,1,0,8,0,4,3,0,9,2] [10] [] t141933 = true := by
  decide +kernel
def t141932 : CertTree := (.conflictDup 6 8 8 10)
theorem t141932_ok : checkTreeNode 11 72 11 [5,1,0,8,0,4,3,9,10,2] [] [] t141932 = true := by
  decide +kernel
def t141931 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t141931_ok : checkTreeNode 11 72 11 [5,1,0,8,10,4,3,9,0,2] [] [] t141931 = true := by
  decide +kernel
def t141930 : CertTree := (.conflictDup 0 3 5 8)
theorem t141930_ok : checkTreeNode 11 72 11 [5,1,10,8,0,4,3,9,0,2] [] [] t141930 = true := by
  decide +kernel
def t141929 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t141929_ok : checkTreeNode 11 72 11 [5,1,0,8,0,4,3,9,0,2] [10] [] t141929 = true := by
  decide +kernel
def t141928 : CertTree := (.branch false t176393 [(2,t176394),(7,t176395)])
theorem t141928_ok : checkTreeNode 11 72 11 [5,1,0,8,9,4,3,0,10,2] [] [] t141928 = true := by
  dsimp only [t141928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176393_ok,t176394_ok,t176395_ok]
  decide +kernel
def t141927 : CertTree := (.conflictDup 4 6 6 8)
theorem t141927_ok : checkTreeNode 11 72 11 [5,1,0,8,9,4,3,10,0,2] [] [] t141927 = true := by
  decide +kernel
def t141926 : CertTree := (.conflictDup 0 3 4 7)
theorem t141926_ok : checkTreeNode 11 72 11 [5,1,10,8,9,4,3,0,0,2] [] [] t141926 = true := by
  decide +kernel
def t141925 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t141925_ok : checkTreeNode 11 72 11 [5,1,0,8,9,4,3,0,0,2] [10] [] t141925 = true := by
  decide +kernel
def t141924 : CertTree := (.branch false t176389 [(4,t176390),(7,t176391),(8,t176392)])
theorem t141924_ok : checkTreeNode 11 72 11 [5,1,9,8,0,4,3,0,0,2] [] [] t141924 = true := by
  dsimp only [t141924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176389_ok,t176390_ok,t176391_ok,t176392_ok]
  decide +kernel
def t141923 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t141923_ok : checkTreeNode 11 72 11 [5,1,8,0,0,4,3,0,10,2] [] [] t141923 = true := by
  decide +kernel
def t141922 : CertTree := (.dual 4 [(1,p 0x14948d24420c2104),(1,p 0x29291a2108)] [])
theorem t141922_ok : checkTreeNode 11 72 11 [5,1,8,0,0,4,3,10,0,2] [] [] t141922 = true := by
  decide +kernel
def t141921 : CertTree := (.conflictDup 0 3 4 6)
theorem t141921_ok : checkTreeNode 11 72 11 [5,1,8,0,10,4,3,0,0,2] [] [] t141921 = true := by
  decide +kernel
def t141920 : CertTree := (.branch false t176385 [(4,t176386),(7,t176387),(8,t176388)])
theorem t141920_ok : checkTreeNode 11 72 11 [5,1,8,10,0,4,3,0,0,2] [] [] t141920 = true := by
  dsimp only [t141920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176385_ok,t176386_ok,t176387_ok,t176388_ok]
  decide +kernel
def t141919 : CertTree := (.dual 30 [(1,p 0xaaa520e29062278c41852082902),(2,p 0xaaa520e21061e68a41842082102),(2,p 0x1529081a2908),(1,p 0x2929162108)] [])
theorem t141919_ok : checkTreeNode 11 72 11 [5,1,8,0,0,4,3,0,0,2] [10] [] t141919 = true := by
  decide +kernel
def t102511 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t102511_ok : checkTreeNode 11 72 10 [5,1,0,0,8,0,3,4,9,2] [] [] t102511 = true := by
  decide +kernel
def t102510 : CertTree := (.branch false t141964 [(2,t141965),(3,t141966),(8,t141967)])
theorem t102510_ok : checkTreeNode 11 72 10 [5,1,0,0,8,9,3,4,0,2] [] [] t102510 = true := by
  dsimp only [t102510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141964_ok,t141965_ok,t141966_ok,t141967_ok]
  decide +kernel
def t102509 : CertTree := (.branch false t141960 [(2,t141961),(5,t141962),(8,t141963)])
theorem t102509_ok : checkTreeNode 11 72 10 [5,1,0,9,8,0,3,4,0,2] [] [] t102509 = true := by
  dsimp only [t102509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141960_ok,t141961_ok,t141962_ok,t141963_ok]
  decide +kernel
def t102508 : CertTree := (.advance 1 3 t141959)
theorem t102508_ok : checkTreeNode 11 72 10 [5,1,9,0,8,0,3,4,0,2] [] [] t102508 = true := by
  dsimp only [t102508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141959_ok]
  decide +kernel
def t102507 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t102507_ok : checkTreeNode 11 72 10 [5,1,0,0,8,0,3,4,0,2] [9] [] t102507 = true := by
  decide +kernel
def t102506 : CertTree := (.dual 5 [(1,p 0x89a294824418818c2),(1,p 0x1a294a)] [])
theorem t102506_ok : checkTreeNode 11 72 10 [5,1,0,8,0,0,3,4,9,2] [] [] t102506 = true := by
  decide +kernel
def t102505 : CertTree := (.branch false t141955 [(2,t141956),(4,t141957),(8,t141958)])
theorem t102505_ok : checkTreeNode 11 72 10 [5,1,0,8,0,9,3,4,0,2] [] [] t102505 = true := by
  dsimp only [t102505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141955_ok,t141956_ok,t141957_ok,t141958_ok]
  decide +kernel
def t102504 : CertTree := (.branch false t141951 [(2,t141952),(5,t141953),(8,t141954)])
theorem t102504_ok : checkTreeNode 11 72 10 [5,1,0,8,9,0,3,4,0,2] [] [] t102504 = true := by
  dsimp only [t102504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141951_ok,t141952_ok,t141953_ok,t141954_ok]
  decide +kernel
def t102503 : CertTree := (.dual 10002 [(833,p 0x2a525029272288c520528c2944),(834,p 0xa94940a49c89e2948)] [])
theorem t102503_ok : checkTreeNode 11 72 10 [5,1,9,8,0,0,3,4,0,2] [] [] t102503 = true := by
  decide +kernel
def t102502 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t102502_ok : checkTreeNode 11 72 10 [5,1,0,8,0,0,3,4,0,2] [9] [] t102502 = true := by
  decide +kernel
def t102501 : CertTree := (.dual 9 [(1,p 0x3cd24418820c2),(1,p 0x3491c318818c2),(2,p 0x162108)] [])
theorem t102501_ok : checkTreeNode 11 72 10 [5,1,0,0,0,4,3,9,8,2] [] [] t102501 = true := by
  decide +kernel
def t102500 : CertTree := (.advance 8 10 t141950)
theorem t102500_ok : checkTreeNode 11 72 10 [5,1,0,0,9,4,3,0,8,2] [] [] t102500 = true := by
  dsimp only [t102500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141950_ok]
  decide +kernel
def t102499 : CertTree := (.advance 8 10 t141949)
theorem t102499_ok : checkTreeNode 11 72 10 [5,1,0,9,0,4,3,0,8,2] [] [] t102499 = true := by
  dsimp only [t102499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141949_ok]
  decide +kernel
def t102498 : CertTree := (.conflictDup 1 3 8 10)
theorem t102498_ok : checkTreeNode 11 72 10 [5,1,9,0,0,4,3,0,8,2] [] [] t102498 = true := by
  decide +kernel
def t102497 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t102497_ok : checkTreeNode 11 72 10 [5,1,0,0,0,4,3,0,8,2] [9] [] t102497 = true := by
  decide +kernel
def t102496 : CertTree := (.conflictDup 6 8 8 10)
theorem t102496_ok : checkTreeNode 11 72 10 [5,1,0,0,0,4,3,8,9,2] [] [] t102496 = true := by
  decide +kernel
def t102495 : CertTree := (.dual 9 [(1,p 0x2a5250292712930f24418820c2),(1,p 0x14948b1c318818c2)] [])
theorem t102495_ok : checkTreeNode 11 72 10 [5,1,0,0,9,4,3,8,0,2] [] [] t102495 = true := by
  decide +kernel
def t102494 : CertTree := (.branch false t141945 [(2,t141946),(4,t141947),(8,t141948)])
theorem t102494_ok : checkTreeNode 11 72 10 [5,1,0,9,0,4,3,8,0,2] [] [] t102494 = true := by
  dsimp only [t102494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141945_ok,t141946_ok,t141947_ok,t141948_ok]
  decide +kernel
def t102493 : CertTree := (.conflictDup 0 3 5 8)
theorem t102493_ok : checkTreeNode 11 72 10 [5,1,9,0,0,4,3,8,0,2] [] [] t102493 = true := by
  decide +kernel
def t102492 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t102492_ok : checkTreeNode 11 72 10 [5,1,0,0,0,4,3,8,0,2] [9] [] t102492 = true := by
  decide +kernel
def t102491 : CertTree := (.branch false t141941 [(2,t141942),(3,t141943),(7,t141944)])
theorem t102491_ok : checkTreeNode 11 72 10 [5,1,0,0,8,4,3,0,9,2] [] [] t102491 = true := by
  dsimp only [t102491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141941_ok,t141942_ok,t141943_ok,t141944_ok]
  decide +kernel
def t102490 : CertTree := (.conflictDup 4 6 6 8)
theorem t102490_ok : checkTreeNode 11 72 10 [5,1,0,0,8,4,3,9,0,2] [] [] t102490 = true := by
  decide +kernel
def t102489 : CertTree := (.branch false t141937 [(2,t141938),(7,t141939),(8,t141940)])
theorem t102489_ok : checkTreeNode 11 72 10 [5,1,0,9,8,4,3,0,0,2] [] [] t102489 = true := by
  dsimp only [t102489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141937_ok,t141938_ok,t141939_ok,t141940_ok]
  decide +kernel
def t102488 : CertTree := (.conflictDup 0 3 4 7)
theorem t102488_ok : checkTreeNode 11 72 10 [5,1,9,0,8,4,3,0,0,2] [] [] t102488 = true := by
  decide +kernel
def t102487 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t102487_ok : checkTreeNode 11 72 10 [5,1,0,0,8,4,3,0,0,2] [9] [] t102487 = true := by
  decide +kernel
def t102486 : CertTree := (.branch false t141933 [(2,t141934),(4,t141935),(7,t141936)])
theorem t102486_ok : checkTreeNode 11 72 10 [5,1,0,8,0,4,3,0,9,2] [] [] t102486 = true := by
  dsimp only [t102486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141933_ok,t141934_ok,t141935_ok,t141936_ok]
  decide +kernel
def t102485 : CertTree := (.branch false t141929 [(2,t141930),(4,t141931),(8,t141932)])
theorem t102485_ok : checkTreeNode 11 72 10 [5,1,0,8,0,4,3,9,0,2] [] [] t102485 = true := by
  dsimp only [t102485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141929_ok,t141930_ok,t141931_ok,t141932_ok]
  decide +kernel
def t102484 : CertTree := (.branch false t141925 [(2,t141926),(7,t141927),(8,t141928)])
theorem t102484_ok : checkTreeNode 11 72 10 [5,1,0,8,9,4,3,0,0,2] [] [] t102484 = true := by
  dsimp only [t102484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141925_ok,t141926_ok,t141927_ok,t141928_ok]
  decide +kernel
def t102483 : CertTree := (.advance 1 3 t141924)
theorem t102483_ok : checkTreeNode 11 72 10 [5,1,9,8,0,4,3,0,0,2] [] [] t102483 = true := by
  dsimp only [t102483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141924_ok]
  decide +kernel
def t102482 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102482_ok : checkTreeNode 11 72 10 [5,1,0,8,0,4,3,0,0,2] [9] [] t102482 = true := by
  decide +kernel
def t102481 : CertTree := (.branch false t141919 [(3,t141920),(4,t141921),(7,t141922),(8,t141923)])
theorem t102481_ok : checkTreeNode 11 72 10 [5,1,8,0,0,4,3,0,0,2] [] [] t102481 = true := by
  dsimp only [t102481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141919_ok,t141920_ok,t141921_ok,t141922_ok,t141923_ok]
  decide +kernel
def t63369 : CertTree := (.dual 3 [(1,p 0xf34b1c318818c2)] [])
theorem t63369_ok : checkTreeNode 11 72 9 [5,1,0,0,0,0,3,4,8,2] [] [] t63369 = true := by
  decide +kernel
def t63368 : CertTree := (.dual 10002 [(714,p 0xa94940a49c524c44f2c518820c2),(715,p 0x54a4a0524e44b24418820c2)] [])
theorem t63368_ok : checkTreeNode 11 72 9 [5,1,0,0,0,8,3,4,0,2] [] [] t63368 = true := by
  decide +kernel
def t63367 : CertTree := (.branch false t102507 [(2,t102508),(3,t102509),(5,t102510),(8,t102511)])
theorem t63367_ok : checkTreeNode 11 72 9 [5,1,0,0,8,0,3,4,0,2] [] [] t63367 = true := by
  dsimp only [t63367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102507_ok,t102508_ok,t102509_ok,t102510_ok,t102511_ok]
  decide +kernel
def t63366 : CertTree := (.branch false t102502 [(2,t102503),(4,t102504),(5,t102505),(8,t102506)])
theorem t63366_ok : checkTreeNode 11 72 9 [5,1,0,8,0,0,3,4,0,2] [] [] t63366 = true := by
  dsimp only [t63366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102502_ok,t102503_ok,t102504_ok,t102505_ok,t102506_ok]
  decide +kernel
def t63365 : CertTree := (.dual 10002 [(1667,p 0xa94940a49c89e58841842082102),(1666,p 0x6962108),(1667,p 0x294a)] [])
theorem t63365_ok : checkTreeNode 11 72 9 [5,1,8,0,0,0,3,4,0,2] [] [] t63365 = true := by
  decide +kernel
def t63364 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t63364_ok : checkTreeNode 11 72 9 [5,1,0,0,0,0,3,4,0,2] [8] [] t63364 = true := by
  decide +kernel
def t63363 : CertTree := (.branch false t102497 [(2,t102498),(3,t102499),(4,t102500),(7,t102501)])
theorem t63363_ok : checkTreeNode 11 72 9 [5,1,0,0,0,4,3,0,8,2] [] [] t63363 = true := by
  dsimp only [t63363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102497_ok,t102498_ok,t102499_ok,t102500_ok,t102501_ok]
  decide +kernel
def t63362 : CertTree := (.branch false t102492 [(2,t102493),(3,t102494),(4,t102495),(8,t102496)])
theorem t63362_ok : checkTreeNode 11 72 9 [5,1,0,0,0,4,3,8,0,2] [] [] t63362 = true := by
  dsimp only [t63362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102492_ok,t102493_ok,t102494_ok,t102495_ok,t102496_ok]
  decide +kernel
def t63361 : CertTree := (.branch false t102487 [(2,t102488),(3,t102489),(7,t102490),(8,t102491)])
theorem t63361_ok : checkTreeNode 11 72 9 [5,1,0,0,8,4,3,0,0,2] [] [] t63361 = true := by
  dsimp only [t63361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102487_ok,t102488_ok,t102489_ok,t102490_ok,t102491_ok]
  decide +kernel
def t63360 : CertTree := (.branch false t102482 [(2,t102483),(4,t102484),(7,t102485),(8,t102486)])
theorem t63360_ok : checkTreeNode 11 72 9 [5,1,0,8,0,4,3,0,0,2] [] [] t63360 = true := by
  dsimp only [t63360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102482_ok,t102483_ok,t102484_ok,t102485_ok,t102486_ok]
  decide +kernel
def t63359 : CertTree := (.advance 1 3 t102481)
theorem t63359_ok : checkTreeNode 11 72 9 [5,1,8,0,0,4,3,0,0,2] [] [] t63359 = true := by
  dsimp only [t63359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102481_ok]
  decide +kernel
def t63358 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t63358_ok : checkTreeNode 11 72 9 [5,1,0,0,0,4,3,0,0,2] [8] [] t63358 = true := by
  decide +kernel
def t32330 : CertTree := (.branch false t63364 [(2,t63365),(3,t63366),(4,t63367),(5,t63368),(8,t63369)])
theorem t32330_ok : checkTreeNode 11 72 8 [5,1,0,0,0,0,3,4,0,2] [] [] t32330 = true := by
  dsimp only [t32330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63364_ok,t63365_ok,t63366_ok,t63367_ok,t63368_ok,t63369_ok]
  decide +kernel
def t32329 : CertTree := (.branch false t63358 [(2,t63359),(3,t63360),(4,t63361),(7,t63362),(8,t63363)])
theorem t32329_ok : checkTreeNode 11 72 8 [5,1,0,0,0,4,3,0,0,2] [] [] t32329 = true := by
  dsimp only [t32329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63358_ok,t63359_ok,t63360_ok,t63361_ok,t63362_ok,t63363_ok]
  decide +kernel
def t13694 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t13694_ok : checkTreeNode 11 72 7 [0,1,0,0,5,0,3,4,6,2] [] [] t13694 = true := by
  decide +kernel
def t13693 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t13693_ok : checkTreeNode 11 72 7 [0,1,0,0,5,6,3,4,0,2] [] [] t13693 = true := by
  decide +kernel
def t13692 : CertTree := (.dual 10002 [(278,p 0xa94940a49ca92628831058a3109),(1111,p 0xa94940a49c88e62863105883109),(417,p 0x149485),(3611,p 0x3)] [])
theorem t13692_ok : checkTreeNode 11 72 7 [0,1,0,6,5,0,3,4,0,2] [] [] t13692 = true := by
  decide +kernel
def t13691 : CertTree := (.conflictDup 1 3 6 8)
theorem t13691_ok : checkTreeNode 11 72 7 [0,1,6,0,5,0,3,4,0,2] [] [] t13691 = true := by
  decide +kernel
def t13690 : CertTree := (.conflictDup 0 2 6 8)
theorem t13690_ok : checkTreeNode 11 72 7 [6,1,0,0,5,0,3,4,0,2] [] [] t13690 = true := by
  decide +kernel
def t13689 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e68a310b),(2,p 0x1529281493911cc51a5883109),(2,p 0xa94940f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t13689_ok : checkTreeNode 11 72 7 [0,1,0,0,5,0,3,4,0,2] [6] [] t13689 = true := by
  decide +kernel
def t13688 : CertTree := (.advance 6 8 t32330)
theorem t13688_ok : checkTreeNode 11 72 7 [5,1,0,0,0,0,3,4,0,2] [] [] t13688 = true := by
  dsimp only [t13688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32330_ok]
  decide +kernel
def t13687 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109),(2778,p 0x5)] [])
theorem t13687_ok : checkTreeNode 11 72 7 [0,1,0,5,0,4,3,0,6,2] [] [] t13687 = true := by
  decide +kernel
def t13686 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t13686_ok : checkTreeNode 11 72 7 [0,1,0,5,0,4,3,6,0,2] [] [] t13686 = true := by
  decide +kernel
def t13685 : CertTree := (.dual 10002 [(565,p 0x555290714830a41478e310b),(218,p 0x55529071483084144883107),(521,p 0x1544841c3863107),(783,p 0x149485)] [])
theorem t13685_ok : checkTreeNode 11 72 7 [0,1,0,5,6,4,3,0,0,2] [] [] t13685 = true := by
  decide +kernel
def t13684 : CertTree := (.conflictDup 1 3 5 7)
theorem t13684_ok : checkTreeNode 11 72 7 [0,1,6,5,0,4,3,0,0,2] [] [] t13684 = true := by
  decide +kernel
def t13683 : CertTree := (.conflictDup 0 2 5 7)
theorem t13683_ok : checkTreeNode 11 72 7 [6,1,0,5,0,4,3,0,0,2] [] [] t13683 = true := by
  decide +kernel
def t13682 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44729068a310b),(2,p 0x1554a41c420c3c62905883109),(2,p 0x2a52103452903863107),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t13682_ok : checkTreeNode 11 72 7 [0,1,0,5,0,4,3,0,0,2] [6] [] t13682 = true := by
  decide +kernel
def t13681 : CertTree := (.advance 5 7 t32329)
theorem t13681_ok : checkTreeNode 11 72 7 [5,1,0,0,0,4,3,0,0,2] [] [] t13681 = true := by
  dsimp only [t13681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32329_ok]
  decide +kernel
def t4471 : CertTree := (.conflictDup 6 8 8 10)
theorem t4471_ok : checkTreeNode 11 72 6 [0,1,0,0,0,0,3,4,5,2] [] [] t4471 = true := by
  decide +kernel
def t4470 : CertTree := (.dual 10002 [(313,p 0x15292814938a49889e68a310b),(937,p 0x15292814938a49889e4883109),(4688,p 0x3)] [])
theorem t4470_ok : checkTreeNode 11 72 6 [0,1,0,0,0,5,3,4,0,2] [] [] t4470 = true := by
  decide +kernel
def t4469 : CertTree := (.branch false t13689 [(0,t13690),(2,t13691),(3,t13692),(5,t13693),(8,t13694)])
theorem t4469_ok : checkTreeNode 11 72 6 [0,1,0,0,5,0,3,4,0,2] [] [] t4469 = true := by
  dsimp only [t4469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13689_ok,t13690_ok,t13691_ok,t13692_ok,t13693_ok,t13694_ok]
  decide +kernel
def t4468 : CertTree := (.dual 9999 [(385,p 0x15292814939544729058a3109),(384,p 0x15292814939144729058a3109),(769,p 0x1529281493913452904883107),(770,p 0xa5285),(1538,p 0x5)] [])
theorem t4468_ok : checkTreeNode 11 72 6 [0,1,0,5,0,0,3,4,0,2] [] [] t4468 = true := by
  decide +kernel
def t4467 : CertTree := (.dual 10002 [(395,p 0x15292814939544d14830a4109),(789,p 0x15292814939134b14830a4109),(132,p 0xa9494113491083084107),(263,p 0xa94940d3491083084107),(132,p 0x1529281a6884207),(1842,p 0x68a5285),(131,p 0x318c)] [])
theorem t4467_ok : checkTreeNode 11 72 6 [0,1,5,0,0,0,3,4,0,2] [] [] t4467 = true := by
  decide +kernel
def t4466 : CertTree := (.advance 0 2 t13688)
theorem t4466_ok : checkTreeNode 11 72 6 [5,1,0,0,0,0,3,4,0,2] [] [] t4466 = true := by
  dsimp only [t4466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13688_ok]
  decide +kernel
def t4465 : CertTree := (.dual 30 [(1,p 0x2a525029272a89e68a310b),(2,p 0x2a525029272279a5883109),(2,p 0x1529281e6963863107),(1,p 0x29291a5884205),(9,p 0x3)] [])
theorem t4465_ok : checkTreeNode 11 72 6 [0,1,0,0,0,0,3,4,0,2] [5] [] t4465 = true := by
  decide +kernel
def t4464 : CertTree := (.conflictDup 5 7 8 10)
theorem t4464_ok : checkTreeNode 11 72 6 [0,1,0,0,0,4,3,0,5,2] [] [] t4464 = true := by
  decide +kernel
def t4463 : CertTree := (.dual 10002 [(313,p 0x15292814938a49889e68a310b),(937,p 0x15292814938a49889e4883109),(4688,p 0x3)] [])
theorem t4463_ok : checkTreeNode 11 72 6 [0,1,0,0,0,4,3,5,0,2] [] [] t4463 = true := by
  decide +kernel
def t4462 : CertTree := (.dual 9998 [(431,p 0x1554a41c520c29052278e310d),(86,p 0x1554a41c520c29051e58a3107),(1681,p 0x5512107123863105),(733,p 0x2929084205)] [])
theorem t4462_ok : checkTreeNode 11 72 6 [0,1,0,0,5,4,3,0,0,2] [] [] t4462 = true := by
  decide +kernel
def t4461 : CertTree := (.branch false t13682 [(0,t13683),(2,t13684),(4,t13685),(7,t13686),(8,t13687)])
theorem t4461_ok : checkTreeNode 11 72 6 [0,1,0,5,0,4,3,0,0,2] [] [] t4461 = true := by
  dsimp only [t4461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13682_ok,t13683_ok,t13684_ok,t13685_ok,t13686_ok,t13687_ok]
  decide +kernel
def t4460 : CertTree := (.dual 10001 [(141,p 0x1554a41c520c44f1c830e410b),(915,p 0x1554841c420c3c91083084107),(1338,p 0x1544841c420c3c91083084107),(1268,p 0xa4a45884205)] [])
theorem t4460_ok : checkTreeNode 11 72 6 [0,1,5,0,0,4,3,0,0,2] [] [] t4460 = true := by
  decide +kernel
def t4459 : CertTree := (.advance 0 2 t13681)
theorem t4459_ok : checkTreeNode 11 72 6 [5,1,0,0,0,4,3,0,0,2] [] [] t4459 = true := by
  dsimp only [t4459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13681_ok]
  decide +kernel
def t4458 : CertTree := (.dual 30 [(1,p 0x2aa94838a41889e68a310b),(2,p 0x2aa94838841879a5883109),(2,p 0x54a4206963863107),(1,p 0xa4a45884205),(9,p 0x3)] [])
theorem t4458_ok : checkTreeNode 11 72 6 [0,1,0,0,0,4,3,0,0,2] [5] [] t4458 = true := by
  decide +kernel
def t1118 : CertTree := (.branch false t4465 [(0,t4466),(2,t4467),(3,t4468),(4,t4469),(5,t4470),(8,t4471)])
theorem t1118_ok : checkTreeNode 11 72 5 [0,1,0,0,0,0,3,4,0,2] [] [] t1118 = true := by
  dsimp only [t1118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4465_ok,t4466_ok,t4467_ok,t4468_ok,t4469_ok,t4470_ok,t4471_ok]
  decide +kernel
def t1117 : CertTree := (.branch false t4458 [(0,t4459),(2,t4460),(3,t4461),(4,t4462),(7,t4463),(8,t4464)])
theorem t1117_ok : checkTreeNode 11 72 5 [0,1,0,0,0,4,3,0,0,2] [] [] t1117 = true := by
  dsimp only [t1117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4458_ok,t4459_ok,t4460_ok,t4461_ok,t4462_ok,t4463_ok,t4464_ok]
  decide +kernel
end Pure11L72
