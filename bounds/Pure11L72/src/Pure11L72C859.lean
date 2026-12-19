import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230186 : CertTree := (.conflictDup 4 7 7 10)
theorem t230186_ok : checkTreeNode 11 72 18 [3,1,10,5,8,12,6,17,7,2] [] [] t230186 = true := by
  decide +kernel
def t230185 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230185_ok : checkTreeNode 11 72 18 [3,1,10,5,8,12,6,0,7,2] [17] [] t230185 = true := by
  decide +kernel
def t229494 : CertTree := (.branch false t230185 [(7,t230186)])
theorem t229494_ok : checkTreeNode 11 72 17 [3,1,10,5,8,12,6,0,7,2] [] [] t229494 = true := by
  dsimp only [t229494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230185_ok,t230186_ok]
  decide +kernel
def t229493 : CertTree := (.conflictDup 2 4 7 10)
theorem t229493_ok : checkTreeNode 11 72 17 [3,1,16,5,7,6,9,11,8,2] [14] [] t229493 = true := by
  decide +kernel
def t229492 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229492_ok : checkTreeNode 11 72 17 [3,1,0,5,7,6,9,11,8,2] [16,14] [] t229492 = true := by
  decide +kernel
def t227738 : CertTree := (.advance 1 4 t229494)
theorem t227738_ok : checkTreeNode 11 72 16 [3,1,10,5,8,12,6,0,7,2] [] [] t227738 = true := by
  dsimp only [t227738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229494_ok]
  decide +kernel
def t227737 : CertTree := (.conflictDup 2 4 7 10)
theorem t227737_ok : checkTreeNode 11 72 16 [3,1,15,5,8,6,10,11,7,2] [12] [] t227737 = true := by
  decide +kernel
def t227736 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227736_ok : checkTreeNode 11 72 16 [3,1,0,5,8,6,10,11,7,2] [15,12] [] t227736 = true := by
  decide +kernel
def t227735 : CertTree := (.branch false t229492 [(2,t229493)])
theorem t227735_ok : checkTreeNode 11 72 16 [3,1,0,5,7,6,9,11,8,2] [14] [] t227735 = true := by
  dsimp only [t227735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229492_ok,t229493_ok]
  decide +kernel
def t224403 : CertTree := (.advance 2 4 t227738)
theorem t224403_ok : checkTreeNode 11 72 15 [3,1,10,5,8,12,6,0,7,2] [] [] t224403 = true := by
  dsimp only [t224403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227738_ok]
  decide +kernel
def t224402 : CertTree := (.branch false t227736 [(2,t227737)])
theorem t224402_ok : checkTreeNode 11 72 15 [3,1,0,5,8,6,10,11,7,2] [12] [] t224402 = true := by
  dsimp only [t224402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227736_ok,t227737_ok]
  decide +kernel
def t224401 : CertTree := (.conflictDup 2 4 7 9)
theorem t224401_ok : checkTreeNode 11 72 15 [3,1,14,5,7,6,9,11,8,2] [] [] t224401 = true := by
  decide +kernel
def t224400 : CertTree := (.advance 5 7 t227735)
theorem t224400_ok : checkTreeNode 11 72 15 [3,1,0,5,7,6,9,11,8,2] [14] [] t224400 = true := by
  dsimp only [t224400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227735_ok]
  decide +kernel
def t216758 : CertTree := (.advance 0 3 t224403)
theorem t216758_ok : checkTreeNode 11 72 14 [3,1,10,5,8,12,6,0,7,2] [] [] t216758 = true := by
  dsimp only [t216758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224403_ok]
  decide +kernel
def t216757 : CertTree := (.conflictDup 2 4 7 9)
theorem t216757_ok : checkTreeNode 11 72 14 [3,1,13,5,10,6,8,11,7,2] [12] [] t216757 = true := by
  decide +kernel
def t216756 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216756_ok : checkTreeNode 11 72 14 [3,1,0,5,10,6,8,11,7,2] [13,12] [] t216756 = true := by
  decide +kernel
def t216755 : CertTree := (.conflictDup 1 4 7 9)
theorem t216755_ok : checkTreeNode 11 72 14 [3,1,13,5,11,6,8,12,7,2] [10] [] t216755 = true := by
  decide +kernel
def t216754 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216754_ok : checkTreeNode 11 72 14 [3,1,0,5,11,6,8,12,7,2] [13,10] [] t216754 = true := by
  decide +kernel
def t216753 : CertTree := (.advance 4 6 t224402)
theorem t216753_ok : checkTreeNode 11 72 14 [3,1,0,5,8,6,10,11,7,2] [12] [] t216753 = true := by
  dsimp only [t216753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224402_ok]
  decide +kernel
def t216752 : CertTree := (.branch false t224400 [(2,t224401)])
theorem t216752_ok : checkTreeNode 11 72 14 [3,1,0,5,7,6,9,11,8,2] [] [] t216752 = true := by
  dsimp only [t216752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224400_ok,t224401_ok]
  decide +kernel
def t201032 : CertTree := (.conflictDup 4 6 6 8)
theorem t201032_ok : checkTreeNode 11 72 13 [3,1,0,5,10,8,6,12,7,2] [11] [] t201032 = true := by
  decide +kernel
def t201031 : CertTree := (.conflictDup 1 4 4 6)
theorem t201031_ok : checkTreeNode 11 72 13 [3,1,12,5,10,8,6,0,7,2] [11] [] t201031 = true := by
  decide +kernel
def t201030 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201030_ok : checkTreeNode 11 72 13 [3,1,0,5,10,8,6,0,7,2] [12,11] [] t201030 = true := by
  decide +kernel
def t201029 : CertTree := (.conflictDup 0 4 7 9)
theorem t201029_ok : checkTreeNode 11 72 13 [3,1,10,5,8,0,6,12,7,2] [] [] t201029 = true := by
  decide +kernel
def t201028 : CertTree := (.advance 3 5 t216758)
theorem t201028_ok : checkTreeNode 11 72 13 [3,1,10,5,8,12,6,0,7,2] [] [] t201028 = true := by
  dsimp only [t201028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216758_ok]
  decide +kernel
def t201027 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t201027_ok : checkTreeNode 11 72 13 [3,1,10,5,8,0,6,0,7,2] [12] [] t201027 = true := by
  decide +kernel
def t201026 : CertTree := (.conflictDup 1 4 7 9)
theorem t201026_ok : checkTreeNode 11 72 13 [3,1,12,5,10,6,8,11,7,2] [] [] t201026 = true := by
  decide +kernel
def t201025 : CertTree := (.branch false t216756 [(2,t216757)])
theorem t201025_ok : checkTreeNode 11 72 13 [3,1,0,5,10,6,8,11,7,2] [12] [] t201025 = true := by
  dsimp only [t201025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216756_ok,t216757_ok]
  decide +kernel
def t201024 : CertTree := (.conflictDup 3 6 7 10)
theorem t201024_ok : checkTreeNode 11 72 13 [3,1,0,5,10,6,8,12,7,2] [11] [] t201024 = true := by
  decide +kernel
def t201023 : CertTree := (.conflictDup 0 3 4 6)
theorem t201023_ok : checkTreeNode 11 72 13 [3,1,12,5,10,6,8,0,7,2] [11] [] t201023 = true := by
  decide +kernel
def t201022 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201022_ok : checkTreeNode 11 72 13 [3,1,0,5,10,6,8,0,7,2] [12,11] [] t201022 = true := by
  decide +kernel
def t201021 : CertTree := (.branch false t216754 [(2,t216755)])
theorem t201021_ok : checkTreeNode 11 72 13 [3,1,0,5,11,6,8,12,7,2] [10] [] t201021 = true := by
  dsimp only [t201021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216754_ok,t216755_ok]
  decide +kernel
def t201020 : CertTree := (.conflictDup 2 4 4 6)
theorem t201020_ok : checkTreeNode 11 72 13 [3,1,12,5,11,6,8,0,7,2] [10] [] t201020 = true := by
  decide +kernel
def t201019 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201019_ok : checkTreeNode 11 72 13 [3,1,0,5,11,6,8,0,7,2] [12,10] [] t201019 = true := by
  decide +kernel
def t201018 : CertTree := (.conflictDup 1 4 7 9)
theorem t201018_ok : checkTreeNode 11 72 13 [3,1,12,5,8,6,10,11,7,2] [] [] t201018 = true := by
  decide +kernel
def t201017 : CertTree := (.advance 3 5 t216753)
theorem t201017_ok : checkTreeNode 11 72 13 [3,1,0,5,8,6,10,11,7,2] [12] [] t201017 = true := by
  dsimp only [t201017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216753_ok]
  decide +kernel
def t201016 : CertTree := (.conflictDup 3 6 7 9)
theorem t201016_ok : checkTreeNode 11 72 13 [3,1,0,5,8,6,10,12,7,2] [11] [] t201016 = true := by
  decide +kernel
def t201015 : CertTree := (.conflictDup 0 3 5 7)
theorem t201015_ok : checkTreeNode 11 72 13 [3,1,12,5,8,6,10,0,7,2] [11] [] t201015 = true := by
  decide +kernel
def t201014 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201014_ok : checkTreeNode 11 72 13 [3,1,0,5,8,6,10,0,7,2] [12,11] [] t201014 = true := by
  decide +kernel
def t201013 : CertTree := (.conflictDup 5 7 7 10)
theorem t201013_ok : checkTreeNode 11 72 13 [3,1,0,5,8,6,12,7,9,2] [10] [] t201013 = true := by
  decide +kernel
def t201012 : CertTree := (.conflictDup 1 4 7 10)
theorem t201012_ok : checkTreeNode 11 72 13 [3,1,12,5,8,6,0,7,9,2] [10] [] t201012 = true := by
  decide +kernel
def t201011 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t201011_ok : checkTreeNode 11 72 13 [3,1,0,5,8,6,0,7,9,2] [12,10] [] t201011 = true := by
  decide +kernel
def t201010 : CertTree := (.conflictDup 0 4 7 10)
theorem t201010_ok : checkTreeNode 11 72 13 [3,1,12,5,9,6,7,11,8,2] [] [] t201010 = true := by
  decide +kernel
def t201009 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t201009_ok : checkTreeNode 11 72 13 [3,1,0,5,9,6,7,11,8,2] [12] [] t201009 = true := by
  decide +kernel
def t201008 : CertTree := (.conflictDup 4 7 7 10)
theorem t201008_ok : checkTreeNode 11 72 13 [3,1,0,5,9,6,7,12,8,2] [11] [] t201008 = true := by
  decide +kernel
def t201007 : CertTree := (.conflictDup 1 3 5 7)
theorem t201007_ok : checkTreeNode 11 72 13 [3,1,12,5,9,6,7,0,8,2] [11] [] t201007 = true := by
  decide +kernel
def t201006 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201006_ok : checkTreeNode 11 72 13 [3,1,0,5,9,6,7,0,8,2] [12,11] [] t201006 = true := by
  decide +kernel
def t201005 : CertTree := (.advance 4 6 t216752)
theorem t201005_ok : checkTreeNode 11 72 13 [3,1,0,5,7,6,9,11,8,2] [] [] t201005 = true := by
  dsimp only [t201005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216752_ok]
  decide +kernel
def t174430 : CertTree := (.conflictDup 4 6 6 9)
theorem t174430_ok : checkTreeNode 11 72 12 [3,1,0,5,11,10,8,6,7,2] [] [] t174430 = true := by
  decide +kernel
def t174429 : CertTree := (.conflictDup 0 3 7 10)
theorem t174429_ok : checkTreeNode 11 72 12 [3,1,11,5,0,10,8,6,7,2] [] [] t174429 = true := by
  decide +kernel
def t174428 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t174428_ok : checkTreeNode 11 72 12 [3,1,0,5,0,10,8,6,7,2] [11] [] t174428 = true := by
  decide +kernel
def t174427 : CertTree := (.conflictDup 3 5 6 8)
theorem t174427_ok : checkTreeNode 11 72 12 [3,1,0,5,11,8,10,6,7,2] [] [] t174427 = true := by
  decide +kernel
def t174426 : CertTree := (.conflictDup 0 3 7 10)
theorem t174426_ok : checkTreeNode 11 72 12 [3,1,11,5,0,8,10,6,7,2] [] [] t174426 = true := by
  decide +kernel
def t174425 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t174425_ok : checkTreeNode 11 72 12 [3,1,0,5,0,8,10,6,7,2] [11] [] t174425 = true := by
  decide +kernel
def t174424 : CertTree := (.conflictDup 1 3 8 10)
theorem t174424_ok : checkTreeNode 11 72 12 [3,1,11,5,9,8,7,6,10,2] [] [] t174424 = true := by
  decide +kernel
def t174423 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t174423_ok : checkTreeNode 11 72 12 [3,1,0,5,9,8,7,6,10,2] [11] [] t174423 = true := by
  decide +kernel
def t174422 : CertTree := (.conflictDup 3 6 6 9)
theorem t174422_ok : checkTreeNode 11 72 12 [3,1,0,5,7,11,9,6,8,2] [] [] t174422 = true := by
  decide +kernel
def t174421 : CertTree := (.conflictDup 2 4 7 10)
theorem t174421_ok : checkTreeNode 11 72 12 [3,1,11,5,7,0,9,6,8,2] [] [] t174421 = true := by
  decide +kernel
def t174420 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t174420_ok : checkTreeNode 11 72 12 [3,1,0,5,7,0,9,6,8,2] [11] [] t174420 = true := by
  decide +kernel
def t174419 : CertTree := (.conflictDup 4 6 6 9)
theorem t174419_ok : checkTreeNode 11 72 12 [3,1,0,5,11,10,6,8,7,2] [] [] t174419 = true := by
  decide +kernel
def t174418 : CertTree := (.conflictDup 1 4 7 10)
theorem t174418_ok : checkTreeNode 11 72 12 [3,1,11,5,0,10,6,8,7,2] [] [] t174418 = true := by
  decide +kernel
def t174417 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t174417_ok : checkTreeNode 11 72 12 [3,1,0,5,0,10,6,8,7,2] [11] [] t174417 = true := by
  decide +kernel
def t174416 : CertTree := (.conflictDup 4 6 7 10)
theorem t174416_ok : checkTreeNode 11 72 12 [3,1,0,5,11,8,6,10,7,2] [] [] t174416 = true := by
  decide +kernel
def t174415 : CertTree := (.conflictDup 1 4 7 9)
theorem t174415_ok : checkTreeNode 11 72 12 [3,1,11,5,0,8,6,10,7,2] [] [] t174415 = true := by
  decide +kernel
def t174414 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t174414_ok : checkTreeNode 11 72 12 [3,1,0,5,0,8,6,10,7,2] [11] [] t174414 = true := by
  decide +kernel
def t174413 : CertTree := (.conflictDup 4 6 7 9)
theorem t174413_ok : checkTreeNode 11 72 12 [3,1,0,5,10,8,6,11,7,2] [] [] t174413 = true := by
  decide +kernel
def t174412 : CertTree := (.conflictDup 0 3 3 5)
theorem t174412_ok : checkTreeNode 11 72 12 [3,1,11,5,10,8,6,0,7,2] [] [] t174412 = true := by
  decide +kernel
def t174411 : CertTree := (.branch false t201030 [(2,t201031),(7,t201032)])
theorem t174411_ok : checkTreeNode 11 72 12 [3,1,0,5,10,8,6,0,7,2] [11] [] t174411 = true := by
  dsimp only [t174411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201030_ok,t201031_ok,t201032_ok]
  decide +kernel
def t174410 : CertTree := (.conflictDup 4 6 7 10)
theorem t174410_ok : checkTreeNode 11 72 12 [3,1,0,5,8,11,6,10,7,2] [] [] t174410 = true := by
  decide +kernel
def t174409 : CertTree := (.conflictDup 1 4 7 9)
theorem t174409_ok : checkTreeNode 11 72 12 [3,1,11,5,8,0,6,10,7,2] [] [] t174409 = true := by
  decide +kernel
def t174408 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2)] [])
theorem t174408_ok : checkTreeNode 11 72 12 [3,1,0,5,8,0,6,10,7,2] [11] [] t174408 = true := by
  decide +kernel
def t174407 : CertTree := (.conflictDup 4 6 7 9)
theorem t174407_ok : checkTreeNode 11 72 12 [3,1,0,5,8,10,6,11,7,2] [] [] t174407 = true := by
  decide +kernel
def t174406 : CertTree := (.conflictDup 2 4 5 7)
theorem t174406_ok : checkTreeNode 11 72 12 [3,1,11,5,8,10,6,0,7,2] [] [] t174406 = true := by
  decide +kernel
def t174405 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t174405_ok : checkTreeNode 11 72 12 [3,1,0,5,8,10,6,0,7,2] [11] [] t174405 = true := by
  decide +kernel
def t174404 : CertTree := (.branch false t201027 [(5,t201028),(7,t201029)])
theorem t174404_ok : checkTreeNode 11 72 12 [3,1,10,5,8,0,6,0,7,2] [] [] t174404 = true := by
  dsimp only [t174404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201027_ok,t201028_ok,t201029_ok]
  decide +kernel
def t174403 : CertTree := (.conflictDup 5 7 7 10)
theorem t174403_ok : checkTreeNode 11 72 12 [3,1,0,5,9,11,6,7,8,2] [] [] t174403 = true := by
  decide +kernel
def t174402 : CertTree := (.conflictDup 1 4 7 10)
theorem t174402_ok : checkTreeNode 11 72 12 [3,1,11,5,9,0,6,7,8,2] [] [] t174402 = true := by
  decide +kernel
def t174401 : CertTree := (.dual 9998 [(667,p 0x4c731439882c518820c2),(666,p 0x44731439882c418820c2)] [])
theorem t174401_ok : checkTreeNode 11 72 12 [3,1,0,5,9,0,6,7,8,2] [11] [] t174401 = true := by
  decide +kernel
def t174400 : CertTree := (.conflictDup 3 6 6 9)
theorem t174400_ok : checkTreeNode 11 72 12 [3,1,0,5,11,7,6,9,8,2] [] [] t174400 = true := by
  decide +kernel
def t174399 : CertTree := (.conflictDup 1 4 7 9)
theorem t174399_ok : checkTreeNode 11 72 12 [3,1,11,5,0,7,6,9,8,2] [] [] t174399 = true := by
  decide +kernel
def t174398 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t174398_ok : checkTreeNode 11 72 12 [3,1,0,5,0,7,6,9,8,2] [11] [] t174398 = true := by
  decide +kernel
def t174397 : CertTree := (.conflictDup 3 6 7 10)
theorem t174397_ok : checkTreeNode 11 72 12 [3,1,0,5,9,7,6,11,8,2] [] [] t174397 = true := by
  decide +kernel
def t174396 : CertTree := (.conflictDup 2 4 4 6)
theorem t174396_ok : checkTreeNode 11 72 12 [3,1,11,5,9,7,6,0,8,2] [] [] t174396 = true := by
  decide +kernel
def t174395 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t174395_ok : checkTreeNode 11 72 12 [3,1,0,5,9,7,6,0,8,2] [11] [] t174395 = true := by
  decide +kernel
def t174394 : CertTree := (.conflictDup 5 7 7 9)
theorem t174394_ok : checkTreeNode 11 72 12 [3,1,0,5,7,11,6,9,8,2] [] [] t174394 = true := by
  decide +kernel
def t174393 : CertTree := (.conflictDup 1 4 7 9)
theorem t174393_ok : checkTreeNode 11 72 12 [3,1,11,5,7,0,6,9,8,2] [] [] t174393 = true := by
  decide +kernel
def t174392 : CertTree := (.dual 9998 [(667,p 0x4c731439882c518820c2),(666,p 0x44731439882c418820c2)] [])
theorem t174392_ok : checkTreeNode 11 72 12 [3,1,0,5,7,0,6,9,8,2] [11] [] t174392 = true := by
  decide +kernel
def t174391 : CertTree := (.conflictDup 3 6 7 10)
theorem t174391_ok : checkTreeNode 11 72 12 [3,1,0,5,7,9,6,11,8,2] [] [] t174391 = true := by
  decide +kernel
def t174390 : CertTree := (.conflictDup 0 3 5 7)
theorem t174390_ok : checkTreeNode 11 72 12 [3,1,11,5,7,9,6,0,8,2] [] [] t174390 = true := by
  decide +kernel
def t174389 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t174389_ok : checkTreeNode 11 72 12 [3,1,0,5,7,9,6,0,8,2] [11] [] t174389 = true := by
  decide +kernel
def t174388 : CertTree := (.conflictDup 4 6 7 10)
theorem t174388_ok : checkTreeNode 11 72 12 [3,1,0,5,11,6,10,8,7,2] [] [] t174388 = true := by
  decide +kernel
def t174387 : CertTree := (.conflictDup 1 4 7 10)
theorem t174387_ok : checkTreeNode 11 72 12 [3,1,11,5,0,6,10,8,7,2] [] [] t174387 = true := by
  decide +kernel
def t174386 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t174386_ok : checkTreeNode 11 72 12 [3,1,0,5,0,6,10,8,7,2] [11] [] t174386 = true := by
  decide +kernel
def t174385 : CertTree := (.conflictDup 4 6 7 9)
theorem t174385_ok : checkTreeNode 11 72 12 [3,1,0,5,11,6,8,10,7,2] [] [] t174385 = true := by
  decide +kernel
def t174384 : CertTree := (.conflictDup 1 4 7 9)
theorem t174384_ok : checkTreeNode 11 72 12 [3,1,11,5,0,6,8,10,7,2] [] [] t174384 = true := by
  decide +kernel
def t174383 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t174383_ok : checkTreeNode 11 72 12 [3,1,0,5,0,6,8,10,7,2] [11] [] t174383 = true := by
  decide +kernel
def t174382 : CertTree := (.branch false t201025 [(2,t201026)])
theorem t174382_ok : checkTreeNode 11 72 12 [3,1,0,5,10,6,8,11,7,2] [] [] t174382 = true := by
  dsimp only [t174382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201025_ok,t201026_ok]
  decide +kernel
def t174381 : CertTree := (.conflictDup 2 4 4 6)
theorem t174381_ok : checkTreeNode 11 72 12 [3,1,11,5,10,6,8,0,7,2] [] [] t174381 = true := by
  decide +kernel
def t174380 : CertTree := (.branch false t201022 [(2,t201023),(7,t201024)])
theorem t174380_ok : checkTreeNode 11 72 12 [3,1,0,5,10,6,8,0,7,2] [11] [] t174380 = true := by
  dsimp only [t174380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201022_ok,t201023_ok,t201024_ok]
  decide +kernel
def t174379 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t174379_ok : checkTreeNode 11 72 12 [3,1,0,5,0,6,8,11,7,2] [10] [] t174379 = true := by
  decide +kernel
def t174378 : CertTree := (.branch false t201019 [(2,t201020),(7,t201021)])
theorem t174378_ok : checkTreeNode 11 72 12 [3,1,0,5,11,6,8,0,7,2] [10] [] t174378 = true := by
  dsimp only [t174378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201019_ok,t201020_ok,t201021_ok]
  decide +kernel
def t174377 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t174377_ok : checkTreeNode 11 72 12 [3,1,11,5,0,6,8,0,7,2] [10] [] t174377 = true := by
  decide +kernel
def t174376 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t174376_ok : checkTreeNode 11 72 12 [3,1,0,5,0,6,8,0,7,2] [11,10] [] t174376 = true := by
  decide +kernel
def t174375 : CertTree := (.branch false t201017 [(2,t201018)])
theorem t174375_ok : checkTreeNode 11 72 12 [3,1,0,5,8,6,10,11,7,2] [] [] t174375 = true := by
  dsimp only [t174375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201017_ok,t201018_ok]
  decide +kernel
def t174374 : CertTree := (.conflictDup 2 4 5 7)
theorem t174374_ok : checkTreeNode 11 72 12 [3,1,11,5,8,6,10,0,7,2] [] [] t174374 = true := by
  decide +kernel
def t174373 : CertTree := (.branch false t201014 [(2,t201015),(7,t201016)])
theorem t174373_ok : checkTreeNode 11 72 12 [3,1,0,5,8,6,10,0,7,2] [11] [] t174373 = true := by
  dsimp only [t174373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201014_ok,t201015_ok,t201016_ok]
  decide +kernel
def t174372 : CertTree := (.branch false t201011 [(2,t201012),(6,t201013)])
theorem t174372_ok : checkTreeNode 11 72 12 [3,1,0,5,8,6,0,7,9,2] [10] [] t174372 = true := by
  dsimp only [t174372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201011_ok,t201012_ok,t201013_ok]
  decide +kernel
def t174371 : CertTree := (.conflictDup 4 6 7 9)
theorem t174371_ok : checkTreeNode 11 72 12 [3,1,0,5,11,6,7,9,8,2] [] [] t174371 = true := by
  decide +kernel
def t174370 : CertTree := (.conflictDup 1 4 7 9)
theorem t174370_ok : checkTreeNode 11 72 12 [3,1,11,5,0,6,7,9,8,2] [] [] t174370 = true := by
  decide +kernel
def t174369 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t174369_ok : checkTreeNode 11 72 12 [3,1,0,5,0,6,7,9,8,2] [11] [] t174369 = true := by
  decide +kernel
def t174368 : CertTree := (.branch false t201009 [(2,t201010)])
theorem t174368_ok : checkTreeNode 11 72 12 [3,1,0,5,9,6,7,11,8,2] [] [] t174368 = true := by
  dsimp only [t174368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201009_ok,t201010_ok]
  decide +kernel
def t174367 : CertTree := (.conflictDup 0 3 4 6)
theorem t174367_ok : checkTreeNode 11 72 12 [3,1,11,5,9,6,7,0,8,2] [] [] t174367 = true := by
  decide +kernel
def t174366 : CertTree := (.branch false t201006 [(2,t201007),(7,t201008)])
theorem t174366_ok : checkTreeNode 11 72 12 [3,1,0,5,9,6,7,0,8,2] [11] [] t174366 = true := by
  dsimp only [t174366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201006_ok,t201007_ok,t201008_ok]
  decide +kernel
def t174365 : CertTree := (.conflictDup 5 7 7 9)
theorem t174365_ok : checkTreeNode 11 72 12 [3,1,0,5,7,6,11,9,8,2] [] [] t174365 = true := by
  decide +kernel
def t174364 : CertTree := (.conflictDup 1 4 7 9)
theorem t174364_ok : checkTreeNode 11 72 12 [3,1,11,5,7,6,0,9,8,2] [] [] t174364 = true := by
  decide +kernel
def t174363 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t174363_ok : checkTreeNode 11 72 12 [3,1,0,5,7,6,0,9,8,2] [11] [] t174363 = true := by
  decide +kernel
def t174362 : CertTree := (.advance 3 5 t201005)
theorem t174362_ok : checkTreeNode 11 72 12 [3,1,0,5,7,6,9,11,8,2] [] [] t174362 = true := by
  dsimp only [t174362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201005_ok]
  decide +kernel
def t174361 : CertTree := (.conflictDup 0 3 5 7)
theorem t174361_ok : checkTreeNode 11 72 12 [3,1,11,5,7,6,9,0,8,2] [] [] t174361 = true := by
  decide +kernel
def t174360 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t174360_ok : checkTreeNode 11 72 12 [3,1,0,5,7,6,9,0,8,2] [11] [] t174360 = true := by
  decide +kernel
def t139685 : CertTree := (.branch false t174428 [(2,t174429),(4,t174430)])
theorem t139685_ok : checkTreeNode 11 72 11 [3,1,0,5,0,10,8,6,7,2] [] [] t139685 = true := by
  dsimp only [t139685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174428_ok,t174429_ok,t174430_ok]
  decide +kernel
def t139684 : CertTree := (.conflictDup 3 5 7 10)
theorem t139684_ok : checkTreeNode 11 72 11 [3,1,0,5,10,0,8,6,7,2] [] [] t139684 = true := by
  decide +kernel
def t139683 : CertTree := (.conflictDup 2 4 7 10)
theorem t139683_ok : checkTreeNode 11 72 11 [3,1,10,5,0,0,8,6,7,2] [] [] t139683 = true := by
  decide +kernel
def t139682 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t139682_ok : checkTreeNode 11 72 11 [3,1,0,5,0,0,8,6,7,2] [10] [] t139682 = true := by
  decide +kernel
def t139681 : CertTree := (.branch false t174425 [(2,t174426),(4,t174427)])
theorem t139681_ok : checkTreeNode 11 72 11 [3,1,0,5,0,8,10,6,7,2] [] [] t139681 = true := by
  dsimp only [t139681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174425_ok,t174426_ok,t174427_ok]
  decide +kernel
def t139680 : CertTree := (.conflictDup 3 5 7 10)
theorem t139680_ok : checkTreeNode 11 72 11 [3,1,0,5,10,8,0,6,7,2] [] [] t139680 = true := by
  decide +kernel
def t139679 : CertTree := (.conflictDup 2 4 7 10)
theorem t139679_ok : checkTreeNode 11 72 11 [3,1,10,5,0,8,0,6,7,2] [] [] t139679 = true := by
  decide +kernel
def t139678 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t139678_ok : checkTreeNode 11 72 11 [3,1,0,5,0,8,0,6,7,2] [10] [] t139678 = true := by
  decide +kernel
def t139677 : CertTree := (.branch false t174423 [(2,t174424)])
theorem t139677_ok : checkTreeNode 11 72 11 [3,1,0,5,9,8,7,6,10,2] [] [] t139677 = true := by
  dsimp only [t139677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174423_ok,t174424_ok]
  decide +kernel
def t139676 : CertTree := (.conflictDup 2 4 5 7)
theorem t139676_ok : checkTreeNode 11 72 11 [3,1,10,5,9,8,7,6,0,2] [] [] t139676 = true := by
  decide +kernel
def t139675 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139675_ok : checkTreeNode 11 72 11 [3,1,0,5,9,8,7,6,0,2] [10] [] t139675 = true := by
  decide +kernel
def t139674 : CertTree := (.branch false t174420 [(2,t174421),(5,t174422)])
theorem t139674_ok : checkTreeNode 11 72 11 [3,1,0,5,7,0,9,6,8,2] [] [] t139674 = true := by
  dsimp only [t139674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174420_ok,t174421_ok,t174422_ok]
  decide +kernel
def t139673 : CertTree := (.conflictDup 4 6 7 10)
theorem t139673_ok : checkTreeNode 11 72 11 [3,1,0,5,7,10,8,6,9,2] [] [] t139673 = true := by
  decide +kernel
def t139672 : CertTree := (.conflictDup 1 3 8 10)
theorem t139672_ok : checkTreeNode 11 72 11 [3,1,10,5,7,0,8,6,9,2] [] [] t139672 = true := by
  decide +kernel
def t139671 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t139671_ok : checkTreeNode 11 72 11 [3,1,0,5,7,0,8,6,9,2] [10] [] t139671 = true := by
  decide +kernel
def t139670 : CertTree := (.conflictDup 3 5 8 10)
theorem t139670_ok : checkTreeNode 11 72 11 [3,1,0,5,7,9,8,6,10,2] [] [] t139670 = true := by
  decide +kernel
def t139669 : CertTree := (.conflictDup 0 3 6 8)
theorem t139669_ok : checkTreeNode 11 72 11 [3,1,10,5,7,9,8,6,0,2] [] [] t139669 = true := by
  decide +kernel
def t139668 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139668_ok : checkTreeNode 11 72 11 [3,1,0,5,7,9,8,6,0,2] [10] [] t139668 = true := by
  decide +kernel
def t139667 : CertTree := (.branch false t174417 [(2,t174418),(4,t174419)])
theorem t139667_ok : checkTreeNode 11 72 11 [3,1,0,5,0,10,6,8,7,2] [] [] t139667 = true := by
  dsimp only [t139667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174417_ok,t174418_ok,t174419_ok]
  decide +kernel
def t139666 : CertTree := (.conflictDup 3 5 7 9)
theorem t139666_ok : checkTreeNode 11 72 11 [3,1,0,5,10,0,6,8,7,2] [] [] t139666 = true := by
  decide +kernel
def t139665 : CertTree := (.conflictDup 2 4 7 9)
theorem t139665_ok : checkTreeNode 11 72 11 [3,1,10,5,0,0,6,8,7,2] [] [] t139665 = true := by
  decide +kernel
def t139664 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t139664_ok : checkTreeNode 11 72 11 [3,1,0,5,0,0,6,8,7,2] [10] [] t139664 = true := by
  decide +kernel
def t139663 : CertTree := (.branch false t174414 [(2,t174415),(4,t174416)])
theorem t139663_ok : checkTreeNode 11 72 11 [3,1,0,5,0,8,6,10,7,2] [] [] t139663 = true := by
  dsimp only [t139663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174414_ok,t174415_ok,t174416_ok]
  decide +kernel
def t139662 : CertTree := (.branch false t174411 [(2,t174412),(7,t174413)])
theorem t139662_ok : checkTreeNode 11 72 11 [3,1,0,5,10,8,6,0,7,2] [] [] t139662 = true := by
  dsimp only [t139662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174411_ok,t174412_ok,t174413_ok]
  decide +kernel
def t139661 : CertTree := (.conflictDup 0 3 5 7)
theorem t139661_ok : checkTreeNode 11 72 11 [3,1,10,5,0,8,6,0,7,2] [] [] t139661 = true := by
  decide +kernel
def t139660 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t139660_ok : checkTreeNode 11 72 11 [3,1,0,5,0,8,6,0,7,2] [10] [] t139660 = true := by
  decide +kernel
def t139659 : CertTree := (.branch false t174408 [(2,t174409),(5,t174410)])
theorem t139659_ok : checkTreeNode 11 72 11 [3,1,0,5,8,0,6,10,7,2] [] [] t139659 = true := by
  dsimp only [t139659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174408_ok,t174409_ok,t174410_ok]
  decide +kernel
def t139658 : CertTree := (.branch false t174405 [(2,t174406),(7,t174407)])
theorem t139658_ok : checkTreeNode 11 72 11 [3,1,0,5,8,10,6,0,7,2] [] [] t139658 = true := by
  dsimp only [t139658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174405_ok,t174406_ok,t174407_ok]
  decide +kernel
def t139657 : CertTree := (.advance 1 3 t174404)
theorem t139657_ok : checkTreeNode 11 72 11 [3,1,10,5,8,0,6,0,7,2] [] [] t139657 = true := by
  dsimp only [t139657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174404_ok]
  decide +kernel
def t139656 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2)] [])
theorem t139656_ok : checkTreeNode 11 72 11 [3,1,0,5,8,0,6,0,7,2] [10] [] t139656 = true := by
  decide +kernel
def t139655 : CertTree := (.branch false t174401 [(2,t174402),(5,t174403)])
theorem t139655_ok : checkTreeNode 11 72 11 [3,1,0,5,9,0,6,7,8,2] [] [] t139655 = true := by
  dsimp only [t139655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174401_ok,t174402_ok,t174403_ok]
  decide +kernel
def t139654 : CertTree := (.conflictDup 4 6 7 10)
theorem t139654_ok : checkTreeNode 11 72 11 [3,1,0,5,10,8,6,7,9,2] [] [] t139654 = true := by
  decide +kernel
def t139653 : CertTree := (.conflictDup 1 3 8 10)
theorem t139653_ok : checkTreeNode 11 72 11 [3,1,10,5,0,8,6,7,9,2] [] [] t139653 = true := by
  decide +kernel
def t139652 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t139652_ok : checkTreeNode 11 72 11 [3,1,0,5,0,8,6,7,9,2] [10] [] t139652 = true := by
  decide +kernel
def t139651 : CertTree := (.branch false t174398 [(2,t174399),(4,t174400)])
theorem t139651_ok : checkTreeNode 11 72 11 [3,1,0,5,0,7,6,9,8,2] [] [] t139651 = true := by
  dsimp only [t139651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174398_ok,t174399_ok,t174400_ok]
  decide +kernel
def t139650 : CertTree := (.branch false t174395 [(2,t174396),(7,t174397)])
theorem t139650_ok : checkTreeNode 11 72 11 [3,1,0,5,9,7,6,0,8,2] [] [] t139650 = true := by
  dsimp only [t139650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174395_ok,t174396_ok,t174397_ok]
  decide +kernel
def t139649 : CertTree := (.conflictDup 4 6 7 9)
theorem t139649_ok : checkTreeNode 11 72 11 [3,1,0,5,10,7,6,8,9,2] [] [] t139649 = true := by
  decide +kernel
def t139648 : CertTree := (.conflictDup 1 3 8 10)
theorem t139648_ok : checkTreeNode 11 72 11 [3,1,10,5,0,7,6,8,9,2] [] [] t139648 = true := by
  decide +kernel
def t139647 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t139647_ok : checkTreeNode 11 72 11 [3,1,0,5,0,7,6,8,9,2] [10] [] t139647 = true := by
  decide +kernel
def t139646 : CertTree := (.branch false t174392 [(2,t174393),(5,t174394)])
theorem t139646_ok : checkTreeNode 11 72 11 [3,1,0,5,7,0,6,9,8,2] [] [] t139646 = true := by
  dsimp only [t139646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174392_ok,t174393_ok,t174394_ok]
  decide +kernel
def t139645 : CertTree := (.branch false t174389 [(2,t174390),(7,t174391)])
theorem t139645_ok : checkTreeNode 11 72 11 [3,1,0,5,7,9,6,0,8,2] [] [] t139645 = true := by
  dsimp only [t139645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174389_ok,t174390_ok,t174391_ok]
  decide +kernel
def t139644 : CertTree := (.conflictDup 4 6 7 9)
theorem t139644_ok : checkTreeNode 11 72 11 [3,1,0,5,7,10,6,8,9,2] [] [] t139644 = true := by
  decide +kernel
def t139643 : CertTree := (.conflictDup 1 3 8 10)
theorem t139643_ok : checkTreeNode 11 72 11 [3,1,10,5,7,0,6,8,9,2] [] [] t139643 = true := by
  decide +kernel
def t139642 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t139642_ok : checkTreeNode 11 72 11 [3,1,0,5,7,0,6,8,9,2] [10] [] t139642 = true := by
  decide +kernel
def t139641 : CertTree := (.conflictDup 3 5 8 10)
theorem t139641_ok : checkTreeNode 11 72 11 [3,1,0,5,7,9,6,8,10,2] [] [] t139641 = true := by
  decide +kernel
def t139640 : CertTree := (.conflictDup 0 3 6 8)
theorem t139640_ok : checkTreeNode 11 72 11 [3,1,10,5,7,9,6,8,0,2] [] [] t139640 = true := by
  decide +kernel
def t139639 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139639_ok : checkTreeNode 11 72 11 [3,1,0,5,7,9,6,8,0,2] [10] [] t139639 = true := by
  decide +kernel
def t139638 : CertTree := (.conflictDup 4 7 7 10)
theorem t139638_ok : checkTreeNode 11 72 11 [3,1,0,5,7,8,6,10,9,2] [] [] t139638 = true := by
  decide +kernel
def t139637 : CertTree := (.conflictDup 1 3 8 10)
theorem t139637_ok : checkTreeNode 11 72 11 [3,1,10,5,7,8,6,0,9,2] [] [] t139637 = true := by
  decide +kernel
def t139636 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t139636_ok : checkTreeNode 11 72 11 [3,1,0,5,7,8,6,0,9,2] [10] [] t139636 = true := by
  decide +kernel
def t139635 : CertTree := (.branch false t174386 [(2,t174387),(4,t174388)])
theorem t139635_ok : checkTreeNode 11 72 11 [3,1,0,5,0,6,10,8,7,2] [] [] t139635 = true := by
  dsimp only [t139635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174386_ok,t174387_ok,t174388_ok]
  decide +kernel
def t139634 : CertTree := (.conflictDup 3 5 7 9)
theorem t139634_ok : checkTreeNode 11 72 11 [3,1,0,5,10,6,0,8,7,2] [] [] t139634 = true := by
  decide +kernel
def t139633 : CertTree := (.conflictDup 2 4 7 9)
theorem t139633_ok : checkTreeNode 11 72 11 [3,1,10,5,0,6,0,8,7,2] [] [] t139633 = true := by
  decide +kernel
def t139632 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t139632_ok : checkTreeNode 11 72 11 [3,1,0,5,0,6,0,8,7,2] [10] [] t139632 = true := by
  decide +kernel
def t139631 : CertTree := (.branch false t174383 [(2,t174384),(4,t174385)])
theorem t139631_ok : checkTreeNode 11 72 11 [3,1,0,5,0,6,8,10,7,2] [] [] t139631 = true := by
  dsimp only [t139631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174383_ok,t174384_ok,t174385_ok]
  decide +kernel
def t139630 : CertTree := (.branch false t174380 [(2,t174381),(7,t174382)])
theorem t139630_ok : checkTreeNode 11 72 11 [3,1,0,5,10,6,8,0,7,2] [] [] t139630 = true := by
  dsimp only [t139630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174380_ok,t174381_ok,t174382_ok]
  decide +kernel
def t139629 : CertTree := (.conflictDup 0 3 5 7)
theorem t139629_ok : checkTreeNode 11 72 11 [3,1,10,5,0,6,8,0,7,2] [] [] t139629 = true := by
  decide +kernel
def t139628 : CertTree := (.branch false t174376 [(2,t174377),(4,t174378),(7,t174379)])
theorem t139628_ok : checkTreeNode 11 72 11 [3,1,0,5,0,6,8,0,7,2] [10] [] t139628 = true := by
  dsimp only [t139628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174376_ok,t174377_ok,t174378_ok,t174379_ok]
  decide +kernel
def t139627 : CertTree := (.conflictDup 3 6 7 10)
theorem t139627_ok : checkTreeNode 11 72 11 [3,1,0,5,8,6,0,10,7,2] [] [] t139627 = true := by
  decide +kernel
def t139626 : CertTree := (.branch false t174373 [(2,t174374),(7,t174375)])
theorem t139626_ok : checkTreeNode 11 72 11 [3,1,0,5,8,6,10,0,7,2] [] [] t139626 = true := by
  dsimp only [t139626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174373_ok,t174374_ok,t174375_ok]
  decide +kernel
def t139625 : CertTree := (.conflictDup 0 3 4 6)
theorem t139625_ok : checkTreeNode 11 72 11 [3,1,10,5,8,6,0,0,7,2] [] [] t139625 = true := by
  decide +kernel
def t139624 : CertTree := (.dual 10002 [(1667,p 0x1544739839ca24418820c2),(3333,p 0x2239ce)] [])
theorem t139624_ok : checkTreeNode 11 72 11 [3,1,0,5,8,6,0,0,7,2] [10] [] t139624 = true := by
  decide +kernel
def t139623 : CertTree := (.conflictDup 4 6 7 9)
theorem t139623_ok : checkTreeNode 11 72 11 [3,1,0,5,10,6,8,7,9,2] [] [] t139623 = true := by
  decide +kernel
def t139622 : CertTree := (.conflictDup 1 3 8 10)
theorem t139622_ok : checkTreeNode 11 72 11 [3,1,10,5,0,6,8,7,9,2] [] [] t139622 = true := by
  decide +kernel
def t139621 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t139621_ok : checkTreeNode 11 72 11 [3,1,0,5,0,6,8,7,9,2] [10] [] t139621 = true := by
  decide +kernel
def t139620 : CertTree := (.conflictDup 5 7 7 9)
theorem t139620_ok : checkTreeNode 11 72 11 [3,1,0,5,8,6,10,7,9,2] [] [] t139620 = true := by
  decide +kernel
def t139619 : CertTree := (.conflictDup 1 3 8 10)
theorem t139619_ok : checkTreeNode 11 72 11 [3,1,10,5,8,6,0,7,9,2] [] [] t139619 = true := by
  decide +kernel
def t139618 : CertTree := (.advance 8 10 t174372)
theorem t139618_ok : checkTreeNode 11 72 11 [3,1,0,5,8,6,0,7,9,2] [10] [] t139618 = true := by
  dsimp only [t139618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174372_ok]
  decide +kernel
def t139617 : CertTree := (.conflictDup 3 6 7 10)
theorem t139617_ok : checkTreeNode 11 72 11 [3,1,0,5,8,6,9,7,10,2] [] [] t139617 = true := by
  decide +kernel
def t139616 : CertTree := (.conflictDup 1 4 6 8)
theorem t139616_ok : checkTreeNode 11 72 11 [3,1,10,5,8,6,9,7,0,2] [] [] t139616 = true := by
  decide +kernel
def t139615 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139615_ok : checkTreeNode 11 72 11 [3,1,0,5,8,6,9,7,0,2] [10] [] t139615 = true := by
  decide +kernel
def t139614 : CertTree := (.branch false t174369 [(2,t174370),(4,t174371)])
theorem t139614_ok : checkTreeNode 11 72 11 [3,1,0,5,0,6,7,9,8,2] [] [] t139614 = true := by
  dsimp only [t139614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174369_ok,t174370_ok,t174371_ok]
  decide +kernel
def t139613 : CertTree := (.branch false t174366 [(2,t174367),(7,t174368)])
theorem t139613_ok : checkTreeNode 11 72 11 [3,1,0,5,9,6,7,0,8,2] [] [] t139613 = true := by
  dsimp only [t139613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174366_ok,t174367_ok,t174368_ok]
  decide +kernel
def t139612 : CertTree := (.conflictDup 3 5 6 8)
theorem t139612_ok : checkTreeNode 11 72 11 [3,1,0,5,10,6,7,8,9,2] [] [] t139612 = true := by
  decide +kernel
def t139611 : CertTree := (.conflictDup 1 3 8 10)
theorem t139611_ok : checkTreeNode 11 72 11 [3,1,10,5,0,6,7,8,9,2] [] [] t139611 = true := by
  decide +kernel
def t139610 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t139610_ok : checkTreeNode 11 72 11 [3,1,0,5,0,6,7,8,9,2] [10] [] t139610 = true := by
  decide +kernel
def t139609 : CertTree := (.branch false t174363 [(2,t174364),(6,t174365)])
theorem t139609_ok : checkTreeNode 11 72 11 [3,1,0,5,7,6,0,9,8,2] [] [] t139609 = true := by
  dsimp only [t139609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174363_ok,t174364_ok,t174365_ok]
  decide +kernel
def t139608 : CertTree := (.branch false t174360 [(2,t174361),(7,t174362)])
theorem t139608_ok : checkTreeNode 11 72 11 [3,1,0,5,7,6,9,0,8,2] [] [] t139608 = true := by
  dsimp only [t139608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174360_ok,t174361_ok,t174362_ok]
  decide +kernel
def t139607 : CertTree := (.conflictDup 3 6 6 8)
theorem t139607_ok : checkTreeNode 11 72 11 [3,1,0,5,7,6,10,8,9,2] [] [] t139607 = true := by
  decide +kernel
def t139606 : CertTree := (.conflictDup 1 3 8 10)
theorem t139606_ok : checkTreeNode 11 72 11 [3,1,10,5,7,6,0,8,9,2] [] [] t139606 = true := by
  decide +kernel
def t139605 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t139605_ok : checkTreeNode 11 72 11 [3,1,0,5,7,6,0,8,9,2] [10] [] t139605 = true := by
  decide +kernel
def t139604 : CertTree := (.conflictDup 3 5 8 10)
theorem t139604_ok : checkTreeNode 11 72 11 [3,1,0,5,7,6,9,8,10,2] [] [] t139604 = true := by
  decide +kernel
def t139603 : CertTree := (.conflictDup 1 5 5 8)
theorem t139603_ok : checkTreeNode 11 72 11 [3,1,10,5,7,6,9,8,0,2] [] [] t139603 = true := by
  decide +kernel
def t139602 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139602_ok : checkTreeNode 11 72 11 [3,1,0,5,7,6,9,8,0,2] [10] [] t139602 = true := by
  decide +kernel
def t139601 : CertTree := (.conflictDup 4 7 7 10)
theorem t139601_ok : checkTreeNode 11 72 11 [3,1,0,5,7,6,8,10,9,2] [] [] t139601 = true := by
  decide +kernel
def t139600 : CertTree := (.conflictDup 1 3 8 10)
theorem t139600_ok : checkTreeNode 11 72 11 [3,1,10,5,7,6,8,0,9,2] [] [] t139600 = true := by
  decide +kernel
def t139599 : CertTree := (.dual 8 [(1,p 0x2a420e2c518820c2),(4,p 0x4210)] [])
theorem t139599_ok : checkTreeNode 11 72 11 [3,1,0,5,7,6,8,0,9,2] [10] [] t139599 = true := by
  decide +kernel
def t139598 : CertTree := (.conflictDup 3 5 8 10)
theorem t139598_ok : checkTreeNode 11 72 11 [3,1,0,5,7,6,8,9,10,2] [] [] t139598 = true := by
  decide +kernel
def t139597 : CertTree := (.conflictDup 1 5 5 8)
theorem t139597_ok : checkTreeNode 11 72 11 [3,1,10,5,7,6,8,9,0,2] [] [] t139597 = true := by
  decide +kernel
def t139596 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139596_ok : checkTreeNode 11 72 11 [3,1,0,5,7,6,8,9,0,2] [10] [] t139596 = true := by
  decide +kernel
def t100585 : CertTree := (.branch false t139682 [(2,t139683),(4,t139684),(5,t139685)])
theorem t100585_ok : checkTreeNode 11 72 10 [3,1,0,5,0,0,8,6,7,2] [] [] t100585 = true := by
  dsimp only [t100585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139682_ok,t139683_ok,t139684_ok,t139685_ok]
  decide +kernel
def t100584 : CertTree := (.branch false t139678 [(2,t139679),(4,t139680),(6,t139681)])
theorem t100584_ok : checkTreeNode 11 72 10 [3,1,0,5,0,8,0,6,7,2] [] [] t100584 = true := by
  dsimp only [t100584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139678_ok,t139679_ok,t139680_ok,t139681_ok]
  decide +kernel
def t100583 : CertTree := (.conflictDup 5 7 7 10)
theorem t100583_ok : checkTreeNode 11 72 10 [3,1,0,5,0,9,7,6,8,2] [] [] t100583 = true := by
  decide +kernel
def t100582 : CertTree := (.conflictDup 3 5 7 9)
theorem t100582_ok : checkTreeNode 11 72 10 [3,1,0,5,9,0,7,6,8,2] [] [] t100582 = true := by
  decide +kernel
def t100581 : CertTree := (.conflictDup 1 3 8 10)
theorem t100581_ok : checkTreeNode 11 72 10 [3,1,9,5,0,0,7,6,8,2] [] [] t100581 = true := by
  decide +kernel
def t100580 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t100580_ok : checkTreeNode 11 72 10 [3,1,0,5,0,0,7,6,8,2] [9] [] t100580 = true := by
  decide +kernel
def t100579 : CertTree := (.conflictDup 5 7 7 9)
theorem t100579_ok : checkTreeNode 11 72 10 [3,1,0,5,0,8,7,6,9,2] [] [] t100579 = true := by
  decide +kernel
def t100578 : CertTree := (.branch false t139675 [(2,t139676),(8,t139677)])
theorem t100578_ok : checkTreeNode 11 72 10 [3,1,0,5,9,8,7,6,0,2] [] [] t100578 = true := by
  dsimp only [t100578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139675_ok,t139676_ok,t139677_ok]
  decide +kernel
def t100577 : CertTree := (.conflictDup 0 3 6 8)
theorem t100577_ok : checkTreeNode 11 72 10 [3,1,9,5,0,8,7,6,0,2] [] [] t100577 = true := by
  decide +kernel
def t100576 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t100576_ok : checkTreeNode 11 72 10 [3,1,0,5,0,8,7,6,0,2] [9] [] t100576 = true := by
  decide +kernel
def t100575 : CertTree := (.conflictDup 5 7 7 10)
theorem t100575_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,9,6,8,2] [] [] t100575 = true := by
  decide +kernel
def t100574 : CertTree := (.conflictDup 4 6 7 10)
theorem t100574_ok : checkTreeNode 11 72 10 [3,1,0,5,9,7,0,6,8,2] [] [] t100574 = true := by
  decide +kernel
def t100573 : CertTree := (.conflictDup 1 3 8 10)
theorem t100573_ok : checkTreeNode 11 72 10 [3,1,9,5,0,7,0,6,8,2] [] [] t100573 = true := by
  decide +kernel
def t100572 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t100572_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,0,6,8,2] [9] [] t100572 = true := by
  decide +kernel
def t100571 : CertTree := (.conflictDup 5 7 7 9)
theorem t100571_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,8,6,9,2] [] [] t100571 = true := by
  decide +kernel
def t100570 : CertTree := (.conflictDup 3 5 6 8)
theorem t100570_ok : checkTreeNode 11 72 10 [3,1,0,5,9,7,8,6,0,2] [] [] t100570 = true := by
  decide +kernel
def t100569 : CertTree := (.conflictDup 2 4 6 8)
theorem t100569_ok : checkTreeNode 11 72 10 [3,1,9,5,0,7,8,6,0,2] [] [] t100569 = true := by
  decide +kernel
def t100568 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t100568_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,8,6,0,2] [9] [] t100568 = true := by
  decide +kernel
def t100567 : CertTree := (.conflictDup 4 6 7 9)
theorem t100567_ok : checkTreeNode 11 72 10 [3,1,0,5,8,7,0,6,9,2] [] [] t100567 = true := by
  decide +kernel
def t100566 : CertTree := (.conflictDup 4 6 6 8)
theorem t100566_ok : checkTreeNode 11 72 10 [3,1,0,5,8,7,9,6,0,2] [] [] t100566 = true := by
  decide +kernel
def t100565 : CertTree := (.conflictDup 1 4 4 6)
theorem t100565_ok : checkTreeNode 11 72 10 [3,1,9,5,8,7,0,6,0,2] [] [] t100565 = true := by
  decide +kernel
def t100564 : CertTree := (.dual 6 [(1,p 0x2a52504c839839ca24418820c2)] [])
theorem t100564_ok : checkTreeNode 11 72 10 [3,1,0,5,8,7,0,6,0,2] [9] [] t100564 = true := by
  decide +kernel
def t100563 : CertTree := (.advance 8 10 t139674)
theorem t100563_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,9,6,8,2] [] [] t100563 = true := by
  dsimp only [t100563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139674_ok]
  decide +kernel
def t100562 : CertTree := (.conflictDup 4 6 7 10)
theorem t100562_ok : checkTreeNode 11 72 10 [3,1,0,5,7,9,0,6,8,2] [] [] t100562 = true := by
  decide +kernel
def t100561 : CertTree := (.conflictDup 1 3 8 10)
theorem t100561_ok : checkTreeNode 11 72 10 [3,1,9,5,7,0,0,6,8,2] [] [] t100561 = true := by
  decide +kernel
def t100560 : CertTree := (.dual 2 [(1,p 0xf18c60e18c4),(1,p 0x1e318c)] [])
theorem t100560_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,0,6,8,2] [9] [] t100560 = true := by
  decide +kernel
def t100559 : CertTree := (.branch false t139671 [(2,t139672),(5,t139673)])
theorem t100559_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,8,6,9,2] [] [] t100559 = true := by
  dsimp only [t100559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139671_ok,t139672_ok,t139673_ok]
  decide +kernel
def t100558 : CertTree := (.branch false t139668 [(2,t139669),(8,t139670)])
theorem t100558_ok : checkTreeNode 11 72 10 [3,1,0,5,7,9,8,6,0,2] [] [] t100558 = true := by
  dsimp only [t100558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139668_ok,t139669_ok,t139670_ok]
  decide +kernel
def t100557 : CertTree := (.conflictDup 2 4 6 8)
theorem t100557_ok : checkTreeNode 11 72 10 [3,1,9,5,7,0,8,6,0,2] [] [] t100557 = true := by
  decide +kernel
def t100556 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t100556_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,8,6,0,2] [9] [] t100556 = true := by
  decide +kernel
def t100555 : CertTree := (.conflictDup 4 6 7 9)
theorem t100555_ok : checkTreeNode 11 72 10 [3,1,0,5,7,8,0,6,9,2] [] [] t100555 = true := by
  decide +kernel
def t100554 : CertTree := (.conflictDup 4 6 6 8)
theorem t100554_ok : checkTreeNode 11 72 10 [3,1,0,5,7,8,9,6,0,2] [] [] t100554 = true := by
  decide +kernel
def t100553 : CertTree := (.conflictDup 1 4 4 6)
theorem t100553_ok : checkTreeNode 11 72 10 [3,1,9,5,7,8,0,6,0,2] [] [] t100553 = true := by
  decide +kernel
def t100552 : CertTree := (.dual 9 [(1,p 0x54a4a0a90730839439c82c518828c2)] [])
theorem t100552_ok : checkTreeNode 11 72 10 [3,1,0,5,7,8,0,6,0,2] [9] [] t100552 = true := by
  decide +kernel
def t100551 : CertTree := (.branch false t139664 [(2,t139665),(4,t139666),(5,t139667)])
theorem t100551_ok : checkTreeNode 11 72 10 [3,1,0,5,0,0,6,8,7,2] [] [] t100551 = true := by
  dsimp only [t100551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139664_ok,t139665_ok,t139666_ok,t139667_ok]
  decide +kernel
def t100550 : CertTree := (.branch false t139660 [(2,t139661),(4,t139662),(7,t139663)])
theorem t100550_ok : checkTreeNode 11 72 10 [3,1,0,5,0,8,6,0,7,2] [] [] t100550 = true := by
  dsimp only [t100550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139660_ok,t139661_ok,t139662_ok,t139663_ok]
  decide +kernel
def t100549 : CertTree := (.branch false t139656 [(2,t139657),(5,t139658),(7,t139659)])
theorem t100549_ok : checkTreeNode 11 72 10 [3,1,0,5,8,0,6,0,7,2] [] [] t100549 = true := by
  dsimp only [t100549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139656_ok,t139657_ok,t139658_ok,t139659_ok]
  decide +kernel
def t100548 : CertTree := (.conflictDup 5 7 7 9)
theorem t100548_ok : checkTreeNode 11 72 10 [3,1,0,5,0,9,6,7,8,2] [] [] t100548 = true := by
  decide +kernel
def t100547 : CertTree := (.advance 8 10 t139655)
theorem t100547_ok : checkTreeNode 11 72 10 [3,1,0,5,9,0,6,7,8,2] [] [] t100547 = true := by
  dsimp only [t100547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139655_ok]
  decide +kernel
def t100546 : CertTree := (.conflictDup 1 3 8 10)
theorem t100546_ok : checkTreeNode 11 72 10 [3,1,9,5,0,0,6,7,8,2] [] [] t100546 = true := by
  decide +kernel
def t100545 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t100545_ok : checkTreeNode 11 72 10 [3,1,0,5,0,0,6,7,8,2] [9] [] t100545 = true := by
  decide +kernel
def t100544 : CertTree := (.branch false t139652 [(2,t139653),(4,t139654)])
theorem t100544_ok : checkTreeNode 11 72 10 [3,1,0,5,0,8,6,7,9,2] [] [] t100544 = true := by
  dsimp only [t100544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139652_ok,t139653_ok,t139654_ok]
  decide +kernel
def t100543 : CertTree := (.conflictDup 3 5 5 7)
theorem t100543_ok : checkTreeNode 11 72 10 [3,1,0,5,9,8,6,7,0,2] [] [] t100543 = true := by
  decide +kernel
def t100542 : CertTree := (.conflictDup 0 3 6 8)
theorem t100542_ok : checkTreeNode 11 72 10 [3,1,9,5,0,8,6,7,0,2] [] [] t100542 = true := by
  decide +kernel
def t100541 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t100541_ok : checkTreeNode 11 72 10 [3,1,0,5,0,8,6,7,0,2] [9] [] t100541 = true := by
  decide +kernel
def t100540 : CertTree := (.advance 8 10 t139651)
theorem t100540_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,6,9,8,2] [] [] t100540 = true := by
  dsimp only [t100540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139651_ok]
  decide +kernel
def t100539 : CertTree := (.advance 8 10 t139650)
theorem t100539_ok : checkTreeNode 11 72 10 [3,1,0,5,9,7,6,0,8,2] [] [] t100539 = true := by
  dsimp only [t100539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139650_ok]
  decide +kernel
def t100538 : CertTree := (.conflictDup 1 3 8 10)
theorem t100538_ok : checkTreeNode 11 72 10 [3,1,9,5,0,7,6,0,8,2] [] [] t100538 = true := by
  decide +kernel
def t100537 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t100537_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,6,0,8,2] [9] [] t100537 = true := by
  decide +kernel
def t100536 : CertTree := (.branch false t139647 [(2,t139648),(4,t139649)])
theorem t100536_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,6,8,9,2] [] [] t100536 = true := by
  dsimp only [t100536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139647_ok,t139648_ok,t139649_ok]
  decide +kernel
def t100535 : CertTree := (.conflictDup 3 5 6 8)
theorem t100535_ok : checkTreeNode 11 72 10 [3,1,0,5,9,7,6,8,0,2] [] [] t100535 = true := by
  decide +kernel
def t100534 : CertTree := (.conflictDup 2 4 6 8)
theorem t100534_ok : checkTreeNode 11 72 10 [3,1,9,5,0,7,6,8,0,2] [] [] t100534 = true := by
  decide +kernel
def t100533 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e25262239482c518820c2),(790,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t100533_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,6,8,0,2] [9] [] t100533 = true := by
  decide +kernel
def t100532 : CertTree := (.advance 8 10 t139646)
theorem t100532_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,6,9,8,2] [] [] t100532 = true := by
  dsimp only [t100532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139646_ok]
  decide +kernel
def t100531 : CertTree := (.advance 8 10 t139645)
theorem t100531_ok : checkTreeNode 11 72 10 [3,1,0,5,7,9,6,0,8,2] [] [] t100531 = true := by
  dsimp only [t100531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139645_ok]
  decide +kernel
def t100530 : CertTree := (.conflictDup 1 3 8 10)
theorem t100530_ok : checkTreeNode 11 72 10 [3,1,9,5,7,0,6,0,8,2] [] [] t100530 = true := by
  decide +kernel
def t100529 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t100529_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,6,0,8,2] [9] [] t100529 = true := by
  decide +kernel
def t100528 : CertTree := (.branch false t139642 [(2,t139643),(5,t139644)])
theorem t100528_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,6,8,9,2] [] [] t100528 = true := by
  dsimp only [t100528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139642_ok,t139643_ok,t139644_ok]
  decide +kernel
def t100527 : CertTree := (.branch false t139639 [(2,t139640),(8,t139641)])
theorem t100527_ok : checkTreeNode 11 72 10 [3,1,0,5,7,9,6,8,0,2] [] [] t100527 = true := by
  dsimp only [t100527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139639_ok,t139640_ok,t139641_ok]
  decide +kernel
def t100526 : CertTree := (.conflictDup 2 4 6 8)
theorem t100526_ok : checkTreeNode 11 72 10 [3,1,9,5,7,0,6,8,0,2] [] [] t100526 = true := by
  decide +kernel
def t100525 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t100525_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,6,8,0,2] [9] [] t100525 = true := by
  decide +kernel
def t100524 : CertTree := (.branch false t139636 [(2,t139637),(7,t139638)])
theorem t100524_ok : checkTreeNode 11 72 10 [3,1,0,5,7,8,6,0,9,2] [] [] t100524 = true := by
  dsimp only [t100524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139636_ok,t139637_ok,t139638_ok]
  decide +kernel
def t100523 : CertTree := (.conflictDup 4 6 6 8)
theorem t100523_ok : checkTreeNode 11 72 10 [3,1,0,5,7,8,6,9,0,2] [] [] t100523 = true := by
  decide +kernel
def t100522 : CertTree := (.conflictDup 2 4 5 7)
theorem t100522_ok : checkTreeNode 11 72 10 [3,1,9,5,7,8,6,0,0,2] [] [] t100522 = true := by
  decide +kernel
def t100521 : CertTree := (.dual 9997 [(833,p 0x5552907128308414420834618830c2),(1667,p 0x264210)] [])
theorem t100521_ok : checkTreeNode 11 72 10 [3,1,0,5,7,8,6,0,0,2] [9] [] t100521 = true := by
  decide +kernel
def t100520 : CertTree := (.branch false t139632 [(2,t139633),(4,t139634),(6,t139635)])
theorem t100520_ok : checkTreeNode 11 72 10 [3,1,0,5,0,6,0,8,7,2] [] [] t100520 = true := by
  dsimp only [t100520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139632_ok,t139633_ok,t139634_ok,t139635_ok]
  decide +kernel
def t100519 : CertTree := (.branch false t139628 [(2,t139629),(4,t139630),(7,t139631)])
theorem t100519_ok : checkTreeNode 11 72 10 [3,1,0,5,0,6,8,0,7,2] [] [] t100519 = true := by
  dsimp only [t100519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139628_ok,t139629_ok,t139630_ok,t139631_ok]
  decide +kernel
def t100518 : CertTree := (.branch false t139624 [(2,t139625),(6,t139626),(7,t139627)])
theorem t100518_ok : checkTreeNode 11 72 10 [3,1,0,5,8,6,0,0,7,2] [] [] t100518 = true := by
  dsimp only [t100518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139624_ok,t139625_ok,t139626_ok,t139627_ok]
  decide +kernel
def t100517 : CertTree := (.conflictDup 5 7 7 9)
theorem t100517_ok : checkTreeNode 11 72 10 [3,1,0,5,0,6,9,7,8,2] [] [] t100517 = true := by
  decide +kernel
def t100516 : CertTree := (.conflictDup 4 6 7 9)
theorem t100516_ok : checkTreeNode 11 72 10 [3,1,0,5,9,6,0,7,8,2] [] [] t100516 = true := by
  decide +kernel
def t100515 : CertTree := (.conflictDup 1 3 8 10)
theorem t100515_ok : checkTreeNode 11 72 10 [3,1,9,5,0,6,0,7,8,2] [] [] t100515 = true := by
  decide +kernel
def t100514 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t100514_ok : checkTreeNode 11 72 10 [3,1,0,5,0,6,0,7,8,2] [9] [] t100514 = true := by
  decide +kernel
def t100513 : CertTree := (.branch false t139621 [(2,t139622),(4,t139623)])
theorem t100513_ok : checkTreeNode 11 72 10 [3,1,0,5,0,6,8,7,9,2] [] [] t100513 = true := by
  dsimp only [t100513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139621_ok,t139622_ok,t139623_ok]
  decide +kernel
def t100512 : CertTree := (.conflictDup 4 6 6 8)
theorem t100512_ok : checkTreeNode 11 72 10 [3,1,0,5,9,6,8,7,0,2] [] [] t100512 = true := by
  decide +kernel
def t100511 : CertTree := (.conflictDup 1 4 6 8)
theorem t100511_ok : checkTreeNode 11 72 10 [3,1,9,5,0,6,8,7,0,2] [] [] t100511 = true := by
  decide +kernel
def t100510 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e25262239482c518820c2),(790,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t100510_ok : checkTreeNode 11 72 10 [3,1,0,5,0,6,8,7,0,2] [9] [] t100510 = true := by
  decide +kernel
def t100509 : CertTree := (.branch false t139618 [(2,t139619),(6,t139620)])
theorem t100509_ok : checkTreeNode 11 72 10 [3,1,0,5,8,6,0,7,9,2] [] [] t100509 = true := by
  dsimp only [t100509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139618_ok,t139619_ok,t139620_ok]
  decide +kernel
def t100508 : CertTree := (.branch false t139615 [(2,t139616),(8,t139617)])
theorem t100508_ok : checkTreeNode 11 72 10 [3,1,0,5,8,6,9,7,0,2] [] [] t100508 = true := by
  dsimp only [t100508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139615_ok,t139616_ok,t139617_ok]
  decide +kernel
def t100507 : CertTree := (.conflictDup 2 4 4 6)
theorem t100507_ok : checkTreeNode 11 72 10 [3,1,9,5,8,6,0,7,0,2] [] [] t100507 = true := by
  decide +kernel
def t100506 : CertTree := (.dual 12 [(1,p 0x54a4a0a94730839441c834618830c2)] [])
theorem t100506_ok : checkTreeNode 11 72 10 [3,1,0,5,8,6,0,7,0,2] [9] [] t100506 = true := by
  decide +kernel
def t100505 : CertTree := (.advance 8 10 t139614)
theorem t100505_ok : checkTreeNode 11 72 10 [3,1,0,5,0,6,7,9,8,2] [] [] t100505 = true := by
  dsimp only [t100505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139614_ok]
  decide +kernel
def t100504 : CertTree := (.advance 8 10 t139613)
theorem t100504_ok : checkTreeNode 11 72 10 [3,1,0,5,9,6,7,0,8,2] [] [] t100504 = true := by
  dsimp only [t100504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139613_ok]
  decide +kernel
def t100503 : CertTree := (.conflictDup 1 3 8 10)
theorem t100503_ok : checkTreeNode 11 72 10 [3,1,9,5,0,6,7,0,8,2] [] [] t100503 = true := by
  decide +kernel
def t100502 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t100502_ok : checkTreeNode 11 72 10 [3,1,0,5,0,6,7,0,8,2] [9] [] t100502 = true := by
  decide +kernel
def t100501 : CertTree := (.branch false t139610 [(2,t139611),(4,t139612)])
theorem t100501_ok : checkTreeNode 11 72 10 [3,1,0,5,0,6,7,8,9,2] [] [] t100501 = true := by
  dsimp only [t100501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139610_ok,t139611_ok,t139612_ok]
  decide +kernel
def t100500 : CertTree := (.conflictDup 4 6 6 8)
theorem t100500_ok : checkTreeNode 11 72 10 [3,1,0,5,9,6,7,8,0,2] [] [] t100500 = true := by
  decide +kernel
def t100499 : CertTree := (.conflictDup 1 4 6 8)
theorem t100499_ok : checkTreeNode 11 72 10 [3,1,9,5,0,6,7,8,0,2] [] [] t100499 = true := by
  decide +kernel
def t100498 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e25262239482c518820c2),(790,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t100498_ok : checkTreeNode 11 72 10 [3,1,0,5,0,6,7,8,0,2] [9] [] t100498 = true := by
  decide +kernel
def t100497 : CertTree := (.advance 8 10 t139609)
theorem t100497_ok : checkTreeNode 11 72 10 [3,1,0,5,7,6,0,9,8,2] [] [] t100497 = true := by
  dsimp only [t100497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139609_ok]
  decide +kernel
def t100496 : CertTree := (.advance 8 10 t139608)
theorem t100496_ok : checkTreeNode 11 72 10 [3,1,0,5,7,6,9,0,8,2] [] [] t100496 = true := by
  dsimp only [t100496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139608_ok]
  decide +kernel
def t100495 : CertTree := (.conflictDup 1 3 8 10)
theorem t100495_ok : checkTreeNode 11 72 10 [3,1,9,5,7,6,0,0,8,2] [] [] t100495 = true := by
  decide +kernel
def t100494 : CertTree := (.dual 9 [(1,p 0x2a98e730739439c82c518828c2),(3,p 0x2239ce)] [])
theorem t100494_ok : checkTreeNode 11 72 10 [3,1,0,5,7,6,0,0,8,2] [9] [] t100494 = true := by
  decide +kernel
def t100493 : CertTree := (.branch false t139605 [(2,t139606),(6,t139607)])
theorem t100493_ok : checkTreeNode 11 72 10 [3,1,0,5,7,6,0,8,9,2] [] [] t100493 = true := by
  dsimp only [t100493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139605_ok,t139606_ok,t139607_ok]
  decide +kernel
def t100492 : CertTree := (.branch false t139602 [(2,t139603),(8,t139604)])
theorem t100492_ok : checkTreeNode 11 72 10 [3,1,0,5,7,6,9,8,0,2] [] [] t100492 = true := by
  dsimp only [t100492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139602_ok,t139603_ok,t139604_ok]
  decide +kernel
def t100491 : CertTree := (.conflictDup 0 3 4 6)
theorem t100491_ok : checkTreeNode 11 72 10 [3,1,9,5,7,6,0,8,0,2] [] [] t100491 = true := by
  decide +kernel
def t100490 : CertTree := (.dual 9999 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2)] [])
theorem t100490_ok : checkTreeNode 11 72 10 [3,1,0,5,7,6,0,8,0,2] [9] [] t100490 = true := by
  decide +kernel
def t100489 : CertTree := (.branch false t139599 [(2,t139600),(7,t139601)])
theorem t100489_ok : checkTreeNode 11 72 10 [3,1,0,5,7,6,8,0,9,2] [] [] t100489 = true := by
  dsimp only [t100489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139599_ok,t139600_ok,t139601_ok]
  decide +kernel
def t100488 : CertTree := (.branch false t139596 [(2,t139597),(8,t139598)])
theorem t100488_ok : checkTreeNode 11 72 10 [3,1,0,5,7,6,8,9,0,2] [] [] t100488 = true := by
  dsimp only [t100488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139596_ok,t139597_ok,t139598_ok]
  decide +kernel
def t100487 : CertTree := (.conflictDup 2 4 5 7)
theorem t100487_ok : checkTreeNode 11 72 10 [3,1,9,5,7,6,8,0,0,2] [] [] t100487 = true := by
  decide +kernel
def t100486 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210)] [])
theorem t100486_ok : checkTreeNode 11 72 10 [3,1,0,5,7,6,8,0,0,2] [9] [] t100486 = true := by
  decide +kernel
def t62135 : CertTree := (.advance 8 10 t100585)
theorem t62135_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,8,6,7,2] [] [] t62135 = true := by
  dsimp only [t62135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100585_ok]
  decide +kernel
def t62134 : CertTree := (.advance 8 10 t100584)
theorem t62134_ok : checkTreeNode 11 72 9 [3,1,0,5,0,8,0,6,7,2] [] [] t62134 = true := by
  dsimp only [t62134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100584_ok]
  decide +kernel
def t62133 : CertTree := (.conflictDup 3 5 7 9)
theorem t62133_ok : checkTreeNode 11 72 9 [3,1,0,5,8,0,0,6,7,2] [] [] t62133 = true := by
  decide +kernel
def t62132 : CertTree := (.conflictDup 1 3 8 10)
theorem t62132_ok : checkTreeNode 11 72 9 [3,1,8,5,0,0,0,6,7,2] [] [] t62132 = true := by
  decide +kernel
def t62131 : CertTree := (.dual 5 [(1,p 0x2679a294824418818c2),(1,p 0x79a294a),(1,p 0x1a294a)] [])
theorem t62131_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,0,6,7,2] [8] [] t62131 = true := by
  decide +kernel
def t62130 : CertTree := (.branch false t100580 [(2,t100581),(4,t100582),(5,t100583)])
theorem t62130_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,7,6,8,2] [] [] t62130 = true := by
  dsimp only [t62130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100580_ok,t100581_ok,t100582_ok,t100583_ok]
  decide +kernel
def t62129 : CertTree := (.branch false t100576 [(2,t100577),(4,t100578),(8,t100579)])
theorem t62129_ok : checkTreeNode 11 72 9 [3,1,0,5,0,8,7,6,0,2] [] [] t62129 = true := by
  dsimp only [t62129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100576_ok,t100577_ok,t100578_ok,t100579_ok]
  decide +kernel
def t62128 : CertTree := (.conflictDup 3 5 6 8)
theorem t62128_ok : checkTreeNode 11 72 9 [3,1,0,5,8,0,7,6,0,2] [] [] t62128 = true := by
  decide +kernel
def t62127 : CertTree := (.conflictDup 2 4 6 8)
theorem t62127_ok : checkTreeNode 11 72 9 [3,1,8,5,0,0,7,6,0,2] [] [] t62127 = true := by
  decide +kernel
def t62126 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t62126_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,7,6,0,2] [8] [] t62126 = true := by
  decide +kernel
def t62125 : CertTree := (.branch false t100572 [(2,t100573),(4,t100574),(6,t100575)])
theorem t62125_ok : checkTreeNode 11 72 9 [3,1,0,5,0,7,0,6,8,2] [] [] t62125 = true := by
  dsimp only [t62125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100572_ok,t100573_ok,t100574_ok,t100575_ok]
  decide +kernel
def t62124 : CertTree := (.branch false t100568 [(2,t100569),(4,t100570),(8,t100571)])
theorem t62124_ok : checkTreeNode 11 72 9 [3,1,0,5,0,7,8,6,0,2] [] [] t62124 = true := by
  dsimp only [t62124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100568_ok,t100569_ok,t100570_ok,t100571_ok]
  decide +kernel
def t62123 : CertTree := (.branch false t100564 [(2,t100565),(6,t100566),(8,t100567)])
theorem t62123_ok : checkTreeNode 11 72 9 [3,1,0,5,8,7,0,6,0,2] [] [] t62123 = true := by
  dsimp only [t62123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100564_ok,t100565_ok,t100566_ok,t100567_ok]
  decide +kernel
def t62122 : CertTree := (.dual 10000 [(833,p 0xa94941120e61a2948),(834,p 0xa9494111ce61a2948),(833,p 0x1494911ce61a2948),(833,p 0x14948f1ce61a2948)] [])
theorem t62122_ok : checkTreeNode 11 72 9 [3,1,8,5,0,7,0,6,0,2] [] [] t62122 = true := by
  decide +kernel
def t62121 : CertTree := (.dual 10004 [(455,p 0xa94941528e622394834518828c2),(909,p 0xa94941120e61a314824418820c2),(1363,p 0x14948739c294a)] [])
theorem t62121_ok : checkTreeNode 11 72 9 [3,1,0,5,0,7,0,6,0,2] [8] [] t62121 = true := by
  decide +kernel
def t62120 : CertTree := (.branch false t100560 [(2,t100561),(5,t100562),(6,t100563)])
theorem t62120_ok : checkTreeNode 11 72 9 [3,1,0,5,7,0,0,6,8,2] [] [] t62120 = true := by
  dsimp only [t62120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100560_ok,t100561_ok,t100562_ok,t100563_ok]
  decide +kernel
def t62119 : CertTree := (.branch false t100556 [(2,t100557),(5,t100558),(8,t100559)])
theorem t62119_ok : checkTreeNode 11 72 9 [3,1,0,5,7,0,8,6,0,2] [] [] t62119 = true := by
  dsimp only [t62119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100556_ok,t100557_ok,t100558_ok,t100559_ok]
  decide +kernel
def t62118 : CertTree := (.branch false t100552 [(2,t100553),(6,t100554),(8,t100555)])
theorem t62118_ok : checkTreeNode 11 72 9 [3,1,0,5,7,8,0,6,0,2] [] [] t62118 = true := by
  dsimp only [t62118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100552_ok,t100553_ok,t100554_ok,t100555_ok]
  decide +kernel
def t62117 : CertTree := (.conflictDup 0 3 3 5)
theorem t62117_ok : checkTreeNode 11 72 9 [3,1,8,5,7,0,0,6,0,2] [] [] t62117 = true := by
  decide +kernel
def t62116 : CertTree := (.dual 7 [(1,p 0xa94941544731431882c418820c2)] [])
theorem t62116_ok : checkTreeNode 11 72 9 [3,1,0,5,7,0,0,6,0,2] [8] [] t62116 = true := by
  decide +kernel
def t62115 : CertTree := (.advance 8 10 t100551)
theorem t62115_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,6,8,7,2] [] [] t62115 = true := by
  dsimp only [t62115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100551_ok]
  decide +kernel
def t62114 : CertTree := (.advance 8 10 t100550)
theorem t62114_ok : checkTreeNode 11 72 9 [3,1,0,5,0,8,6,0,7,2] [] [] t62114 = true := by
  dsimp only [t62114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100550_ok]
  decide +kernel
def t62113 : CertTree := (.advance 8 10 t100549)
theorem t62113_ok : checkTreeNode 11 72 9 [3,1,0,5,8,0,6,0,7,2] [] [] t62113 = true := by
  dsimp only [t62113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100549_ok]
  decide +kernel
def t62112 : CertTree := (.conflictDup 1 3 8 10)
theorem t62112_ok : checkTreeNode 11 72 9 [3,1,8,5,0,0,6,0,7,2] [] [] t62112 = true := by
  decide +kernel
def t62111 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t62111_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,6,0,7,2] [8] [] t62111 = true := by
  decide +kernel
def t62110 : CertTree := (.branch false t100545 [(2,t100546),(4,t100547),(5,t100548)])
theorem t62110_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,6,7,8,2] [] [] t62110 = true := by
  dsimp only [t62110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100545_ok,t100546_ok,t100547_ok,t100548_ok]
  decide +kernel
def t62109 : CertTree := (.branch false t100541 [(2,t100542),(4,t100543),(8,t100544)])
theorem t62109_ok : checkTreeNode 11 72 9 [3,1,0,5,0,8,6,7,0,2] [] [] t62109 = true := by
  dsimp only [t62109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100541_ok,t100542_ok,t100543_ok,t100544_ok]
  decide +kernel
def t62108 : CertTree := (.conflictDup 3 5 6 8)
theorem t62108_ok : checkTreeNode 11 72 9 [3,1,0,5,8,0,6,7,0,2] [] [] t62108 = true := by
  decide +kernel
def t62107 : CertTree := (.conflictDup 2 4 6 8)
theorem t62107_ok : checkTreeNode 11 72 9 [3,1,8,5,0,0,6,7,0,2] [] [] t62107 = true := by
  decide +kernel
def t62106 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t62106_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,6,7,0,2] [8] [] t62106 = true := by
  decide +kernel
def t62105 : CertTree := (.branch false t100537 [(2,t100538),(4,t100539),(7,t100540)])
theorem t62105_ok : checkTreeNode 11 72 9 [3,1,0,5,0,7,6,0,8,2] [] [] t62105 = true := by
  dsimp only [t62105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100537_ok,t100538_ok,t100539_ok,t100540_ok]
  decide +kernel
def t62104 : CertTree := (.branch false t100533 [(2,t100534),(4,t100535),(8,t100536)])
theorem t62104_ok : checkTreeNode 11 72 9 [3,1,0,5,0,7,6,8,0,2] [] [] t62104 = true := by
  dsimp only [t62104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100533_ok,t100534_ok,t100535_ok,t100536_ok]
  decide +kernel
def t62103 : CertTree := (.conflictDup 3 5 5 7)
theorem t62103_ok : checkTreeNode 11 72 9 [3,1,0,5,8,7,6,0,0,2] [] [] t62103 = true := by
  decide +kernel
def t62102 : CertTree := (.conflictDup 2 4 5 7)
theorem t62102_ok : checkTreeNode 11 72 9 [3,1,8,5,0,7,6,0,0,2] [] [] t62102 = true := by
  decide +kernel
def t62101 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t62101_ok : checkTreeNode 11 72 9 [3,1,0,5,0,7,6,0,0,2] [8] [] t62101 = true := by
  decide +kernel
def t62100 : CertTree := (.branch false t100529 [(2,t100530),(5,t100531),(7,t100532)])
theorem t62100_ok : checkTreeNode 11 72 9 [3,1,0,5,7,0,6,0,8,2] [] [] t62100 = true := by
  dsimp only [t62100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100529_ok,t100530_ok,t100531_ok,t100532_ok]
  decide +kernel
def t62099 : CertTree := (.branch false t100525 [(2,t100526),(5,t100527),(8,t100528)])
theorem t62099_ok : checkTreeNode 11 72 9 [3,1,0,5,7,0,6,8,0,2] [] [] t62099 = true := by
  dsimp only [t62099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100525_ok,t100526_ok,t100527_ok,t100528_ok]
  decide +kernel
def t62098 : CertTree := (.branch false t100521 [(2,t100522),(7,t100523),(8,t100524)])
theorem t62098_ok : checkTreeNode 11 72 9 [3,1,0,5,7,8,6,0,0,2] [] [] t62098 = true := by
  dsimp only [t62098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100521_ok,t100522_ok,t100523_ok,t100524_ok]
  decide +kernel
def t62097 : CertTree := (.conflictDup 0 3 3 5)
theorem t62097_ok : checkTreeNode 11 72 9 [3,1,8,5,7,0,6,0,0,2] [] [] t62097 = true := by
  decide +kernel
def t62096 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t62096_ok : checkTreeNode 11 72 9 [3,1,0,5,7,0,6,0,0,2] [8] [] t62096 = true := by
  decide +kernel
def t62095 : CertTree := (.advance 8 10 t100520)
theorem t62095_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,0,8,7,2] [] [] t62095 = true := by
  dsimp only [t62095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100520_ok]
  decide +kernel
def t62094 : CertTree := (.advance 8 10 t100519)
theorem t62094_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,8,0,7,2] [] [] t62094 = true := by
  dsimp only [t62094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100519_ok]
  decide +kernel
def t62093 : CertTree := (.advance 8 10 t100518)
theorem t62093_ok : checkTreeNode 11 72 9 [3,1,0,5,8,6,0,0,7,2] [] [] t62093 = true := by
  dsimp only [t62093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100518_ok]
  decide +kernel
def t62092 : CertTree := (.conflictDup 1 3 8 10)
theorem t62092_ok : checkTreeNode 11 72 9 [3,1,8,5,0,6,0,0,7,2] [] [] t62092 = true := by
  decide +kernel
def t62091 : CertTree := (.dual 10002 [(1667,p 0x5511ce61a314824418820c2),(3333,p 0x44739c294a)] [])
theorem t62091_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,0,0,7,2] [8] [] t62091 = true := by
  decide +kernel
def t62090 : CertTree := (.branch false t100514 [(2,t100515),(4,t100516),(6,t100517)])
theorem t62090_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,0,7,8,2] [] [] t62090 = true := by
  dsimp only [t62090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100514_ok,t100515_ok,t100516_ok,t100517_ok]
  decide +kernel
def t62089 : CertTree := (.branch false t100510 [(2,t100511),(4,t100512),(8,t100513)])
theorem t62089_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,8,7,0,2] [] [] t62089 = true := by
  dsimp only [t62089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100510_ok,t100511_ok,t100512_ok,t100513_ok]
  decide +kernel
def t62088 : CertTree := (.branch false t100506 [(2,t100507),(6,t100508),(8,t100509)])
theorem t62088_ok : checkTreeNode 11 72 9 [3,1,0,5,8,6,0,7,0,2] [] [] t62088 = true := by
  dsimp only [t62088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100506_ok,t100507_ok,t100508_ok,t100509_ok]
  decide +kernel
def t62087 : CertTree := (.dual 10000 [(833,p 0xa94941120e61a2948),(834,p 0xa9494111ce61a2948),(833,p 0x1494911ce61a2948),(833,p 0x14948f1ce61a2948)] [])
theorem t62087_ok : checkTreeNode 11 72 9 [3,1,8,5,0,6,0,7,0,2] [] [] t62087 = true := by
  decide +kernel
def t62086 : CertTree := (.dual 10004 [(455,p 0xa94941528e622394834518828c2),(909,p 0xa94941120e61a314824418820c2),(1363,p 0x14948739c294a)] [])
theorem t62086_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,0,7,0,2] [8] [] t62086 = true := by
  decide +kernel
def t62085 : CertTree := (.branch false t100502 [(2,t100503),(4,t100504),(7,t100505)])
theorem t62085_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,7,0,8,2] [] [] t62085 = true := by
  dsimp only [t62085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100502_ok,t100503_ok,t100504_ok,t100505_ok]
  decide +kernel
def t62084 : CertTree := (.branch false t100498 [(2,t100499),(4,t100500),(8,t100501)])
theorem t62084_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,7,8,0,2] [] [] t62084 = true := by
  dsimp only [t62084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100498_ok,t100499_ok,t100500_ok,t100501_ok]
  decide +kernel
def t62083 : CertTree := (.conflictDup 3 5 5 7)
theorem t62083_ok : checkTreeNode 11 72 9 [3,1,0,5,8,6,7,0,0,2] [] [] t62083 = true := by
  decide +kernel
def t62082 : CertTree := (.conflictDup 2 4 5 7)
theorem t62082_ok : checkTreeNode 11 72 9 [3,1,8,5,0,6,7,0,0,2] [] [] t62082 = true := by
  decide +kernel
def t62081 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t62081_ok : checkTreeNode 11 72 9 [3,1,0,5,0,6,7,0,0,2] [8] [] t62081 = true := by
  decide +kernel
def t62080 : CertTree := (.branch false t100494 [(2,t100495),(6,t100496),(7,t100497)])
theorem t62080_ok : checkTreeNode 11 72 9 [3,1,0,5,7,6,0,0,8,2] [] [] t62080 = true := by
  dsimp only [t62080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100494_ok,t100495_ok,t100496_ok,t100497_ok]
  decide +kernel
def t62079 : CertTree := (.branch false t100490 [(2,t100491),(6,t100492),(8,t100493)])
theorem t62079_ok : checkTreeNode 11 72 9 [3,1,0,5,7,6,0,8,0,2] [] [] t62079 = true := by
  dsimp only [t62079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100490_ok,t100491_ok,t100492_ok,t100493_ok]
  decide +kernel
def t62078 : CertTree := (.branch false t100486 [(2,t100487),(7,t100488),(8,t100489)])
theorem t62078_ok : checkTreeNode 11 72 9 [3,1,0,5,7,6,8,0,0,2] [] [] t62078 = true := by
  dsimp only [t62078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100486_ok,t100487_ok,t100488_ok,t100489_ok]
  decide +kernel
def t62077 : CertTree := (.conflictDup 2 4 4 6)
theorem t62077_ok : checkTreeNode 11 72 9 [3,1,8,5,7,6,0,0,0,2] [] [] t62077 = true := by
  decide +kernel
def t62076 : CertTree := (.dual 10002 [(370,p 0xaaaa92730839441c834618830c2),(618,p 0xaaaa90730739439c82c518828c2),(308,p 0xaa639ce),(679,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t62076_ok : checkTreeNode 11 72 9 [3,1,0,5,7,6,0,0,0,2] [8] [] t62076 = true := by
  decide +kernel
def t31771 : CertTree := (.branch false t62131 [(2,t62132),(4,t62133),(5,t62134),(6,t62135)])
theorem t31771_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,0,6,7,2] [] [] t31771 = true := by
  dsimp only [t31771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62131_ok,t62132_ok,t62133_ok,t62134_ok,t62135_ok]
  decide +kernel
def t31770 : CertTree := (.branch false t62126 [(2,t62127),(4,t62128),(5,t62129),(8,t62130)])
theorem t31770_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,7,6,0,2] [] [] t31770 = true := by
  dsimp only [t31770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62126_ok,t62127_ok,t62128_ok,t62129_ok,t62130_ok]
  decide +kernel
def t31769 : CertTree := (.branch false t62121 [(2,t62122),(4,t62123),(6,t62124),(8,t62125)])
theorem t31769_ok : checkTreeNode 11 72 8 [3,1,0,5,0,7,0,6,0,2] [] [] t31769 = true := by
  dsimp only [t31769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62121_ok,t62122_ok,t62123_ok,t62124_ok,t62125_ok]
  decide +kernel
def t31768 : CertTree := (.branch false t62116 [(2,t62117),(5,t62118),(6,t62119),(8,t62120)])
theorem t31768_ok : checkTreeNode 11 72 8 [3,1,0,5,7,0,0,6,0,2] [] [] t31768 = true := by
  dsimp only [t31768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62116_ok,t62117_ok,t62118_ok,t62119_ok,t62120_ok]
  decide +kernel
def t31767 : CertTree := (.dual 8 [(1,p 0x2a525044f3452902946),(1,p 0xa4a489e314a),(2,p 0x94a479a294a)] [])
theorem t31767_ok : checkTreeNode 11 72 8 [3,1,7,5,0,0,0,6,0,2] [] [] t31767 = true := by
  decide +kernel
def t31766 : CertTree := (.dual 16 [(2,p 0x1529282a89e31482c418820c2),(1,p 0xa94941134d14a40e18c4)] [])
theorem t31766_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,0,6,0,2] [7] [] t31766 = true := by
  decide +kernel
def t31765 : CertTree := (.branch false t62111 [(2,t62112),(4,t62113),(5,t62114),(7,t62115)])
theorem t31765_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,6,0,7,2] [] [] t31765 = true := by
  dsimp only [t31765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62111_ok,t62112_ok,t62113_ok,t62114_ok,t62115_ok]
  decide +kernel
def t31764 : CertTree := (.branch false t62106 [(2,t62107),(4,t62108),(5,t62109),(8,t62110)])
theorem t31764_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,6,7,0,2] [] [] t31764 = true := by
  dsimp only [t31764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62106_ok,t62107_ok,t62108_ok,t62109_ok,t62110_ok]
  decide +kernel
def t31763 : CertTree := (.branch false t62101 [(2,t62102),(4,t62103),(7,t62104),(8,t62105)])
theorem t31763_ok : checkTreeNode 11 72 8 [3,1,0,5,0,7,6,0,0,2] [] [] t31763 = true := by
  dsimp only [t31763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62101_ok,t62102_ok,t62103_ok,t62104_ok,t62105_ok]
  decide +kernel
def t31762 : CertTree := (.branch false t62096 [(2,t62097),(5,t62098),(7,t62099),(8,t62100)])
theorem t31762_ok : checkTreeNode 11 72 8 [3,1,0,5,7,0,6,0,0,2] [] [] t31762 = true := by
  dsimp only [t31762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62096_ok,t62097_ok,t62098_ok,t62099_ok,t62100_ok]
  decide +kernel
def t31761 : CertTree := (.dual 8 [(1,p 0x2aa90838f3452902946),(1,p 0x55121071e314a),(2,p 0x1321081a294a)] [])
theorem t31761_ok : checkTreeNode 11 72 8 [3,1,7,5,0,0,6,0,0,2] [] [] t31761 = true := by
  decide +kernel
def t31760 : CertTree := (.dual 9999 [(667,p 0x1554a41c99e39482c518820c2),(666,p 0x1554a41c89e39482c418820c2),(1334,p 0x4a52)] [])
theorem t31760_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,6,0,0,2] [7] [] t31760 = true := by
  decide +kernel
def t31759 : CertTree := (.branch false t62091 [(2,t62092),(4,t62093),(6,t62094),(7,t62095)])
theorem t31759_ok : checkTreeNode 11 72 8 [3,1,0,5,0,6,0,0,7,2] [] [] t31759 = true := by
  dsimp only [t31759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62091_ok,t62092_ok,t62093_ok,t62094_ok,t62095_ok]
  decide +kernel
def t31758 : CertTree := (.branch false t62086 [(2,t62087),(4,t62088),(6,t62089),(8,t62090)])
theorem t31758_ok : checkTreeNode 11 72 8 [3,1,0,5,0,6,0,7,0,2] [] [] t31758 = true := by
  dsimp only [t31758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62086_ok,t62087_ok,t62088_ok,t62089_ok,t62090_ok]
  decide +kernel
def t31757 : CertTree := (.branch false t62081 [(2,t62082),(4,t62083),(7,t62084),(8,t62085)])
theorem t31757_ok : checkTreeNode 11 72 8 [3,1,0,5,0,6,7,0,0,2] [] [] t31757 = true := by
  dsimp only [t31757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62081_ok,t62082_ok,t62083_ok,t62084_ok,t62085_ok]
  decide +kernel
def t31756 : CertTree := (.branch false t62076 [(2,t62077),(6,t62078),(7,t62079),(8,t62080)])
theorem t31756_ok : checkTreeNode 11 72 8 [3,1,0,5,7,6,0,0,0,2] [] [] t31756 = true := by
  dsimp only [t31756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62076_ok,t62077_ok,t62078_ok,t62079_ok,t62080_ok]
  decide +kernel
def t31755 : CertTree := (.dual 2 [(1,p 0x5513c7398314a)] [])
theorem t31755_ok : checkTreeNode 11 72 8 [3,1,7,5,0,6,0,0,0,2] [] [] t31755 = true := by
  decide +kernel
def t31754 : CertTree := (.dual 10002 [(1667,p 0x1555120e61e314824418820c2),(1666,p 0x1544739c294a)] [])
theorem t31754_ok : checkTreeNode 11 72 8 [3,1,0,5,0,6,0,0,0,2] [7] [] t31754 = true := by
  decide +kernel
def t13321 : CertTree := (.branch false t31766 [(2,t31767),(4,t31768),(5,t31769),(6,t31770),(8,t31771)])
theorem t13321_ok : checkTreeNode 11 72 7 [3,1,0,5,0,0,0,6,0,2] [] [] t13321 = true := by
  dsimp only [t13321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31766_ok,t31767_ok,t31768_ok,t31769_ok,t31770_ok,t31771_ok]
  decide +kernel
def t13320 : CertTree := (.branch false t31760 [(2,t31761),(4,t31762),(5,t31763),(7,t31764),(8,t31765)])
theorem t13320_ok : checkTreeNode 11 72 7 [3,1,0,5,0,0,6,0,0,2] [] [] t13320 = true := by
  dsimp only [t13320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31760_ok,t31761_ok,t31762_ok,t31763_ok,t31764_ok,t31765_ok]
  decide +kernel
def t13319 : CertTree := (.branch false t31754 [(2,t31755),(4,t31756),(6,t31757),(7,t31758),(8,t31759)])
theorem t13319_ok : checkTreeNode 11 72 7 [3,1,0,5,0,6,0,0,0,2] [] [] t13319 = true := by
  dsimp only [t13319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31754_ok,t31755_ok,t31756_ok,t31757_ok,t31758_ok,t31759_ok]
  decide +kernel
end Pure11L72
