import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224025 : CertTree := (.conflictDup 0 3 7 10)
theorem t224025_ok : checkTreeNode 11 72 15 [3,1,14,2,8,11,9,6,7,5] [] [] t224025 = true := by
  decide +kernel
def t224024 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224024_ok : checkTreeNode 11 72 15 [3,1,0,2,8,11,9,6,7,5] [14] [] t224024 = true := by
  decide +kernel
def t215683 : CertTree := (.branch false t224024 [(2,t224025)])
theorem t215683_ok : checkTreeNode 11 72 14 [3,1,0,2,8,11,9,6,7,5] [] [] t215683 = true := by
  dsimp only [t215683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224024_ok,t224025_ok]
  decide +kernel
def t198858 : CertTree := (.advance 7 9 t215683)
theorem t198858_ok : checkTreeNode 11 72 13 [3,1,0,2,8,11,9,6,7,5] [] [] t198858 = true := by
  dsimp only [t198858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215683_ok]
  decide +kernel
def t198857 : CertTree := (.conflictDup 2 4 8 10)
theorem t198857_ok : checkTreeNode 11 72 13 [3,1,12,2,8,11,7,6,9,5] [] [] t198857 = true := by
  decide +kernel
def t198856 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t198856_ok : checkTreeNode 11 72 13 [3,1,0,2,8,11,7,6,9,5] [12] [] t198856 = true := by
  decide +kernel
def t198855 : CertTree := (.conflictDup 1 3 8 10)
theorem t198855_ok : checkTreeNode 11 72 13 [3,1,12,2,7,11,10,6,8,5] [] [] t198855 = true := by
  decide +kernel
def t198854 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t198854_ok : checkTreeNode 11 72 13 [3,1,0,2,7,11,10,6,8,5] [12] [] t198854 = true := by
  decide +kernel
def t198853 : CertTree := (.conflictDup 1 4 8 10)
theorem t198853_ok : checkTreeNode 11 72 13 [3,1,12,2,7,11,8,6,10,5] [] [] t198853 = true := by
  decide +kernel
def t198852 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t198852_ok : checkTreeNode 11 72 13 [3,1,0,2,7,11,8,6,10,5] [12] [] t198852 = true := by
  decide +kernel
def t171420 : CertTree := (.advance 8 10 t198858)
theorem t171420_ok : checkTreeNode 11 72 12 [3,1,0,2,8,11,9,6,7,5] [] [] t171420 = true := by
  dsimp only [t171420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198858_ok]
  decide +kernel
def t171419 : CertTree := (.conflictDup 1 3 8 10)
theorem t171419_ok : checkTreeNode 11 72 12 [3,1,11,2,8,0,9,6,7,5] [] [] t171419 = true := by
  decide +kernel
def t171418 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171418_ok : checkTreeNode 11 72 12 [3,1,0,2,8,0,9,6,7,5] [11] [] t171418 = true := by
  decide +kernel
def t171417 : CertTree := (.conflictDup 4 6 6 8)
theorem t171417_ok : checkTreeNode 11 72 12 [3,1,0,2,8,9,11,6,7,5] [] [] t171417 = true := by
  decide +kernel
def t171416 : CertTree := (.conflictDup 1 3 8 10)
theorem t171416_ok : checkTreeNode 11 72 12 [3,1,11,2,8,9,0,6,7,5] [] [] t171416 = true := by
  decide +kernel
def t171415 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t171415_ok : checkTreeNode 11 72 12 [3,1,0,2,8,9,0,6,7,5] [11] [] t171415 = true := by
  decide +kernel
def t171414 : CertTree := (.branch false t198856 [(2,t198857)])
theorem t171414_ok : checkTreeNode 11 72 12 [3,1,0,2,8,11,7,6,9,5] [] [] t171414 = true := by
  dsimp only [t171414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198856_ok,t198857_ok]
  decide +kernel
def t171413 : CertTree := (.conflictDup 1 4 8 10)
theorem t171413_ok : checkTreeNode 11 72 12 [3,1,11,2,8,0,7,6,9,5] [] [] t171413 = true := by
  decide +kernel
def t171412 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171412_ok : checkTreeNode 11 72 12 [3,1,0,2,8,0,7,6,9,5] [11] [] t171412 = true := by
  decide +kernel
def t171411 : CertTree := (.branch false t198854 [(2,t198855)])
theorem t171411_ok : checkTreeNode 11 72 12 [3,1,0,2,7,11,10,6,8,5] [] [] t171411 = true := by
  dsimp only [t171411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198854_ok,t198855_ok]
  decide +kernel
def t171410 : CertTree := (.conflictDup 2 4 8 10)
theorem t171410_ok : checkTreeNode 11 72 12 [3,1,11,2,7,0,10,6,8,5] [] [] t171410 = true := by
  decide +kernel
def t171409 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171409_ok : checkTreeNode 11 72 12 [3,1,0,2,7,0,10,6,8,5] [11] [] t171409 = true := by
  decide +kernel
def t171408 : CertTree := (.branch false t198852 [(2,t198853)])
theorem t171408_ok : checkTreeNode 11 72 12 [3,1,0,2,7,11,8,6,10,5] [] [] t171408 = true := by
  dsimp only [t171408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198852_ok,t198853_ok]
  decide +kernel
def t171407 : CertTree := (.conflictDup 0 3 8 10)
theorem t171407_ok : checkTreeNode 11 72 12 [3,1,11,2,7,0,8,6,10,5] [] [] t171407 = true := by
  decide +kernel
def t171406 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171406_ok : checkTreeNode 11 72 12 [3,1,0,2,7,0,8,6,10,5] [11] [] t171406 = true := by
  decide +kernel
def t171405 : CertTree := (.conflictDup 3 6 7 10)
theorem t171405_ok : checkTreeNode 11 72 12 [3,1,0,2,8,11,6,9,7,5] [] [] t171405 = true := by
  decide +kernel
def t171404 : CertTree := (.conflictDup 1 3 8 10)
theorem t171404_ok : checkTreeNode 11 72 12 [3,1,11,2,8,0,6,9,7,5] [] [] t171404 = true := by
  decide +kernel
def t171403 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171403_ok : checkTreeNode 11 72 12 [3,1,0,2,8,0,6,9,7,5] [11] [] t171403 = true := by
  decide +kernel
def t171402 : CertTree := (.conflictDup 4 7 7 10)
theorem t171402_ok : checkTreeNode 11 72 12 [3,1,0,2,8,9,6,11,7,5] [] [] t171402 = true := by
  decide +kernel
def t171401 : CertTree := (.conflictDup 1 3 8 10)
theorem t171401_ok : checkTreeNode 11 72 12 [3,1,11,2,8,9,6,0,7,5] [] [] t171401 = true := by
  decide +kernel
def t171400 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171400_ok : checkTreeNode 11 72 12 [3,1,0,2,8,9,6,0,7,5] [11] [] t171400 = true := by
  decide +kernel
def t171399 : CertTree := (.conflictDup 3 6 7 10)
theorem t171399_ok : checkTreeNode 11 72 12 [3,1,0,2,8,11,6,7,9,5] [] [] t171399 = true := by
  decide +kernel
def t171398 : CertTree := (.conflictDup 1 4 8 10)
theorem t171398_ok : checkTreeNode 11 72 12 [3,1,11,2,8,0,6,7,9,5] [] [] t171398 = true := by
  decide +kernel
def t171397 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171397_ok : checkTreeNode 11 72 12 [3,1,0,2,8,0,6,7,9,5] [11] [] t171397 = true := by
  decide +kernel
def t171396 : CertTree := (.conflictDup 3 6 6 8)
theorem t171396_ok : checkTreeNode 11 72 12 [3,1,0,2,8,7,6,11,9,5] [] [] t171396 = true := by
  decide +kernel
def t171395 : CertTree := (.conflictDup 1 4 8 10)
theorem t171395_ok : checkTreeNode 11 72 12 [3,1,11,2,8,7,6,0,9,5] [] [] t171395 = true := by
  decide +kernel
def t171394 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171394_ok : checkTreeNode 11 72 12 [3,1,0,2,8,7,6,0,9,5] [11] [] t171394 = true := by
  decide +kernel
def t171393 : CertTree := (.conflictDup 4 6 7 9)
theorem t171393_ok : checkTreeNode 11 72 12 [3,1,0,2,7,11,6,10,8,5] [] [] t171393 = true := by
  decide +kernel
def t171392 : CertTree := (.conflictDup 2 4 8 10)
theorem t171392_ok : checkTreeNode 11 72 12 [3,1,11,2,7,0,6,10,8,5] [] [] t171392 = true := by
  decide +kernel
def t171391 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171391_ok : checkTreeNode 11 72 12 [3,1,0,2,7,0,6,10,8,5] [11] [] t171391 = true := by
  decide +kernel
def t171390 : CertTree := (.conflictDup 3 6 7 9)
theorem t171390_ok : checkTreeNode 11 72 12 [3,1,0,2,7,10,6,11,8,5] [] [] t171390 = true := by
  decide +kernel
def t171389 : CertTree := (.conflictDup 2 4 8 10)
theorem t171389_ok : checkTreeNode 11 72 12 [3,1,11,2,7,10,6,0,8,5] [] [] t171389 = true := by
  decide +kernel
def t171388 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171388_ok : checkTreeNode 11 72 12 [3,1,0,2,7,10,6,0,8,5] [11] [] t171388 = true := by
  decide +kernel
def t171387 : CertTree := (.conflictDup 4 6 7 9)
theorem t171387_ok : checkTreeNode 11 72 12 [3,1,0,2,7,11,6,8,10,5] [] [] t171387 = true := by
  decide +kernel
def t171386 : CertTree := (.conflictDup 0 3 8 10)
theorem t171386_ok : checkTreeNode 11 72 12 [3,1,11,2,7,0,6,8,10,5] [] [] t171386 = true := by
  decide +kernel
def t171385 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171385_ok : checkTreeNode 11 72 12 [3,1,0,2,7,0,6,8,10,5] [11] [] t171385 = true := by
  decide +kernel
def t171384 : CertTree := (.conflictDup 4 7 7 10)
theorem t171384_ok : checkTreeNode 11 72 12 [3,1,0,2,8,6,9,11,7,5] [] [] t171384 = true := by
  decide +kernel
def t171383 : CertTree := (.conflictDup 1 3 8 10)
theorem t171383_ok : checkTreeNode 11 72 12 [3,1,11,2,8,6,9,0,7,5] [] [] t171383 = true := by
  decide +kernel
def t171382 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171382_ok : checkTreeNode 11 72 12 [3,1,0,2,8,6,9,0,7,5] [11] [] t171382 = true := by
  decide +kernel
def t171381 : CertTree := (.conflictDup 1 4 8 10)
theorem t171381_ok : checkTreeNode 11 72 12 [3,1,11,2,10,6,7,8,9,5] [] [] t171381 = true := by
  decide +kernel
def t171380 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t171380_ok : checkTreeNode 11 72 12 [3,1,0,2,10,6,7,8,9,5] [11] [] t171380 = true := by
  decide +kernel
def t135924 : CertTree := (.conflictDup 3 5 8 10)
theorem t135924_ok : checkTreeNode 11 72 11 [3,1,0,2,10,9,8,6,7,5] [] [] t135924 = true := by
  decide +kernel
def t135923 : CertTree := (.conflictDup 2 4 8 10)
theorem t135923_ok : checkTreeNode 11 72 11 [3,1,10,2,0,9,8,6,7,5] [] [] t135923 = true := by
  decide +kernel
def t135922 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135922_ok : checkTreeNode 11 72 11 [3,1,0,2,0,9,8,6,7,5] [10] [] t135922 = true := by
  decide +kernel
def t135921 : CertTree := (.conflictDup 5 7 7 10)
theorem t135921_ok : checkTreeNode 11 72 11 [3,1,0,2,9,10,8,6,7,5] [] [] t135921 = true := by
  decide +kernel
def t135920 : CertTree := (.conflictDup 2 4 8 10)
theorem t135920_ok : checkTreeNode 11 72 11 [3,1,10,2,9,0,8,6,7,5] [] [] t135920 = true := by
  decide +kernel
def t135919 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135919_ok : checkTreeNode 11 72 11 [3,1,0,2,9,0,8,6,7,5] [10] [] t135919 = true := by
  decide +kernel
def t135918 : CertTree := (.conflictDup 3 5 8 10)
theorem t135918_ok : checkTreeNode 11 72 11 [3,1,0,2,10,8,9,6,7,5] [] [] t135918 = true := by
  decide +kernel
def t135917 : CertTree := (.conflictDup 2 4 8 10)
theorem t135917_ok : checkTreeNode 11 72 11 [3,1,10,2,0,8,9,6,7,5] [] [] t135917 = true := by
  decide +kernel
def t135916 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135916_ok : checkTreeNode 11 72 11 [3,1,0,2,0,8,9,6,7,5] [10] [] t135916 = true := by
  decide +kernel
def t135915 : CertTree := (.conflictDup 5 7 7 10)
theorem t135915_ok : checkTreeNode 11 72 11 [3,1,0,2,9,8,10,6,7,5] [] [] t135915 = true := by
  decide +kernel
def t135914 : CertTree := (.conflictDup 2 4 8 10)
theorem t135914_ok : checkTreeNode 11 72 11 [3,1,10,2,9,8,0,6,7,5] [] [] t135914 = true := by
  decide +kernel
def t135913 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t135913_ok : checkTreeNode 11 72 11 [3,1,0,2,9,8,0,6,7,5] [10] [] t135913 = true := by
  decide +kernel
def t135912 : CertTree := (.branch false t171418 [(2,t171419),(5,t171420)])
theorem t135912_ok : checkTreeNode 11 72 11 [3,1,0,2,8,0,9,6,7,5] [] [] t135912 = true := by
  dsimp only [t135912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171418_ok,t171419_ok,t171420_ok]
  decide +kernel
def t135911 : CertTree := (.branch false t171415 [(2,t171416),(6,t171417)])
theorem t135911_ok : checkTreeNode 11 72 11 [3,1,0,2,8,9,0,6,7,5] [] [] t135911 = true := by
  dsimp only [t135911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171415_ok,t171416_ok,t171417_ok]
  decide +kernel
def t135910 : CertTree := (.conflictDup 5 7 8 10)
theorem t135910_ok : checkTreeNode 11 72 11 [3,1,0,2,9,8,7,6,10,5] [] [] t135910 = true := by
  decide +kernel
def t135909 : CertTree := (.conflictDup 1 4 6 8)
theorem t135909_ok : checkTreeNode 11 72 11 [3,1,10,2,9,8,7,6,0,5] [] [] t135909 = true := by
  decide +kernel
def t135908 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135908_ok : checkTreeNode 11 72 11 [3,1,0,2,9,8,7,6,0,5] [10] [] t135908 = true := by
  decide +kernel
def t135907 : CertTree := (.branch false t171412 [(2,t171413),(5,t171414)])
theorem t135907_ok : checkTreeNode 11 72 11 [3,1,0,2,8,0,7,6,9,5] [] [] t135907 = true := by
  dsimp only [t135907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171412_ok,t171413_ok,t171414_ok]
  decide +kernel
def t135906 : CertTree := (.conflictDup 3 6 7 10)
theorem t135906_ok : checkTreeNode 11 72 11 [3,1,0,2,10,7,9,6,8,5] [] [] t135906 = true := by
  decide +kernel
def t135905 : CertTree := (.conflictDup 1 4 8 10)
theorem t135905_ok : checkTreeNode 11 72 11 [3,1,10,2,0,7,9,6,8,5] [] [] t135905 = true := by
  decide +kernel
def t135904 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135904_ok : checkTreeNode 11 72 11 [3,1,0,2,0,7,9,6,8,5] [10] [] t135904 = true := by
  decide +kernel
def t135903 : CertTree := (.conflictDup 4 6 6 8)
theorem t135903_ok : checkTreeNode 11 72 11 [3,1,0,2,9,7,10,6,8,5] [] [] t135903 = true := by
  decide +kernel
def t135902 : CertTree := (.conflictDup 1 4 8 10)
theorem t135902_ok : checkTreeNode 11 72 11 [3,1,10,2,9,7,0,6,8,5] [] [] t135902 = true := by
  decide +kernel
def t135901 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t135901_ok : checkTreeNode 11 72 11 [3,1,0,2,9,7,0,6,8,5] [10] [] t135901 = true := by
  decide +kernel
def t135900 : CertTree := (.conflictDup 5 7 8 10)
theorem t135900_ok : checkTreeNode 11 72 11 [3,1,0,2,9,7,8,6,10,5] [] [] t135900 = true := by
  decide +kernel
def t135899 : CertTree := (.conflictDup 0 3 6 8)
theorem t135899_ok : checkTreeNode 11 72 11 [3,1,10,2,9,7,8,6,0,5] [] [] t135899 = true := by
  decide +kernel
def t135898 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135898_ok : checkTreeNode 11 72 11 [3,1,0,2,9,7,8,6,0,5] [10] [] t135898 = true := by
  decide +kernel
def t135897 : CertTree := (.branch false t171409 [(2,t171410),(5,t171411)])
theorem t135897_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,10,6,8,5] [] [] t135897 = true := by
  dsimp only [t135897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171409_ok,t171410_ok,t171411_ok]
  decide +kernel
def t135896 : CertTree := (.conflictDup 3 6 7 10)
theorem t135896_ok : checkTreeNode 11 72 11 [3,1,0,2,7,10,0,6,8,5] [] [] t135896 = true := by
  decide +kernel
def t135895 : CertTree := (.conflictDup 1 4 8 10)
theorem t135895_ok : checkTreeNode 11 72 11 [3,1,10,2,7,0,0,6,8,5] [] [] t135895 = true := by
  decide +kernel
def t135894 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t135894_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,0,6,8,5] [10] [] t135894 = true := by
  decide +kernel
def t135893 : CertTree := (.branch false t171406 [(2,t171407),(5,t171408)])
theorem t135893_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,8,6,10,5] [] [] t135893 = true := by
  dsimp only [t135893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171406_ok,t171407_ok,t171408_ok]
  decide +kernel
def t135892 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2)] [])
theorem t135892_ok : checkTreeNode 11 72 11 [3,1,0,2,7,10,8,6,0,5] [] [] t135892 = true := by
  decide +kernel
def t135891 : CertTree := (.conflictDup 0 3 6 8)
theorem t135891_ok : checkTreeNode 11 72 11 [3,1,10,2,7,0,8,6,0,5] [] [] t135891 = true := by
  decide +kernel
def t135890 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t135890_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,8,6,0,5] [10] [] t135890 = true := by
  decide +kernel
def t135889 : CertTree := (.conflictDup 4 6 8 10)
theorem t135889_ok : checkTreeNode 11 72 11 [3,1,0,2,7,8,0,6,10,5] [] [] t135889 = true := by
  decide +kernel
def t135888 : CertTree := (.dual 11 [(1,p 0xa94940a49c4a4c34618828c2)] [])
theorem t135888_ok : checkTreeNode 11 72 11 [3,1,0,2,7,8,10,6,0,5] [] [] t135888 = true := by
  decide +kernel
def t135887 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t135887_ok : checkTreeNode 11 72 11 [3,1,10,2,7,8,0,6,0,5] [] [] t135887 = true := by
  decide +kernel
def t135886 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t135886_ok : checkTreeNode 11 72 11 [3,1,0,2,7,8,0,6,0,5] [10] [] t135886 = true := by
  decide +kernel
def t135885 : CertTree := (.conflictDup 3 6 6 9)
theorem t135885_ok : checkTreeNode 11 72 11 [3,1,0,2,9,10,6,8,7,5] [] [] t135885 = true := by
  decide +kernel
def t135884 : CertTree := (.conflictDup 2 4 8 10)
theorem t135884_ok : checkTreeNode 11 72 11 [3,1,10,2,9,0,6,8,7,5] [] [] t135884 = true := by
  decide +kernel
def t135883 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135883_ok : checkTreeNode 11 72 11 [3,1,0,2,9,0,6,8,7,5] [10] [] t135883 = true := by
  decide +kernel
def t135882 : CertTree := (.conflictDup 3 5 8 10)
theorem t135882_ok : checkTreeNode 11 72 11 [3,1,0,2,10,8,6,9,7,5] [] [] t135882 = true := by
  decide +kernel
def t135881 : CertTree := (.conflictDup 2 4 8 10)
theorem t135881_ok : checkTreeNode 11 72 11 [3,1,10,2,0,8,6,9,7,5] [] [] t135881 = true := by
  decide +kernel
def t135880 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135880_ok : checkTreeNode 11 72 11 [3,1,0,2,0,8,6,9,7,5] [10] [] t135880 = true := by
  decide +kernel
def t135879 : CertTree := (.conflictDup 4 6 7 9)
theorem t135879_ok : checkTreeNode 11 72 11 [3,1,0,2,9,8,6,10,7,5] [] [] t135879 = true := by
  decide +kernel
def t135878 : CertTree := (.conflictDup 2 4 8 10)
theorem t135878_ok : checkTreeNode 11 72 11 [3,1,10,2,9,8,6,0,7,5] [] [] t135878 = true := by
  decide +kernel
def t135877 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t135877_ok : checkTreeNode 11 72 11 [3,1,0,2,9,8,6,0,7,5] [10] [] t135877 = true := by
  decide +kernel
def t135876 : CertTree := (.branch false t171403 [(2,t171404),(5,t171405)])
theorem t135876_ok : checkTreeNode 11 72 11 [3,1,0,2,8,0,6,9,7,5] [] [] t135876 = true := by
  dsimp only [t135876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171403_ok,t171404_ok,t171405_ok]
  decide +kernel
def t135875 : CertTree := (.branch false t171400 [(2,t171401),(7,t171402)])
theorem t135875_ok : checkTreeNode 11 72 11 [3,1,0,2,8,9,6,0,7,5] [] [] t135875 = true := by
  dsimp only [t135875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171400_ok,t171401_ok,t171402_ok]
  decide +kernel
def t135874 : CertTree := (.conflictDup 4 6 7 9)
theorem t135874_ok : checkTreeNode 11 72 11 [3,1,0,2,9,8,6,7,10,5] [] [] t135874 = true := by
  decide +kernel
def t135873 : CertTree := (.conflictDup 1 4 6 8)
theorem t135873_ok : checkTreeNode 11 72 11 [3,1,10,2,9,8,6,7,0,5] [] [] t135873 = true := by
  decide +kernel
def t135872 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135872_ok : checkTreeNode 11 72 11 [3,1,0,2,9,8,6,7,0,5] [10] [] t135872 = true := by
  decide +kernel
def t135871 : CertTree := (.branch false t171397 [(2,t171398),(5,t171399)])
theorem t135871_ok : checkTreeNode 11 72 11 [3,1,0,2,8,0,6,7,9,5] [] [] t135871 = true := by
  dsimp only [t135871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171397_ok,t171398_ok,t171399_ok]
  decide +kernel
def t135870 : CertTree := (.conflictDup 3 6 7 9)
theorem t135870_ok : checkTreeNode 11 72 11 [3,1,0,2,9,7,6,8,10,5] [] [] t135870 = true := by
  decide +kernel
def t135869 : CertTree := (.conflictDup 0 3 6 8)
theorem t135869_ok : checkTreeNode 11 72 11 [3,1,10,2,9,7,6,8,0,5] [] [] t135869 = true := by
  decide +kernel
def t135868 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135868_ok : checkTreeNode 11 72 11 [3,1,0,2,9,7,6,8,0,5] [10] [] t135868 = true := by
  decide +kernel
def t135867 : CertTree := (.branch false t171394 [(2,t171395),(7,t171396)])
theorem t135867_ok : checkTreeNode 11 72 11 [3,1,0,2,8,7,6,0,9,5] [] [] t135867 = true := by
  dsimp only [t135867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171394_ok,t171395_ok,t171396_ok]
  decide +kernel
def t135866 : CertTree := (.branch false t171391 [(2,t171392),(5,t171393)])
theorem t135866_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,6,10,8,5] [] [] t135866 = true := by
  dsimp only [t135866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171391_ok,t171392_ok,t171393_ok]
  decide +kernel
def t135865 : CertTree := (.branch false t171388 [(2,t171389),(7,t171390)])
theorem t135865_ok : checkTreeNode 11 72 11 [3,1,0,2,7,10,6,0,8,5] [] [] t135865 = true := by
  dsimp only [t135865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171388_ok,t171389_ok,t171390_ok]
  decide +kernel
def t135864 : CertTree := (.conflictDup 1 4 8 10)
theorem t135864_ok : checkTreeNode 11 72 11 [3,1,10,2,7,0,6,0,8,5] [] [] t135864 = true := by
  decide +kernel
def t135863 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t135863_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,6,0,8,5] [10] [] t135863 = true := by
  decide +kernel
def t135862 : CertTree := (.branch false t171385 [(2,t171386),(5,t171387)])
theorem t135862_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,6,8,10,5] [] [] t135862 = true := by
  dsimp only [t135862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171385_ok,t171386_ok,t171387_ok]
  decide +kernel
def t135861 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2)] [])
theorem t135861_ok : checkTreeNode 11 72 11 [3,1,0,2,7,10,6,8,0,5] [] [] t135861 = true := by
  decide +kernel
def t135860 : CertTree := (.conflictDup 0 3 6 8)
theorem t135860_ok : checkTreeNode 11 72 11 [3,1,10,2,7,0,6,8,0,5] [] [] t135860 = true := by
  decide +kernel
def t135859 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t135859_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,6,8,0,5] [10] [] t135859 = true := by
  decide +kernel
def t135858 : CertTree := (.conflictDup 3 5 8 10)
theorem t135858_ok : checkTreeNode 11 72 11 [3,1,0,2,10,6,8,9,7,5] [] [] t135858 = true := by
  decide +kernel
def t135857 : CertTree := (.conflictDup 2 4 8 10)
theorem t135857_ok : checkTreeNode 11 72 11 [3,1,10,2,0,6,8,9,7,5] [] [] t135857 = true := by
  decide +kernel
def t135856 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135856_ok : checkTreeNode 11 72 11 [3,1,0,2,0,6,8,9,7,5] [10] [] t135856 = true := by
  decide +kernel
def t135855 : CertTree := (.conflictDup 3 6 7 9)
theorem t135855_ok : checkTreeNode 11 72 11 [3,1,0,2,9,6,8,10,7,5] [] [] t135855 = true := by
  decide +kernel
def t135854 : CertTree := (.conflictDup 2 4 8 10)
theorem t135854_ok : checkTreeNode 11 72 11 [3,1,10,2,9,6,8,0,7,5] [] [] t135854 = true := by
  decide +kernel
def t135853 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t135853_ok : checkTreeNode 11 72 11 [3,1,0,2,9,6,8,0,7,5] [10] [] t135853 = true := by
  decide +kernel
def t135852 : CertTree := (.branch false t171382 [(2,t171383),(7,t171384)])
theorem t135852_ok : checkTreeNode 11 72 11 [3,1,0,2,8,6,9,0,7,5] [] [] t135852 = true := by
  dsimp only [t135852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171382_ok,t171383_ok,t171384_ok]
  decide +kernel
def t135851 : CertTree := (.branch false t171380 [(2,t171381)])
theorem t135851_ok : checkTreeNode 11 72 11 [3,1,0,2,10,6,7,8,9,5] [] [] t135851 = true := by
  dsimp only [t135851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171380_ok,t171381_ok]
  decide +kernel
def t135850 : CertTree := (.conflictDup 0 3 8 10)
theorem t135850_ok : checkTreeNode 11 72 11 [3,1,10,2,0,6,7,8,9,5] [] [] t135850 = true := by
  decide +kernel
def t135849 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135849_ok : checkTreeNode 11 72 11 [3,1,0,2,0,6,7,8,9,5] [10] [] t135849 = true := by
  decide +kernel
def t97048 : CertTree := (.branch false t135922 [(2,t135923),(4,t135924)])
theorem t97048_ok : checkTreeNode 11 72 10 [3,1,0,2,0,9,8,6,7,5] [] [] t97048 = true := by
  dsimp only [t97048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135922_ok,t135923_ok,t135924_ok]
  decide +kernel
def t97047 : CertTree := (.branch false t135919 [(2,t135920),(5,t135921)])
theorem t97047_ok : checkTreeNode 11 72 10 [3,1,0,2,9,0,8,6,7,5] [] [] t97047 = true := by
  dsimp only [t97047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135919_ok,t135920_ok,t135921_ok]
  decide +kernel
def t97046 : CertTree := (.conflictDup 1 4 8 10)
theorem t97046_ok : checkTreeNode 11 72 10 [3,1,9,2,0,0,8,6,7,5] [] [] t97046 = true := by
  decide +kernel
def t97045 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97045_ok : checkTreeNode 11 72 10 [3,1,0,2,0,0,8,6,7,5] [9] [] t97045 = true := by
  decide +kernel
def t97044 : CertTree := (.branch false t135916 [(2,t135917),(4,t135918)])
theorem t97044_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,9,6,7,5] [] [] t97044 = true := by
  dsimp only [t97044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135916_ok,t135917_ok,t135918_ok]
  decide +kernel
def t97043 : CertTree := (.branch false t135913 [(2,t135914),(6,t135915)])
theorem t97043_ok : checkTreeNode 11 72 10 [3,1,0,2,9,8,0,6,7,5] [] [] t97043 = true := by
  dsimp only [t97043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135913_ok,t135914_ok,t135915_ok]
  decide +kernel
def t97042 : CertTree := (.conflictDup 1 4 8 10)
theorem t97042_ok : checkTreeNode 11 72 10 [3,1,9,2,0,8,0,6,7,5] [] [] t97042 = true := by
  decide +kernel
def t97041 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97041_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,0,6,7,5] [9] [] t97041 = true := by
  decide +kernel
def t97040 : CertTree := (.advance 3 5 t135912)
theorem t97040_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,9,6,7,5] [] [] t97040 = true := by
  dsimp only [t97040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135912_ok]
  decide +kernel
def t97039 : CertTree := (.advance 3 5 t135911)
theorem t97039_ok : checkTreeNode 11 72 10 [3,1,0,2,8,9,0,6,7,5] [] [] t97039 = true := by
  dsimp only [t97039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135911_ok]
  decide +kernel
def t97038 : CertTree := (.conflictDup 1 4 8 10)
theorem t97038_ok : checkTreeNode 11 72 10 [3,1,9,2,8,0,0,6,7,5] [] [] t97038 = true := by
  decide +kernel
def t97037 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97037_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,0,6,7,5] [9] [] t97037 = true := by
  decide +kernel
def t97036 : CertTree := (.conflictDup 5 7 7 9)
theorem t97036_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,7,6,9,5] [] [] t97036 = true := by
  decide +kernel
def t97035 : CertTree := (.branch false t135908 [(2,t135909),(8,t135910)])
theorem t97035_ok : checkTreeNode 11 72 10 [3,1,0,2,9,8,7,6,0,5] [] [] t97035 = true := by
  dsimp only [t97035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135908_ok,t135909_ok,t135910_ok]
  decide +kernel
def t97034 : CertTree := (.conflictDup 0 3 6 8)
theorem t97034_ok : checkTreeNode 11 72 10 [3,1,9,2,0,8,7,6,0,5] [] [] t97034 = true := by
  decide +kernel
def t97033 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t97033_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,7,6,0,5] [9] [] t97033 = true := by
  decide +kernel
def t97032 : CertTree := (.advance 3 5 t135907)
theorem t97032_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,7,6,9,5] [] [] t97032 = true := by
  dsimp only [t97032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135907_ok]
  decide +kernel
def t97031 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2),(2,p 0x4a52)] [])
theorem t97031_ok : checkTreeNode 11 72 10 [3,1,0,2,8,9,7,6,0,5] [] [] t97031 = true := by
  decide +kernel
def t97030 : CertTree := (.conflictDup 0 3 6 8)
theorem t97030_ok : checkTreeNode 11 72 10 [3,1,9,2,8,0,7,6,0,5] [] [] t97030 = true := by
  decide +kernel
def t97029 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t97029_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,7,6,0,5] [9] [] t97029 = true := by
  decide +kernel
def t97028 : CertTree := (.branch false t135904 [(2,t135905),(4,t135906)])
theorem t97028_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,9,6,8,5] [] [] t97028 = true := by
  dsimp only [t97028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135904_ok,t135905_ok,t135906_ok]
  decide +kernel
def t97027 : CertTree := (.branch false t135901 [(2,t135902),(6,t135903)])
theorem t97027_ok : checkTreeNode 11 72 10 [3,1,0,2,9,7,0,6,8,5] [] [] t97027 = true := by
  dsimp only [t97027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135901_ok,t135902_ok,t135903_ok]
  decide +kernel
def t97026 : CertTree := (.conflictDup 0 3 8 10)
theorem t97026_ok : checkTreeNode 11 72 10 [3,1,9,2,0,7,0,6,8,5] [] [] t97026 = true := by
  decide +kernel
def t97025 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97025_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,0,6,8,5] [9] [] t97025 = true := by
  decide +kernel
def t97024 : CertTree := (.conflictDup 6 8 8 10)
theorem t97024_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,8,6,9,5] [] [] t97024 = true := by
  decide +kernel
def t97023 : CertTree := (.branch false t135898 [(2,t135899),(8,t135900)])
theorem t97023_ok : checkTreeNode 11 72 10 [3,1,0,2,9,7,8,6,0,5] [] [] t97023 = true := by
  dsimp only [t97023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135898_ok,t135899_ok,t135900_ok]
  decide +kernel
def t97022 : CertTree := (.conflictDup 0 4 5 7)
theorem t97022_ok : checkTreeNode 11 72 10 [3,1,9,2,0,7,8,6,0,5] [] [] t97022 = true := by
  decide +kernel
def t97021 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t97021_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,8,6,0,5] [9] [] t97021 = true := by
  decide +kernel
def t97020 : CertTree := (.conflictDup 4 6 7 9)
theorem t97020_ok : checkTreeNode 11 72 10 [3,1,0,2,8,7,0,6,9,5] [] [] t97020 = true := by
  decide +kernel
def t97019 : CertTree := (.conflictDup 4 6 6 8)
theorem t97019_ok : checkTreeNode 11 72 10 [3,1,0,2,8,7,9,6,0,5] [] [] t97019 = true := by
  decide +kernel
def t97018 : CertTree := (.conflictDup 0 4 4 6)
theorem t97018_ok : checkTreeNode 11 72 10 [3,1,9,2,8,7,0,6,0,5] [] [] t97018 = true := by
  decide +kernel
def t97017 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t97017_ok : checkTreeNode 11 72 10 [3,1,0,2,8,7,0,6,0,5] [9] [] t97017 = true := by
  decide +kernel
def t97016 : CertTree := (.branch false t135894 [(2,t135895),(5,t135896),(6,t135897)])
theorem t97016_ok : checkTreeNode 11 72 10 [3,1,0,2,7,0,0,6,8,5] [] [] t97016 = true := by
  dsimp only [t97016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135894_ok,t135895_ok,t135896_ok,t135897_ok]
  decide +kernel
def t97015 : CertTree := (.branch false t135890 [(2,t135891),(5,t135892),(8,t135893)])
theorem t97015_ok : checkTreeNode 11 72 10 [3,1,0,2,7,0,8,6,0,5] [] [] t97015 = true := by
  dsimp only [t97015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135890_ok,t135891_ok,t135892_ok,t135893_ok]
  decide +kernel
def t97014 : CertTree := (.branch false t135886 [(2,t135887),(6,t135888),(8,t135889)])
theorem t97014_ok : checkTreeNode 11 72 10 [3,1,0,2,7,8,0,6,0,5] [] [] t97014 = true := by
  dsimp only [t97014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135886_ok,t135887_ok,t135888_ok,t135889_ok]
  decide +kernel
def t97013 : CertTree := (.conflictDup 5 7 7 9)
theorem t97013_ok : checkTreeNode 11 72 10 [3,1,0,2,0,9,6,8,7,5] [] [] t97013 = true := by
  decide +kernel
def t97012 : CertTree := (.branch false t135883 [(2,t135884),(5,t135885)])
theorem t97012_ok : checkTreeNode 11 72 10 [3,1,0,2,9,0,6,8,7,5] [] [] t97012 = true := by
  dsimp only [t97012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135883_ok,t135884_ok,t135885_ok]
  decide +kernel
def t97011 : CertTree := (.conflictDup 1 4 8 10)
theorem t97011_ok : checkTreeNode 11 72 10 [3,1,9,2,0,0,6,8,7,5] [] [] t97011 = true := by
  decide +kernel
def t97010 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97010_ok : checkTreeNode 11 72 10 [3,1,0,2,0,0,6,8,7,5] [9] [] t97010 = true := by
  decide +kernel
def t97009 : CertTree := (.branch false t135880 [(2,t135881),(4,t135882)])
theorem t97009_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,6,9,7,5] [] [] t97009 = true := by
  dsimp only [t97009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135880_ok,t135881_ok,t135882_ok]
  decide +kernel
def t97008 : CertTree := (.branch false t135877 [(2,t135878),(7,t135879)])
theorem t97008_ok : checkTreeNode 11 72 10 [3,1,0,2,9,8,6,0,7,5] [] [] t97008 = true := by
  dsimp only [t97008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135877_ok,t135878_ok,t135879_ok]
  decide +kernel
def t97007 : CertTree := (.conflictDup 1 4 8 10)
theorem t97007_ok : checkTreeNode 11 72 10 [3,1,9,2,0,8,6,0,7,5] [] [] t97007 = true := by
  decide +kernel
def t97006 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t97006_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,6,0,7,5] [9] [] t97006 = true := by
  decide +kernel
def t97005 : CertTree := (.advance 3 5 t135876)
theorem t97005_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,6,9,7,5] [] [] t97005 = true := by
  dsimp only [t97005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135876_ok]
  decide +kernel
def t97004 : CertTree := (.advance 3 5 t135875)
theorem t97004_ok : checkTreeNode 11 72 10 [3,1,0,2,8,9,6,0,7,5] [] [] t97004 = true := by
  dsimp only [t97004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135875_ok]
  decide +kernel
def t97003 : CertTree := (.conflictDup 1 4 8 10)
theorem t97003_ok : checkTreeNode 11 72 10 [3,1,9,2,8,0,6,0,7,5] [] [] t97003 = true := by
  decide +kernel
def t97002 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t97002_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,6,0,7,5] [9] [] t97002 = true := by
  decide +kernel
def t97001 : CertTree := (.conflictDup 5 7 8 10)
theorem t97001_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,6,7,9,5] [] [] t97001 = true := by
  decide +kernel
def t97000 : CertTree := (.branch false t135872 [(2,t135873),(8,t135874)])
theorem t97000_ok : checkTreeNode 11 72 10 [3,1,0,2,9,8,6,7,0,5] [] [] t97000 = true := by
  dsimp only [t97000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135872_ok,t135873_ok,t135874_ok]
  decide +kernel
def t96999 : CertTree := (.conflictDup 0 3 6 8)
theorem t96999_ok : checkTreeNode 11 72 10 [3,1,9,2,0,8,6,7,0,5] [] [] t96999 = true := by
  decide +kernel
def t96998 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96998_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,6,7,0,5] [9] [] t96998 = true := by
  decide +kernel
def t96997 : CertTree := (.advance 3 5 t135871)
theorem t96997_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,6,7,9,5] [] [] t96997 = true := by
  dsimp only [t96997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135871_ok]
  decide +kernel
def t96996 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2),(2,p 0x4a52)] [])
theorem t96996_ok : checkTreeNode 11 72 10 [3,1,0,2,8,9,6,7,0,5] [] [] t96996 = true := by
  decide +kernel
def t96995 : CertTree := (.conflictDup 0 3 6 8)
theorem t96995_ok : checkTreeNode 11 72 10 [3,1,9,2,8,0,6,7,0,5] [] [] t96995 = true := by
  decide +kernel
def t96994 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t96994_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,6,7,0,5] [9] [] t96994 = true := by
  decide +kernel
def t96993 : CertTree := (.conflictDup 6 8 8 10)
theorem t96993_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,6,8,9,5] [] [] t96993 = true := by
  decide +kernel
def t96992 : CertTree := (.branch false t135868 [(2,t135869),(8,t135870)])
theorem t96992_ok : checkTreeNode 11 72 10 [3,1,0,2,9,7,6,8,0,5] [] [] t96992 = true := by
  dsimp only [t96992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135868_ok,t135869_ok,t135870_ok]
  decide +kernel
def t96991 : CertTree := (.conflictDup 0 3 5 7)
theorem t96991_ok : checkTreeNode 11 72 10 [3,1,9,2,0,7,6,8,0,5] [] [] t96991 = true := by
  decide +kernel
def t96990 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96990_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,6,8,0,5] [9] [] t96990 = true := by
  decide +kernel
def t96989 : CertTree := (.advance 3 5 t135867)
theorem t96989_ok : checkTreeNode 11 72 10 [3,1,0,2,8,7,6,0,9,5] [] [] t96989 = true := by
  dsimp only [t96989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135867_ok]
  decide +kernel
def t96988 : CertTree := (.conflictDup 4 6 6 8)
theorem t96988_ok : checkTreeNode 11 72 10 [3,1,0,2,8,7,6,9,0,5] [] [] t96988 = true := by
  decide +kernel
def t96987 : CertTree := (.conflictDup 0 3 5 7)
theorem t96987_ok : checkTreeNode 11 72 10 [3,1,9,2,8,7,6,0,0,5] [] [] t96987 = true := by
  decide +kernel
def t96986 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t96986_ok : checkTreeNode 11 72 10 [3,1,0,2,8,7,6,0,0,5] [9] [] t96986 = true := by
  decide +kernel
def t96985 : CertTree := (.branch false t135863 [(2,t135864),(5,t135865),(7,t135866)])
theorem t96985_ok : checkTreeNode 11 72 10 [3,1,0,2,7,0,6,0,8,5] [] [] t96985 = true := by
  dsimp only [t96985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135863_ok,t135864_ok,t135865_ok,t135866_ok]
  decide +kernel
def t96984 : CertTree := (.branch false t135859 [(2,t135860),(5,t135861),(8,t135862)])
theorem t96984_ok : checkTreeNode 11 72 10 [3,1,0,2,7,0,6,8,0,5] [] [] t96984 = true := by
  dsimp only [t96984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135859_ok,t135860_ok,t135861_ok,t135862_ok]
  decide +kernel
def t96983 : CertTree := (.conflictDup 5 7 7 9)
theorem t96983_ok : checkTreeNode 11 72 10 [3,1,0,2,0,6,9,8,7,5] [] [] t96983 = true := by
  decide +kernel
def t96982 : CertTree := (.conflictDup 4 6 7 9)
theorem t96982_ok : checkTreeNode 11 72 10 [3,1,0,2,9,6,0,8,7,5] [] [] t96982 = true := by
  decide +kernel
def t96981 : CertTree := (.conflictDup 1 4 8 10)
theorem t96981_ok : checkTreeNode 11 72 10 [3,1,9,2,0,6,0,8,7,5] [] [] t96981 = true := by
  decide +kernel
def t96980 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96980_ok : checkTreeNode 11 72 10 [3,1,0,2,0,6,0,8,7,5] [9] [] t96980 = true := by
  decide +kernel
def t96979 : CertTree := (.branch false t135856 [(2,t135857),(4,t135858)])
theorem t96979_ok : checkTreeNode 11 72 10 [3,1,0,2,0,6,8,9,7,5] [] [] t96979 = true := by
  dsimp only [t96979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135856_ok,t135857_ok,t135858_ok]
  decide +kernel
def t96978 : CertTree := (.branch false t135853 [(2,t135854),(7,t135855)])
theorem t96978_ok : checkTreeNode 11 72 10 [3,1,0,2,9,6,8,0,7,5] [] [] t96978 = true := by
  dsimp only [t96978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135853_ok,t135854_ok,t135855_ok]
  decide +kernel
def t96977 : CertTree := (.conflictDup 1 4 8 10)
theorem t96977_ok : checkTreeNode 11 72 10 [3,1,9,2,0,6,8,0,7,5] [] [] t96977 = true := by
  decide +kernel
def t96976 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t96976_ok : checkTreeNode 11 72 10 [3,1,0,2,0,6,8,0,7,5] [9] [] t96976 = true := by
  decide +kernel
def t96975 : CertTree := (.conflictDup 3 6 7 9)
theorem t96975_ok : checkTreeNode 11 72 10 [3,1,0,2,8,6,0,9,7,5] [] [] t96975 = true := by
  decide +kernel
def t96974 : CertTree := (.advance 3 5 t135852)
theorem t96974_ok : checkTreeNode 11 72 10 [3,1,0,2,8,6,9,0,7,5] [] [] t96974 = true := by
  dsimp only [t96974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135852_ok]
  decide +kernel
def t96973 : CertTree := (.conflictDup 1 4 8 10)
theorem t96973_ok : checkTreeNode 11 72 10 [3,1,9,2,8,6,0,0,7,5] [] [] t96973 = true := by
  decide +kernel
def t96972 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t96972_ok : checkTreeNode 11 72 10 [3,1,0,2,8,6,0,0,7,5] [9] [] t96972 = true := by
  decide +kernel
def t96971 : CertTree := (.conflictDup 5 7 7 9)
theorem t96971_ok : checkTreeNode 11 72 10 [3,1,0,2,0,6,9,7,8,5] [] [] t96971 = true := by
  decide +kernel
def t96970 : CertTree := (.conflictDup 4 6 7 9)
theorem t96970_ok : checkTreeNode 11 72 10 [3,1,0,2,9,6,0,7,8,5] [] [] t96970 = true := by
  decide +kernel
def t96969 : CertTree := (.conflictDup 0 3 8 10)
theorem t96969_ok : checkTreeNode 11 72 10 [3,1,9,2,0,6,0,7,8,5] [] [] t96969 = true := by
  decide +kernel
def t96968 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96968_ok : checkTreeNode 11 72 10 [3,1,0,2,0,6,0,7,8,5] [9] [] t96968 = true := by
  decide +kernel
def t96967 : CertTree := (.conflictDup 5 7 8 10)
theorem t96967_ok : checkTreeNode 11 72 10 [3,1,0,2,0,6,8,7,9,5] [] [] t96967 = true := by
  decide +kernel
def t96966 : CertTree := (.conflictDup 4 6 6 8)
theorem t96966_ok : checkTreeNode 11 72 10 [3,1,0,2,9,6,8,7,0,5] [] [] t96966 = true := by
  decide +kernel
def t96965 : CertTree := (.conflictDup 0 4 6 8)
theorem t96965_ok : checkTreeNode 11 72 10 [3,1,9,2,0,6,8,7,0,5] [] [] t96965 = true := by
  decide +kernel
def t96964 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96964_ok : checkTreeNode 11 72 10 [3,1,0,2,0,6,8,7,0,5] [9] [] t96964 = true := by
  decide +kernel
def t96963 : CertTree := (.conflictDup 4 6 8 10)
theorem t96963_ok : checkTreeNode 11 72 10 [3,1,0,2,8,6,0,7,9,5] [] [] t96963 = true := by
  decide +kernel
def t96962 : CertTree := (.conflictDup 3 6 6 8)
theorem t96962_ok : checkTreeNode 11 72 10 [3,1,0,2,8,6,9,7,0,5] [] [] t96962 = true := by
  decide +kernel
def t96961 : CertTree := (.conflictDup 1 3 3 5)
theorem t96961_ok : checkTreeNode 11 72 10 [3,1,9,2,8,6,0,7,0,5] [] [] t96961 = true := by
  decide +kernel
def t96960 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t96960_ok : checkTreeNode 11 72 10 [3,1,0,2,8,6,0,7,0,5] [9] [] t96960 = true := by
  decide +kernel
def t96959 : CertTree := (.branch false t135849 [(2,t135850),(4,t135851)])
theorem t96959_ok : checkTreeNode 11 72 10 [3,1,0,2,0,6,7,8,9,5] [] [] t96959 = true := by
  dsimp only [t96959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135849_ok,t135850_ok,t135851_ok]
  decide +kernel
def t96958 : CertTree := (.conflictDup 4 6 6 8)
theorem t96958_ok : checkTreeNode 11 72 10 [3,1,0,2,9,6,7,8,0,5] [] [] t96958 = true := by
  decide +kernel
def t96957 : CertTree := (.conflictDup 0 4 6 8)
theorem t96957_ok : checkTreeNode 11 72 10 [3,1,9,2,0,6,7,8,0,5] [] [] t96957 = true := by
  decide +kernel
def t96956 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96956_ok : checkTreeNode 11 72 10 [3,1,0,2,0,6,7,8,0,5] [9] [] t96956 = true := by
  decide +kernel
def t96955 : CertTree := (.conflictDup 4 6 8 10)
theorem t96955_ok : checkTreeNode 11 72 10 [3,1,0,2,8,6,7,0,9,5] [] [] t96955 = true := by
  decide +kernel
def t96954 : CertTree := (.conflictDup 3 6 6 8)
theorem t96954_ok : checkTreeNode 11 72 10 [3,1,0,2,8,6,7,9,0,5] [] [] t96954 = true := by
  decide +kernel
def t96953 : CertTree := (.conflictDup 0 3 5 7)
theorem t96953_ok : checkTreeNode 11 72 10 [3,1,9,2,8,6,7,0,0,5] [] [] t96953 = true := by
  decide +kernel
def t96952 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t96952_ok : checkTreeNode 11 72 10 [3,1,0,2,8,6,7,0,0,5] [9] [] t96952 = true := by
  decide +kernel
def t59355 : CertTree := (.branch false t97045 [(2,t97046),(4,t97047),(5,t97048)])
theorem t59355_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,8,6,7,5] [] [] t59355 = true := by
  dsimp only [t59355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97045_ok,t97046_ok,t97047_ok,t97048_ok]
  decide +kernel
def t59354 : CertTree := (.branch false t97041 [(2,t97042),(4,t97043),(6,t97044)])
theorem t59354_ok : checkTreeNode 11 72 9 [3,1,0,2,0,8,0,6,7,5] [] [] t59354 = true := by
  dsimp only [t59354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97041_ok,t97042_ok,t97043_ok,t97044_ok]
  decide +kernel
def t59353 : CertTree := (.branch false t97037 [(2,t97038),(5,t97039),(6,t97040)])
theorem t59353_ok : checkTreeNode 11 72 9 [3,1,0,2,8,0,0,6,7,5] [] [] t59353 = true := by
  dsimp only [t59353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97037_ok,t97038_ok,t97039_ok,t97040_ok]
  decide +kernel
def t59352 : CertTree := (.conflictDup 0 3 8 10)
theorem t59352_ok : checkTreeNode 11 72 9 [3,1,8,2,0,0,0,6,7,5] [] [] t59352 = true := by
  decide +kernel
def t59351 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59351_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,0,6,7,5] [8] [] t59351 = true := by
  decide +kernel
def t59350 : CertTree := (.conflictDup 6 8 8 10)
theorem t59350_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,7,6,8,5] [] [] t59350 = true := by
  decide +kernel
def t59349 : CertTree := (.branch false t97033 [(2,t97034),(4,t97035),(8,t97036)])
theorem t59349_ok : checkTreeNode 11 72 9 [3,1,0,2,0,8,7,6,0,5] [] [] t59349 = true := by
  dsimp only [t59349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97033_ok,t97034_ok,t97035_ok,t97036_ok]
  decide +kernel
def t59348 : CertTree := (.branch false t97029 [(2,t97030),(5,t97031),(8,t97032)])
theorem t59348_ok : checkTreeNode 11 72 9 [3,1,0,2,8,0,7,6,0,5] [] [] t59348 = true := by
  dsimp only [t59348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97029_ok,t97030_ok,t97031_ok,t97032_ok]
  decide +kernel
def t59347 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t59347_ok : checkTreeNode 11 72 9 [3,1,8,2,0,0,7,6,0,5] [] [] t59347 = true := by
  decide +kernel
def t59346 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t59346_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,7,6,0,5] [8] [] t59346 = true := by
  decide +kernel
def t59345 : CertTree := (.branch false t97025 [(2,t97026),(4,t97027),(6,t97028)])
theorem t59345_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,0,6,8,5] [] [] t59345 = true := by
  dsimp only [t59345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97025_ok,t97026_ok,t97027_ok,t97028_ok]
  decide +kernel
def t59344 : CertTree := (.branch false t97021 [(2,t97022),(4,t97023),(8,t97024)])
theorem t59344_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,8,6,0,5] [] [] t59344 = true := by
  dsimp only [t59344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97021_ok,t97022_ok,t97023_ok,t97024_ok]
  decide +kernel
def t59343 : CertTree := (.branch false t97017 [(2,t97018),(6,t97019),(8,t97020)])
theorem t59343_ok : checkTreeNode 11 72 9 [3,1,0,2,8,7,0,6,0,5] [] [] t59343 = true := by
  dsimp only [t59343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97017_ok,t97018_ok,t97019_ok,t97020_ok]
  decide +kernel
def t59342 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t59342_ok : checkTreeNode 11 72 9 [3,1,8,2,0,7,0,6,0,5] [] [] t59342 = true := by
  decide +kernel
def t59341 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t59341_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,0,6,0,5] [8] [] t59341 = true := by
  decide +kernel
def t59340 : CertTree := (.advance 3 5 t97016)
theorem t59340_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,0,6,8,5] [] [] t59340 = true := by
  dsimp only [t59340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97016_ok]
  decide +kernel
def t59339 : CertTree := (.advance 3 5 t97015)
theorem t59339_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,8,6,0,5] [] [] t59339 = true := by
  dsimp only [t59339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97015_ok]
  decide +kernel
def t59338 : CertTree := (.advance 3 5 t97014)
theorem t59338_ok : checkTreeNode 11 72 9 [3,1,0,2,7,8,0,6,0,5] [] [] t59338 = true := by
  dsimp only [t59338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97014_ok]
  decide +kernel
def t59337 : CertTree := (.conflictDup 1 3 3 5)
theorem t59337_ok : checkTreeNode 11 72 9 [3,1,8,2,7,0,0,6,0,5] [] [] t59337 = true := by
  decide +kernel
def t59336 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t59336_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,0,6,0,5] [8] [] t59336 = true := by
  decide +kernel
def t59335 : CertTree := (.branch false t97010 [(2,t97011),(4,t97012),(5,t97013)])
theorem t59335_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,6,8,7,5] [] [] t59335 = true := by
  dsimp only [t59335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97010_ok,t97011_ok,t97012_ok,t97013_ok]
  decide +kernel
def t59334 : CertTree := (.branch false t97006 [(2,t97007),(4,t97008),(7,t97009)])
theorem t59334_ok : checkTreeNode 11 72 9 [3,1,0,2,0,8,6,0,7,5] [] [] t59334 = true := by
  dsimp only [t59334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97006_ok,t97007_ok,t97008_ok,t97009_ok]
  decide +kernel
def t59333 : CertTree := (.branch false t97002 [(2,t97003),(5,t97004),(7,t97005)])
theorem t59333_ok : checkTreeNode 11 72 9 [3,1,0,2,8,0,6,0,7,5] [] [] t59333 = true := by
  dsimp only [t59333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97002_ok,t97003_ok,t97004_ok,t97005_ok]
  decide +kernel
def t59332 : CertTree := (.conflictDup 0 3 8 10)
theorem t59332_ok : checkTreeNode 11 72 9 [3,1,8,2,0,0,6,0,7,5] [] [] t59332 = true := by
  decide +kernel
def t59331 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t59331_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,6,0,7,5] [8] [] t59331 = true := by
  decide +kernel
def t59330 : CertTree := (.conflictDup 6 8 8 10)
theorem t59330_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,6,7,8,5] [] [] t59330 = true := by
  decide +kernel
def t59329 : CertTree := (.branch false t96998 [(2,t96999),(4,t97000),(8,t97001)])
theorem t59329_ok : checkTreeNode 11 72 9 [3,1,0,2,0,8,6,7,0,5] [] [] t59329 = true := by
  dsimp only [t59329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96998_ok,t96999_ok,t97000_ok,t97001_ok]
  decide +kernel
def t59328 : CertTree := (.branch false t96994 [(2,t96995),(5,t96996),(8,t96997)])
theorem t59328_ok : checkTreeNode 11 72 9 [3,1,0,2,8,0,6,7,0,5] [] [] t59328 = true := by
  dsimp only [t59328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96994_ok,t96995_ok,t96996_ok,t96997_ok]
  decide +kernel
def t59327 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t59327_ok : checkTreeNode 11 72 9 [3,1,8,2,0,0,6,7,0,5] [] [] t59327 = true := by
  decide +kernel
def t59326 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t59326_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,6,7,0,5] [8] [] t59326 = true := by
  decide +kernel
def t59325 : CertTree := (.conflictDup 5 7 8 10)
theorem t59325_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,6,0,8,5] [] [] t59325 = true := by
  decide +kernel
def t59324 : CertTree := (.branch false t96990 [(2,t96991),(4,t96992),(8,t96993)])
theorem t59324_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,6,8,0,5] [] [] t59324 = true := by
  dsimp only [t59324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96990_ok,t96991_ok,t96992_ok,t96993_ok]
  decide +kernel
def t59323 : CertTree := (.branch false t96986 [(2,t96987),(7,t96988),(8,t96989)])
theorem t59323_ok : checkTreeNode 11 72 9 [3,1,0,2,8,7,6,0,0,5] [] [] t59323 = true := by
  dsimp only [t59323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96986_ok,t96987_ok,t96988_ok,t96989_ok]
  decide +kernel
def t59322 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t59322_ok : checkTreeNode 11 72 9 [3,1,8,2,0,7,6,0,0,5] [] [] t59322 = true := by
  decide +kernel
def t59321 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t59321_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,6,0,0,5] [8] [] t59321 = true := by
  decide +kernel
def t59320 : CertTree := (.advance 3 5 t96985)
theorem t59320_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,6,0,8,5] [] [] t59320 = true := by
  dsimp only [t59320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96985_ok]
  decide +kernel
def t59319 : CertTree := (.advance 3 5 t96984)
theorem t59319_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,6,8,0,5] [] [] t59319 = true := by
  dsimp only [t59319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96984_ok]
  decide +kernel
def t59318 : CertTree := (.dual 11 [(1,p 0x5552907128308414420834618828c2),(1,p 0x264210),(3,p 0x4a52)] [])
theorem t59318_ok : checkTreeNode 11 72 9 [3,1,0,2,7,8,6,0,0,5] [] [] t59318 = true := by
  decide +kernel
def t59317 : CertTree := (.conflictDup 1 3 3 5)
theorem t59317_ok : checkTreeNode 11 72 9 [3,1,8,2,7,0,6,0,0,5] [] [] t59317 = true := by
  decide +kernel
def t59316 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t59316_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,6,0,0,5] [8] [] t59316 = true := by
  decide +kernel
def t59315 : CertTree := (.branch false t96980 [(2,t96981),(4,t96982),(6,t96983)])
theorem t59315_ok : checkTreeNode 11 72 9 [3,1,0,2,0,6,0,8,7,5] [] [] t59315 = true := by
  dsimp only [t59315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96980_ok,t96981_ok,t96982_ok,t96983_ok]
  decide +kernel
def t59314 : CertTree := (.branch false t96976 [(2,t96977),(4,t96978),(7,t96979)])
theorem t59314_ok : checkTreeNode 11 72 9 [3,1,0,2,0,6,8,0,7,5] [] [] t59314 = true := by
  dsimp only [t59314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96976_ok,t96977_ok,t96978_ok,t96979_ok]
  decide +kernel
def t59313 : CertTree := (.branch false t96972 [(2,t96973),(6,t96974),(7,t96975)])
theorem t59313_ok : checkTreeNode 11 72 9 [3,1,0,2,8,6,0,0,7,5] [] [] t59313 = true := by
  dsimp only [t59313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96972_ok,t96973_ok,t96974_ok,t96975_ok]
  decide +kernel
def t59312 : CertTree := (.conflictDup 0 3 8 10)
theorem t59312_ok : checkTreeNode 11 72 9 [3,1,8,2,0,6,0,0,7,5] [] [] t59312 = true := by
  decide +kernel
def t59311 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59311_ok : checkTreeNode 11 72 9 [3,1,0,2,0,6,0,0,7,5] [8] [] t59311 = true := by
  decide +kernel
def t59310 : CertTree := (.branch false t96968 [(2,t96969),(4,t96970),(6,t96971)])
theorem t59310_ok : checkTreeNode 11 72 9 [3,1,0,2,0,6,0,7,8,5] [] [] t59310 = true := by
  dsimp only [t59310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96968_ok,t96969_ok,t96970_ok,t96971_ok]
  decide +kernel
def t59309 : CertTree := (.branch false t96964 [(2,t96965),(4,t96966),(8,t96967)])
theorem t59309_ok : checkTreeNode 11 72 9 [3,1,0,2,0,6,8,7,0,5] [] [] t59309 = true := by
  dsimp only [t59309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96964_ok,t96965_ok,t96966_ok,t96967_ok]
  decide +kernel
def t59308 : CertTree := (.branch false t96960 [(2,t96961),(6,t96962),(8,t96963)])
theorem t59308_ok : checkTreeNode 11 72 9 [3,1,0,2,8,6,0,7,0,5] [] [] t59308 = true := by
  dsimp only [t59308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96960_ok,t96961_ok,t96962_ok,t96963_ok]
  decide +kernel
def t59307 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t59307_ok : checkTreeNode 11 72 9 [3,1,8,2,0,6,0,7,0,5] [] [] t59307 = true := by
  decide +kernel
def t59306 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t59306_ok : checkTreeNode 11 72 9 [3,1,0,2,0,6,0,7,0,5] [8] [] t59306 = true := by
  decide +kernel
def t59305 : CertTree := (.conflictDup 5 7 8 10)
theorem t59305_ok : checkTreeNode 11 72 9 [3,1,0,2,0,6,7,0,8,5] [] [] t59305 = true := by
  decide +kernel
def t59304 : CertTree := (.branch false t96956 [(2,t96957),(4,t96958),(8,t96959)])
theorem t59304_ok : checkTreeNode 11 72 9 [3,1,0,2,0,6,7,8,0,5] [] [] t59304 = true := by
  dsimp only [t59304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96956_ok,t96957_ok,t96958_ok,t96959_ok]
  decide +kernel
def t59303 : CertTree := (.branch false t96952 [(2,t96953),(7,t96954),(8,t96955)])
theorem t59303_ok : checkTreeNode 11 72 9 [3,1,0,2,8,6,7,0,0,5] [] [] t59303 = true := by
  dsimp only [t59303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96952_ok,t96953_ok,t96954_ok,t96955_ok]
  decide +kernel
def t59302 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t59302_ok : checkTreeNode 11 72 9 [3,1,8,2,0,6,7,0,0,5] [] [] t59302 = true := by
  decide +kernel
def t59301 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t59301_ok : checkTreeNode 11 72 9 [3,1,0,2,0,6,7,0,0,5] [8] [] t59301 = true := by
  decide +kernel
def t59300 : CertTree := (.conflictDup 4 6 8 10)
theorem t59300_ok : checkTreeNode 11 72 9 [3,1,0,2,7,6,0,0,8,5] [] [] t59300 = true := by
  decide +kernel
def t59299 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0x94a439ce),(3333,p 0x4a52)] [])
theorem t59299_ok : checkTreeNode 11 72 9 [3,1,0,2,7,6,0,8,0,5] [] [] t59299 = true := by
  decide +kernel
def t59298 : CertTree := (.dual 11 [(1,p 0x5552907128308414420834618828c2),(1,p 0x264210),(3,p 0x4a52)] [])
theorem t59298_ok : checkTreeNode 11 72 9 [3,1,0,2,7,6,8,0,0,5] [] [] t59298 = true := by
  decide +kernel
def t59297 : CertTree := (.conflictDup 1 3 3 5)
theorem t59297_ok : checkTreeNode 11 72 9 [3,1,8,2,7,6,0,0,0,5] [] [] t59297 = true := by
  decide +kernel
def t59296 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t59296_ok : checkTreeNode 11 72 9 [3,1,0,2,7,6,0,0,0,5] [8] [] t59296 = true := by
  decide +kernel
def t30197 : CertTree := (.branch false t59351 [(2,t59352),(4,t59353),(5,t59354),(6,t59355)])
theorem t30197_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,0,6,7,5] [] [] t30197 = true := by
  dsimp only [t30197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59351_ok,t59352_ok,t59353_ok,t59354_ok,t59355_ok]
  decide +kernel
def t30196 : CertTree := (.branch false t59346 [(2,t59347),(4,t59348),(5,t59349),(8,t59350)])
theorem t30196_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,7,6,0,5] [] [] t30196 = true := by
  dsimp only [t30196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59346_ok,t59347_ok,t59348_ok,t59349_ok,t59350_ok]
  decide +kernel
def t30195 : CertTree := (.branch false t59341 [(2,t59342),(4,t59343),(6,t59344),(8,t59345)])
theorem t30195_ok : checkTreeNode 11 72 8 [3,1,0,2,0,7,0,6,0,5] [] [] t30195 = true := by
  dsimp only [t30195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59341_ok,t59342_ok,t59343_ok,t59344_ok,t59345_ok]
  decide +kernel
def t30194 : CertTree := (.branch false t59336 [(2,t59337),(5,t59338),(6,t59339),(8,t59340)])
theorem t30194_ok : checkTreeNode 11 72 8 [3,1,0,2,7,0,0,6,0,5] [] [] t30194 = true := by
  dsimp only [t30194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59336_ok,t59337_ok,t59338_ok,t59339_ok,t59340_ok]
  decide +kernel
def t30193 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t30193_ok : checkTreeNode 11 72 8 [3,1,7,2,0,0,0,6,0,5] [] [] t30193 = true := by
  decide +kernel
def t30192 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t30192_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,0,6,0,5] [7] [] t30192 = true := by
  decide +kernel
def t30191 : CertTree := (.branch false t59331 [(2,t59332),(4,t59333),(5,t59334),(7,t59335)])
theorem t30191_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,6,0,7,5] [] [] t30191 = true := by
  dsimp only [t30191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59331_ok,t59332_ok,t59333_ok,t59334_ok,t59335_ok]
  decide +kernel
def t30190 : CertTree := (.branch false t59326 [(2,t59327),(4,t59328),(5,t59329),(8,t59330)])
theorem t30190_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,6,7,0,5] [] [] t30190 = true := by
  dsimp only [t30190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59326_ok,t59327_ok,t59328_ok,t59329_ok,t59330_ok]
  decide +kernel
def t30189 : CertTree := (.branch false t59321 [(2,t59322),(4,t59323),(7,t59324),(8,t59325)])
theorem t30189_ok : checkTreeNode 11 72 8 [3,1,0,2,0,7,6,0,0,5] [] [] t30189 = true := by
  dsimp only [t30189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59321_ok,t59322_ok,t59323_ok,t59324_ok,t59325_ok]
  decide +kernel
def t30188 : CertTree := (.branch false t59316 [(2,t59317),(5,t59318),(7,t59319),(8,t59320)])
theorem t30188_ok : checkTreeNode 11 72 8 [3,1,0,2,7,0,6,0,0,5] [] [] t30188 = true := by
  dsimp only [t30188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59316_ok,t59317_ok,t59318_ok,t59319_ok,t59320_ok]
  decide +kernel
def t30187 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t30187_ok : checkTreeNode 11 72 8 [3,1,7,2,0,0,6,0,0,5] [] [] t30187 = true := by
  decide +kernel
def t30186 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t30186_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,6,0,0,5] [7] [] t30186 = true := by
  decide +kernel
def t30185 : CertTree := (.branch false t59311 [(2,t59312),(4,t59313),(6,t59314),(7,t59315)])
theorem t30185_ok : checkTreeNode 11 72 8 [3,1,0,2,0,6,0,0,7,5] [] [] t30185 = true := by
  dsimp only [t30185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59311_ok,t59312_ok,t59313_ok,t59314_ok,t59315_ok]
  decide +kernel
def t30184 : CertTree := (.branch false t59306 [(2,t59307),(4,t59308),(6,t59309),(8,t59310)])
theorem t30184_ok : checkTreeNode 11 72 8 [3,1,0,2,0,6,0,7,0,5] [] [] t30184 = true := by
  dsimp only [t30184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59306_ok,t59307_ok,t59308_ok,t59309_ok,t59310_ok]
  decide +kernel
def t30183 : CertTree := (.branch false t59301 [(2,t59302),(4,t59303),(7,t59304),(8,t59305)])
theorem t30183_ok : checkTreeNode 11 72 8 [3,1,0,2,0,6,7,0,0,5] [] [] t30183 = true := by
  dsimp only [t30183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59301_ok,t59302_ok,t59303_ok,t59304_ok,t59305_ok]
  decide +kernel
def t30182 : CertTree := (.branch false t59296 [(2,t59297),(6,t59298),(7,t59299),(8,t59300)])
theorem t30182_ok : checkTreeNode 11 72 8 [3,1,0,2,7,6,0,0,0,5] [] [] t30182 = true := by
  dsimp only [t30182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59296_ok,t59297_ok,t59298_ok,t59299_ok,t59300_ok]
  decide +kernel
def t30181 : CertTree := (.dual 9999 [(833,p 0x55544739839ca18a40c51862883142),(6667,p 0x9a239ce)] [])
theorem t30181_ok : checkTreeNode 11 72 8 [3,1,7,2,0,6,0,0,0,5] [] [] t30181 = true := by
  decide +kernel
def t30180 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t30180_ok : checkTreeNode 11 72 8 [3,1,0,2,0,6,0,0,0,5] [7] [] t30180 = true := by
  decide +kernel
def t12415 : CertTree := (.branch false t30192 [(2,t30193),(4,t30194),(5,t30195),(6,t30196),(8,t30197)])
theorem t12415_ok : checkTreeNode 11 72 7 [3,1,0,2,0,0,0,6,0,5] [] [] t12415 = true := by
  dsimp only [t12415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30192_ok,t30193_ok,t30194_ok,t30195_ok,t30196_ok,t30197_ok]
  decide +kernel
def t12414 : CertTree := (.branch false t30186 [(2,t30187),(4,t30188),(5,t30189),(7,t30190),(8,t30191)])
theorem t12414_ok : checkTreeNode 11 72 7 [3,1,0,2,0,0,6,0,0,5] [] [] t12414 = true := by
  dsimp only [t12414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30186_ok,t30187_ok,t30188_ok,t30189_ok,t30190_ok,t30191_ok]
  decide +kernel
def t12413 : CertTree := (.branch false t30180 [(2,t30181),(4,t30182),(6,t30183),(7,t30184),(8,t30185)])
theorem t12413_ok : checkTreeNode 11 72 7 [3,1,0,2,0,6,0,0,0,5] [] [] t12413 = true := by
  dsimp only [t12413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30180_ok,t30181_ok,t30182_ok,t30183_ok,t30184_ok,t30185_ok]
  decide +kernel
end Pure11L72
