import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224540 : CertTree := (.conflictDup 0 3 7 10)
theorem t224540_ok : checkTreeNode 11 72 15 [4,1,14,3,7,6,12,8,9,2] [] [] t224540 = true := by
  decide +kernel
def t224539 : CertTree := (.dual 10 [(1,p 0x34518828c2)] [])
theorem t224539_ok : checkTreeNode 11 72 15 [4,1,0,3,7,6,12,8,9,2] [14] [] t224539 = true := by
  decide +kernel
def t217030 : CertTree := (.conflictDup 0 4 7 10)
theorem t217030_ok : checkTreeNode 11 72 14 [4,1,13,3,8,6,10,12,7,2] [] [] t217030 = true := by
  decide +kernel
def t217029 : CertTree := (.dual 11 [(1,p 0x34618828c2)] [])
theorem t217029_ok : checkTreeNode 11 72 14 [4,1,0,3,8,6,10,12,7,2] [13] [] t217029 = true := by
  decide +kernel
def t217028 : CertTree := (.branch false t224539 [(2,t224540)])
theorem t217028_ok : checkTreeNode 11 72 14 [4,1,0,3,7,6,12,8,9,2] [] [] t217028 = true := by
  dsimp only [t217028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224539_ok,t224540_ok]
  decide +kernel
def t201914 : CertTree := (.conflictDup 3 6 6 9)
theorem t201914_ok : checkTreeNode 11 72 13 [4,1,0,3,8,12,6,10,7,2] [] [] t201914 = true := by
  decide +kernel
def t201913 : CertTree := (.conflictDup 0 3 7 9)
theorem t201913_ok : checkTreeNode 11 72 13 [4,1,12,3,8,0,6,10,7,2] [] [] t201913 = true := by
  decide +kernel
def t201912 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t201912_ok : checkTreeNode 11 72 13 [4,1,0,3,8,0,6,10,7,2] [12] [] t201912 = true := by
  decide +kernel
def t201911 : CertTree := (.conflictDup 3 6 7 10)
theorem t201911_ok : checkTreeNode 11 72 13 [4,1,0,3,8,10,6,12,7,2] [] [] t201911 = true := by
  decide +kernel
def t201910 : CertTree := (.conflictDup 1 4 5 7)
theorem t201910_ok : checkTreeNode 11 72 13 [4,1,12,3,8,10,6,0,7,2] [] [] t201910 = true := by
  decide +kernel
def t201909 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t201909_ok : checkTreeNode 11 72 13 [4,1,0,3,8,10,6,0,7,2] [12] [] t201909 = true := by
  decide +kernel
def t201908 : CertTree := (.conflictDup 0 3 7 9)
theorem t201908_ok : checkTreeNode 11 72 13 [4,1,12,3,11,7,6,9,8,2] [] [] t201908 = true := by
  decide +kernel
def t201907 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t201907_ok : checkTreeNode 11 72 13 [4,1,0,3,11,7,6,9,8,2] [12] [] t201907 = true := by
  decide +kernel
def t201906 : CertTree := (.conflictDup 4 6 7 10)
theorem t201906_ok : checkTreeNode 11 72 13 [4,1,0,3,7,12,6,8,9,2] [] [] t201906 = true := by
  decide +kernel
def t201905 : CertTree := (.conflictDup 0 3 7 9)
theorem t201905_ok : checkTreeNode 11 72 13 [4,1,12,3,7,0,6,8,9,2] [] [] t201905 = true := by
  decide +kernel
def t201904 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t201904_ok : checkTreeNode 11 72 13 [4,1,0,3,7,0,6,8,9,2] [12] [] t201904 = true := by
  decide +kernel
def t201903 : CertTree := (.conflictDup 4 7 7 9)
theorem t201903_ok : checkTreeNode 11 72 13 [4,1,0,3,7,8,6,12,9,2] [] [] t201903 = true := by
  decide +kernel
def t201902 : CertTree := (.conflictDup 2 4 4 6)
theorem t201902_ok : checkTreeNode 11 72 13 [4,1,12,3,7,8,6,0,9,2] [] [] t201902 = true := by
  decide +kernel
def t201901 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t201901_ok : checkTreeNode 11 72 13 [4,1,0,3,7,8,6,0,9,2] [12] [] t201901 = true := by
  decide +kernel
def t201900 : CertTree := (.branch false t217029 [(2,t217030)])
theorem t201900_ok : checkTreeNode 11 72 13 [4,1,0,3,8,6,10,12,7,2] [] [] t201900 = true := by
  dsimp only [t201900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217029_ok,t217030_ok]
  decide +kernel
def t201899 : CertTree := (.conflictDup 1 4 5 7)
theorem t201899_ok : checkTreeNode 11 72 13 [4,1,12,3,8,6,10,0,7,2] [] [] t201899 = true := by
  decide +kernel
def t201898 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t201898_ok : checkTreeNode 11 72 13 [4,1,0,3,8,6,10,0,7,2] [12] [] t201898 = true := by
  decide +kernel
def t201897 : CertTree := (.advance 4 6 t217028)
theorem t201897_ok : checkTreeNode 11 72 13 [4,1,0,3,7,6,12,8,9,2] [] [] t201897 = true := by
  dsimp only [t201897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217028_ok]
  decide +kernel
def t201896 : CertTree := (.conflictDup 0 3 7 9)
theorem t201896_ok : checkTreeNode 11 72 13 [4,1,12,3,7,6,0,8,9,2] [] [] t201896 = true := by
  decide +kernel
def t201895 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t201895_ok : checkTreeNode 11 72 13 [4,1,0,3,7,6,0,8,9,2] [12] [] t201895 = true := by
  decide +kernel
def t201894 : CertTree := (.conflictDup 4 7 7 9)
theorem t201894_ok : checkTreeNode 11 72 13 [4,1,0,3,7,6,8,12,9,2] [] [] t201894 = true := by
  decide +kernel
def t201893 : CertTree := (.conflictDup 1 3 4 6)
theorem t201893_ok : checkTreeNode 11 72 13 [4,1,12,3,7,6,8,0,9,2] [] [] t201893 = true := by
  decide +kernel
def t201892 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t201892_ok : checkTreeNode 11 72 13 [4,1,0,3,7,6,8,0,9,2] [12] [] t201892 = true := by
  decide +kernel
def t175424 : CertTree := (.conflictDup 4 6 6 9)
theorem t175424_ok : checkTreeNode 11 72 12 [4,1,0,3,11,10,6,8,7,2] [] [] t175424 = true := by
  decide +kernel
def t175423 : CertTree := (.conflictDup 1 4 7 9)
theorem t175423_ok : checkTreeNode 11 72 12 [4,1,11,3,0,10,6,8,7,2] [] [] t175423 = true := by
  decide +kernel
def t175422 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t175422_ok : checkTreeNode 11 72 12 [4,1,0,3,0,10,6,8,7,2] [11] [] t175422 = true := by
  decide +kernel
def t175421 : CertTree := (.conflictDup 5 7 7 10)
theorem t175421_ok : checkTreeNode 11 72 12 [4,1,0,3,10,11,6,8,7,2] [] [] t175421 = true := by
  decide +kernel
def t175420 : CertTree := (.conflictDup 1 4 7 9)
theorem t175420_ok : checkTreeNode 11 72 12 [4,1,11,3,10,0,6,8,7,2] [] [] t175420 = true := by
  decide +kernel
def t175419 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t175419_ok : checkTreeNode 11 72 12 [4,1,0,3,10,0,6,8,7,2] [11] [] t175419 = true := by
  decide +kernel
def t175418 : CertTree := (.conflictDup 4 6 7 10)
theorem t175418_ok : checkTreeNode 11 72 12 [4,1,0,3,11,8,6,10,7,2] [] [] t175418 = true := by
  decide +kernel
def t175417 : CertTree := (.conflictDup 0 4 7 10)
theorem t175417_ok : checkTreeNode 11 72 12 [4,1,11,3,0,8,6,10,7,2] [] [] t175417 = true := by
  decide +kernel
def t175416 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t175416_ok : checkTreeNode 11 72 12 [4,1,0,3,0,8,6,10,7,2] [11] [] t175416 = true := by
  decide +kernel
def t175415 : CertTree := (.conflictDup 4 6 7 9)
theorem t175415_ok : checkTreeNode 11 72 12 [4,1,0,3,10,8,6,11,7,2] [] [] t175415 = true := by
  decide +kernel
def t175414 : CertTree := (.conflictDup 2 4 5 7)
theorem t175414_ok : checkTreeNode 11 72 12 [4,1,11,3,10,8,6,0,7,2] [] [] t175414 = true := by
  decide +kernel
def t175413 : CertTree := (.dual 8 [(1,p 0xa948388418420a2c518820c2)] [])
theorem t175413_ok : checkTreeNode 11 72 12 [4,1,0,3,10,8,6,0,7,2] [11] [] t175413 = true := by
  decide +kernel
def t175412 : CertTree := (.branch false t201912 [(2,t201913),(5,t201914)])
theorem t175412_ok : checkTreeNode 11 72 12 [4,1,0,3,8,0,6,10,7,2] [] [] t175412 = true := by
  dsimp only [t175412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201912_ok,t201913_ok,t201914_ok]
  decide +kernel
def t175411 : CertTree := (.branch false t201909 [(2,t201910),(7,t201911)])
theorem t175411_ok : checkTreeNode 11 72 12 [4,1,0,3,8,10,6,0,7,2] [] [] t175411 = true := by
  dsimp only [t175411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201909_ok,t201910_ok,t201911_ok]
  decide +kernel
def t175410 : CertTree := (.conflictDup 5 7 7 10)
theorem t175410_ok : checkTreeNode 11 72 12 [4,1,0,3,9,11,6,7,8,2] [] [] t175410 = true := by
  decide +kernel
def t175409 : CertTree := (.conflictDup 1 4 7 9)
theorem t175409_ok : checkTreeNode 11 72 12 [4,1,11,3,9,0,6,7,8,2] [] [] t175409 = true := by
  decide +kernel
def t175408 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t175408_ok : checkTreeNode 11 72 12 [4,1,0,3,9,0,6,7,8,2] [11] [] t175408 = true := by
  decide +kernel
def t175407 : CertTree := (.branch false t201907 [(2,t201908)])
theorem t175407_ok : checkTreeNode 11 72 12 [4,1,0,3,11,7,6,9,8,2] [] [] t175407 = true := by
  dsimp only [t175407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201907_ok,t201908_ok]
  decide +kernel
def t175406 : CertTree := (.conflictDup 0 4 7 10)
theorem t175406_ok : checkTreeNode 11 72 12 [4,1,11,3,0,7,6,9,8,2] [] [] t175406 = true := by
  decide +kernel
def t175405 : CertTree := (.dual 8 [(1,p 0x1e394834418820c2)] [])
theorem t175405_ok : checkTreeNode 11 72 12 [4,1,0,3,0,7,6,9,8,2] [11] [] t175405 = true := by
  decide +kernel
def t175404 : CertTree := (.conflictDup 3 6 7 9)
theorem t175404_ok : checkTreeNode 11 72 12 [4,1,0,3,9,7,6,11,8,2] [] [] t175404 = true := by
  decide +kernel
def t175403 : CertTree := (.conflictDup 0 3 4 6)
theorem t175403_ok : checkTreeNode 11 72 12 [4,1,11,3,9,7,6,0,8,2] [] [] t175403 = true := by
  decide +kernel
def t175402 : CertTree := (.dual 8 [(1,p 0xa948388418420a2c518820c2)] [])
theorem t175402_ok : checkTreeNode 11 72 12 [4,1,0,3,9,7,6,0,8,2] [11] [] t175402 = true := by
  decide +kernel
def t175401 : CertTree := (.branch false t201904 [(2,t201905),(5,t201906)])
theorem t175401_ok : checkTreeNode 11 72 12 [4,1,0,3,7,0,6,8,9,2] [] [] t175401 = true := by
  dsimp only [t175401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201904_ok,t201905_ok,t201906_ok]
  decide +kernel
def t175400 : CertTree := (.conflictDup 3 6 7 9)
theorem t175400_ok : checkTreeNode 11 72 12 [4,1,0,3,7,9,6,8,11,2] [] [] t175400 = true := by
  decide +kernel
def t175399 : CertTree := (.conflictDup 2 4 6 8)
theorem t175399_ok : checkTreeNode 11 72 12 [4,1,11,3,7,9,6,8,0,2] [] [] t175399 = true := by
  decide +kernel
def t175398 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175398_ok : checkTreeNode 11 72 12 [4,1,0,3,7,9,6,8,0,2] [11] [] t175398 = true := by
  decide +kernel
def t175397 : CertTree := (.branch false t201901 [(2,t201902),(7,t201903)])
theorem t175397_ok : checkTreeNode 11 72 12 [4,1,0,3,7,8,6,0,9,2] [] [] t175397 = true := by
  dsimp only [t175397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201901_ok,t201902_ok,t201903_ok]
  decide +kernel
def t175396 : CertTree := (.conflictDup 4 6 7 10)
theorem t175396_ok : checkTreeNode 11 72 12 [4,1,0,3,11,6,10,8,7,2] [] [] t175396 = true := by
  decide +kernel
def t175395 : CertTree := (.conflictDup 1 4 7 9)
theorem t175395_ok : checkTreeNode 11 72 12 [4,1,11,3,0,6,10,8,7,2] [] [] t175395 = true := by
  decide +kernel
def t175394 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t175394_ok : checkTreeNode 11 72 12 [4,1,0,3,0,6,10,8,7,2] [11] [] t175394 = true := by
  decide +kernel
def t175393 : CertTree := (.conflictDup 5 7 7 10)
theorem t175393_ok : checkTreeNode 11 72 12 [4,1,0,3,10,6,11,8,7,2] [] [] t175393 = true := by
  decide +kernel
def t175392 : CertTree := (.conflictDup 1 4 7 9)
theorem t175392_ok : checkTreeNode 11 72 12 [4,1,11,3,10,6,0,8,7,2] [] [] t175392 = true := by
  decide +kernel
def t175391 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t175391_ok : checkTreeNode 11 72 12 [4,1,0,3,10,6,0,8,7,2] [11] [] t175391 = true := by
  decide +kernel
def t175390 : CertTree := (.conflictDup 4 6 7 9)
theorem t175390_ok : checkTreeNode 11 72 12 [4,1,0,3,11,6,8,10,7,2] [] [] t175390 = true := by
  decide +kernel
def t175389 : CertTree := (.conflictDup 0 4 7 10)
theorem t175389_ok : checkTreeNode 11 72 12 [4,1,11,3,0,6,8,10,7,2] [] [] t175389 = true := by
  decide +kernel
def t175388 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t175388_ok : checkTreeNode 11 72 12 [4,1,0,3,0,6,8,10,7,2] [11] [] t175388 = true := by
  decide +kernel
def t175387 : CertTree := (.conflictDup 3 6 6 8)
theorem t175387_ok : checkTreeNode 11 72 12 [4,1,0,3,10,6,8,11,7,2] [] [] t175387 = true := by
  decide +kernel
def t175386 : CertTree := (.conflictDup 2 4 5 7)
theorem t175386_ok : checkTreeNode 11 72 12 [4,1,11,3,10,6,8,0,7,2] [] [] t175386 = true := by
  decide +kernel
def t175385 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t175385_ok : checkTreeNode 11 72 12 [4,1,0,3,10,6,8,0,7,2] [11] [] t175385 = true := by
  decide +kernel
def t175384 : CertTree := (.branch false t201898 [(2,t201899),(7,t201900)])
theorem t175384_ok : checkTreeNode 11 72 12 [4,1,0,3,8,6,10,0,7,2] [] [] t175384 = true := by
  dsimp only [t175384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201898_ok,t201899_ok,t201900_ok]
  decide +kernel
def t175383 : CertTree := (.conflictDup 4 6 7 9)
theorem t175383_ok : checkTreeNode 11 72 12 [4,1,0,3,11,6,7,9,8,2] [] [] t175383 = true := by
  decide +kernel
def t175382 : CertTree := (.conflictDup 0 4 7 10)
theorem t175382_ok : checkTreeNode 11 72 12 [4,1,11,3,0,6,7,9,8,2] [] [] t175382 = true := by
  decide +kernel
def t175381 : CertTree := (.dual 8 [(1,p 0x1e394834418820c2)] [])
theorem t175381_ok : checkTreeNode 11 72 12 [4,1,0,3,0,6,7,9,8,2] [11] [] t175381 = true := by
  decide +kernel
def t175380 : CertTree := (.conflictDup 3 6 6 8)
theorem t175380_ok : checkTreeNode 11 72 12 [4,1,0,3,9,6,7,11,8,2] [] [] t175380 = true := by
  decide +kernel
def t175379 : CertTree := (.conflictDup 1 4 4 6)
theorem t175379_ok : checkTreeNode 11 72 12 [4,1,11,3,9,6,7,0,8,2] [] [] t175379 = true := by
  decide +kernel
def t175378 : CertTree := (.dual 8 [(1,p 0xa948388418420a2c518820c2)] [])
theorem t175378_ok : checkTreeNode 11 72 12 [4,1,0,3,9,6,7,0,8,2] [11] [] t175378 = true := by
  decide +kernel
def t175377 : CertTree := (.branch false t201895 [(2,t201896),(6,t201897)])
theorem t175377_ok : checkTreeNode 11 72 12 [4,1,0,3,7,6,0,8,9,2] [] [] t175377 = true := by
  dsimp only [t175377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201895_ok,t201896_ok,t201897_ok]
  decide +kernel
def t175376 : CertTree := (.conflictDup 4 6 8 10)
theorem t175376_ok : checkTreeNode 11 72 12 [4,1,0,3,7,6,9,8,11,2] [] [] t175376 = true := by
  decide +kernel
def t175375 : CertTree := (.conflictDup 1 4 5 7)
theorem t175375_ok : checkTreeNode 11 72 12 [4,1,11,3,7,6,9,8,0,2] [] [] t175375 = true := by
  decide +kernel
def t175374 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175374_ok : checkTreeNode 11 72 12 [4,1,0,3,7,6,9,8,0,2] [11] [] t175374 = true := by
  decide +kernel
def t175373 : CertTree := (.branch false t201892 [(2,t201893),(7,t201894)])
theorem t175373_ok : checkTreeNode 11 72 12 [4,1,0,3,7,6,8,0,9,2] [] [] t175373 = true := by
  dsimp only [t175373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201892_ok,t201893_ok,t201894_ok]
  decide +kernel
def t175372 : CertTree := (.conflictDup 4 6 8 10)
theorem t175372_ok : checkTreeNode 11 72 12 [4,1,0,3,7,6,8,9,11,2] [] [] t175372 = true := by
  decide +kernel
def t175371 : CertTree := (.conflictDup 2 4 5 7)
theorem t175371_ok : checkTreeNode 11 72 12 [4,1,11,3,7,6,8,9,0,2] [] [] t175371 = true := by
  decide +kernel
def t175370 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175370_ok : checkTreeNode 11 72 12 [4,1,0,3,7,6,8,9,0,2] [11] [] t175370 = true := by
  decide +kernel
def t140855 : CertTree := (.branch false t175422 [(2,t175423),(4,t175424)])
theorem t140855_ok : checkTreeNode 11 72 11 [4,1,0,3,0,10,6,8,7,2] [] [] t140855 = true := by
  dsimp only [t140855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175422_ok,t175423_ok,t175424_ok]
  decide +kernel
def t140854 : CertTree := (.branch false t175419 [(2,t175420),(5,t175421)])
theorem t140854_ok : checkTreeNode 11 72 11 [4,1,0,3,10,0,6,8,7,2] [] [] t140854 = true := by
  dsimp only [t140854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175419_ok,t175420_ok,t175421_ok]
  decide +kernel
def t140853 : CertTree := (.conflictDup 0 3 7 9)
theorem t140853_ok : checkTreeNode 11 72 11 [4,1,10,3,0,0,6,8,7,2] [] [] t140853 = true := by
  decide +kernel
def t140852 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t140852_ok : checkTreeNode 11 72 11 [4,1,0,3,0,0,6,8,7,2] [10] [] t140852 = true := by
  decide +kernel
def t140851 : CertTree := (.branch false t175416 [(2,t175417),(4,t175418)])
theorem t140851_ok : checkTreeNode 11 72 11 [4,1,0,3,0,8,6,10,7,2] [] [] t140851 = true := by
  dsimp only [t140851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175416_ok,t175417_ok,t175418_ok]
  decide +kernel
def t140850 : CertTree := (.branch false t175413 [(2,t175414),(7,t175415)])
theorem t140850_ok : checkTreeNode 11 72 11 [4,1,0,3,10,8,6,0,7,2] [] [] t140850 = true := by
  dsimp only [t140850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175413_ok,t175414_ok,t175415_ok]
  decide +kernel
def t140849 : CertTree := (.conflictDup 1 4 5 7)
theorem t140849_ok : checkTreeNode 11 72 11 [4,1,10,3,0,8,6,0,7,2] [] [] t140849 = true := by
  decide +kernel
def t140848 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t140848_ok : checkTreeNode 11 72 11 [4,1,0,3,0,8,6,0,7,2] [10] [] t140848 = true := by
  decide +kernel
def t140847 : CertTree := (.advance 3 5 t175412)
theorem t140847_ok : checkTreeNode 11 72 11 [4,1,0,3,8,0,6,10,7,2] [] [] t140847 = true := by
  dsimp only [t140847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175412_ok]
  decide +kernel
def t140846 : CertTree := (.advance 3 5 t175411)
theorem t140846_ok : checkTreeNode 11 72 11 [4,1,0,3,8,10,6,0,7,2] [] [] t140846 = true := by
  dsimp only [t140846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175411_ok]
  decide +kernel
def t140845 : CertTree := (.conflictDup 1 3 3 5)
theorem t140845_ok : checkTreeNode 11 72 11 [4,1,10,3,8,0,6,0,7,2] [] [] t140845 = true := by
  decide +kernel
def t140844 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t140844_ok : checkTreeNode 11 72 11 [4,1,0,3,8,0,6,0,7,2] [10] [] t140844 = true := by
  decide +kernel
def t140843 : CertTree := (.branch false t175408 [(2,t175409),(5,t175410)])
theorem t140843_ok : checkTreeNode 11 72 11 [4,1,0,3,9,0,6,7,8,2] [] [] t140843 = true := by
  dsimp only [t140843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175408_ok,t175409_ok,t175410_ok]
  decide +kernel
def t140842 : CertTree := (.conflictDup 4 6 7 10)
theorem t140842_ok : checkTreeNode 11 72 11 [4,1,0,3,10,8,6,7,9,2] [] [] t140842 = true := by
  decide +kernel
def t140841 : CertTree := (.conflictDup 1 3 8 10)
theorem t140841_ok : checkTreeNode 11 72 11 [4,1,10,3,0,8,6,7,9,2] [] [] t140841 = true := by
  decide +kernel
def t140840 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t140840_ok : checkTreeNode 11 72 11 [4,1,0,3,0,8,6,7,9,2] [10] [] t140840 = true := by
  decide +kernel
def t140839 : CertTree := (.conflictDup 3 5 8 10)
theorem t140839_ok : checkTreeNode 11 72 11 [4,1,0,3,9,8,6,7,10,2] [] [] t140839 = true := by
  decide +kernel
def t140838 : CertTree := (.conflictDup 2 4 6 8)
theorem t140838_ok : checkTreeNode 11 72 11 [4,1,10,3,9,8,6,7,0,2] [] [] t140838 = true := by
  decide +kernel
def t140837 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140837_ok : checkTreeNode 11 72 11 [4,1,0,3,9,8,6,7,0,2] [10] [] t140837 = true := by
  decide +kernel
def t140836 : CertTree := (.conflictDup 4 6 7 9)
theorem t140836_ok : checkTreeNode 11 72 11 [4,1,0,3,8,9,6,7,10,2] [] [] t140836 = true := by
  decide +kernel
def t140835 : CertTree := (.conflictDup 2 4 6 8)
theorem t140835_ok : checkTreeNode 11 72 11 [4,1,10,3,8,9,6,7,0,2] [] [] t140835 = true := by
  decide +kernel
def t140834 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140834_ok : checkTreeNode 11 72 11 [4,1,0,3,8,9,6,7,0,2] [10] [] t140834 = true := by
  decide +kernel
def t140833 : CertTree := (.branch false t175405 [(2,t175406),(4,t175407)])
theorem t140833_ok : checkTreeNode 11 72 11 [4,1,0,3,0,7,6,9,8,2] [] [] t140833 = true := by
  dsimp only [t140833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175405_ok,t175406_ok,t175407_ok]
  decide +kernel
def t140832 : CertTree := (.branch false t175402 [(2,t175403),(7,t175404)])
theorem t140832_ok : checkTreeNode 11 72 11 [4,1,0,3,9,7,6,0,8,2] [] [] t140832 = true := by
  dsimp only [t140832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175402_ok,t175403_ok,t175404_ok]
  decide +kernel
def t140831 : CertTree := (.conflictDup 4 6 7 9)
theorem t140831_ok : checkTreeNode 11 72 11 [4,1,0,3,10,7,6,8,9,2] [] [] t140831 = true := by
  decide +kernel
def t140830 : CertTree := (.conflictDup 1 3 8 10)
theorem t140830_ok : checkTreeNode 11 72 11 [4,1,10,3,0,7,6,8,9,2] [] [] t140830 = true := by
  decide +kernel
def t140829 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t140829_ok : checkTreeNode 11 72 11 [4,1,0,3,0,7,6,8,9,2] [10] [] t140829 = true := by
  decide +kernel
def t140828 : CertTree := (.conflictDup 3 5 8 10)
theorem t140828_ok : checkTreeNode 11 72 11 [4,1,0,3,9,7,6,8,10,2] [] [] t140828 = true := by
  decide +kernel
def t140827 : CertTree := (.conflictDup 1 4 6 8)
theorem t140827_ok : checkTreeNode 11 72 11 [4,1,10,3,9,7,6,8,0,2] [] [] t140827 = true := by
  decide +kernel
def t140826 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140826_ok : checkTreeNode 11 72 11 [4,1,0,3,9,7,6,8,0,2] [10] [] t140826 = true := by
  decide +kernel
def t140825 : CertTree := (.advance 8 10 t175401)
theorem t140825_ok : checkTreeNode 11 72 11 [4,1,0,3,7,0,6,8,9,2] [] [] t140825 = true := by
  dsimp only [t140825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175401_ok]
  decide +kernel
def t140824 : CertTree := (.branch false t175398 [(2,t175399),(8,t175400)])
theorem t140824_ok : checkTreeNode 11 72 11 [4,1,0,3,7,9,6,8,0,2] [] [] t140824 = true := by
  dsimp only [t140824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175398_ok,t175399_ok,t175400_ok]
  decide +kernel
def t140823 : CertTree := (.advance 8 10 t175397)
theorem t140823_ok : checkTreeNode 11 72 11 [4,1,0,3,7,8,6,0,9,2] [] [] t140823 = true := by
  dsimp only [t140823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175397_ok]
  decide +kernel
def t140822 : CertTree := (.branch false t175394 [(2,t175395),(4,t175396)])
theorem t140822_ok : checkTreeNode 11 72 11 [4,1,0,3,0,6,10,8,7,2] [] [] t140822 = true := by
  dsimp only [t140822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175394_ok,t175395_ok,t175396_ok]
  decide +kernel
def t140821 : CertTree := (.branch false t175391 [(2,t175392),(6,t175393)])
theorem t140821_ok : checkTreeNode 11 72 11 [4,1,0,3,10,6,0,8,7,2] [] [] t140821 = true := by
  dsimp only [t140821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175391_ok,t175392_ok,t175393_ok]
  decide +kernel
def t140820 : CertTree := (.conflictDup 0 3 7 9)
theorem t140820_ok : checkTreeNode 11 72 11 [4,1,10,3,0,6,0,8,7,2] [] [] t140820 = true := by
  decide +kernel
def t140819 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t140819_ok : checkTreeNode 11 72 11 [4,1,0,3,0,6,0,8,7,2] [10] [] t140819 = true := by
  decide +kernel
def t140818 : CertTree := (.branch false t175388 [(2,t175389),(4,t175390)])
theorem t140818_ok : checkTreeNode 11 72 11 [4,1,0,3,0,6,8,10,7,2] [] [] t140818 = true := by
  dsimp only [t140818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175388_ok,t175389_ok,t175390_ok]
  decide +kernel
def t140817 : CertTree := (.branch false t175385 [(2,t175386),(7,t175387)])
theorem t140817_ok : checkTreeNode 11 72 11 [4,1,0,3,10,6,8,0,7,2] [] [] t140817 = true := by
  dsimp only [t140817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175385_ok,t175386_ok,t175387_ok]
  decide +kernel
def t140816 : CertTree := (.conflictDup 1 4 5 7)
theorem t140816_ok : checkTreeNode 11 72 11 [4,1,10,3,0,6,8,0,7,2] [] [] t140816 = true := by
  decide +kernel
def t140815 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t140815_ok : checkTreeNode 11 72 11 [4,1,0,3,0,6,8,0,7,2] [10] [] t140815 = true := by
  decide +kernel
def t140814 : CertTree := (.conflictDup 3 6 7 9)
theorem t140814_ok : checkTreeNode 11 72 11 [4,1,0,3,8,6,0,10,7,2] [] [] t140814 = true := by
  decide +kernel
def t140813 : CertTree := (.advance 3 5 t175384)
theorem t140813_ok : checkTreeNode 11 72 11 [4,1,0,3,8,6,10,0,7,2] [] [] t140813 = true := by
  dsimp only [t140813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175384_ok]
  decide +kernel
def t140812 : CertTree := (.conflictDup 1 4 4 6)
theorem t140812_ok : checkTreeNode 11 72 11 [4,1,10,3,8,6,0,0,7,2] [] [] t140812 = true := by
  decide +kernel
def t140811 : CertTree := (.dual 5 [(1,p 0xaa239cc24418818c2),(1,p 0x2239ce)] [])
theorem t140811_ok : checkTreeNode 11 72 11 [4,1,0,3,8,6,0,0,7,2] [10] [] t140811 = true := by
  decide +kernel
def t140810 : CertTree := (.conflictDup 4 6 7 9)
theorem t140810_ok : checkTreeNode 11 72 11 [4,1,0,3,10,6,8,7,9,2] [] [] t140810 = true := by
  decide +kernel
def t140809 : CertTree := (.conflictDup 1 3 8 10)
theorem t140809_ok : checkTreeNode 11 72 11 [4,1,10,3,0,6,8,7,9,2] [] [] t140809 = true := by
  decide +kernel
def t140808 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t140808_ok : checkTreeNode 11 72 11 [4,1,0,3,0,6,8,7,9,2] [10] [] t140808 = true := by
  decide +kernel
def t140807 : CertTree := (.conflictDup 3 6 7 9)
theorem t140807_ok : checkTreeNode 11 72 11 [4,1,0,3,8,6,9,7,10,2] [] [] t140807 = true := by
  decide +kernel
def t140806 : CertTree := (.conflictDup 1 5 5 8)
theorem t140806_ok : checkTreeNode 11 72 11 [4,1,10,3,8,6,9,7,0,2] [] [] t140806 = true := by
  decide +kernel
def t140805 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140805_ok : checkTreeNode 11 72 11 [4,1,0,3,8,6,9,7,0,2] [10] [] t140805 = true := by
  decide +kernel
def t140804 : CertTree := (.branch false t175381 [(2,t175382),(4,t175383)])
theorem t140804_ok : checkTreeNode 11 72 11 [4,1,0,3,0,6,7,9,8,2] [] [] t140804 = true := by
  dsimp only [t140804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175381_ok,t175382_ok,t175383_ok]
  decide +kernel
def t140803 : CertTree := (.branch false t175378 [(2,t175379),(7,t175380)])
theorem t140803_ok : checkTreeNode 11 72 11 [4,1,0,3,9,6,7,0,8,2] [] [] t140803 = true := by
  dsimp only [t140803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175378_ok,t175379_ok,t175380_ok]
  decide +kernel
def t140802 : CertTree := (.conflictDup 3 6 7 10)
theorem t140802_ok : checkTreeNode 11 72 11 [4,1,0,3,10,6,7,8,9,2] [] [] t140802 = true := by
  decide +kernel
def t140801 : CertTree := (.conflictDup 1 3 8 10)
theorem t140801_ok : checkTreeNode 11 72 11 [4,1,10,3,0,6,7,8,9,2] [] [] t140801 = true := by
  decide +kernel
def t140800 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t140800_ok : checkTreeNode 11 72 11 [4,1,0,3,0,6,7,8,9,2] [10] [] t140800 = true := by
  decide +kernel
def t140799 : CertTree := (.conflictDup 4 7 7 10)
theorem t140799_ok : checkTreeNode 11 72 11 [4,1,0,3,8,6,7,9,10,2] [] [] t140799 = true := by
  decide +kernel
def t140798 : CertTree := (.conflictDup 1 5 5 8)
theorem t140798_ok : checkTreeNode 11 72 11 [4,1,10,3,8,6,7,9,0,2] [] [] t140798 = true := by
  decide +kernel
def t140797 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140797_ok : checkTreeNode 11 72 11 [4,1,0,3,8,6,7,9,0,2] [10] [] t140797 = true := by
  decide +kernel
def t140796 : CertTree := (.advance 8 10 t175377)
theorem t140796_ok : checkTreeNode 11 72 11 [4,1,0,3,7,6,0,8,9,2] [] [] t140796 = true := by
  dsimp only [t140796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175377_ok]
  decide +kernel
def t140795 : CertTree := (.branch false t175374 [(2,t175375),(8,t175376)])
theorem t140795_ok : checkTreeNode 11 72 11 [4,1,0,3,7,6,9,8,0,2] [] [] t140795 = true := by
  dsimp only [t140795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175374_ok,t175375_ok,t175376_ok]
  decide +kernel
def t140794 : CertTree := (.advance 8 10 t175373)
theorem t140794_ok : checkTreeNode 11 72 11 [4,1,0,3,7,6,8,0,9,2] [] [] t140794 = true := by
  dsimp only [t140794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175373_ok]
  decide +kernel
def t140793 : CertTree := (.branch false t175370 [(2,t175371),(8,t175372)])
theorem t140793_ok : checkTreeNode 11 72 11 [4,1,0,3,7,6,8,9,0,2] [] [] t140793 = true := by
  dsimp only [t140793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175370_ok,t175371_ok,t175372_ok]
  decide +kernel
def t101523 : CertTree := (.branch false t140852 [(2,t140853),(4,t140854),(5,t140855)])
theorem t101523_ok : checkTreeNode 11 72 10 [4,1,0,3,0,0,6,8,7,2] [] [] t101523 = true := by
  dsimp only [t101523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140852_ok,t140853_ok,t140854_ok,t140855_ok]
  decide +kernel
def t101522 : CertTree := (.branch false t140848 [(2,t140849),(4,t140850),(7,t140851)])
theorem t101522_ok : checkTreeNode 11 72 10 [4,1,0,3,0,8,6,0,7,2] [] [] t101522 = true := by
  dsimp only [t101522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140848_ok,t140849_ok,t140850_ok,t140851_ok]
  decide +kernel
def t101521 : CertTree := (.branch false t140844 [(2,t140845),(5,t140846),(7,t140847)])
theorem t101521_ok : checkTreeNode 11 72 10 [4,1,0,3,8,0,6,0,7,2] [] [] t101521 = true := by
  dsimp only [t101521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140844_ok,t140845_ok,t140846_ok,t140847_ok]
  decide +kernel
def t101520 : CertTree := (.conflictDup 5 7 7 9)
theorem t101520_ok : checkTreeNode 11 72 10 [4,1,0,3,0,9,6,7,8,2] [] [] t101520 = true := by
  decide +kernel
def t101519 : CertTree := (.advance 8 10 t140843)
theorem t101519_ok : checkTreeNode 11 72 10 [4,1,0,3,9,0,6,7,8,2] [] [] t101519 = true := by
  dsimp only [t101519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140843_ok]
  decide +kernel
def t101518 : CertTree := (.conflictDup 1 3 8 10)
theorem t101518_ok : checkTreeNode 11 72 10 [4,1,9,3,0,0,6,7,8,2] [] [] t101518 = true := by
  decide +kernel
def t101517 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t101517_ok : checkTreeNode 11 72 10 [4,1,0,3,0,0,6,7,8,2] [9] [] t101517 = true := by
  decide +kernel
def t101516 : CertTree := (.branch false t140840 [(2,t140841),(4,t140842)])
theorem t101516_ok : checkTreeNode 11 72 10 [4,1,0,3,0,8,6,7,9,2] [] [] t101516 = true := by
  dsimp only [t101516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140840_ok,t140841_ok,t140842_ok]
  decide +kernel
def t101515 : CertTree := (.branch false t140837 [(2,t140838),(8,t140839)])
theorem t101515_ok : checkTreeNode 11 72 10 [4,1,0,3,9,8,6,7,0,2] [] [] t101515 = true := by
  dsimp only [t101515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140837_ok,t140838_ok,t140839_ok]
  decide +kernel
def t101514 : CertTree := (.conflictDup 1 4 6 8)
theorem t101514_ok : checkTreeNode 11 72 10 [4,1,9,3,0,8,6,7,0,2] [] [] t101514 = true := by
  decide +kernel
def t101513 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101513_ok : checkTreeNode 11 72 10 [4,1,0,3,0,8,6,7,0,2] [9] [] t101513 = true := by
  decide +kernel
def t101512 : CertTree := (.conflictDup 3 5 8 10)
theorem t101512_ok : checkTreeNode 11 72 10 [4,1,0,3,8,0,6,7,9,2] [] [] t101512 = true := by
  decide +kernel
def t101511 : CertTree := (.branch false t140834 [(2,t140835),(8,t140836)])
theorem t101511_ok : checkTreeNode 11 72 10 [4,1,0,3,8,9,6,7,0,2] [] [] t101511 = true := by
  dsimp only [t101511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140834_ok,t140835_ok,t140836_ok]
  decide +kernel
def t101510 : CertTree := (.conflictDup 1 4 6 8)
theorem t101510_ok : checkTreeNode 11 72 10 [4,1,9,3,8,0,6,7,0,2] [] [] t101510 = true := by
  decide +kernel
def t101509 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101509_ok : checkTreeNode 11 72 10 [4,1,0,3,8,0,6,7,0,2] [9] [] t101509 = true := by
  decide +kernel
def t101508 : CertTree := (.advance 8 10 t140833)
theorem t101508_ok : checkTreeNode 11 72 10 [4,1,0,3,0,7,6,9,8,2] [] [] t101508 = true := by
  dsimp only [t101508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140833_ok]
  decide +kernel
def t101507 : CertTree := (.advance 8 10 t140832)
theorem t101507_ok : checkTreeNode 11 72 10 [4,1,0,3,9,7,6,0,8,2] [] [] t101507 = true := by
  dsimp only [t101507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140832_ok]
  decide +kernel
def t101506 : CertTree := (.conflictDup 1 3 8 10)
theorem t101506_ok : checkTreeNode 11 72 10 [4,1,9,3,0,7,6,0,8,2] [] [] t101506 = true := by
  decide +kernel
def t101505 : CertTree := (.dual 10002 [(196,p 0x2a520e29062641483c718838c2),(588,p 0x2a520e25061e394824418820c2),(589,p 0x264a0e21061e314824418820c2)] [])
theorem t101505_ok : checkTreeNode 11 72 10 [4,1,0,3,0,7,6,0,8,2] [9] [] t101505 = true := by
  decide +kernel
def t101504 : CertTree := (.branch false t140829 [(2,t140830),(4,t140831)])
theorem t101504_ok : checkTreeNode 11 72 10 [4,1,0,3,0,7,6,8,9,2] [] [] t101504 = true := by
  dsimp only [t101504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140829_ok,t140830_ok,t140831_ok]
  decide +kernel
def t101503 : CertTree := (.branch false t140826 [(2,t140827),(8,t140828)])
theorem t101503_ok : checkTreeNode 11 72 10 [4,1,0,3,9,7,6,8,0,2] [] [] t101503 = true := by
  dsimp only [t101503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140826_ok,t140827_ok,t140828_ok]
  decide +kernel
def t101502 : CertTree := (.conflictDup 0 3 6 8)
theorem t101502_ok : checkTreeNode 11 72 10 [4,1,9,3,0,7,6,8,0,2] [] [] t101502 = true := by
  decide +kernel
def t101501 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101501_ok : checkTreeNode 11 72 10 [4,1,0,3,0,7,6,8,0,2] [9] [] t101501 = true := by
  decide +kernel
def t101500 : CertTree := (.conflictDup 3 5 8 10)
theorem t101500_ok : checkTreeNode 11 72 10 [4,1,0,3,8,7,6,0,9,2] [] [] t101500 = true := by
  decide +kernel
def t101499 : CertTree := (.conflictDup 4 6 6 8)
theorem t101499_ok : checkTreeNode 11 72 10 [4,1,0,3,8,7,6,9,0,2] [] [] t101499 = true := by
  decide +kernel
def t101498 : CertTree := (.conflictDup 1 4 5 7)
theorem t101498_ok : checkTreeNode 11 72 10 [4,1,9,3,8,7,6,0,0,2] [] [] t101498 = true := by
  decide +kernel
def t101497 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t101497_ok : checkTreeNode 11 72 10 [4,1,0,3,8,7,6,0,0,2] [9] [] t101497 = true := by
  decide +kernel
def t101496 : CertTree := (.advance 3 5 t140825)
theorem t101496_ok : checkTreeNode 11 72 10 [4,1,0,3,7,0,6,8,9,2] [] [] t101496 = true := by
  dsimp only [t101496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140825_ok]
  decide +kernel
def t101495 : CertTree := (.advance 3 5 t140824)
theorem t101495_ok : checkTreeNode 11 72 10 [4,1,0,3,7,9,6,8,0,2] [] [] t101495 = true := by
  dsimp only [t101495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140824_ok]
  decide +kernel
def t101494 : CertTree := (.conflictDup 0 3 6 8)
theorem t101494_ok : checkTreeNode 11 72 10 [4,1,9,3,7,0,6,8,0,2] [] [] t101494 = true := by
  decide +kernel
def t101493 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101493_ok : checkTreeNode 11 72 10 [4,1,0,3,7,0,6,8,0,2] [9] [] t101493 = true := by
  decide +kernel
def t101492 : CertTree := (.advance 3 5 t140823)
theorem t101492_ok : checkTreeNode 11 72 10 [4,1,0,3,7,8,6,0,9,2] [] [] t101492 = true := by
  dsimp only [t101492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140823_ok]
  decide +kernel
def t101491 : CertTree := (.conflictDup 4 6 6 8)
theorem t101491_ok : checkTreeNode 11 72 10 [4,1,0,3,7,8,6,9,0,2] [] [] t101491 = true := by
  decide +kernel
def t101490 : CertTree := (.conflictDup 0 3 5 7)
theorem t101490_ok : checkTreeNode 11 72 10 [4,1,9,3,7,8,6,0,0,2] [] [] t101490 = true := by
  decide +kernel
def t101489 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t101489_ok : checkTreeNode 11 72 10 [4,1,0,3,7,8,6,0,0,2] [9] [] t101489 = true := by
  decide +kernel
def t101488 : CertTree := (.branch false t140819 [(2,t140820),(4,t140821),(6,t140822)])
theorem t101488_ok : checkTreeNode 11 72 10 [4,1,0,3,0,6,0,8,7,2] [] [] t101488 = true := by
  dsimp only [t101488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140819_ok,t140820_ok,t140821_ok,t140822_ok]
  decide +kernel
def t101487 : CertTree := (.branch false t140815 [(2,t140816),(4,t140817),(7,t140818)])
theorem t101487_ok : checkTreeNode 11 72 10 [4,1,0,3,0,6,8,0,7,2] [] [] t101487 = true := by
  dsimp only [t101487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140815_ok,t140816_ok,t140817_ok,t140818_ok]
  decide +kernel
def t101486 : CertTree := (.branch false t140811 [(2,t140812),(6,t140813),(7,t140814)])
theorem t101486_ok : checkTreeNode 11 72 10 [4,1,0,3,8,6,0,0,7,2] [] [] t101486 = true := by
  dsimp only [t101486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140811_ok,t140812_ok,t140813_ok,t140814_ok]
  decide +kernel
def t101485 : CertTree := (.conflictDup 5 7 7 9)
theorem t101485_ok : checkTreeNode 11 72 10 [4,1,0,3,0,6,9,7,8,2] [] [] t101485 = true := by
  decide +kernel
def t101484 : CertTree := (.conflictDup 4 6 7 9)
theorem t101484_ok : checkTreeNode 11 72 10 [4,1,0,3,9,6,0,7,8,2] [] [] t101484 = true := by
  decide +kernel
def t101483 : CertTree := (.conflictDup 1 3 8 10)
theorem t101483_ok : checkTreeNode 11 72 10 [4,1,9,3,0,6,0,7,8,2] [] [] t101483 = true := by
  decide +kernel
def t101482 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t101482_ok : checkTreeNode 11 72 10 [4,1,0,3,0,6,0,7,8,2] [9] [] t101482 = true := by
  decide +kernel
def t101481 : CertTree := (.branch false t140808 [(2,t140809),(4,t140810)])
theorem t101481_ok : checkTreeNode 11 72 10 [4,1,0,3,0,6,8,7,9,2] [] [] t101481 = true := by
  dsimp only [t101481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140808_ok,t140809_ok,t140810_ok]
  decide +kernel
def t101480 : CertTree := (.conflictDup 4 6 6 8)
theorem t101480_ok : checkTreeNode 11 72 10 [4,1,0,3,9,6,8,7,0,2] [] [] t101480 = true := by
  decide +kernel
def t101479 : CertTree := (.conflictDup 0 3 5 7)
theorem t101479_ok : checkTreeNode 11 72 10 [4,1,9,3,0,6,8,7,0,2] [] [] t101479 = true := by
  decide +kernel
def t101478 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101478_ok : checkTreeNode 11 72 10 [4,1,0,3,0,6,8,7,0,2] [9] [] t101478 = true := by
  decide +kernel
def t101477 : CertTree := (.conflictDup 3 5 8 10)
theorem t101477_ok : checkTreeNode 11 72 10 [4,1,0,3,8,6,0,7,9,2] [] [] t101477 = true := by
  decide +kernel
def t101476 : CertTree := (.branch false t140805 [(2,t140806),(8,t140807)])
theorem t101476_ok : checkTreeNode 11 72 10 [4,1,0,3,8,6,9,7,0,2] [] [] t101476 = true := by
  dsimp only [t101476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140805_ok,t140806_ok,t140807_ok]
  decide +kernel
def t101475 : CertTree := (.conflictDup 0 3 4 6)
theorem t101475_ok : checkTreeNode 11 72 10 [4,1,9,3,8,6,0,7,0,2] [] [] t101475 = true := by
  decide +kernel
def t101474 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t101474_ok : checkTreeNode 11 72 10 [4,1,0,3,8,6,0,7,0,2] [9] [] t101474 = true := by
  decide +kernel
def t101473 : CertTree := (.advance 8 10 t140804)
theorem t101473_ok : checkTreeNode 11 72 10 [4,1,0,3,0,6,7,9,8,2] [] [] t101473 = true := by
  dsimp only [t101473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140804_ok]
  decide +kernel
def t101472 : CertTree := (.advance 8 10 t140803)
theorem t101472_ok : checkTreeNode 11 72 10 [4,1,0,3,9,6,7,0,8,2] [] [] t101472 = true := by
  dsimp only [t101472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140803_ok]
  decide +kernel
def t101471 : CertTree := (.conflictDup 1 3 8 10)
theorem t101471_ok : checkTreeNode 11 72 10 [4,1,9,3,0,6,7,0,8,2] [] [] t101471 = true := by
  decide +kernel
def t101470 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t101470_ok : checkTreeNode 11 72 10 [4,1,0,3,0,6,7,0,8,2] [9] [] t101470 = true := by
  decide +kernel
def t101469 : CertTree := (.branch false t140800 [(2,t140801),(4,t140802)])
theorem t101469_ok : checkTreeNode 11 72 10 [4,1,0,3,0,6,7,8,9,2] [] [] t101469 = true := by
  dsimp only [t101469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140800_ok,t140801_ok,t140802_ok]
  decide +kernel
def t101468 : CertTree := (.conflictDup 4 6 6 8)
theorem t101468_ok : checkTreeNode 11 72 10 [4,1,0,3,9,6,7,8,0,2] [] [] t101468 = true := by
  decide +kernel
def t101467 : CertTree := (.conflictDup 1 4 5 7)
theorem t101467_ok : checkTreeNode 11 72 10 [4,1,9,3,0,6,7,8,0,2] [] [] t101467 = true := by
  decide +kernel
def t101466 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101466_ok : checkTreeNode 11 72 10 [4,1,0,3,0,6,7,8,0,2] [9] [] t101466 = true := by
  decide +kernel
def t101465 : CertTree := (.conflictDup 3 5 8 10)
theorem t101465_ok : checkTreeNode 11 72 10 [4,1,0,3,8,6,7,0,9,2] [] [] t101465 = true := by
  decide +kernel
def t101464 : CertTree := (.branch false t140797 [(2,t140798),(8,t140799)])
theorem t101464_ok : checkTreeNode 11 72 10 [4,1,0,3,8,6,7,9,0,2] [] [] t101464 = true := by
  dsimp only [t101464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140797_ok,t140798_ok,t140799_ok]
  decide +kernel
def t101463 : CertTree := (.conflictDup 1 4 5 7)
theorem t101463_ok : checkTreeNode 11 72 10 [4,1,9,3,8,6,7,0,0,2] [] [] t101463 = true := by
  decide +kernel
def t101462 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t101462_ok : checkTreeNode 11 72 10 [4,1,0,3,8,6,7,0,0,2] [9] [] t101462 = true := by
  decide +kernel
def t101461 : CertTree := (.advance 3 5 t140796)
theorem t101461_ok : checkTreeNode 11 72 10 [4,1,0,3,7,6,0,8,9,2] [] [] t101461 = true := by
  dsimp only [t101461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140796_ok]
  decide +kernel
def t101460 : CertTree := (.advance 3 5 t140795)
theorem t101460_ok : checkTreeNode 11 72 10 [4,1,0,3,7,6,9,8,0,2] [] [] t101460 = true := by
  dsimp only [t101460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140795_ok]
  decide +kernel
def t101459 : CertTree := (.conflictDup 1 4 4 6)
theorem t101459_ok : checkTreeNode 11 72 10 [4,1,9,3,7,6,0,8,0,2] [] [] t101459 = true := by
  decide +kernel
def t101458 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t101458_ok : checkTreeNode 11 72 10 [4,1,0,3,7,6,0,8,0,2] [9] [] t101458 = true := by
  decide +kernel
def t101457 : CertTree := (.advance 3 5 t140794)
theorem t101457_ok : checkTreeNode 11 72 10 [4,1,0,3,7,6,8,0,9,2] [] [] t101457 = true := by
  dsimp only [t101457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140794_ok]
  decide +kernel
def t101456 : CertTree := (.advance 3 5 t140793)
theorem t101456_ok : checkTreeNode 11 72 10 [4,1,0,3,7,6,8,9,0,2] [] [] t101456 = true := by
  dsimp only [t101456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140793_ok]
  decide +kernel
def t101455 : CertTree := (.conflictDup 0 3 5 7)
theorem t101455_ok : checkTreeNode 11 72 10 [4,1,9,3,7,6,8,0,0,2] [] [] t101455 = true := by
  decide +kernel
def t101454 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t101454_ok : checkTreeNode 11 72 10 [4,1,0,3,7,6,8,0,0,2] [9] [] t101454 = true := by
  decide +kernel
def t62638 : CertTree := (.advance 8 10 t101523)
theorem t62638_ok : checkTreeNode 11 72 9 [4,1,0,3,0,0,6,8,7,2] [] [] t62638 = true := by
  dsimp only [t62638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101523_ok]
  decide +kernel
def t62637 : CertTree := (.advance 8 10 t101522)
theorem t62637_ok : checkTreeNode 11 72 9 [4,1,0,3,0,8,6,0,7,2] [] [] t62637 = true := by
  dsimp only [t62637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101522_ok]
  decide +kernel
def t62636 : CertTree := (.advance 8 10 t101521)
theorem t62636_ok : checkTreeNode 11 72 9 [4,1,0,3,8,0,6,0,7,2] [] [] t62636 = true := by
  dsimp only [t62636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101521_ok]
  decide +kernel
def t62635 : CertTree := (.conflictDup 1 3 8 10)
theorem t62635_ok : checkTreeNode 11 72 9 [4,1,8,3,0,0,6,0,7,2] [] [] t62635 = true := by
  decide +kernel
def t62634 : CertTree := (.dual 5 [(1,p 0x54841c79a294824418818c2),(1,p 0x21081a294a),(1,p 0x1a294a)] [])
theorem t62634_ok : checkTreeNode 11 72 9 [4,1,0,3,0,0,6,0,7,2] [8] [] t62634 = true := by
  decide +kernel
def t62633 : CertTree := (.branch false t101517 [(2,t101518),(4,t101519),(5,t101520)])
theorem t62633_ok : checkTreeNode 11 72 9 [4,1,0,3,0,0,6,7,8,2] [] [] t62633 = true := by
  dsimp only [t62633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101517_ok,t101518_ok,t101519_ok,t101520_ok]
  decide +kernel
def t62632 : CertTree := (.branch false t101513 [(2,t101514),(4,t101515),(8,t101516)])
theorem t62632_ok : checkTreeNode 11 72 9 [4,1,0,3,0,8,6,7,0,2] [] [] t62632 = true := by
  dsimp only [t62632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101513_ok,t101514_ok,t101515_ok,t101516_ok]
  decide +kernel
def t62631 : CertTree := (.branch false t101509 [(2,t101510),(5,t101511),(8,t101512)])
theorem t62631_ok : checkTreeNode 11 72 9 [4,1,0,3,8,0,6,7,0,2] [] [] t62631 = true := by
  dsimp only [t62631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101509_ok,t101510_ok,t101511_ok,t101512_ok]
  decide +kernel
def t62630 : CertTree := (.conflictDup 0 3 6 8)
theorem t62630_ok : checkTreeNode 11 72 9 [4,1,8,3,0,0,6,7,0,2] [] [] t62630 = true := by
  decide +kernel
def t62629 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t62629_ok : checkTreeNode 11 72 9 [4,1,0,3,0,0,6,7,0,2] [8] [] t62629 = true := by
  decide +kernel
def t62628 : CertTree := (.branch false t101505 [(2,t101506),(4,t101507),(7,t101508)])
theorem t62628_ok : checkTreeNode 11 72 9 [4,1,0,3,0,7,6,0,8,2] [] [] t62628 = true := by
  dsimp only [t62628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101505_ok,t101506_ok,t101507_ok,t101508_ok]
  decide +kernel
def t62627 : CertTree := (.branch false t101501 [(2,t101502),(4,t101503),(8,t101504)])
theorem t62627_ok : checkTreeNode 11 72 9 [4,1,0,3,0,7,6,8,0,2] [] [] t62627 = true := by
  dsimp only [t62627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101501_ok,t101502_ok,t101503_ok,t101504_ok]
  decide +kernel
def t62626 : CertTree := (.branch false t101497 [(2,t101498),(7,t101499),(8,t101500)])
theorem t62626_ok : checkTreeNode 11 72 9 [4,1,0,3,8,7,6,0,0,2] [] [] t62626 = true := by
  dsimp only [t62626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101497_ok,t101498_ok,t101499_ok,t101500_ok]
  decide +kernel
def t62625 : CertTree := (.conflictDup 0 3 5 7)
theorem t62625_ok : checkTreeNode 11 72 9 [4,1,8,3,0,7,6,0,0,2] [] [] t62625 = true := by
  decide +kernel
def t62624 : CertTree := (.dual 10001 [(263,p 0xaaa520e29062239483c718828c2),(1053,p 0xaaa4a0e25061e394824418820c2),(131,p 0x25290e18c4)] [])
theorem t62624_ok : checkTreeNode 11 72 9 [4,1,0,3,0,7,6,0,0,2] [8] [] t62624 = true := by
  decide +kernel
def t62623 : CertTree := (.conflictDup 3 5 8 10)
theorem t62623_ok : checkTreeNode 11 72 9 [4,1,0,3,7,0,6,0,8,2] [] [] t62623 = true := by
  decide +kernel
def t62622 : CertTree := (.branch false t101493 [(2,t101494),(5,t101495),(8,t101496)])
theorem t62622_ok : checkTreeNode 11 72 9 [4,1,0,3,7,0,6,8,0,2] [] [] t62622 = true := by
  dsimp only [t62622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101493_ok,t101494_ok,t101495_ok,t101496_ok]
  decide +kernel
def t62621 : CertTree := (.branch false t101489 [(2,t101490),(7,t101491),(8,t101492)])
theorem t62621_ok : checkTreeNode 11 72 9 [4,1,0,3,7,8,6,0,0,2] [] [] t62621 = true := by
  dsimp only [t62621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101489_ok,t101490_ok,t101491_ok,t101492_ok]
  decide +kernel
def t62620 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t62620_ok : checkTreeNode 11 72 9 [4,1,8,3,7,0,6,0,0,2] [] [] t62620 = true := by
  decide +kernel
def t62619 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t62619_ok : checkTreeNode 11 72 9 [4,1,0,3,7,0,6,0,0,2] [8] [] t62619 = true := by
  decide +kernel
def t62618 : CertTree := (.advance 8 10 t101488)
theorem t62618_ok : checkTreeNode 11 72 9 [4,1,0,3,0,6,0,8,7,2] [] [] t62618 = true := by
  dsimp only [t62618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101488_ok]
  decide +kernel
def t62617 : CertTree := (.advance 8 10 t101487)
theorem t62617_ok : checkTreeNode 11 72 9 [4,1,0,3,0,6,8,0,7,2] [] [] t62617 = true := by
  dsimp only [t62617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101487_ok]
  decide +kernel
def t62616 : CertTree := (.advance 8 10 t101486)
theorem t62616_ok : checkTreeNode 11 72 9 [4,1,0,3,8,6,0,0,7,2] [] [] t62616 = true := by
  dsimp only [t62616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101486_ok]
  decide +kernel
def t62615 : CertTree := (.conflictDup 1 3 8 10)
theorem t62615_ok : checkTreeNode 11 72 9 [4,1,8,3,0,6,0,0,7,2] [] [] t62615 = true := by
  decide +kernel
def t62614 : CertTree := (.dual 5 [(1,p 0x5511ce61a294824418818c2),(1,p 0x44739c294a),(1,p 0x739c294a)] [])
theorem t62614_ok : checkTreeNode 11 72 9 [4,1,0,3,0,6,0,0,7,2] [8] [] t62614 = true := by
  decide +kernel
def t62613 : CertTree := (.branch false t101482 [(2,t101483),(4,t101484),(6,t101485)])
theorem t62613_ok : checkTreeNode 11 72 9 [4,1,0,3,0,6,0,7,8,2] [] [] t62613 = true := by
  dsimp only [t62613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101482_ok,t101483_ok,t101484_ok,t101485_ok]
  decide +kernel
def t62612 : CertTree := (.branch false t101478 [(2,t101479),(4,t101480),(8,t101481)])
theorem t62612_ok : checkTreeNode 11 72 9 [4,1,0,3,0,6,8,7,0,2] [] [] t62612 = true := by
  dsimp only [t62612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101478_ok,t101479_ok,t101480_ok,t101481_ok]
  decide +kernel
def t62611 : CertTree := (.branch false t101474 [(2,t101475),(6,t101476),(8,t101477)])
theorem t62611_ok : checkTreeNode 11 72 9 [4,1,0,3,8,6,0,7,0,2] [] [] t62611 = true := by
  dsimp only [t62611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101474_ok,t101475_ok,t101476_ok,t101477_ok]
  decide +kernel
def t62610 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t62610_ok : checkTreeNode 11 72 9 [4,1,8,3,0,6,0,7,0,2] [] [] t62610 = true := by
  decide +kernel
def t62609 : CertTree := (.dual 11 [(1,p 0xa94941520e61e314824418820c2),(1,p 0xa94941120e61a314824418818c2),(1,p 0x94a4294a)] [])
theorem t62609_ok : checkTreeNode 11 72 9 [4,1,0,3,0,6,0,7,0,2] [8] [] t62609 = true := by
  decide +kernel
def t62608 : CertTree := (.branch false t101470 [(2,t101471),(4,t101472),(7,t101473)])
theorem t62608_ok : checkTreeNode 11 72 9 [4,1,0,3,0,6,7,0,8,2] [] [] t62608 = true := by
  dsimp only [t62608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101470_ok,t101471_ok,t101472_ok,t101473_ok]
  decide +kernel
def t62607 : CertTree := (.branch false t101466 [(2,t101467),(4,t101468),(8,t101469)])
theorem t62607_ok : checkTreeNode 11 72 9 [4,1,0,3,0,6,7,8,0,2] [] [] t62607 = true := by
  dsimp only [t62607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101466_ok,t101467_ok,t101468_ok,t101469_ok]
  decide +kernel
def t62606 : CertTree := (.branch false t101462 [(2,t101463),(7,t101464),(8,t101465)])
theorem t62606_ok : checkTreeNode 11 72 9 [4,1,0,3,8,6,7,0,0,2] [] [] t62606 = true := by
  dsimp only [t62606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101462_ok,t101463_ok,t101464_ok,t101465_ok]
  decide +kernel
def t62605 : CertTree := (.conflictDup 0 3 5 7)
theorem t62605_ok : checkTreeNode 11 72 9 [4,1,8,3,0,6,7,0,0,2] [] [] t62605 = true := by
  decide +kernel
def t62604 : CertTree := (.dual 10001 [(263,p 0xaaa520e29062239483c718828c2),(1053,p 0xaaa4a0e25061e394824418820c2),(131,p 0x25290e18c4)] [])
theorem t62604_ok : checkTreeNode 11 72 9 [4,1,0,3,0,6,7,0,0,2] [8] [] t62604 = true := by
  decide +kernel
def t62603 : CertTree := (.conflictDup 3 5 8 10)
theorem t62603_ok : checkTreeNode 11 72 9 [4,1,0,3,7,6,0,0,8,2] [] [] t62603 = true := by
  decide +kernel
def t62602 : CertTree := (.branch false t101458 [(2,t101459),(6,t101460),(8,t101461)])
theorem t62602_ok : checkTreeNode 11 72 9 [4,1,0,3,7,6,0,8,0,2] [] [] t62602 = true := by
  dsimp only [t62602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101458_ok,t101459_ok,t101460_ok,t101461_ok]
  decide +kernel
def t62601 : CertTree := (.branch false t101454 [(2,t101455),(7,t101456),(8,t101457)])
theorem t62601_ok : checkTreeNode 11 72 9 [4,1,0,3,7,6,8,0,0,2] [] [] t62601 = true := by
  dsimp only [t62601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101454_ok,t101455_ok,t101456_ok,t101457_ok]
  decide +kernel
def t62600 : CertTree := (.conflictDup 0 3 4 6)
theorem t62600_ok : checkTreeNode 11 72 9 [4,1,8,3,7,6,0,0,0,2] [] [] t62600 = true := by
  decide +kernel
def t62599 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t62599_ok : checkTreeNode 11 72 9 [4,1,0,3,7,6,0,0,0,2] [8] [] t62599 = true := by
  decide +kernel
def t31975 : CertTree := (.branch false t62634 [(2,t62635),(4,t62636),(5,t62637),(7,t62638)])
theorem t31975_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,6,0,7,2] [] [] t31975 = true := by
  dsimp only [t31975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62634_ok,t62635_ok,t62636_ok,t62637_ok,t62638_ok]
  decide +kernel
def t31974 : CertTree := (.branch false t62629 [(2,t62630),(4,t62631),(5,t62632),(8,t62633)])
theorem t31974_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,6,7,0,2] [] [] t31974 = true := by
  dsimp only [t31974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62629_ok,t62630_ok,t62631_ok,t62632_ok,t62633_ok]
  decide +kernel
def t31973 : CertTree := (.branch false t62624 [(2,t62625),(4,t62626),(7,t62627),(8,t62628)])
theorem t31973_ok : checkTreeNode 11 72 8 [4,1,0,3,0,7,6,0,0,2] [] [] t31973 = true := by
  dsimp only [t31973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62624_ok,t62625_ok,t62626_ok,t62627_ok,t62628_ok]
  decide +kernel
def t31972 : CertTree := (.branch false t62619 [(2,t62620),(5,t62621),(7,t62622),(8,t62623)])
theorem t31972_ok : checkTreeNode 11 72 8 [4,1,0,3,7,0,6,0,0,2] [] [] t31972 = true := by
  dsimp only [t31972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62619_ok,t62620_ok,t62621_ok,t62622_ok,t62623_ok]
  decide +kernel
def t31971 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t31971_ok : checkTreeNode 11 72 8 [4,1,7,3,0,0,6,0,0,2] [] [] t31971 = true := by
  decide +kernel
def t31970 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t31970_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,6,0,0,2] [7] [] t31970 = true := by
  decide +kernel
def t31969 : CertTree := (.branch false t62614 [(2,t62615),(4,t62616),(6,t62617),(7,t62618)])
theorem t31969_ok : checkTreeNode 11 72 8 [4,1,0,3,0,6,0,0,7,2] [] [] t31969 = true := by
  dsimp only [t31969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62614_ok,t62615_ok,t62616_ok,t62617_ok,t62618_ok]
  decide +kernel
def t31968 : CertTree := (.branch false t62609 [(2,t62610),(4,t62611),(6,t62612),(8,t62613)])
theorem t31968_ok : checkTreeNode 11 72 8 [4,1,0,3,0,6,0,7,0,2] [] [] t31968 = true := by
  dsimp only [t31968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62609_ok,t62610_ok,t62611_ok,t62612_ok,t62613_ok]
  decide +kernel
def t31967 : CertTree := (.branch false t62604 [(2,t62605),(4,t62606),(7,t62607),(8,t62608)])
theorem t31967_ok : checkTreeNode 11 72 8 [4,1,0,3,0,6,7,0,0,2] [] [] t31967 = true := by
  dsimp only [t31967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62604_ok,t62605_ok,t62606_ok,t62607_ok,t62608_ok]
  decide +kernel
def t31966 : CertTree := (.branch false t62599 [(2,t62600),(6,t62601),(7,t62602),(8,t62603)])
theorem t31966_ok : checkTreeNode 11 72 8 [4,1,0,3,7,6,0,0,0,2] [] [] t31966 = true := by
  dsimp only [t31966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62599_ok,t62600_ok,t62601_ok,t62602_ok,t62603_ok]
  decide +kernel
def t31965 : CertTree := (.dual 10001 [(588,p 0x1555320e61e3148),(588,p 0x1555120e61e3148),(589,p 0x155511ce61e3148),(1176,p 0x1544739c294a)] [])
theorem t31965_ok : checkTreeNode 11 72 8 [4,1,7,3,0,6,0,0,0,2] [] [] t31965 = true := by
  decide +kernel
def t31964 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t31964_ok : checkTreeNode 11 72 8 [4,1,0,3,0,6,0,0,0,2] [7] [] t31964 = true := by
  decide +kernel
def t13397 : CertTree := (.branch false t31970 [(2,t31971),(4,t31972),(5,t31973),(7,t31974),(8,t31975)])
theorem t13397_ok : checkTreeNode 11 72 7 [4,1,0,3,0,0,6,0,0,2] [] [] t13397 = true := by
  dsimp only [t13397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31970_ok,t31971_ok,t31972_ok,t31973_ok,t31974_ok,t31975_ok]
  decide +kernel
def t13396 : CertTree := (.branch false t31964 [(2,t31965),(4,t31966),(6,t31967),(7,t31968),(8,t31969)])
theorem t13396_ok : checkTreeNode 11 72 7 [4,1,0,3,0,6,0,0,0,2] [] [] t13396 = true := by
  dsimp only [t13396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31964_ok,t31965_ok,t31966_ok,t31967_ok,t31968_ok,t31969_ok]
  decide +kernel
end Pure11L72
