import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230255 : CertTree := (.conflictDup 2 5 7 10)
theorem t230255_ok : checkTreeNode 11 72 18 [2,10,15,1,8,5,6,17,3,4] [] [] t230255 = true := by
  decide +kernel
def t230254 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230254_ok : checkTreeNode 11 72 18 [2,10,15,1,8,5,6,0,3,4] [17] [] t230254 = true := by
  decide +kernel
def t230253 : CertTree := (.conflictDup 4 7 7 10)
theorem t230253_ok : checkTreeNode 11 72 18 [2,6,12,1,10,5,9,17,3,4] [] [] t230253 = true := by
  decide +kernel
def t230252 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230252_ok : checkTreeNode 11 72 18 [2,6,12,1,10,5,9,0,3,4] [17] [] t230252 = true := by
  decide +kernel
def t229650 : CertTree := (.conflictDup 2 4 7 10)
theorem t229650_ok : checkTreeNode 11 72 17 [2,6,16,1,11,9,5,10,3,4] [] [] t229650 = true := by
  decide +kernel
def t229649 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229649_ok : checkTreeNode 11 72 17 [2,6,0,1,11,9,5,10,3,4] [16] [] t229649 = true := by
  decide +kernel
def t229648 : CertTree := (.branch false t230254 [(7,t230255)])
theorem t229648_ok : checkTreeNode 11 72 17 [2,10,15,1,8,5,6,0,3,4] [] [] t229648 = true := by
  dsimp only [t229648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230254_ok,t230255_ok]
  decide +kernel
def t229647 : CertTree := (.branch false t230252 [(7,t230253)])
theorem t229647_ok : checkTreeNode 11 72 17 [2,6,12,1,10,5,9,0,3,4] [] [] t229647 = true := by
  dsimp only [t229647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230252_ok,t230253_ok]
  decide +kernel
def t229646 : CertTree := (.conflictDup 1 3 6 9)
theorem t229646_ok : checkTreeNode 11 72 17 [2,9,16,1,5,8,10,12,3,4] [] [] t229646 = true := by
  decide +kernel
def t229645 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t229645_ok : checkTreeNode 11 72 17 [2,9,0,1,5,8,10,12,3,4] [16] [] t229645 = true := by
  decide +kernel
def t228112 : CertTree := (.conflictDup 2 4 7 10)
theorem t228112_ok : checkTreeNode 11 72 16 [2,6,15,1,10,13,5,9,3,4] [] [] t228112 = true := by
  decide +kernel
def t228111 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t228111_ok : checkTreeNode 11 72 16 [2,6,0,1,10,13,5,9,3,4] [15] [] t228111 = true := by
  decide +kernel
def t228110 : CertTree := (.branch false t229649 [(2,t229650)])
theorem t228110_ok : checkTreeNode 11 72 16 [2,6,0,1,11,9,5,10,3,4] [] [] t228110 = true := by
  dsimp only [t228110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229649_ok,t229650_ok]
  decide +kernel
def t228109 : CertTree := (.conflictDup 3 6 7 10)
theorem t228109_ok : checkTreeNode 11 72 16 [2,6,10,1,12,9,5,15,3,4] [] [] t228109 = true := by
  decide +kernel
def t228108 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228108_ok : checkTreeNode 11 72 16 [2,6,10,1,12,9,5,0,3,4] [15] [] t228108 = true := by
  decide +kernel
def t228107 : CertTree := (.conflictDup 2 5 6 10)
theorem t228107_ok : checkTreeNode 11 72 16 [2,8,15,1,11,5,14,6,3,4] [] [] t228107 = true := by
  decide +kernel
def t228106 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t228106_ok : checkTreeNode 11 72 16 [2,8,0,1,11,5,14,6,3,4] [15] [] t228106 = true := by
  decide +kernel
def t228105 : CertTree := (.dual 13 [(1,p 0x3c618830c2)] [])
theorem t228105_ok : checkTreeNode 11 72 16 [2,10,0,1,8,5,6,15,3,4] [] [] t228105 = true := by
  decide +kernel
def t228104 : CertTree := (.advance 2 4 t229648)
theorem t228104_ok : checkTreeNode 11 72 16 [2,10,15,1,8,5,6,0,3,4] [] [] t228104 = true := by
  dsimp only [t228104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229648_ok]
  decide +kernel
def t228103 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t228103_ok : checkTreeNode 11 72 16 [2,10,0,1,8,5,6,0,3,4] [15] [] t228103 = true := by
  decide +kernel
def t228102 : CertTree := (.advance 3 6 t229647)
theorem t228102_ok : checkTreeNode 11 72 16 [2,6,12,1,10,5,9,0,3,4] [] [] t228102 = true := by
  dsimp only [t228102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229647_ok]
  decide +kernel
def t228101 : CertTree := (.branch false t229645 [(2,t229646)])
theorem t228101_ok : checkTreeNode 11 72 16 [2,9,0,1,5,8,10,12,3,4] [] [] t228101 = true := by
  dsimp only [t228101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229645_ok,t229646_ok]
  decide +kernel
def t225077 : CertTree := (.branch false t228111 [(2,t228112)])
theorem t225077_ok : checkTreeNode 11 72 15 [2,6,0,1,10,13,5,9,3,4] [] [] t225077 = true := by
  dsimp only [t225077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228111_ok,t228112_ok]
  decide +kernel
def t225076 : CertTree := (.advance 6 8 t228110)
theorem t225076_ok : checkTreeNode 11 72 15 [2,6,0,1,11,9,5,10,3,4] [] [] t225076 = true := by
  dsimp only [t225076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228110_ok]
  decide +kernel
def t225075 : CertTree := (.branch false t228108 [(7,t228109)])
theorem t225075_ok : checkTreeNode 11 72 15 [2,6,10,1,12,9,5,0,3,4] [] [] t225075 = true := by
  dsimp only [t225075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228108_ok,t228109_ok]
  decide +kernel
def t225074 : CertTree := (.branch false t228106 [(2,t228107)])
theorem t225074_ok : checkTreeNode 11 72 15 [2,8,0,1,11,5,14,6,3,4] [] [] t225074 = true := by
  dsimp only [t225074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228106_ok,t228107_ok]
  decide +kernel
def t225073 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t225073_ok : checkTreeNode 11 72 15 [2,8,14,1,11,5,0,6,3,4] [] [] t225073 = true := by
  decide +kernel
def t225072 : CertTree := (.dual 1 [(1,p 0x739c2106)] [])
theorem t225072_ok : checkTreeNode 11 72 15 [2,8,0,1,11,5,0,6,3,4] [14] [] t225072 = true := by
  decide +kernel
def t225071 : CertTree := (.conflictDup 1 4 6 8)
theorem t225071_ok : checkTreeNode 11 72 15 [2,8,11,1,0,5,14,6,3,4] [] [] t225071 = true := by
  decide +kernel
def t225070 : CertTree := (.conflictDup 1 3 4 6)
theorem t225070_ok : checkTreeNode 11 72 15 [2,8,11,1,14,5,0,6,3,4] [] [] t225070 = true := by
  decide +kernel
def t225069 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t225069_ok : checkTreeNode 11 72 15 [2,8,11,1,0,5,0,6,3,4] [14] [] t225069 = true := by
  decide +kernel
def t225068 : CertTree := (.branch false t228103 [(2,t228104),(7,t228105)])
theorem t225068_ok : checkTreeNode 11 72 15 [2,10,0,1,8,5,6,0,3,4] [] [] t225068 = true := by
  dsimp only [t225068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228103_ok,t228104_ok,t228105_ok]
  decide +kernel
def t225067 : CertTree := (.advance 4 6 t228102)
theorem t225067_ok : checkTreeNode 11 72 15 [2,6,12,1,10,5,9,0,3,4] [] [] t225067 = true := by
  dsimp only [t225067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228102_ok]
  decide +kernel
def t225066 : CertTree := (.conflictDup 2 4 7 10)
theorem t225066_ok : checkTreeNode 11 72 15 [2,10,14,1,5,13,9,8,3,4] [] [] t225066 = true := by
  decide +kernel
def t225065 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225065_ok : checkTreeNode 11 72 15 [2,10,0,1,5,13,9,8,3,4] [14] [] t225065 = true := by
  decide +kernel
def t225064 : CertTree := (.advance 7 9 t228101)
theorem t225064_ok : checkTreeNode 11 72 15 [2,9,0,1,5,8,10,12,3,4] [] [] t225064 = true := by
  dsimp only [t225064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228101_ok]
  decide +kernel
def t225063 : CertTree := (.conflictDup 1 4 6 9)
theorem t225063_ok : checkTreeNode 11 72 15 [2,8,14,1,5,13,11,9,3,4] [] [] t225063 = true := by
  decide +kernel
def t225062 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t225062_ok : checkTreeNode 11 72 15 [2,8,0,1,5,13,11,9,3,4] [14] [] t225062 = true := by
  decide +kernel
def t218434 : CertTree := (.conflictDup 3 7 7 10)
theorem t218434_ok : checkTreeNode 11 72 14 [2,10,0,1,8,6,5,13,3,4] [] [] t218434 = true := by
  decide +kernel
def t218433 : CertTree := (.conflictDup 2 4 4 6)
theorem t218433_ok : checkTreeNode 11 72 14 [2,10,13,1,8,6,5,0,3,4] [] [] t218433 = true := by
  decide +kernel
def t218432 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218432_ok : checkTreeNode 11 72 14 [2,10,0,1,8,6,5,0,3,4] [13] [] t218432 = true := by
  decide +kernel
def t218431 : CertTree := (.conflictDup 0 3 7 10)
theorem t218431_ok : checkTreeNode 11 72 14 [2,10,8,1,0,6,5,13,3,4] [] [] t218431 = true := by
  decide +kernel
def t218430 : CertTree := (.conflictDup 1 4 4 6)
theorem t218430_ok : checkTreeNode 11 72 14 [2,10,8,1,13,6,5,0,3,4] [] [] t218430 = true := by
  decide +kernel
def t218429 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218429_ok : checkTreeNode 11 72 14 [2,10,8,1,0,6,5,0,3,4] [13] [] t218429 = true := by
  decide +kernel
def t218428 : CertTree := (.advance 6 8 t225077)
theorem t218428_ok : checkTreeNode 11 72 14 [2,6,0,1,10,13,5,9,3,4] [] [] t218428 = true := by
  dsimp only [t218428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225077_ok]
  decide +kernel
def t218427 : CertTree := (.conflictDup 0 3 6 10)
theorem t218427_ok : checkTreeNode 11 72 14 [2,6,13,1,10,0,5,9,3,4] [] [] t218427 = true := by
  decide +kernel
def t218426 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218426_ok : checkTreeNode 11 72 14 [2,6,0,1,10,0,5,9,3,4] [13] [] t218426 = true := by
  decide +kernel
def t218425 : CertTree := (.advance 5 7 t225076)
theorem t218425_ok : checkTreeNode 11 72 14 [2,6,0,1,11,9,5,10,3,4] [] [] t218425 = true := by
  dsimp only [t218425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225076_ok]
  decide +kernel
def t218424 : CertTree := (.advance 5 7 t225075)
theorem t218424_ok : checkTreeNode 11 72 14 [2,6,10,1,12,9,5,0,3,4] [] [] t218424 = true := by
  dsimp only [t218424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225075_ok]
  decide +kernel
def t218423 : CertTree := (.conflictDup 2 4 7 9)
theorem t218423_ok : checkTreeNode 11 72 14 [2,6,13,1,9,12,5,11,3,4] [] [] t218423 = true := by
  decide +kernel
def t218422 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t218422_ok : checkTreeNode 11 72 14 [2,6,0,1,9,12,5,11,3,4] [13] [] t218422 = true := by
  decide +kernel
def t218421 : CertTree := (.conflictDup 0 4 7 10)
theorem t218421_ok : checkTreeNode 11 72 14 [2,6,11,1,9,0,5,13,3,4] [] [] t218421 = true := by
  decide +kernel
def t218420 : CertTree := (.conflictDup 1 4 5 7)
theorem t218420_ok : checkTreeNode 11 72 14 [2,6,11,1,9,13,5,0,3,4] [] [] t218420 = true := by
  decide +kernel
def t218419 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t218419_ok : checkTreeNode 11 72 14 [2,6,11,1,9,0,5,0,3,4] [13] [] t218419 = true := by
  decide +kernel
def t218418 : CertTree := (.conflictDup 1 4 7 9)
theorem t218418_ok : checkTreeNode 11 72 14 [2,6,9,1,11,0,5,13,3,4] [] [] t218418 = true := by
  decide +kernel
def t218417 : CertTree := (.conflictDup 0 4 5 7)
theorem t218417_ok : checkTreeNode 11 72 14 [2,6,9,1,11,13,5,0,3,4] [] [] t218417 = true := by
  decide +kernel
def t218416 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t218416_ok : checkTreeNode 11 72 14 [2,6,9,1,11,0,5,0,3,4] [13] [] t218416 = true := by
  decide +kernel
def t218415 : CertTree := (.branch false t225072 [(2,t225073),(6,t225074)])
theorem t218415_ok : checkTreeNode 11 72 14 [2,8,0,1,11,5,0,6,3,4] [] [] t218415 = true := by
  dsimp only [t218415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225072_ok,t225073_ok,t225074_ok]
  decide +kernel
def t218414 : CertTree := (.branch false t225069 [(4,t225070),(6,t225071)])
theorem t218414_ok : checkTreeNode 11 72 14 [2,8,11,1,0,5,0,6,3,4] [] [] t218414 = true := by
  dsimp only [t218414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225069_ok,t225070_ok,t225071_ok]
  decide +kernel
def t218413 : CertTree := (.advance 3 6 t225068)
theorem t218413_ok : checkTreeNode 11 72 14 [2,10,0,1,8,5,6,0,3,4] [] [] t218413 = true := by
  dsimp only [t218413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225068_ok]
  decide +kernel
def t218412 : CertTree := (.conflictDup 0 3 7 10)
theorem t218412_ok : checkTreeNode 11 72 14 [2,10,8,1,0,5,6,13,3,4] [] [] t218412 = true := by
  decide +kernel
def t218411 : CertTree := (.conflictDup 1 3 4 6)
theorem t218411_ok : checkTreeNode 11 72 14 [2,10,8,1,13,5,6,0,3,4] [] [] t218411 = true := by
  decide +kernel
def t218410 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218410_ok : checkTreeNode 11 72 14 [2,10,8,1,0,5,6,0,3,4] [13] [] t218410 = true := by
  decide +kernel
def t218409 : CertTree := (.advance 5 7 t225067)
theorem t218409_ok : checkTreeNode 11 72 14 [2,6,12,1,10,5,9,0,3,4] [] [] t218409 = true := by
  dsimp only [t218409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225067_ok]
  decide +kernel
def t218408 : CertTree := (.branch false t225065 [(2,t225066)])
theorem t218408_ok : checkTreeNode 11 72 14 [2,10,0,1,5,13,9,8,3,4] [] [] t218408 = true := by
  dsimp only [t218408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225065_ok,t225066_ok]
  decide +kernel
def t218407 : CertTree := (.conflictDup 1 4 6 10)
theorem t218407_ok : checkTreeNode 11 72 14 [2,10,13,1,5,0,9,8,3,4] [] [] t218407 = true := by
  decide +kernel
def t218406 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t218406_ok : checkTreeNode 11 72 14 [2,10,0,1,5,0,9,8,3,4] [13] [] t218406 = true := by
  decide +kernel
def t218405 : CertTree := (.advance 3 6 t225064)
theorem t218405_ok : checkTreeNode 11 72 14 [2,9,0,1,5,8,10,12,3,4] [] [] t218405 = true := by
  dsimp only [t218405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225064_ok]
  decide +kernel
def t218404 : CertTree := (.branch false t225062 [(2,t225063)])
theorem t218404_ok : checkTreeNode 11 72 14 [2,8,0,1,5,13,11,9,3,4] [] [] t218404 = true := by
  dsimp only [t218404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225062_ok,t225063_ok]
  decide +kernel
def t218403 : CertTree := (.conflictDup 1 5 6 10)
theorem t218403_ok : checkTreeNode 11 72 14 [2,8,13,1,5,0,11,9,3,4] [] [] t218403 = true := by
  decide +kernel
def t218402 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t218402_ok : checkTreeNode 11 72 14 [2,8,0,1,5,0,11,9,3,4] [13] [] t218402 = true := by
  decide +kernel
def t218401 : CertTree := (.conflictDup 2 5 7 10)
theorem t218401_ok : checkTreeNode 11 72 14 [2,8,13,1,5,11,9,12,3,4] [] [] t218401 = true := by
  decide +kernel
def t218400 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t218400_ok : checkTreeNode 11 72 14 [2,8,0,1,5,11,9,12,3,4] [13] [] t218400 = true := by
  decide +kernel
def t204259 : CertTree := (.branch false t218432 [(2,t218433),(7,t218434)])
theorem t204259_ok : checkTreeNode 11 72 13 [2,10,0,1,8,6,5,0,3,4] [] [] t204259 = true := by
  dsimp only [t204259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218432_ok,t218433_ok,t218434_ok]
  decide +kernel
def t204258 : CertTree := (.branch false t218429 [(4,t218430),(7,t218431)])
theorem t204258_ok : checkTreeNode 11 72 13 [2,10,8,1,0,6,5,0,3,4] [] [] t204258 = true := by
  dsimp only [t204258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218429_ok,t218430_ok,t218431_ok]
  decide +kernel
def t204257 : CertTree := (.branch false t218426 [(2,t218427),(5,t218428)])
theorem t204257_ok : checkTreeNode 11 72 13 [2,6,0,1,10,0,5,9,3,4] [] [] t204257 = true := by
  dsimp only [t204257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218426_ok,t218427_ok,t218428_ok]
  decide +kernel
def t204256 : CertTree := (.advance 7 9 t218425)
theorem t204256_ok : checkTreeNode 11 72 13 [2,6,0,1,11,9,5,10,3,4] [] [] t204256 = true := by
  dsimp only [t204256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218425_ok]
  decide +kernel
def t204255 : CertTree := (.conflictDup 4 6 7 10)
theorem t204255_ok : checkTreeNode 11 72 13 [2,6,0,1,10,9,5,12,3,4] [] [] t204255 = true := by
  decide +kernel
def t204254 : CertTree := (.conflictDup 1 4 4 6)
theorem t204254_ok : checkTreeNode 11 72 13 [2,6,12,1,10,9,5,0,3,4] [] [] t204254 = true := by
  decide +kernel
def t204253 : CertTree := (.dual 10002 [(833,p 0x2a520e2c418820c2),(834,p 0x2a520e2c318818c2)] [])
theorem t204253_ok : checkTreeNode 11 72 13 [2,6,0,1,10,9,5,0,3,4] [12] [] t204253 = true := by
  decide +kernel
def t204252 : CertTree := (.conflictDup 0 4 7 10)
theorem t204252_ok : checkTreeNode 11 72 13 [2,6,10,1,0,9,5,12,3,4] [] [] t204252 = true := by
  decide +kernel
def t204251 : CertTree := (.advance 3 5 t218424)
theorem t204251_ok : checkTreeNode 11 72 13 [2,6,10,1,12,9,5,0,3,4] [] [] t204251 = true := by
  dsimp only [t204251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218424_ok]
  decide +kernel
def t204250 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t204250_ok : checkTreeNode 11 72 13 [2,6,10,1,0,9,5,0,3,4] [12] [] t204250 = true := by
  decide +kernel
def t204249 : CertTree := (.branch false t218422 [(2,t218423)])
theorem t204249_ok : checkTreeNode 11 72 13 [2,6,0,1,9,12,5,11,3,4] [] [] t204249 = true := by
  dsimp only [t204249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218422_ok,t218423_ok]
  decide +kernel
def t204248 : CertTree := (.conflictDup 1 3 7 10)
theorem t204248_ok : checkTreeNode 11 72 13 [2,6,12,1,9,0,5,11,3,4] [] [] t204248 = true := by
  decide +kernel
def t204247 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t204247_ok : checkTreeNode 11 72 13 [2,6,0,1,9,0,5,11,3,4] [12] [] t204247 = true := by
  decide +kernel
def t204246 : CertTree := (.conflictDup 4 6 6 9)
theorem t204246_ok : checkTreeNode 11 72 13 [2,6,0,1,9,11,5,12,3,4] [] [] t204246 = true := by
  decide +kernel
def t204245 : CertTree := (.conflictDup 0 3 4 6)
theorem t204245_ok : checkTreeNode 11 72 13 [2,6,12,1,9,11,5,0,3,4] [] [] t204245 = true := by
  decide +kernel
def t204244 : CertTree := (.dual 10002 [(833,p 0x2a520e2c418820c2),(834,p 0x2a520e2c318818c2)] [])
theorem t204244_ok : checkTreeNode 11 72 13 [2,6,0,1,9,11,5,0,3,4] [12] [] t204244 = true := by
  decide +kernel
def t204243 : CertTree := (.branch false t218419 [(5,t218420),(7,t218421)])
theorem t204243_ok : checkTreeNode 11 72 13 [2,6,11,1,9,0,5,0,3,4] [] [] t204243 = true := by
  dsimp only [t204243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218419_ok,t218420_ok,t218421_ok]
  decide +kernel
def t204242 : CertTree := (.branch false t218416 [(5,t218417),(7,t218418)])
theorem t204242_ok : checkTreeNode 11 72 13 [2,6,9,1,11,0,5,0,3,4] [] [] t204242 = true := by
  dsimp only [t204242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218416_ok,t218417_ok,t218418_ok]
  decide +kernel
def t204241 : CertTree := (.conflictDup 3 5 7 10)
theorem t204241_ok : checkTreeNode 11 72 13 [2,8,0,1,12,5,11,6,3,4] [] [] t204241 = true := by
  decide +kernel
def t204240 : CertTree := (.conflictDup 2 4 7 10)
theorem t204240_ok : checkTreeNode 11 72 13 [2,8,12,1,0,5,11,6,3,4] [] [] t204240 = true := by
  decide +kernel
def t204239 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204239_ok : checkTreeNode 11 72 13 [2,8,0,1,0,5,11,6,3,4] [12] [] t204239 = true := by
  decide +kernel
def t204238 : CertTree := (.advance 7 10 t218415)
theorem t204238_ok : checkTreeNode 11 72 13 [2,8,0,1,11,5,0,6,3,4] [] [] t204238 = true := by
  dsimp only [t204238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218415_ok]
  decide +kernel
def t204237 : CertTree := (.advance 7 10 t218414)
theorem t204237_ok : checkTreeNode 11 72 13 [2,8,11,1,0,5,0,6,3,4] [] [] t204237 = true := by
  dsimp only [t204237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218414_ok]
  decide +kernel
def t204236 : CertTree := (.advance 4 6 t218413)
theorem t204236_ok : checkTreeNode 11 72 13 [2,10,0,1,8,5,6,0,3,4] [] [] t204236 = true := by
  dsimp only [t204236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218413_ok]
  decide +kernel
def t204235 : CertTree := (.branch false t218410 [(4,t218411),(7,t218412)])
theorem t204235_ok : checkTreeNode 11 72 13 [2,10,8,1,0,5,6,0,3,4] [] [] t204235 = true := by
  dsimp only [t204235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218410_ok,t218411_ok,t218412_ok]
  decide +kernel
def t204234 : CertTree := (.conflictDup 4 6 7 9)
theorem t204234_ok : checkTreeNode 11 72 13 [2,6,0,1,10,5,9,12,3,4] [] [] t204234 = true := by
  decide +kernel
def t204233 : CertTree := (.advance 2 4 t218409)
theorem t204233_ok : checkTreeNode 11 72 13 [2,6,12,1,10,5,9,0,3,4] [] [] t204233 = true := by
  dsimp only [t204233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218409_ok]
  decide +kernel
def t204232 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204232_ok : checkTreeNode 11 72 13 [2,6,0,1,10,5,9,0,3,4] [12] [] t204232 = true := by
  decide +kernel
def t204231 : CertTree := (.conflictDup 0 4 7 10)
theorem t204231_ok : checkTreeNode 11 72 13 [2,6,10,1,0,5,9,12,3,4] [] [] t204231 = true := by
  decide +kernel
def t204230 : CertTree := (.conflictDup 1 4 4 6)
theorem t204230_ok : checkTreeNode 11 72 13 [2,6,10,1,12,5,9,0,3,4] [] [] t204230 = true := by
  decide +kernel
def t204229 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t204229_ok : checkTreeNode 11 72 13 [2,6,10,1,0,5,9,0,3,4] [12] [] t204229 = true := by
  decide +kernel
def t204228 : CertTree := (.conflictDup 3 6 7 9)
theorem t204228_ok : checkTreeNode 11 72 13 [2,6,0,1,9,5,11,12,3,4] [] [] t204228 = true := by
  decide +kernel
def t204227 : CertTree := (.dual 2 [(1,p 0x4a10)] [])
theorem t204227_ok : checkTreeNode 11 72 13 [2,6,12,1,9,5,11,0,3,4] [] [] t204227 = true := by
  decide +kernel
def t204226 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204226_ok : checkTreeNode 11 72 13 [2,6,0,1,9,5,11,0,3,4] [12] [] t204226 = true := by
  decide +kernel
def t204225 : CertTree := (.branch false t218406 [(2,t218407),(5,t218408)])
theorem t204225_ok : checkTreeNode 11 72 13 [2,10,0,1,5,0,9,8,3,4] [] [] t204225 = true := by
  dsimp only [t204225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218406_ok,t218407_ok,t218408_ok]
  decide +kernel
def t204224 : CertTree := (.conflictDup 4 6 7 10)
theorem t204224_ok : checkTreeNode 11 72 13 [2,9,0,1,5,12,8,10,3,4] [] [] t204224 = true := by
  decide +kernel
def t204223 : CertTree := (.conflictDup 2 4 7 9)
theorem t204223_ok : checkTreeNode 11 72 13 [2,9,12,1,5,0,8,10,3,4] [] [] t204223 = true := by
  decide +kernel
def t204222 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204222_ok : checkTreeNode 11 72 13 [2,9,0,1,5,0,8,10,3,4] [12] [] t204222 = true := by
  decide +kernel
def t204221 : CertTree := (.conflictDup 4 6 7 9)
theorem t204221_ok : checkTreeNode 11 72 13 [2,9,0,1,5,10,8,12,3,4] [] [] t204221 = true := by
  decide +kernel
def t204220 : CertTree := (.conflictDup 2 5 5 7)
theorem t204220_ok : checkTreeNode 11 72 13 [2,9,12,1,5,10,8,0,3,4] [] [] t204220 = true := by
  decide +kernel
def t204219 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204219_ok : checkTreeNode 11 72 13 [2,9,0,1,5,10,8,0,3,4] [12] [] t204219 = true := by
  decide +kernel
def t204218 : CertTree := (.advance 4 6 t218405)
theorem t204218_ok : checkTreeNode 11 72 13 [2,9,0,1,5,8,10,12,3,4] [] [] t204218 = true := by
  dsimp only [t204218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218405_ok]
  decide +kernel
def t204217 : CertTree := (.conflictDup 2 5 5 7)
theorem t204217_ok : checkTreeNode 11 72 13 [2,9,12,1,5,8,10,0,3,4] [] [] t204217 = true := by
  decide +kernel
def t204216 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204216_ok : checkTreeNode 11 72 13 [2,9,0,1,5,8,10,0,3,4] [12] [] t204216 = true := by
  decide +kernel
def t204215 : CertTree := (.branch false t218402 [(2,t218403),(5,t218404)])
theorem t204215_ok : checkTreeNode 11 72 13 [2,8,0,1,5,0,11,9,3,4] [] [] t204215 = true := by
  dsimp only [t204215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218402_ok,t218403_ok,t218404_ok]
  decide +kernel
def t204214 : CertTree := (.conflictDup 3 6 7 10)
theorem t204214_ok : checkTreeNode 11 72 13 [2,8,0,1,5,12,9,11,3,4] [] [] t204214 = true := by
  decide +kernel
def t204213 : CertTree := (.conflictDup 2 5 7 10)
theorem t204213_ok : checkTreeNode 11 72 13 [2,8,12,1,5,0,9,11,3,4] [] [] t204213 = true := by
  decide +kernel
def t204212 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204212_ok : checkTreeNode 11 72 13 [2,8,0,1,5,0,9,11,3,4] [12] [] t204212 = true := by
  decide +kernel
def t204211 : CertTree := (.branch false t218400 [(2,t218401)])
theorem t204211_ok : checkTreeNode 11 72 13 [2,8,0,1,5,11,9,12,3,4] [] [] t204211 = true := by
  dsimp only [t204211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218400_ok,t218401_ok]
  decide +kernel
def t204210 : CertTree := (.conflictDup 1 3 5 7)
theorem t204210_ok : checkTreeNode 11 72 13 [2,8,12,1,5,11,9,0,3,4] [] [] t204210 = true := by
  decide +kernel
def t204209 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204209_ok : checkTreeNode 11 72 13 [2,8,0,1,5,11,9,0,3,4] [12] [] t204209 = true := by
  decide +kernel
def t204208 : CertTree := (.conflictDup 3 6 7 9)
theorem t204208_ok : checkTreeNode 11 72 13 [2,8,0,1,5,9,11,12,3,4] [] [] t204208 = true := by
  decide +kernel
def t204207 : CertTree := (.conflictDup 1 3 5 7)
theorem t204207_ok : checkTreeNode 11 72 13 [2,8,12,1,5,9,11,0,3,4] [] [] t204207 = true := by
  decide +kernel
def t204206 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204206_ok : checkTreeNode 11 72 13 [2,8,0,1,5,9,11,0,3,4] [12] [] t204206 = true := by
  decide +kernel
def t178671 : CertTree := (.advance 0 2 t204259)
theorem t178671_ok : checkTreeNode 11 72 12 [2,10,0,1,8,6,5,0,3,4] [] [] t178671 = true := by
  dsimp only [t178671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204259_ok]
  decide +kernel
def t178670 : CertTree := (.advance 0 2 t204258)
theorem t178670_ok : checkTreeNode 11 72 12 [2,10,8,1,0,6,5,0,3,4] [] [] t178670 = true := by
  dsimp only [t178670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204258_ok]
  decide +kernel
def t178669 : CertTree := (.conflictDup 3 5 7 9)
theorem t178669_ok : checkTreeNode 11 72 12 [2,6,0,1,11,10,5,9,3,4] [] [] t178669 = true := by
  decide +kernel
def t178668 : CertTree := (.conflictDup 2 4 7 9)
theorem t178668_ok : checkTreeNode 11 72 12 [2,6,11,1,0,10,5,9,3,4] [] [] t178668 = true := by
  decide +kernel
def t178667 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178667_ok : checkTreeNode 11 72 12 [2,6,0,1,0,10,5,9,3,4] [11] [] t178667 = true := by
  decide +kernel
def t178666 : CertTree := (.advance 7 9 t204257)
theorem t178666_ok : checkTreeNode 11 72 12 [2,6,0,1,10,0,5,9,3,4] [] [] t178666 = true := by
  dsimp only [t178666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204257_ok]
  decide +kernel
def t178665 : CertTree := (.advance 3 5 t204256)
theorem t178665_ok : checkTreeNode 11 72 12 [2,6,0,1,11,9,5,10,3,4] [] [] t178665 = true := by
  dsimp only [t178665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204256_ok]
  decide +kernel
def t178664 : CertTree := (.conflictDup 1 3 7 10)
theorem t178664_ok : checkTreeNode 11 72 12 [2,6,11,1,0,9,5,10,3,4] [] [] t178664 = true := by
  decide +kernel
def t178663 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178663_ok : checkTreeNode 11 72 12 [2,6,0,1,0,9,5,10,3,4] [11] [] t178663 = true := by
  decide +kernel
def t178662 : CertTree := (.branch false t204253 [(2,t204254),(7,t204255)])
theorem t178662_ok : checkTreeNode 11 72 12 [2,6,0,1,10,9,5,0,3,4] [] [] t178662 = true := by
  dsimp only [t178662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204253_ok,t204254_ok,t204255_ok]
  decide +kernel
def t178661 : CertTree := (.branch false t204250 [(4,t204251),(7,t204252)])
theorem t178661_ok : checkTreeNode 11 72 12 [2,6,10,1,0,9,5,0,3,4] [] [] t178661 = true := by
  dsimp only [t178661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204250_ok,t204251_ok,t204252_ok]
  decide +kernel
def t178660 : CertTree := (.branch false t204247 [(2,t204248),(5,t204249)])
theorem t178660_ok : checkTreeNode 11 72 12 [2,6,0,1,9,0,5,11,3,4] [] [] t178660 = true := by
  dsimp only [t178660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204247_ok,t204248_ok,t204249_ok]
  decide +kernel
def t178659 : CertTree := (.branch false t204244 [(2,t204245),(7,t204246)])
theorem t178659_ok : checkTreeNode 11 72 12 [2,6,0,1,9,11,5,0,3,4] [] [] t178659 = true := by
  dsimp only [t178659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204244_ok,t204245_ok,t204246_ok]
  decide +kernel
def t178658 : CertTree := (.advance 2 4 t204243)
theorem t178658_ok : checkTreeNode 11 72 12 [2,6,11,1,9,0,5,0,3,4] [] [] t178658 = true := by
  dsimp only [t178658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204243_ok]
  decide +kernel
def t178657 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t178657_ok : checkTreeNode 11 72 12 [2,6,0,1,9,0,5,0,3,4] [11] [] t178657 = true := by
  decide +kernel
def t178656 : CertTree := (.conflictDup 0 4 7 10)
theorem t178656_ok : checkTreeNode 11 72 12 [2,6,9,1,0,0,5,11,3,4] [] [] t178656 = true := by
  decide +kernel
def t178655 : CertTree := (.conflictDup 1 4 5 7)
theorem t178655_ok : checkTreeNode 11 72 12 [2,6,9,1,0,11,5,0,3,4] [] [] t178655 = true := by
  decide +kernel
def t178654 : CertTree := (.advance 3 5 t204242)
theorem t178654_ok : checkTreeNode 11 72 12 [2,6,9,1,11,0,5,0,3,4] [] [] t178654 = true := by
  dsimp only [t178654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204242_ok]
  decide +kernel
def t178653 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t178653_ok : checkTreeNode 11 72 12 [2,6,9,1,0,0,5,0,3,4] [11] [] t178653 = true := by
  decide +kernel
def t178652 : CertTree := (.branch false t204239 [(2,t204240),(4,t204241)])
theorem t178652_ok : checkTreeNode 11 72 12 [2,8,0,1,0,5,11,6,3,4] [] [] t178652 = true := by
  dsimp only [t178652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204239_ok,t204240_ok,t204241_ok]
  decide +kernel
def t178651 : CertTree := (.advance 3 5 t204238)
theorem t178651_ok : checkTreeNode 11 72 12 [2,8,0,1,11,5,0,6,3,4] [] [] t178651 = true := by
  dsimp only [t178651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204238_ok]
  decide +kernel
def t178650 : CertTree := (.advance 2 4 t204237)
theorem t178650_ok : checkTreeNode 11 72 12 [2,8,11,1,0,5,0,6,3,4] [] [] t178650 = true := by
  dsimp only [t178650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204237_ok]
  decide +kernel
def t178649 : CertTree := (.dual 10004 [(78,p 0x1528e626494834618828c2),(310,p 0x1524e61e31482c418820c2),(620,p 0x1524e61a31482c418820c2),(310,p 0x1520e61a31482c418820c2),(232,p 0x39ce34629020c6),(698,p 0x162948)] [])
theorem t178649_ok : checkTreeNode 11 72 12 [2,8,0,1,0,5,0,6,3,4] [11] [] t178649 = true := by
  decide +kernel
def t178648 : CertTree := (.advance 0 2 t204236)
theorem t178648_ok : checkTreeNode 11 72 12 [2,10,0,1,8,5,6,0,3,4] [] [] t178648 = true := by
  dsimp only [t178648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204236_ok]
  decide +kernel
def t178647 : CertTree := (.advance 0 2 t204235)
theorem t178647_ok : checkTreeNode 11 72 12 [2,10,8,1,0,5,6,0,3,4] [] [] t178647 = true := by
  dsimp only [t178647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204235_ok]
  decide +kernel
def t178646 : CertTree := (.conflictDup 4 6 7 10)
theorem t178646_ok : checkTreeNode 11 72 12 [2,6,0,1,11,5,10,9,3,4] [] [] t178646 = true := by
  decide +kernel
def t178645 : CertTree := (.conflictDup 2 4 7 9)
theorem t178645_ok : checkTreeNode 11 72 12 [2,6,11,1,0,5,10,9,3,4] [] [] t178645 = true := by
  decide +kernel
def t178644 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t178644_ok : checkTreeNode 11 72 12 [2,6,0,1,0,5,10,9,3,4] [11] [] t178644 = true := by
  decide +kernel
def t178643 : CertTree := (.conflictDup 3 6 7 10)
theorem t178643_ok : checkTreeNode 11 72 12 [2,6,0,1,11,5,9,10,3,4] [] [] t178643 = true := by
  decide +kernel
def t178642 : CertTree := (.conflictDup 1 3 7 10)
theorem t178642_ok : checkTreeNode 11 72 12 [2,6,11,1,0,5,9,10,3,4] [] [] t178642 = true := by
  decide +kernel
def t178641 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t178641_ok : checkTreeNode 11 72 12 [2,6,0,1,0,5,9,10,3,4] [11] [] t178641 = true := by
  decide +kernel
def t178640 : CertTree := (.branch false t204232 [(2,t204233),(7,t204234)])
theorem t178640_ok : checkTreeNode 11 72 12 [2,6,0,1,10,5,9,0,3,4] [] [] t178640 = true := by
  dsimp only [t178640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204232_ok,t204233_ok,t204234_ok]
  decide +kernel
def t178639 : CertTree := (.branch false t204229 [(4,t204230),(7,t204231)])
theorem t178639_ok : checkTreeNode 11 72 12 [2,6,10,1,0,5,9,0,3,4] [] [] t178639 = true := by
  dsimp only [t178639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204229_ok,t204230_ok,t204231_ok]
  decide +kernel
def t178638 : CertTree := (.conflictDup 4 6 7 9)
theorem t178638_ok : checkTreeNode 11 72 12 [2,6,0,1,9,5,0,11,3,4] [] [] t178638 = true := by
  decide +kernel
def t178637 : CertTree := (.branch false t204226 [(2,t204227),(7,t204228)])
theorem t178637_ok : checkTreeNode 11 72 12 [2,6,0,1,9,5,11,0,3,4] [] [] t178637 = true := by
  dsimp only [t178637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204226_ok,t204227_ok,t204228_ok]
  decide +kernel
def t178636 : CertTree := (.dual 3 [(1,p 0xa9e39cc)] [])
theorem t178636_ok : checkTreeNode 11 72 12 [2,6,11,1,9,5,0,0,3,4] [] [] t178636 = true := by
  decide +kernel
def t178635 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t178635_ok : checkTreeNode 11 72 12 [2,6,0,1,9,5,0,0,3,4] [11] [] t178635 = true := by
  decide +kernel
def t178634 : CertTree := (.conflictDup 0 4 7 10)
theorem t178634_ok : checkTreeNode 11 72 12 [2,6,9,1,0,5,0,11,3,4] [] [] t178634 = true := by
  decide +kernel
def t178633 : CertTree := (.conflictDup 1 4 5 7)
theorem t178633_ok : checkTreeNode 11 72 12 [2,6,9,1,0,5,11,0,3,4] [] [] t178633 = true := by
  decide +kernel
def t178632 : CertTree := (.conflictDup 1 4 4 6)
theorem t178632_ok : checkTreeNode 11 72 12 [2,6,9,1,11,5,0,0,3,4] [] [] t178632 = true := by
  decide +kernel
def t178631 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t178631_ok : checkTreeNode 11 72 12 [2,6,9,1,0,5,0,0,3,4] [11] [] t178631 = true := by
  decide +kernel
def t178630 : CertTree := (.advance 0 2 t204225)
theorem t178630_ok : checkTreeNode 11 72 12 [2,10,0,1,5,0,9,8,3,4] [] [] t178630 = true := by
  dsimp only [t178630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204225_ok]
  decide +kernel
def t178629 : CertTree := (.conflictDup 4 6 7 9)
theorem t178629_ok : checkTreeNode 11 72 12 [2,10,0,1,5,9,8,11,3,4] [] [] t178629 = true := by
  decide +kernel
def t178628 : CertTree := (.conflictDup 2 5 5 7)
theorem t178628_ok : checkTreeNode 11 72 12 [2,10,11,1,5,9,8,0,3,4] [] [] t178628 = true := by
  decide +kernel
def t178627 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178627_ok : checkTreeNode 11 72 12 [2,10,0,1,5,9,8,0,3,4] [11] [] t178627 = true := by
  decide +kernel
def t178626 : CertTree := (.branch false t204222 [(2,t204223),(5,t204224)])
theorem t178626_ok : checkTreeNode 11 72 12 [2,9,0,1,5,0,8,10,3,4] [] [] t178626 = true := by
  dsimp only [t178626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204222_ok,t204223_ok,t204224_ok]
  decide +kernel
def t178625 : CertTree := (.branch false t204219 [(2,t204220),(7,t204221)])
theorem t178625_ok : checkTreeNode 11 72 12 [2,9,0,1,5,10,8,0,3,4] [] [] t178625 = true := by
  dsimp only [t178625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204219_ok,t204220_ok,t204221_ok]
  decide +kernel
def t178624 : CertTree := (.conflictDup 3 6 7 9)
theorem t178624_ok : checkTreeNode 11 72 12 [2,10,0,1,5,8,9,11,3,4] [] [] t178624 = true := by
  decide +kernel
def t178623 : CertTree := (.conflictDup 2 5 5 7)
theorem t178623_ok : checkTreeNode 11 72 12 [2,10,11,1,5,8,9,0,3,4] [] [] t178623 = true := by
  decide +kernel
def t178622 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178622_ok : checkTreeNode 11 72 12 [2,10,0,1,5,8,9,0,3,4] [11] [] t178622 = true := by
  decide +kernel
def t178621 : CertTree := (.branch false t204216 [(2,t204217),(7,t204218)])
theorem t178621_ok : checkTreeNode 11 72 12 [2,9,0,1,5,8,10,0,3,4] [] [] t178621 = true := by
  dsimp only [t178621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204216_ok,t204217_ok,t204218_ok]
  decide +kernel
def t178620 : CertTree := (.advance 7 9 t204215)
theorem t178620_ok : checkTreeNode 11 72 12 [2,8,0,1,5,0,11,9,3,4] [] [] t178620 = true := by
  dsimp only [t178620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204215_ok]
  decide +kernel
def t178619 : CertTree := (.conflictDup 4 6 7 10)
theorem t178619_ok : checkTreeNode 11 72 12 [2,8,0,1,5,11,0,9,3,4] [] [] t178619 = true := by
  decide +kernel
def t178618 : CertTree := (.conflictDup 2 4 7 9)
theorem t178618_ok : checkTreeNode 11 72 12 [2,8,11,1,5,0,0,9,3,4] [] [] t178618 = true := by
  decide +kernel
def t178617 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t178617_ok : checkTreeNode 11 72 12 [2,8,0,1,5,0,0,9,3,4] [11] [] t178617 = true := by
  decide +kernel
def t178616 : CertTree := (.branch false t204212 [(2,t204213),(5,t204214)])
theorem t178616_ok : checkTreeNode 11 72 12 [2,8,0,1,5,0,9,11,3,4] [] [] t178616 = true := by
  dsimp only [t178616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204212_ok,t204213_ok,t204214_ok]
  decide +kernel
def t178615 : CertTree := (.branch false t204209 [(2,t204210),(7,t204211)])
theorem t178615_ok : checkTreeNode 11 72 12 [2,8,0,1,5,11,9,0,3,4] [] [] t178615 = true := by
  dsimp only [t178615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204209_ok,t204210_ok,t204211_ok]
  decide +kernel
def t178614 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t178614_ok : checkTreeNode 11 72 12 [2,8,11,1,5,0,9,0,3,4] [] [] t178614 = true := by
  decide +kernel
def t178613 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t178613_ok : checkTreeNode 11 72 12 [2,8,0,1,5,0,9,0,3,4] [11] [] t178613 = true := by
  decide +kernel
def t178612 : CertTree := (.conflictDup 4 6 7 9)
theorem t178612_ok : checkTreeNode 11 72 12 [2,8,0,1,5,9,0,11,3,4] [] [] t178612 = true := by
  decide +kernel
def t178611 : CertTree := (.branch false t204206 [(2,t204207),(7,t204208)])
theorem t178611_ok : checkTreeNode 11 72 12 [2,8,0,1,5,9,11,0,3,4] [] [] t178611 = true := by
  dsimp only [t178611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204206_ok,t204207_ok,t204208_ok]
  decide +kernel
def t178610 : CertTree := (.dual 3 [(1,p 0xa9e39cc)] [])
theorem t178610_ok : checkTreeNode 11 72 12 [2,8,11,1,5,9,0,0,3,4] [] [] t178610 = true := by
  decide +kernel
def t178609 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t178609_ok : checkTreeNode 11 72 12 [2,8,0,1,5,9,0,0,3,4] [11] [] t178609 = true := by
  decide +kernel
def t144835 : CertTree := (.conflictDup 3 6 6 8)
theorem t144835_ok : checkTreeNode 11 72 11 [2,0,0,1,8,6,5,10,3,4] [] [] t144835 = true := by
  decide +kernel
def t144834 : CertTree := (.conflictDup 2 4 5 7)
theorem t144834_ok : checkTreeNode 11 72 11 [2,0,10,1,8,6,5,0,3,4] [] [] t144834 = true := by
  decide +kernel
def t144833 : CertTree := (.advance 5 7 t178671)
theorem t144833_ok : checkTreeNode 11 72 11 [2,10,0,1,8,6,5,0,3,4] [] [] t144833 = true := by
  dsimp only [t144833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178671_ok]
  decide +kernel
def t144832 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t144832_ok : checkTreeNode 11 72 11 [2,0,0,1,8,6,5,0,3,4] [10] [] t144832 = true := by
  decide +kernel
def t144831 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t144831_ok : checkTreeNode 11 72 11 [2,0,8,1,0,6,5,10,3,4] [] [] t144831 = true := by
  decide +kernel
def t144830 : CertTree := (.conflictDup 3 5 5 7)
theorem t144830_ok : checkTreeNode 11 72 11 [2,0,8,1,10,6,5,0,3,4] [] [] t144830 = true := by
  decide +kernel
def t144829 : CertTree := (.advance 5 7 t178670)
theorem t144829_ok : checkTreeNode 11 72 11 [2,10,8,1,0,6,5,0,3,4] [] [] t144829 = true := by
  dsimp only [t144829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178670_ok]
  decide +kernel
def t144828 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144828_ok : checkTreeNode 11 72 11 [2,0,8,1,0,6,5,0,3,4] [10] [] t144828 = true := by
  decide +kernel
def t144827 : CertTree := (.branch false t178667 [(2,t178668),(4,t178669)])
theorem t144827_ok : checkTreeNode 11 72 11 [2,6,0,1,0,10,5,9,3,4] [] [] t144827 = true := by
  dsimp only [t144827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178667_ok,t178668_ok,t178669_ok]
  decide +kernel
def t144826 : CertTree := (.advance 3 5 t178666)
theorem t144826_ok : checkTreeNode 11 72 11 [2,6,0,1,10,0,5,9,3,4] [] [] t144826 = true := by
  dsimp only [t144826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178666_ok]
  decide +kernel
def t144825 : CertTree := (.conflictDup 1 3 7 10)
theorem t144825_ok : checkTreeNode 11 72 11 [2,6,10,1,0,0,5,9,3,4] [] [] t144825 = true := by
  decide +kernel
def t144824 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t144824_ok : checkTreeNode 11 72 11 [2,6,0,1,0,0,5,9,3,4] [10] [] t144824 = true := by
  decide +kernel
def t144823 : CertTree := (.branch false t178663 [(2,t178664),(4,t178665)])
theorem t144823_ok : checkTreeNode 11 72 11 [2,6,0,1,0,9,5,10,3,4] [] [] t144823 = true := by
  dsimp only [t144823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178663_ok,t178664_ok,t178665_ok]
  decide +kernel
def t144822 : CertTree := (.advance 3 5 t178662)
theorem t144822_ok : checkTreeNode 11 72 11 [2,6,0,1,10,9,5,0,3,4] [] [] t144822 = true := by
  dsimp only [t144822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178662_ok]
  decide +kernel
def t144821 : CertTree := (.advance 2 4 t178661)
theorem t144821_ok : checkTreeNode 11 72 11 [2,6,10,1,0,9,5,0,3,4] [] [] t144821 = true := by
  dsimp only [t144821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178661_ok]
  decide +kernel
def t144820 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t144820_ok : checkTreeNode 11 72 11 [2,6,0,1,0,9,5,0,3,4] [10] [] t144820 = true := by
  decide +kernel
def t144819 : CertTree := (.branch false t178657 [(2,t178658),(5,t178659),(7,t178660)])
theorem t144819_ok : checkTreeNode 11 72 11 [2,6,0,1,9,0,5,0,3,4] [] [] t144819 = true := by
  dsimp only [t144819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178657_ok,t178658_ok,t178659_ok,t178660_ok]
  decide +kernel
def t144818 : CertTree := (.branch false t178653 [(4,t178654),(5,t178655),(7,t178656)])
theorem t144818_ok : checkTreeNode 11 72 11 [2,6,9,1,0,0,5,0,3,4] [] [] t144818 = true := by
  dsimp only [t144818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178653_ok,t178654_ok,t178655_ok,t178656_ok]
  decide +kernel
def t144817 : CertTree := (.branch false t178649 [(2,t178650),(4,t178651),(6,t178652)])
theorem t144817_ok : checkTreeNode 11 72 11 [2,8,0,1,0,5,0,6,3,4] [] [] t144817 = true := by
  dsimp only [t144817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178649_ok,t178650_ok,t178651_ok,t178652_ok]
  decide +kernel
def t144816 : CertTree := (.conflictDup 4 6 7 9)
theorem t144816_ok : checkTreeNode 11 72 11 [2,0,0,1,8,5,6,10,3,4] [] [] t144816 = true := by
  decide +kernel
def t144815 : CertTree := (.conflictDup 2 4 5 7)
theorem t144815_ok : checkTreeNode 11 72 11 [2,0,10,1,8,5,6,0,3,4] [] [] t144815 = true := by
  decide +kernel
def t144814 : CertTree := (.advance 5 7 t178648)
theorem t144814_ok : checkTreeNode 11 72 11 [2,10,0,1,8,5,6,0,3,4] [] [] t144814 = true := by
  dsimp only [t144814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178648_ok]
  decide +kernel
def t144813 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t144813_ok : checkTreeNode 11 72 11 [2,0,0,1,8,5,6,0,3,4] [10] [] t144813 = true := by
  decide +kernel
def t144812 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t144812_ok : checkTreeNode 11 72 11 [2,0,8,1,0,5,6,10,3,4] [] [] t144812 = true := by
  decide +kernel
def t144811 : CertTree := (.conflictDup 3 5 5 7)
theorem t144811_ok : checkTreeNode 11 72 11 [2,0,8,1,10,5,6,0,3,4] [] [] t144811 = true := by
  decide +kernel
def t144810 : CertTree := (.advance 5 7 t178647)
theorem t144810_ok : checkTreeNode 11 72 11 [2,10,8,1,0,5,6,0,3,4] [] [] t144810 = true := by
  dsimp only [t144810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178647_ok]
  decide +kernel
def t144809 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144809_ok : checkTreeNode 11 72 11 [2,0,8,1,0,5,6,0,3,4] [10] [] t144809 = true := by
  decide +kernel
def t144808 : CertTree := (.branch false t178644 [(2,t178645),(4,t178646)])
theorem t144808_ok : checkTreeNode 11 72 11 [2,6,0,1,0,5,10,9,3,4] [] [] t144808 = true := by
  dsimp only [t144808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178644_ok,t178645_ok,t178646_ok]
  decide +kernel
def t144807 : CertTree := (.conflictDup 3 6 7 10)
theorem t144807_ok : checkTreeNode 11 72 11 [2,6,0,1,10,5,0,9,3,4] [] [] t144807 = true := by
  decide +kernel
def t144806 : CertTree := (.conflictDup 1 3 7 10)
theorem t144806_ok : checkTreeNode 11 72 11 [2,6,10,1,0,5,0,9,3,4] [] [] t144806 = true := by
  decide +kernel
def t144805 : CertTree := (.dual 10 [(1,p 0x1520e61a314824418820c2),(2,p 0x1e39cc34529020c6)] [])
theorem t144805_ok : checkTreeNode 11 72 11 [2,6,0,1,0,5,0,9,3,4] [10] [] t144805 = true := by
  decide +kernel
def t144804 : CertTree := (.branch false t178641 [(2,t178642),(4,t178643)])
theorem t144804_ok : checkTreeNode 11 72 11 [2,6,0,1,0,5,9,10,3,4] [] [] t144804 = true := by
  dsimp only [t144804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178641_ok,t178642_ok,t178643_ok]
  decide +kernel
def t144803 : CertTree := (.advance 3 5 t178640)
theorem t144803_ok : checkTreeNode 11 72 11 [2,6,0,1,10,5,9,0,3,4] [] [] t144803 = true := by
  dsimp only [t144803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178640_ok]
  decide +kernel
def t144802 : CertTree := (.advance 2 4 t178639)
theorem t144802_ok : checkTreeNode 11 72 11 [2,6,10,1,0,5,9,0,3,4] [] [] t144802 = true := by
  dsimp only [t144802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178639_ok]
  decide +kernel
def t144801 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t144801_ok : checkTreeNode 11 72 11 [2,6,0,1,0,5,9,0,3,4] [10] [] t144801 = true := by
  decide +kernel
def t144800 : CertTree := (.branch false t178635 [(2,t178636),(6,t178637),(7,t178638)])
theorem t144800_ok : checkTreeNode 11 72 11 [2,6,0,1,9,5,0,0,3,4] [] [] t144800 = true := by
  dsimp only [t144800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178635_ok,t178636_ok,t178637_ok,t178638_ok]
  decide +kernel
def t144799 : CertTree := (.branch false t178631 [(4,t178632),(6,t178633),(7,t178634)])
theorem t144799_ok : checkTreeNode 11 72 11 [2,6,9,1,0,5,0,0,3,4] [] [] t144799 = true := by
  dsimp only [t144799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178631_ok,t178632_ok,t178633_ok,t178634_ok]
  decide +kernel
def t144798 : CertTree := (.conflictDup 4 6 7 10)
theorem t144798_ok : checkTreeNode 11 72 11 [2,0,0,1,5,10,9,8,3,4] [] [] t144798 = true := by
  decide +kernel
def t144797 : CertTree := (.conflictDup 2 4 7 9)
theorem t144797_ok : checkTreeNode 11 72 11 [2,0,10,1,5,0,9,8,3,4] [] [] t144797 = true := by
  decide +kernel
def t144796 : CertTree := (.advance 7 9 t178630)
theorem t144796_ok : checkTreeNode 11 72 11 [2,10,0,1,5,0,9,8,3,4] [] [] t144796 = true := by
  dsimp only [t144796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178630_ok]
  decide +kernel
def t144795 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t144795_ok : checkTreeNode 11 72 11 [2,0,0,1,5,0,9,8,3,4] [10] [] t144795 = true := by
  decide +kernel
def t144794 : CertTree := (.conflictDup 3 6 7 10)
theorem t144794_ok : checkTreeNode 11 72 11 [2,0,0,1,5,10,8,9,3,4] [] [] t144794 = true := by
  decide +kernel
def t144793 : CertTree := (.conflictDup 2 5 7 10)
theorem t144793_ok : checkTreeNode 11 72 11 [2,0,10,1,5,0,8,9,3,4] [] [] t144793 = true := by
  decide +kernel
def t144792 : CertTree := (.conflictDup 0 2 7 9)
theorem t144792_ok : checkTreeNode 11 72 11 [2,10,0,1,5,0,8,9,3,4] [] [] t144792 = true := by
  decide +kernel
def t144791 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t144791_ok : checkTreeNode 11 72 11 [2,0,0,1,5,0,8,9,3,4] [10] [] t144791 = true := by
  decide +kernel
def t144790 : CertTree := (.conflictDup 5 7 7 10)
theorem t144790_ok : checkTreeNode 11 72 11 [2,0,0,1,5,9,8,10,3,4] [] [] t144790 = true := by
  decide +kernel
def t144789 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t144789_ok : checkTreeNode 11 72 11 [2,0,10,1,5,9,8,0,3,4] [] [] t144789 = true := by
  decide +kernel
def t144788 : CertTree := (.branch false t178627 [(2,t178628),(7,t178629)])
theorem t144788_ok : checkTreeNode 11 72 11 [2,10,0,1,5,9,8,0,3,4] [] [] t144788 = true := by
  dsimp only [t144788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178627_ok,t178628_ok,t178629_ok]
  decide +kernel
def t144787 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t144787_ok : checkTreeNode 11 72 11 [2,0,0,1,5,9,8,0,3,4] [10] [] t144787 = true := by
  decide +kernel
def t144786 : CertTree := (.advance 0 2 t178626)
theorem t144786_ok : checkTreeNode 11 72 11 [2,9,0,1,5,0,8,10,3,4] [] [] t144786 = true := by
  dsimp only [t144786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178626_ok]
  decide +kernel
def t144785 : CertTree := (.advance 0 2 t178625)
theorem t144785_ok : checkTreeNode 11 72 11 [2,9,0,1,5,10,8,0,3,4] [] [] t144785 = true := by
  dsimp only [t144785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178625_ok]
  decide +kernel
def t144784 : CertTree := (.conflictDup 0 2 2 4)
theorem t144784_ok : checkTreeNode 11 72 11 [2,9,10,1,5,0,8,0,3,4] [] [] t144784 = true := by
  decide +kernel
def t144783 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t144783_ok : checkTreeNode 11 72 11 [2,9,0,1,5,0,8,0,3,4] [10] [] t144783 = true := by
  decide +kernel
def t144782 : CertTree := (.conflictDup 5 7 7 10)
theorem t144782_ok : checkTreeNode 11 72 11 [2,0,0,1,5,8,9,10,3,4] [] [] t144782 = true := by
  decide +kernel
def t144781 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t144781_ok : checkTreeNode 11 72 11 [2,0,10,1,5,8,9,0,3,4] [] [] t144781 = true := by
  decide +kernel
def t144780 : CertTree := (.branch false t178622 [(2,t178623),(7,t178624)])
theorem t144780_ok : checkTreeNode 11 72 11 [2,10,0,1,5,8,9,0,3,4] [] [] t144780 = true := by
  dsimp only [t144780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178622_ok,t178623_ok,t178624_ok]
  decide +kernel
def t144779 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t144779_ok : checkTreeNode 11 72 11 [2,0,0,1,5,8,9,0,3,4] [10] [] t144779 = true := by
  decide +kernel
def t144778 : CertTree := (.conflictDup 4 6 7 9)
theorem t144778_ok : checkTreeNode 11 72 11 [2,9,0,1,5,8,0,10,3,4] [] [] t144778 = true := by
  decide +kernel
def t144777 : CertTree := (.advance 0 2 t178621)
theorem t144777_ok : checkTreeNode 11 72 11 [2,9,0,1,5,8,10,0,3,4] [] [] t144777 = true := by
  dsimp only [t144777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178621_ok]
  decide +kernel
def t144776 : CertTree := (.conflictDup 0 2 2 4)
theorem t144776_ok : checkTreeNode 11 72 11 [2,9,10,1,5,8,0,0,3,4] [] [] t144776 = true := by
  decide +kernel
def t144775 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t144775_ok : checkTreeNode 11 72 11 [2,9,0,1,5,8,0,0,3,4] [10] [] t144775 = true := by
  decide +kernel
def t144774 : CertTree := (.branch false t178617 [(2,t178618),(5,t178619),(6,t178620)])
theorem t144774_ok : checkTreeNode 11 72 11 [2,8,0,1,5,0,0,9,3,4] [] [] t144774 = true := by
  dsimp only [t144774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178617_ok,t178618_ok,t178619_ok,t178620_ok]
  decide +kernel
def t144773 : CertTree := (.branch false t178613 [(2,t178614),(5,t178615),(7,t178616)])
theorem t144773_ok : checkTreeNode 11 72 11 [2,8,0,1,5,0,9,0,3,4] [] [] t144773 = true := by
  dsimp only [t144773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178613_ok,t178614_ok,t178615_ok,t178616_ok]
  decide +kernel
def t144772 : CertTree := (.branch false t178609 [(2,t178610),(6,t178611),(7,t178612)])
theorem t144772_ok : checkTreeNode 11 72 11 [2,8,0,1,5,9,0,0,3,4] [] [] t144772 = true := by
  dsimp only [t144772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178609_ok,t178610_ok,t178611_ok,t178612_ok]
  decide +kernel
def t105585 : CertTree := (.branch false t144832 [(1,t144833),(2,t144834),(7,t144835)])
theorem t105585_ok : checkTreeNode 11 72 10 [2,0,0,1,8,6,5,0,3,4] [] [] t105585 = true := by
  dsimp only [t105585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144832_ok,t144833_ok,t144834_ok,t144835_ok]
  decide +kernel
def t105584 : CertTree := (.branch false t144828 [(1,t144829),(4,t144830),(7,t144831)])
theorem t105584_ok : checkTreeNode 11 72 10 [2,0,8,1,0,6,5,0,3,4] [] [] t105584 = true := by
  dsimp only [t105584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144828_ok,t144829_ok,t144830_ok,t144831_ok]
  decide +kernel
def t105583 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t105583_ok : checkTreeNode 11 72 10 [2,8,0,1,0,6,5,9,3,4] [] [] t105583 = true := by
  decide +kernel
def t105582 : CertTree := (.conflictDup 0 2 3 5)
theorem t105582_ok : checkTreeNode 11 72 10 [2,8,0,1,9,6,5,0,3,4] [] [] t105582 = true := by
  decide +kernel
def t105581 : CertTree := (.conflictDup 0 2 2 4)
theorem t105581_ok : checkTreeNode 11 72 10 [2,8,9,1,0,6,5,0,3,4] [] [] t105581 = true := by
  decide +kernel
def t105580 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t105580_ok : checkTreeNode 11 72 10 [2,8,0,1,0,6,5,0,3,4] [9] [] t105580 = true := by
  decide +kernel
def t105579 : CertTree := (.branch false t144824 [(2,t144825),(4,t144826),(5,t144827)])
theorem t105579_ok : checkTreeNode 11 72 10 [2,6,0,1,0,0,5,9,3,4] [] [] t105579 = true := by
  dsimp only [t105579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144824_ok,t144825_ok,t144826_ok,t144827_ok]
  decide +kernel
def t105578 : CertTree := (.branch false t144820 [(2,t144821),(4,t144822),(7,t144823)])
theorem t105578_ok : checkTreeNode 11 72 10 [2,6,0,1,0,9,5,0,3,4] [] [] t105578 = true := by
  dsimp only [t105578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144820_ok,t144821_ok,t144822_ok,t144823_ok]
  decide +kernel
def t105577 : CertTree := (.advance 3 5 t144819)
theorem t105577_ok : checkTreeNode 11 72 10 [2,6,0,1,9,0,5,0,3,4] [] [] t105577 = true := by
  dsimp only [t105577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144819_ok]
  decide +kernel
def t105576 : CertTree := (.advance 2 4 t144818)
theorem t105576_ok : checkTreeNode 11 72 10 [2,6,9,1,0,0,5,0,3,4] [] [] t105576 = true := by
  dsimp only [t105576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144818_ok]
  decide +kernel
def t105575 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t105575_ok : checkTreeNode 11 72 10 [2,6,0,1,0,0,5,0,3,4] [9] [] t105575 = true := by
  decide +kernel
def t105574 : CertTree := (.advance 0 2 t144817)
theorem t105574_ok : checkTreeNode 11 72 10 [2,8,0,1,0,5,0,6,3,4] [] [] t105574 = true := by
  dsimp only [t105574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144817_ok]
  decide +kernel
def t105573 : CertTree := (.branch false t144813 [(1,t144814),(2,t144815),(7,t144816)])
theorem t105573_ok : checkTreeNode 11 72 10 [2,0,0,1,8,5,6,0,3,4] [] [] t105573 = true := by
  dsimp only [t105573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144813_ok,t144814_ok,t144815_ok,t144816_ok]
  decide +kernel
def t105572 : CertTree := (.branch false t144809 [(1,t144810),(4,t144811),(7,t144812)])
theorem t105572_ok : checkTreeNode 11 72 10 [2,0,8,1,0,5,6,0,3,4] [] [] t105572 = true := by
  dsimp only [t105572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144809_ok,t144810_ok,t144811_ok,t144812_ok]
  decide +kernel
def t105571 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t105571_ok : checkTreeNode 11 72 10 [2,8,0,1,0,5,6,9,3,4] [] [] t105571 = true := by
  decide +kernel
def t105570 : CertTree := (.conflictDup 0 2 3 5)
theorem t105570_ok : checkTreeNode 11 72 10 [2,8,0,1,9,5,6,0,3,4] [] [] t105570 = true := by
  decide +kernel
def t105569 : CertTree := (.conflictDup 0 2 2 4)
theorem t105569_ok : checkTreeNode 11 72 10 [2,8,9,1,0,5,6,0,3,4] [] [] t105569 = true := by
  decide +kernel
def t105568 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t105568_ok : checkTreeNode 11 72 10 [2,8,0,1,0,5,6,0,3,4] [9] [] t105568 = true := by
  decide +kernel
def t105567 : CertTree := (.branch false t144805 [(2,t144806),(4,t144807),(6,t144808)])
theorem t105567_ok : checkTreeNode 11 72 10 [2,6,0,1,0,5,0,9,3,4] [] [] t105567 = true := by
  dsimp only [t105567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144805_ok,t144806_ok,t144807_ok,t144808_ok]
  decide +kernel
def t105566 : CertTree := (.branch false t144801 [(2,t144802),(4,t144803),(7,t144804)])
theorem t105566_ok : checkTreeNode 11 72 10 [2,6,0,1,0,5,9,0,3,4] [] [] t105566 = true := by
  dsimp only [t105566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144801_ok,t144802_ok,t144803_ok,t144804_ok]
  decide +kernel
def t105565 : CertTree := (.advance 3 5 t144800)
theorem t105565_ok : checkTreeNode 11 72 10 [2,6,0,1,9,5,0,0,3,4] [] [] t105565 = true := by
  dsimp only [t105565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144800_ok]
  decide +kernel
def t105564 : CertTree := (.advance 2 4 t144799)
theorem t105564_ok : checkTreeNode 11 72 10 [2,6,9,1,0,5,0,0,3,4] [] [] t105564 = true := by
  dsimp only [t105564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144799_ok]
  decide +kernel
def t105563 : CertTree := (.dual 7 [(1,p 0x55520e61e31482c418820c2)] [])
theorem t105563_ok : checkTreeNode 11 72 10 [2,6,0,1,0,5,0,0,3,4] [9] [] t105563 = true := by
  decide +kernel
def t105562 : CertTree := (.branch false t144795 [(1,t144796),(2,t144797),(5,t144798)])
theorem t105562_ok : checkTreeNode 11 72 10 [2,0,0,1,5,0,9,8,3,4] [] [] t105562 = true := by
  dsimp only [t105562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144795_ok,t144796_ok,t144797_ok,t144798_ok]
  decide +kernel
def t105561 : CertTree := (.conflictDup 3 6 7 10)
theorem t105561_ok : checkTreeNode 11 72 10 [2,0,0,1,5,9,0,8,3,4] [] [] t105561 = true := by
  decide +kernel
def t105560 : CertTree := (.conflictDup 2 5 7 10)
theorem t105560_ok : checkTreeNode 11 72 10 [2,0,9,1,5,0,0,8,3,4] [] [] t105560 = true := by
  decide +kernel
def t105559 : CertTree := (.conflictDup 0 2 7 9)
theorem t105559_ok : checkTreeNode 11 72 10 [2,9,0,1,5,0,0,8,3,4] [] [] t105559 = true := by
  decide +kernel
def t105558 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t105558_ok : checkTreeNode 11 72 10 [2,0,0,1,5,0,0,8,3,4] [9] [] t105558 = true := by
  decide +kernel
def t105557 : CertTree := (.branch false t144791 [(1,t144792),(2,t144793),(5,t144794)])
theorem t105557_ok : checkTreeNode 11 72 10 [2,0,0,1,5,0,8,9,3,4] [] [] t105557 = true := by
  dsimp only [t105557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144791_ok,t144792_ok,t144793_ok,t144794_ok]
  decide +kernel
def t105556 : CertTree := (.branch false t144787 [(1,t144788),(2,t144789),(7,t144790)])
theorem t105556_ok : checkTreeNode 11 72 10 [2,0,0,1,5,9,8,0,3,4] [] [] t105556 = true := by
  dsimp only [t105556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144787_ok,t144788_ok,t144789_ok,t144790_ok]
  decide +kernel
def t105555 : CertTree := (.dual 8 [(1,p 0x2a520e447314398818c3162882),(1,p 0x4210)] [])
theorem t105555_ok : checkTreeNode 11 72 10 [2,0,9,1,5,0,8,0,3,4] [] [] t105555 = true := by
  decide +kernel
def t105554 : CertTree := (.branch false t144783 [(2,t144784),(5,t144785),(7,t144786)])
theorem t105554_ok : checkTreeNode 11 72 10 [2,9,0,1,5,0,8,0,3,4] [] [] t105554 = true := by
  dsimp only [t105554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144783_ok,t144784_ok,t144785_ok,t144786_ok]
  decide +kernel
def t105553 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t105553_ok : checkTreeNode 11 72 10 [2,0,0,1,5,0,8,0,3,4] [9] [] t105553 = true := by
  decide +kernel
def t105552 : CertTree := (.dual 4 [(1,p 0x44739848a1082),(1,p 0x739c48a1082)] [])
theorem t105552_ok : checkTreeNode 11 72 10 [2,0,0,1,5,8,0,9,3,4] [] [] t105552 = true := by
  decide +kernel
def t105551 : CertTree := (.branch false t144779 [(1,t144780),(2,t144781),(7,t144782)])
theorem t105551_ok : checkTreeNode 11 72 10 [2,0,0,1,5,8,9,0,3,4] [] [] t105551 = true := by
  dsimp only [t105551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144779_ok,t144780_ok,t144781_ok,t144782_ok]
  decide +kernel
def t105550 : CertTree := (.dual 2 [(1,p 0x131ce70a1082)] [])
theorem t105550_ok : checkTreeNode 11 72 10 [2,0,9,1,5,8,0,0,3,4] [] [] t105550 = true := by
  decide +kernel
def t105549 : CertTree := (.branch false t144775 [(2,t144776),(6,t144777),(7,t144778)])
theorem t105549_ok : checkTreeNode 11 72 10 [2,9,0,1,5,8,0,0,3,4] [] [] t105549 = true := by
  dsimp only [t105549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144775_ok,t144776_ok,t144777_ok,t144778_ok]
  decide +kernel
def t105548 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t105548_ok : checkTreeNode 11 72 10 [2,0,0,1,5,8,0,0,3,4] [9] [] t105548 = true := by
  decide +kernel
def t105547 : CertTree := (.advance 0 2 t144774)
theorem t105547_ok : checkTreeNode 11 72 10 [2,8,0,1,5,0,0,9,3,4] [] [] t105547 = true := by
  dsimp only [t105547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144774_ok]
  decide +kernel
def t105546 : CertTree := (.advance 0 2 t144773)
theorem t105546_ok : checkTreeNode 11 72 10 [2,8,0,1,5,0,9,0,3,4] [] [] t105546 = true := by
  dsimp only [t105546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144773_ok]
  decide +kernel
def t105545 : CertTree := (.advance 0 2 t144772)
theorem t105545_ok : checkTreeNode 11 72 10 [2,8,0,1,5,9,0,0,3,4] [] [] t105545 = true := by
  dsimp only [t105545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144772_ok]
  decide +kernel
def t105544 : CertTree := (.conflictDup 0 2 2 4)
theorem t105544_ok : checkTreeNode 11 72 10 [2,8,9,1,5,0,0,0,3,4] [] [] t105544 = true := by
  decide +kernel
def t105543 : CertTree := (.dual 10001 [(556,p 0x55544731431882c518828c2),(555,p 0x5513c731431882c518828c2),(3889,p 0x89e318c)] [])
theorem t105543_ok : checkTreeNode 11 72 10 [2,8,0,1,5,0,0,0,3,4] [9] [] t105543 = true := by
  decide +kernel
def t66497 : CertTree := (.conflictDup 5 7 7 9)
theorem t66497_ok : checkTreeNode 11 72 9 [2,0,0,1,0,6,5,8,3,4] [] [] t66497 = true := by
  decide +kernel
def t66496 : CertTree := (.advance 3 5 t105585)
theorem t66496_ok : checkTreeNode 11 72 9 [2,0,0,1,8,6,5,0,3,4] [] [] t66496 = true := by
  dsimp only [t66496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105585_ok]
  decide +kernel
def t66495 : CertTree := (.advance 2 4 t105584)
theorem t66495_ok : checkTreeNode 11 72 9 [2,0,8,1,0,6,5,0,3,4] [] [] t66495 = true := by
  dsimp only [t66495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105584_ok]
  decide +kernel
def t66494 : CertTree := (.branch false t105580 [(2,t105581),(4,t105582),(7,t105583)])
theorem t66494_ok : checkTreeNode 11 72 9 [2,8,0,1,0,6,5,0,3,4] [] [] t66494 = true := by
  dsimp only [t66494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105580_ok,t105581_ok,t105582_ok,t105583_ok]
  decide +kernel
def t66493 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t66493_ok : checkTreeNode 11 72 9 [2,0,0,1,0,6,5,0,3,4] [8] [] t66493 = true := by
  decide +kernel
def t66492 : CertTree := (.branch false t105575 [(2,t105576),(4,t105577),(5,t105578),(7,t105579)])
theorem t66492_ok : checkTreeNode 11 72 9 [2,6,0,1,0,0,5,0,3,4] [] [] t66492 = true := by
  dsimp only [t66492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105575_ok,t105576_ok,t105577_ok,t105578_ok,t105579_ok]
  decide +kernel
def t66491 : CertTree := (.conflictDup 5 7 7 10)
theorem t66491_ok : checkTreeNode 11 72 9 [2,0,0,1,0,5,8,6,3,4] [] [] t66491 = true := by
  decide +kernel
def t66490 : CertTree := (.conflictDup 4 6 7 10)
theorem t66490_ok : checkTreeNode 11 72 9 [2,0,0,1,8,5,0,6,3,4] [] [] t66490 = true := by
  decide +kernel
def t66489 : CertTree := (.conflictDup 2 4 7 9)
theorem t66489_ok : checkTreeNode 11 72 9 [2,0,8,1,0,5,0,6,3,4] [] [] t66489 = true := by
  decide +kernel
def t66488 : CertTree := (.advance 7 9 t105574)
theorem t66488_ok : checkTreeNode 11 72 9 [2,8,0,1,0,5,0,6,3,4] [] [] t66488 = true := by
  dsimp only [t66488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105574_ok]
  decide +kernel
def t66487 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t66487_ok : checkTreeNode 11 72 9 [2,0,0,1,0,5,0,6,3,4] [8] [] t66487 = true := by
  decide +kernel
def t66486 : CertTree := (.conflictDup 5 7 7 9)
theorem t66486_ok : checkTreeNode 11 72 9 [2,0,0,1,0,5,6,8,3,4] [] [] t66486 = true := by
  decide +kernel
def t66485 : CertTree := (.advance 3 5 t105573)
theorem t66485_ok : checkTreeNode 11 72 9 [2,0,0,1,8,5,6,0,3,4] [] [] t66485 = true := by
  dsimp only [t66485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105573_ok]
  decide +kernel
def t66484 : CertTree := (.advance 2 4 t105572)
theorem t66484_ok : checkTreeNode 11 72 9 [2,0,8,1,0,5,6,0,3,4] [] [] t66484 = true := by
  dsimp only [t66484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105572_ok]
  decide +kernel
def t66483 : CertTree := (.branch false t105568 [(2,t105569),(4,t105570),(7,t105571)])
theorem t66483_ok : checkTreeNode 11 72 9 [2,8,0,1,0,5,6,0,3,4] [] [] t66483 = true := by
  dsimp only [t66483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105568_ok,t105569_ok,t105570_ok,t105571_ok]
  decide +kernel
def t66482 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t66482_ok : checkTreeNode 11 72 9 [2,0,0,1,0,5,6,0,3,4] [8] [] t66482 = true := by
  decide +kernel
def t66481 : CertTree := (.branch false t105563 [(2,t105564),(4,t105565),(6,t105566),(7,t105567)])
theorem t66481_ok : checkTreeNode 11 72 9 [2,6,0,1,0,5,0,0,3,4] [] [] t66481 = true := by
  dsimp only [t66481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105563_ok,t105564_ok,t105565_ok,t105566_ok,t105567_ok]
  decide +kernel
def t66480 : CertTree := (.branch false t105558 [(1,t105559),(2,t105560),(5,t105561),(6,t105562)])
theorem t66480_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,0,8,3,4] [] [] t66480 = true := by
  dsimp only [t66480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105558_ok,t105559_ok,t105560_ok,t105561_ok,t105562_ok]
  decide +kernel
def t66479 : CertTree := (.branch false t105553 [(1,t105554),(2,t105555),(5,t105556),(7,t105557)])
theorem t66479_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,8,0,3,4] [] [] t66479 = true := by
  dsimp only [t66479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105553_ok,t105554_ok,t105555_ok,t105556_ok,t105557_ok]
  decide +kernel
def t66478 : CertTree := (.branch false t105548 [(1,t105549),(2,t105550),(6,t105551),(7,t105552)])
theorem t66478_ok : checkTreeNode 11 72 9 [2,0,0,1,5,8,0,0,3,4] [] [] t66478 = true := by
  dsimp only [t66478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105548_ok,t105549_ok,t105550_ok,t105551_ok,t105552_ok]
  decide +kernel
def t66477 : CertTree := (.dual 8 [(1,p 0x5553c7314398818c3162882),(1,p 0x99e318c)] [])
theorem t66477_ok : checkTreeNode 11 72 9 [2,0,8,1,5,0,0,0,3,4] [] [] t66477 = true := by
  decide +kernel
def t66476 : CertTree := (.branch false t105543 [(2,t105544),(5,t105545),(6,t105546),(7,t105547)])
theorem t66476_ok : checkTreeNode 11 72 9 [2,8,0,1,5,0,0,0,3,4] [] [] t66476 = true := by
  dsimp only [t66476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105543_ok,t105544_ok,t105545_ok,t105546_ok,t105547_ok]
  decide +kernel
def t66475 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t66475_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,0,0,3,4] [8] [] t66475 = true := by
  decide +kernel
def t35240 : CertTree := (.branch false t66493 [(1,t66494),(2,t66495),(4,t66496),(7,t66497)])
theorem t35240_ok : checkTreeNode 11 72 8 [2,0,0,1,0,6,5,0,3,4] [] [] t35240 = true := by
  dsimp only [t35240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66493_ok,t66494_ok,t66495_ok,t66496_ok,t66497_ok]
  decide +kernel
def t35239 : CertTree := (.advance 0 2 t66492)
theorem t35239_ok : checkTreeNode 11 72 8 [2,6,0,1,0,0,5,0,3,4] [] [] t35239 = true := by
  dsimp only [t35239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66492_ok]
  decide +kernel
def t35238 : CertTree := (.branch false t66487 [(1,t66488),(2,t66489),(4,t66490),(6,t66491)])
theorem t35238_ok : checkTreeNode 11 72 8 [2,0,0,1,0,5,0,6,3,4] [] [] t35238 = true := by
  dsimp only [t35238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66487_ok,t66488_ok,t66489_ok,t66490_ok,t66491_ok]
  decide +kernel
def t35237 : CertTree := (.branch false t66482 [(1,t66483),(2,t66484),(4,t66485),(7,t66486)])
theorem t35237_ok : checkTreeNode 11 72 8 [2,0,0,1,0,5,6,0,3,4] [] [] t35237 = true := by
  dsimp only [t35237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66482_ok,t66483_ok,t66484_ok,t66485_ok,t66486_ok]
  decide +kernel
def t35236 : CertTree := (.advance 0 2 t66481)
theorem t35236_ok : checkTreeNode 11 72 8 [2,6,0,1,0,5,0,0,3,4] [] [] t35236 = true := by
  dsimp only [t35236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66481_ok]
  decide +kernel
def t35235 : CertTree := (.branch false t66475 [(1,t66476),(2,t66477),(5,t66478),(6,t66479),(7,t66480)])
theorem t35235_ok : checkTreeNode 11 72 8 [2,0,0,1,5,0,0,0,3,4] [] [] t35235 = true := by
  dsimp only [t35235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66475_ok,t66476_ok,t66477_ok,t66478_ok,t66479_ok,t66480_ok]
  decide +kernel
def t15827 : CertTree := (.dual 2 [(1,p 0xd2c529048a1082),(1,p 0x318c)] [])
theorem t15827_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,5,6,3,4] [] [] t15827 = true := by
  decide +kernel
def t15826 : CertTree := (.advance 8 10 t35240)
theorem t15826_ok : checkTreeNode 11 72 7 [2,0,0,1,0,6,5,0,3,4] [] [] t15826 = true := by
  dsimp only [t15826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35240_ok]
  decide +kernel
def t15825 : CertTree := (.conflictDup 3 5 8 10)
theorem t15825_ok : checkTreeNode 11 72 7 [2,0,0,1,6,0,5,0,3,4] [] [] t15825 = true := by
  decide +kernel
def t15824 : CertTree := (.conflictDup 2 4 8 10)
theorem t15824_ok : checkTreeNode 11 72 7 [2,0,6,1,0,0,5,0,3,4] [] [] t15824 = true := by
  decide +kernel
def t15823 : CertTree := (.advance 8 10 t35239)
theorem t15823_ok : checkTreeNode 11 72 7 [2,6,0,1,0,0,5,0,3,4] [] [] t15823 = true := by
  dsimp only [t15823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35239_ok]
  decide +kernel
def t15822 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t15822_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,5,0,3,4] [6] [] t15822 = true := by
  decide +kernel
def t15821 : CertTree := (.advance 8 10 t35238)
theorem t15821_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,0,6,3,4] [] [] t15821 = true := by
  dsimp only [t15821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35238_ok]
  decide +kernel
def t15820 : CertTree := (.advance 8 10 t35237)
theorem t15820_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,6,0,3,4] [] [] t15820 = true := by
  dsimp only [t15820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35237_ok]
  decide +kernel
def t15819 : CertTree := (.conflictDup 3 5 8 10)
theorem t15819_ok : checkTreeNode 11 72 7 [2,0,0,1,6,5,0,0,3,4] [] [] t15819 = true := by
  decide +kernel
def t15818 : CertTree := (.conflictDup 2 4 8 10)
theorem t15818_ok : checkTreeNode 11 72 7 [2,0,6,1,0,5,0,0,3,4] [] [] t15818 = true := by
  decide +kernel
def t15817 : CertTree := (.advance 8 10 t35236)
theorem t15817_ok : checkTreeNode 11 72 7 [2,6,0,1,0,5,0,0,3,4] [] [] t15817 = true := by
  dsimp only [t15817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35236_ok]
  decide +kernel
def t15816 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t15816_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,0,0,3,4] [6] [] t15816 = true := by
  decide +kernel
def t15815 : CertTree := (.advance 8 10 t35235)
theorem t15815_ok : checkTreeNode 11 72 7 [2,0,0,1,5,0,0,0,3,4] [] [] t15815 = true := by
  dsimp only [t15815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35235_ok]
  decide +kernel
def t5445 : CertTree := (.branch false t15822 [(1,t15823),(2,t15824),(4,t15825),(5,t15826),(7,t15827)])
theorem t5445_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,5,0,3,4] [] [] t5445 = true := by
  dsimp only [t5445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15822_ok,t15823_ok,t15824_ok,t15825_ok,t15826_ok,t15827_ok]
  decide +kernel
def t5444 : CertTree := (.branch false t15816 [(1,t15817),(2,t15818),(4,t15819),(6,t15820),(7,t15821)])
theorem t5444_ok : checkTreeNode 11 72 6 [2,0,0,1,0,5,0,0,3,4] [] [] t5444 = true := by
  dsimp only [t5444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15816_ok,t15817_ok,t15818_ok,t15819_ok,t15820_ok,t15821_ok]
  decide +kernel
def t5443 : CertTree := (.advance 3 5 t15815)
theorem t5443_ok : checkTreeNode 11 72 6 [2,0,0,1,5,0,0,0,3,4] [] [] t5443 = true := by
  dsimp only [t5443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15815_ok]
  decide +kernel
end Pure11L72
