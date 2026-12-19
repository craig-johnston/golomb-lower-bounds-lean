import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230578 : CertTree := (.conflictDup 1 5 6 10)
theorem t230578_ok : checkTreeNode 11 72 20 [1,7,9,11,3,10,5,19,2,4] [12] [] t230578 = true := by
  decide +kernel
def t230577 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230577_ok : checkTreeNode 11 72 20 [1,7,9,11,3,10,5,0,2,4] [19,12] [] t230577 = true := by
  decide +kernel
def t230415 : CertTree := (.conflictDup 1 4 7 10)
theorem t230415_ok : checkTreeNode 11 72 19 [1,8,5,11,12,3,7,18,2,4] [17] [] t230415 = true := by
  decide +kernel
def t230414 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230414_ok : checkTreeNode 11 72 19 [1,8,5,11,12,3,7,0,2,4] [18,17] [] t230414 = true := by
  decide +kernel
def t230411 : CertTree := (.branch false t230577 [(7,t230578)])
theorem t230411_ok : checkTreeNode 11 72 19 [1,7,9,11,3,10,5,0,2,4] [12] [] t230411 = true := by
  dsimp only [t230411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230577_ok,t230578_ok]
  decide +kernel
def t229980 : CertTree := (.conflictDup 3 5 7 10)
theorem t229980_ok : checkTreeNode 11 72 18 [1,8,5,11,12,3,7,17,2,4] [] [] t229980 = true := by
  decide +kernel
def t229979 : CertTree := (.branch false t230414 [(7,t230415)])
theorem t229979_ok : checkTreeNode 11 72 18 [1,8,5,11,12,3,7,0,2,4] [17] [] t229979 = true := by
  dsimp only [t229979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230414_ok,t230415_ok]
  decide +kernel
def t229978 : CertTree := (.conflictDup 2 5 7 10)
theorem t229978_ok : checkTreeNode 11 72 18 [1,8,5,11,7,3,12,17,2,4] [] [] t229978 = true := by
  decide +kernel
def t229977 : CertTree := (.dual 4 [(1,p 0x2a420e)] [])
theorem t229977_ok : checkTreeNode 11 72 18 [1,8,5,11,7,3,12,0,2,4] [17] [] t229977 = true := by
  decide +kernel
def t229976 : CertTree := (.conflictDup 3 6 7 10)
theorem t229976_ok : checkTreeNode 11 72 18 [1,9,5,7,13,3,8,17,2,4] [] [] t229976 = true := by
  decide +kernel
def t229975 : CertTree := (.dual 9 [(1,p 0x54a41c520c)] [])
theorem t229975_ok : checkTreeNode 11 72 18 [1,9,5,7,13,3,8,0,2,4] [17] [] t229975 = true := by
  decide +kernel
def t229967 : CertTree := (.advance 4 7 t230411)
theorem t229967_ok : checkTreeNode 11 72 18 [1,7,9,11,3,10,5,0,2,4] [12] [] t229967 = true := by
  dsimp only [t229967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230411_ok]
  decide +kernel
def t228918 : CertTree := (.branch false t229979 [(7,t229980)])
theorem t228918_ok : checkTreeNode 11 72 17 [1,8,5,11,12,3,7,0,2,4] [] [] t228918 = true := by
  dsimp only [t228918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229979_ok,t229980_ok]
  decide +kernel
def t228917 : CertTree := (.branch false t229977 [(7,t229978)])
theorem t228917_ok : checkTreeNode 11 72 17 [1,8,5,11,7,3,12,0,2,4] [] [] t228917 = true := by
  dsimp only [t228917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229977_ok,t229978_ok]
  decide +kernel
def t228916 : CertTree := (.branch false t229975 [(7,t229976)])
theorem t228916_ok : checkTreeNode 11 72 17 [1,9,5,7,13,3,8,0,2,4] [] [] t228916 = true := by
  dsimp only [t228916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229975_ok,t229976_ok]
  decide +kernel
def t228903 : CertTree := (.conflictDup 3 6 7 10)
theorem t228903_ok : checkTreeNode 11 72 17 [1,7,11,10,3,9,5,16,2,4] [15] [] t228903 = true := by
  decide +kernel
def t228902 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228902_ok : checkTreeNode 11 72 17 [1,7,11,10,3,9,5,0,2,4] [16,15] [] t228902 = true := by
  decide +kernel
def t228901 : CertTree := (.advance 0 3 t229967)
theorem t228901_ok : checkTreeNode 11 72 17 [1,7,9,11,3,10,5,0,2,4] [12] [] t228901 = true := by
  dsimp only [t228901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229967_ok]
  decide +kernel
def t226600 : CertTree := (.advance 2 4 t228918)
theorem t226600_ok : checkTreeNode 11 72 16 [1,8,5,11,12,3,7,0,2,4] [] [] t226600 = true := by
  dsimp only [t226600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228918_ok]
  decide +kernel
def t226599 : CertTree := (.advance 2 4 t228917)
theorem t226599_ok : checkTreeNode 11 72 16 [1,8,5,11,7,3,12,0,2,4] [] [] t226599 = true := by
  dsimp only [t226599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228917_ok]
  decide +kernel
def t226598 : CertTree := (.advance 4 6 t228916)
theorem t226598_ok : checkTreeNode 11 72 16 [1,9,5,7,13,3,8,0,2,4] [] [] t226598 = true := by
  dsimp only [t226598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228916_ok]
  decide +kernel
def t226583 : CertTree := (.conflictDup 1 5 5 10)
theorem t226583_ok : checkTreeNode 11 72 16 [1,15,8,9,3,10,14,5,2,4] [] [] t226583 = true := by
  decide +kernel
def t226582 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t226582_ok : checkTreeNode 11 72 16 [1,0,8,9,3,10,14,5,2,4] [15] [] t226582 = true := by
  decide +kernel
def t226581 : CertTree := (.conflictDup 2 4 7 10)
theorem t226581_ok : checkTreeNode 11 72 16 [1,7,11,10,3,9,5,15,2,4] [] [] t226581 = true := by
  decide +kernel
def t226580 : CertTree := (.branch false t228902 [(7,t228903)])
theorem t226580_ok : checkTreeNode 11 72 16 [1,7,11,10,3,9,5,0,2,4] [15] [] t226580 = true := by
  dsimp only [t226580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228902_ok,t228903_ok]
  decide +kernel
def t226579 : CertTree := (.conflictDup 0 3 7 10)
theorem t226579_ok : checkTreeNode 11 72 16 [1,7,13,9,3,11,5,15,2,4] [10] [] t226579 = true := by
  decide +kernel
def t226578 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226578_ok : checkTreeNode 11 72 16 [1,7,13,9,3,11,5,0,2,4] [15,10] [] t226578 = true := by
  decide +kernel
def t226577 : CertTree := (.advance 1 3 t228901)
theorem t226577_ok : checkTreeNode 11 72 16 [1,7,9,11,3,10,5,0,2,4] [12] [] t226577 = true := by
  dsimp only [t226577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228901_ok]
  decide +kernel
def t222091 : CertTree := (.advance 4 6 t226600)
theorem t222091_ok : checkTreeNode 11 72 15 [1,8,5,11,12,3,7,0,2,4] [] [] t222091 = true := by
  dsimp only [t222091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226600_ok]
  decide +kernel
def t222090 : CertTree := (.advance 5 7 t226599)
theorem t222090_ok : checkTreeNode 11 72 15 [1,8,5,11,7,3,12,0,2,4] [] [] t222090 = true := by
  dsimp only [t222090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226599_ok]
  decide +kernel
def t222089 : CertTree := (.advance 0 3 t226598)
theorem t222089_ok : checkTreeNode 11 72 15 [1,9,5,7,13,3,8,0,2,4] [] [] t222089 = true := by
  dsimp only [t222089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226598_ok]
  decide +kernel
def t222061 : CertTree := (.conflictDup 2 5 6 9)
theorem t222061_ok : checkTreeNode 11 72 15 [1,0,8,10,3,9,14,5,2,4] [] [] t222061 = true := by
  decide +kernel
def t222060 : CertTree := (.conflictDup 1 3 3 6)
theorem t222060_ok : checkTreeNode 11 72 15 [1,14,8,10,3,9,0,5,2,4] [] [] t222060 = true := by
  decide +kernel
def t222059 : CertTree := (.dual 1 [] [])
theorem t222059_ok : checkTreeNode 11 72 15 [1,0,8,10,3,9,0,5,2,4] [14] [] t222059 = true := by
  decide +kernel
def t222058 : CertTree := (.branch false t226582 [(1,t226583)])
theorem t222058_ok : checkTreeNode 11 72 15 [1,0,8,9,3,10,14,5,2,4] [] [] t222058 = true := by
  dsimp only [t222058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226582_ok,t226583_ok]
  decide +kernel
def t222057 : CertTree := (.conflictDup 1 3 3 6)
theorem t222057_ok : checkTreeNode 11 72 15 [1,14,8,9,3,10,0,5,2,4] [] [] t222057 = true := by
  decide +kernel
def t222056 : CertTree := (.dual 1 [] [])
theorem t222056_ok : checkTreeNode 11 72 15 [1,0,8,9,3,10,0,5,2,4] [14] [] t222056 = true := by
  decide +kernel
def t222055 : CertTree := (.conflictDup 2 4 6 9)
theorem t222055_ok : checkTreeNode 11 72 15 [1,9,8,13,3,12,14,5,2,4] [] [] t222055 = true := by
  decide +kernel
def t222054 : CertTree := (.dual 1 [] [])
theorem t222054_ok : checkTreeNode 11 72 15 [1,9,8,13,3,12,0,5,2,4] [14] [] t222054 = true := by
  decide +kernel
def t222053 : CertTree := (.conflictDup 1 5 5 8)
theorem t222053_ok : checkTreeNode 11 72 15 [1,9,8,12,3,13,14,5,2,4] [] [] t222053 = true := by
  decide +kernel
def t222052 : CertTree := (.dual 1 [] [])
theorem t222052_ok : checkTreeNode 11 72 15 [1,9,8,12,3,13,0,5,2,4] [14] [] t222052 = true := by
  decide +kernel
def t222051 : CertTree := (.conflictDup 0 3 7 10)
theorem t222051_ok : checkTreeNode 11 72 15 [1,8,11,13,3,7,5,14,2,4] [] [] t222051 = true := by
  decide +kernel
def t222050 : CertTree := (.dual 12 [(1,p 0xa94838a418520a)] [])
theorem t222050_ok : checkTreeNode 11 72 15 [1,8,11,13,3,7,5,0,2,4] [14] [] t222050 = true := by
  decide +kernel
def t222049 : CertTree := (.branch false t226580 [(7,t226581)])
theorem t222049_ok : checkTreeNode 11 72 15 [1,7,11,10,3,9,5,0,2,4] [] [] t222049 = true := by
  dsimp only [t222049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226580_ok,t226581_ok]
  decide +kernel
def t222048 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222048_ok : checkTreeNode 11 72 15 [1,7,0,9,3,10,5,14,2,4] [11] [] t222048 = true := by
  decide +kernel
def t222047 : CertTree := (.conflictDup 0 3 3 6)
theorem t222047_ok : checkTreeNode 11 72 15 [1,7,14,9,3,10,5,0,2,4] [11] [] t222047 = true := by
  decide +kernel
def t222046 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222046_ok : checkTreeNode 11 72 15 [1,7,0,9,3,10,5,0,2,4] [14,11] [] t222046 = true := by
  decide +kernel
def t222045 : CertTree := (.branch false t226578 [(7,t226579)])
theorem t222045_ok : checkTreeNode 11 72 15 [1,7,13,9,3,11,5,0,2,4] [10] [] t222045 = true := by
  dsimp only [t222045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226578_ok,t226579_ok]
  decide +kernel
def t222044 : CertTree := (.advance 5 7 t226577)
theorem t222044_ok : checkTreeNode 11 72 15 [1,7,9,11,3,10,5,0,2,4] [12] [] t222044 = true := by
  dsimp only [t222044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226577_ok]
  decide +kernel
def t211555 : CertTree := (.advance 0 3 t222091)
theorem t211555_ok : checkTreeNode 11 72 14 [1,8,5,11,12,3,7,0,2,4] [] [] t211555 = true := by
  dsimp only [t211555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222091_ok]
  decide +kernel
def t211554 : CertTree := (.advance 0 3 t222090)
theorem t211554_ok : checkTreeNode 11 72 14 [1,8,5,11,7,3,12,0,2,4] [] [] t211554 = true := by
  dsimp only [t211554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222090_ok]
  decide +kernel
def t211553 : CertTree := (.conflictDup 0 3 7 9)
theorem t211553_ok : checkTreeNode 11 72 14 [1,9,5,7,0,3,8,13,2,4] [] [] t211553 = true := by
  decide +kernel
def t211552 : CertTree := (.advance 1 3 t222089)
theorem t211552_ok : checkTreeNode 11 72 14 [1,9,5,7,13,3,8,0,2,4] [] [] t211552 = true := by
  dsimp only [t211552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222089_ok]
  decide +kernel
def t211551 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t211551_ok : checkTreeNode 11 72 14 [1,9,5,7,0,3,8,0,2,4] [13] [] t211551 = true := by
  decide +kernel
def t211460 : CertTree := (.branch false t222059 [(1,t222060),(6,t222061)])
theorem t211460_ok : checkTreeNode 11 72 14 [1,0,8,10,3,9,0,5,2,4] [] [] t211460 = true := by
  dsimp only [t211460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222059_ok,t222060_ok,t222061_ok]
  decide +kernel
def t211459 : CertTree := (.branch false t222056 [(1,t222057),(6,t222058)])
theorem t211459_ok : checkTreeNode 11 72 14 [1,0,8,9,3,10,0,5,2,4] [] [] t211459 = true := by
  dsimp only [t211459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222056_ok,t222057_ok,t222058_ok]
  decide +kernel
def t211458 : CertTree := (.conflictDup 0 3 6 8)
theorem t211458_ok : checkTreeNode 11 72 14 [1,9,8,0,3,12,13,5,2,4] [] [] t211458 = true := by
  decide +kernel
def t211457 : CertTree := (.branch false t222054 [(6,t222055)])
theorem t211457_ok : checkTreeNode 11 72 14 [1,9,8,13,3,12,0,5,2,4] [] [] t211457 = true := by
  dsimp only [t211457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222054_ok,t222055_ok]
  decide +kernel
def t211456 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t211456_ok : checkTreeNode 11 72 14 [1,9,8,0,3,12,0,5,2,4] [13] [] t211456 = true := by
  decide +kernel
def t211455 : CertTree := (.conflictDup 2 4 6 9)
theorem t211455_ok : checkTreeNode 11 72 14 [1,9,8,12,3,0,13,5,2,4] [] [] t211455 = true := by
  decide +kernel
def t211454 : CertTree := (.branch false t222052 [(6,t222053)])
theorem t211454_ok : checkTreeNode 11 72 14 [1,9,8,12,3,13,0,5,2,4] [] [] t211454 = true := by
  dsimp only [t211454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222052_ok,t222053_ok]
  decide +kernel
def t211453 : CertTree := (.dual 2 [(1,p 0x79a318a),(1,p 0x39ce)] [])
theorem t211453_ok : checkTreeNode 11 72 14 [1,9,8,12,3,0,0,5,2,4] [13] [] t211453 = true := by
  decide +kernel
def t211452 : CertTree := (.conflictDup 4 7 7 9)
theorem t211452_ok : checkTreeNode 11 72 14 [1,0,9,8,3,7,5,13,2,4] [] [] t211452 = true := by
  decide +kernel
def t211451 : CertTree := (.conflictDup 0 3 3 7)
theorem t211451_ok : checkTreeNode 11 72 14 [1,13,9,8,3,7,5,0,2,4] [] [] t211451 = true := by
  decide +kernel
def t211450 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t211450_ok : checkTreeNode 11 72 14 [1,0,9,8,3,7,5,0,2,4] [13] [] t211450 = true := by
  decide +kernel
def t211449 : CertTree := (.conflictDup 4 7 7 9)
theorem t211449_ok : checkTreeNode 11 72 14 [1,8,0,11,3,7,5,13,2,4] [] [] t211449 = true := by
  decide +kernel
def t211448 : CertTree := (.conflictDup 1 3 3 6)
theorem t211448_ok : checkTreeNode 11 72 14 [1,8,13,11,3,7,5,0,2,4] [] [] t211448 = true := by
  decide +kernel
def t211447 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t211447_ok : checkTreeNode 11 72 14 [1,8,0,11,3,7,5,0,2,4] [13] [] t211447 = true := by
  decide +kernel
def t211446 : CertTree := (.conflictDup 1 3 7 10)
theorem t211446_ok : checkTreeNode 11 72 14 [1,8,11,0,3,7,5,13,2,4] [] [] t211446 = true := by
  decide +kernel
def t211445 : CertTree := (.branch false t222050 [(7,t222051)])
theorem t211445_ok : checkTreeNode 11 72 14 [1,8,11,13,3,7,5,0,2,4] [] [] t211445 = true := by
  dsimp only [t211445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222050_ok,t222051_ok]
  decide +kernel
def t211444 : CertTree := (.dual 12 [(1,p 0x15290714830a41478c41852082902)] [])
theorem t211444_ok : checkTreeNode 11 72 14 [1,8,11,0,3,7,5,0,2,4] [13] [] t211444 = true := by
  decide +kernel
def t211443 : CertTree := (.advance 5 7 t222049)
theorem t211443_ok : checkTreeNode 11 72 14 [1,7,11,10,3,9,5,0,2,4] [] [] t211443 = true := by
  dsimp only [t211443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222049_ok]
  decide +kernel
def t211442 : CertTree := (.branch false t222046 [(2,t222047),(7,t222048)])
theorem t211442_ok : checkTreeNode 11 72 14 [1,7,0,9,3,10,5,0,2,4] [11] [] t211442 = true := by
  dsimp only [t211442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222046_ok,t222047_ok,t222048_ok]
  decide +kernel
def t211441 : CertTree := (.conflictDup 4 7 7 10)
theorem t211441_ok : checkTreeNode 11 72 14 [1,7,0,9,3,11,5,13,2,4] [10] [] t211441 = true := by
  decide +kernel
def t211440 : CertTree := (.advance 4 6 t222045)
theorem t211440_ok : checkTreeNode 11 72 14 [1,7,13,9,3,11,5,0,2,4] [10] [] t211440 = true := by
  dsimp only [t211440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222045_ok]
  decide +kernel
def t211439 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t211439_ok : checkTreeNode 11 72 14 [1,7,0,9,3,11,5,0,2,4] [13,10] [] t211439 = true := by
  decide +kernel
def t211438 : CertTree := (.advance 3 5 t222044)
theorem t211438_ok : checkTreeNode 11 72 14 [1,7,9,11,3,10,5,0,2,4] [12] [] t211438 = true := by
  dsimp only [t211438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222044_ok]
  decide +kernel
def t190863 : CertTree := (.conflictDup 3 6 6 9)
theorem t190863_ok : checkTreeNode 11 72 13 [1,0,5,10,8,3,12,7,2,4] [] [] t190863 = true := by
  decide +kernel
def t190862 : CertTree := (.conflictDup 0 2 7 10)
theorem t190862_ok : checkTreeNode 11 72 13 [1,12,5,10,8,3,0,7,2,4] [] [] t190862 = true := by
  decide +kernel
def t190861 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t190861_ok : checkTreeNode 11 72 13 [1,0,5,10,8,3,0,7,2,4] [12] [] t190861 = true := by
  decide +kernel
def t190860 : CertTree := (.conflictDup 4 7 7 10)
theorem t190860_ok : checkTreeNode 11 72 13 [1,0,5,9,8,3,7,12,2,4] [] [] t190860 = true := by
  decide +kernel
def t190859 : CertTree := (.conflictDup 0 3 4 7)
theorem t190859_ok : checkTreeNode 11 72 13 [1,12,5,9,8,3,7,0,2,4] [] [] t190859 = true := by
  decide +kernel
def t190858 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t190858_ok : checkTreeNode 11 72 13 [1,0,5,9,8,3,7,0,2,4] [12] [] t190858 = true := by
  decide +kernel
def t190857 : CertTree := (.conflictDup 0 3 7 9)
theorem t190857_ok : checkTreeNode 11 72 13 [1,8,5,11,0,3,7,12,2,4] [] [] t190857 = true := by
  decide +kernel
def t190856 : CertTree := (.advance 1 3 t211555)
theorem t190856_ok : checkTreeNode 11 72 13 [1,8,5,11,12,3,7,0,2,4] [] [] t190856 = true := by
  dsimp only [t190856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211555_ok]
  decide +kernel
def t190855 : CertTree := (.dual 2 [(1,p 0x9420294a)] [])
theorem t190855_ok : checkTreeNode 11 72 13 [1,8,5,11,0,3,7,0,2,4] [12] [] t190855 = true := by
  decide +kernel
def t190854 : CertTree := (.conflictDup 4 7 7 10)
theorem t190854_ok : checkTreeNode 11 72 13 [1,0,5,9,7,3,8,12,2,4] [] [] t190854 = true := by
  decide +kernel
def t190853 : CertTree := (.conflictDup 0 3 4 7)
theorem t190853_ok : checkTreeNode 11 72 13 [1,12,5,9,7,3,8,0,2,4] [] [] t190853 = true := by
  decide +kernel
def t190852 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t190852_ok : checkTreeNode 11 72 13 [1,0,5,9,7,3,8,0,2,4] [12] [] t190852 = true := by
  decide +kernel
def t190851 : CertTree := (.conflictDup 3 5 7 10)
theorem t190851_ok : checkTreeNode 11 72 13 [1,8,5,11,7,3,0,12,2,4] [] [] t190851 = true := by
  decide +kernel
def t190850 : CertTree := (.advance 1 3 t211554)
theorem t190850_ok : checkTreeNode 11 72 13 [1,8,5,11,7,3,12,0,2,4] [] [] t190850 = true := by
  dsimp only [t190850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211554_ok]
  decide +kernel
def t190849 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t190849_ok : checkTreeNode 11 72 13 [1,8,5,11,7,3,0,0,2,4] [12] [] t190849 = true := by
  decide +kernel
def t190848 : CertTree := (.branch false t211551 [(4,t211552),(7,t211553)])
theorem t190848_ok : checkTreeNode 11 72 13 [1,9,5,7,0,3,8,0,2,4] [] [] t190848 = true := by
  dsimp only [t190848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211551_ok,t211552_ok,t211553_ok]
  decide +kernel
def t190654 : CertTree := (.advance 3 5 t211460)
theorem t190654_ok : checkTreeNode 11 72 13 [1,0,8,10,3,9,0,5,2,4] [] [] t190654 = true := by
  dsimp only [t190654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211460_ok]
  decide +kernel
def t190653 : CertTree := (.advance 4 6 t211459)
theorem t190653_ok : checkTreeNode 11 72 13 [1,0,8,9,3,10,0,5,2,4] [] [] t190653 = true := by
  dsimp only [t190653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211459_ok]
  decide +kernel
def t190652 : CertTree := (.conflictDup 1 3 6 8)
theorem t190652_ok : checkTreeNode 11 72 13 [1,9,8,0,3,0,12,5,2,4] [] [] t190652 = true := by
  decide +kernel
def t190651 : CertTree := (.branch false t211456 [(3,t211457),(6,t211458)])
theorem t190651_ok : checkTreeNode 11 72 13 [1,9,8,0,3,12,0,5,2,4] [] [] t190651 = true := by
  dsimp only [t190651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211456_ok,t211457_ok,t211458_ok]
  decide +kernel
def t190650 : CertTree := (.branch false t211453 [(5,t211454),(6,t211455)])
theorem t190650_ok : checkTreeNode 11 72 13 [1,9,8,12,3,0,0,5,2,4] [] [] t190650 = true := by
  dsimp only [t190650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211453_ok,t211454_ok,t211455_ok]
  decide +kernel
def t190649 : CertTree := (.dual 16 [(1,p 0x154c931468c41852082902),(2,p 0x133463142908),(1,p 0x3463142908)] [])
theorem t190649_ok : checkTreeNode 11 72 13 [1,9,8,0,3,0,0,5,2,4] [12] [] t190649 = true := by
  decide +kernel
def t190648 : CertTree := (.branch false t211450 [(1,t211451),(7,t211452)])
theorem t190648_ok : checkTreeNode 11 72 13 [1,0,9,8,3,7,5,0,2,4] [] [] t190648 = true := by
  dsimp only [t190648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211450_ok,t211451_ok,t211452_ok]
  decide +kernel
def t190647 : CertTree := (.branch false t211447 [(2,t211448),(7,t211449)])
theorem t190647_ok : checkTreeNode 11 72 13 [1,8,0,11,3,7,5,0,2,4] [] [] t190647 = true := by
  dsimp only [t190647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211447_ok,t211448_ok,t211449_ok]
  decide +kernel
def t190646 : CertTree := (.branch false t211444 [(3,t211445),(7,t211446)])
theorem t190646_ok : checkTreeNode 11 72 13 [1,8,11,0,3,7,5,0,2,4] [] [] t190646 = true := by
  dsimp only [t190646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211444_ok,t211445_ok,t211446_ok]
  decide +kernel
def t190645 : CertTree := (.conflictDup 5 7 7 10)
theorem t190645_ok : checkTreeNode 11 72 13 [1,8,0,7,3,12,5,11,2,4] [] [] t190645 = true := by
  decide +kernel
def t190644 : CertTree := (.conflictDup 2 5 6 10)
theorem t190644_ok : checkTreeNode 11 72 13 [1,8,12,7,3,0,5,11,2,4] [] [] t190644 = true := by
  decide +kernel
def t190643 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t190643_ok : checkTreeNode 11 72 13 [1,8,0,7,3,0,5,11,2,4] [12] [] t190643 = true := by
  decide +kernel
def t190642 : CertTree := (.conflictDup 4 6 7 9)
theorem t190642_ok : checkTreeNode 11 72 13 [1,8,0,7,3,11,5,12,2,4] [] [] t190642 = true := by
  decide +kernel
def t190641 : CertTree := (.conflictDup 2 4 4 7)
theorem t190641_ok : checkTreeNode 11 72 13 [1,8,12,7,3,11,5,0,2,4] [] [] t190641 = true := by
  decide +kernel
def t190640 : CertTree := (.dual 10002 [(833,p 0x2a520e2c418820c2),(834,p 0x2a520e2c318818c2)] [])
theorem t190640_ok : checkTreeNode 11 72 13 [1,8,0,7,3,11,5,0,2,4] [12] [] t190640 = true := by
  decide +kernel
def t190639 : CertTree := (.conflictDup 2 4 7 10)
theorem t190639_ok : checkTreeNode 11 72 13 [1,8,11,7,3,0,5,12,2,4] [] [] t190639 = true := by
  decide +kernel
def t190638 : CertTree := (.conflictDup 0 3 4 7)
theorem t190638_ok : checkTreeNode 11 72 13 [1,8,11,7,3,12,5,0,2,4] [] [] t190638 = true := by
  decide +kernel
def t190637 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t190637_ok : checkTreeNode 11 72 13 [1,8,11,7,3,0,5,0,2,4] [12] [] t190637 = true := by
  decide +kernel
def t190636 : CertTree := (.conflictDup 2 5 7 10)
theorem t190636_ok : checkTreeNode 11 72 13 [1,9,7,8,3,0,5,12,2,4] [] [] t190636 = true := by
  decide +kernel
def t190635 : CertTree := (.conflictDup 0 3 5 7)
theorem t190635_ok : checkTreeNode 11 72 13 [1,9,7,8,3,12,5,0,2,4] [] [] t190635 = true := by
  decide +kernel
def t190634 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t190634_ok : checkTreeNode 11 72 13 [1,9,7,8,3,0,5,0,2,4] [12] [] t190634 = true := by
  decide +kernel
def t190633 : CertTree := (.conflictDup 4 6 7 10)
theorem t190633_ok : checkTreeNode 11 72 13 [1,7,0,10,3,12,5,9,2,4] [] [] t190633 = true := by
  decide +kernel
def t190632 : CertTree := (.conflictDup 0 3 6 10)
theorem t190632_ok : checkTreeNode 11 72 13 [1,7,12,10,3,0,5,9,2,4] [] [] t190632 = true := by
  decide +kernel
def t190631 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190631_ok : checkTreeNode 11 72 13 [1,7,0,10,3,0,5,9,2,4] [12] [] t190631 = true := by
  decide +kernel
def t190630 : CertTree := (.conflictDup 4 6 7 10)
theorem t190630_ok : checkTreeNode 11 72 13 [1,7,10,0,3,12,5,9,2,4] [] [] t190630 = true := by
  decide +kernel
def t190629 : CertTree := (.conflictDup 3 5 7 10)
theorem t190629_ok : checkTreeNode 11 72 13 [1,7,10,12,3,0,5,9,2,4] [] [] t190629 = true := by
  decide +kernel
def t190628 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t190628_ok : checkTreeNode 11 72 13 [1,7,10,0,3,0,5,9,2,4] [12] [] t190628 = true := by
  decide +kernel
def t190627 : CertTree := (.advance 3 5 t211443)
theorem t190627_ok : checkTreeNode 11 72 13 [1,7,11,10,3,9,5,0,2,4] [] [] t190627 = true := by
  dsimp only [t190627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211443_ok]
  decide +kernel
def t190626 : CertTree := (.advance 4 6 t211442)
theorem t190626_ok : checkTreeNode 11 72 13 [1,7,0,9,3,10,5,0,2,4] [11] [] t190626 = true := by
  dsimp only [t190626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211442_ok]
  decide +kernel
def t190625 : CertTree := (.branch false t211439 [(2,t211440),(7,t211441)])
theorem t190625_ok : checkTreeNode 11 72 13 [1,7,0,9,3,11,5,0,2,4] [10] [] t190625 = true := by
  dsimp only [t190625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211439_ok,t211440_ok,t211441_ok]
  decide +kernel
def t190624 : CertTree := (.conflictDup 4 7 7 10)
theorem t190624_ok : checkTreeNode 11 72 13 [1,7,9,11,3,10,5,12,2,4] [] [] t190624 = true := by
  decide +kernel
def t190623 : CertTree := (.advance 4 6 t211438)
theorem t190623_ok : checkTreeNode 11 72 13 [1,7,9,11,3,10,5,0,2,4] [12] [] t190623 = true := by
  dsimp only [t190623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211438_ok]
  decide +kernel
def t190622 : CertTree := (.conflictDup 4 7 7 10)
theorem t190622_ok : checkTreeNode 11 72 13 [1,7,9,0,3,10,5,12,2,4] [11] [] t190622 = true := by
  decide +kernel
def t190621 : CertTree := (.conflictDup 3 5 5 7)
theorem t190621_ok : checkTreeNode 11 72 13 [1,7,9,12,3,10,5,0,2,4] [11] [] t190621 = true := by
  decide +kernel
def t190620 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t190620_ok : checkTreeNode 11 72 13 [1,7,9,0,3,10,5,0,2,4] [12,11] [] t190620 = true := by
  decide +kernel
def t161180 : CertTree := (.branch false t190861 [(1,t190862),(6,t190863)])
theorem t161180_ok : checkTreeNode 11 72 12 [1,0,5,10,8,3,0,7,2,4] [] [] t161180 = true := by
  dsimp only [t161180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190861_ok,t190862_ok,t190863_ok]
  decide +kernel
def t161179 : CertTree := (.branch false t190858 [(1,t190859),(7,t190860)])
theorem t161179_ok : checkTreeNode 11 72 12 [1,0,5,9,8,3,7,0,2,4] [] [] t161179 = true := by
  dsimp only [t161179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190858_ok,t190859_ok,t190860_ok]
  decide +kernel
def t161178 : CertTree := (.conflictDup 3 5 7 10)
theorem t161178_ok : checkTreeNode 11 72 12 [1,0,5,8,9,3,7,11,2,4] [] [] t161178 = true := by
  decide +kernel
def t161177 : CertTree := (.conflictDup 0 2 4 6)
theorem t161177_ok : checkTreeNode 11 72 12 [1,11,5,8,9,3,7,0,2,4] [] [] t161177 = true := by
  decide +kernel
def t161176 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161176_ok : checkTreeNode 11 72 12 [1,0,5,8,9,3,7,0,2,4] [11] [] t161176 = true := by
  decide +kernel
def t161175 : CertTree := (.conflictDup 1 3 7 9)
theorem t161175_ok : checkTreeNode 11 72 12 [1,8,5,0,0,3,7,11,2,4] [] [] t161175 = true := by
  decide +kernel
def t161174 : CertTree := (.conflictDup 0 3 4 6)
theorem t161174_ok : checkTreeNode 11 72 12 [1,8,5,0,11,3,7,0,2,4] [] [] t161174 = true := by
  decide +kernel
def t161173 : CertTree := (.branch false t190855 [(4,t190856),(7,t190857)])
theorem t161173_ok : checkTreeNode 11 72 12 [1,8,5,11,0,3,7,0,2,4] [] [] t161173 = true := by
  dsimp only [t161173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190855_ok,t190856_ok,t190857_ok]
  decide +kernel
def t161172 : CertTree := (.dual 8 [(1,p 0x2a520e21061e68a41842082102),(1,p 0x21081a2108)] [])
theorem t161172_ok : checkTreeNode 11 72 12 [1,8,5,0,0,3,7,0,2,4] [11] [] t161172 = true := by
  decide +kernel
def t161171 : CertTree := (.branch false t190852 [(1,t190853),(7,t190854)])
theorem t161171_ok : checkTreeNode 11 72 12 [1,0,5,9,7,3,8,0,2,4] [] [] t161171 = true := by
  dsimp only [t161171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190852_ok,t190853_ok,t190854_ok]
  decide +kernel
def t161170 : CertTree := (.conflictDup 2 4 7 9)
theorem t161170_ok : checkTreeNode 11 72 12 [1,0,5,8,7,3,9,11,2,4] [] [] t161170 = true := by
  decide +kernel
def t161169 : CertTree := (.conflictDup 0 2 5 7)
theorem t161169_ok : checkTreeNode 11 72 12 [1,11,5,8,7,3,9,0,2,4] [] [] t161169 = true := by
  decide +kernel
def t161168 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161168_ok : checkTreeNode 11 72 12 [1,0,5,8,7,3,9,0,2,4] [11] [] t161168 = true := by
  decide +kernel
def t161167 : CertTree := (.conflictDup 1 3 7 9)
theorem t161167_ok : checkTreeNode 11 72 12 [1,8,5,0,7,3,0,11,2,4] [] [] t161167 = true := by
  decide +kernel
def t161166 : CertTree := (.conflictDup 0 3 5 7)
theorem t161166_ok : checkTreeNode 11 72 12 [1,8,5,0,7,3,11,0,2,4] [] [] t161166 = true := by
  decide +kernel
def t161165 : CertTree := (.branch false t190849 [(6,t190850),(7,t190851)])
theorem t161165_ok : checkTreeNode 11 72 12 [1,8,5,11,7,3,0,0,2,4] [] [] t161165 = true := by
  dsimp only [t161165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190849_ok,t190850_ok,t190851_ok]
  decide +kernel
def t161164 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t161164_ok : checkTreeNode 11 72 12 [1,8,5,0,7,3,0,0,2,4] [11] [] t161164 = true := by
  decide +kernel
def t161163 : CertTree := (.advance 2 4 t190848)
theorem t161163_ok : checkTreeNode 11 72 12 [1,9,5,7,0,3,8,0,2,4] [] [] t161163 = true := by
  dsimp only [t161163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190848_ok]
  decide +kernel
def t160968 : CertTree := (.advance 4 6 t190654)
theorem t160968_ok : checkTreeNode 11 72 12 [1,0,8,10,3,9,0,5,2,4] [] [] t160968 = true := by
  dsimp only [t160968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190654_ok]
  decide +kernel
def t160967 : CertTree := (.advance 3 5 t190653)
theorem t160967_ok : checkTreeNode 11 72 12 [1,0,8,9,3,10,0,5,2,4] [] [] t160967 = true := by
  dsimp only [t160967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190653_ok]
  decide +kernel
def t160966 : CertTree := (.branch false t190649 [(3,t190650),(5,t190651),(6,t190652)])
theorem t160966_ok : checkTreeNode 11 72 12 [1,9,8,0,3,0,0,5,2,4] [] [] t160966 = true := by
  dsimp only [t160966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190649_ok,t190650_ok,t190651_ok,t190652_ok]
  decide +kernel
def t160965 : CertTree := (.advance 5 7 t190648)
theorem t160965_ok : checkTreeNode 11 72 12 [1,0,9,8,3,7,5,0,2,4] [] [] t160965 = true := by
  dsimp only [t160965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190648_ok]
  decide +kernel
def t160964 : CertTree := (.dual 10001 [(1429,p 0xb24318818c2),(4285,p 0x1218c6)] [])
theorem t160964_ok : checkTreeNode 11 72 12 [1,8,0,0,3,7,5,11,2,4] [] [] t160964 = true := by
  decide +kernel
def t160963 : CertTree := (.advance 5 7 t190647)
theorem t160963_ok : checkTreeNode 11 72 12 [1,8,0,11,3,7,5,0,2,4] [] [] t160963 = true := by
  dsimp only [t160963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190647_ok]
  decide +kernel
def t160962 : CertTree := (.advance 5 7 t190646)
theorem t160962_ok : checkTreeNode 11 72 12 [1,8,11,0,3,7,5,0,2,4] [] [] t160962 = true := by
  dsimp only [t160962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190646_ok]
  decide +kernel
def t160961 : CertTree := (.dual 10003 [(1429,p 0x15290710830b24318818c2),(4285,p 0x1218c6)] [])
theorem t160961_ok : checkTreeNode 11 72 12 [1,8,0,0,3,7,5,0,2,4] [11] [] t160961 = true := by
  decide +kernel
def t160960 : CertTree := (.conflictDup 4 7 7 10)
theorem t160960_ok : checkTreeNode 11 72 12 [1,0,8,7,3,9,5,11,2,4] [] [] t160960 = true := by
  decide +kernel
def t160959 : CertTree := (.conflictDup 0 2 4 6)
theorem t160959_ok : checkTreeNode 11 72 12 [1,11,8,7,3,9,5,0,2,4] [] [] t160959 = true := by
  decide +kernel
def t160958 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t160958_ok : checkTreeNode 11 72 12 [1,0,8,7,3,9,5,0,2,4] [11] [] t160958 = true := by
  decide +kernel
def t160957 : CertTree := (.branch false t190643 [(2,t190644),(5,t190645)])
theorem t160957_ok : checkTreeNode 11 72 12 [1,8,0,7,3,0,5,11,2,4] [] [] t160957 = true := by
  dsimp only [t160957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190643_ok,t190644_ok,t190645_ok]
  decide +kernel
def t160956 : CertTree := (.branch false t190640 [(2,t190641),(7,t190642)])
theorem t160956_ok : checkTreeNode 11 72 12 [1,8,0,7,3,11,5,0,2,4] [] [] t160956 = true := by
  dsimp only [t160956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190640_ok,t190641_ok,t190642_ok]
  decide +kernel
def t160955 : CertTree := (.branch false t190637 [(5,t190638),(7,t190639)])
theorem t160955_ok : checkTreeNode 11 72 12 [1,8,11,7,3,0,5,0,2,4] [] [] t160955 = true := by
  dsimp only [t160955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190637_ok,t190638_ok,t190639_ok]
  decide +kernel
def t160954 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t160954_ok : checkTreeNode 11 72 12 [1,8,0,7,3,0,5,0,2,4] [11] [] t160954 = true := by
  decide +kernel
def t160953 : CertTree := (.branch false t190634 [(5,t190635),(7,t190636)])
theorem t160953_ok : checkTreeNode 11 72 12 [1,9,7,8,3,0,5,0,2,4] [] [] t160953 = true := by
  dsimp only [t160953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190634_ok,t190635_ok,t190636_ok]
  decide +kernel
def t160952 : CertTree := (.conflictDup 2 4 7 10)
theorem t160952_ok : checkTreeNode 11 72 12 [1,8,7,10,3,0,5,11,2,4] [] [] t160952 = true := by
  decide +kernel
def t160951 : CertTree := (.conflictDup 0 3 5 7)
theorem t160951_ok : checkTreeNode 11 72 12 [1,8,7,10,3,11,5,0,2,4] [] [] t160951 = true := by
  decide +kernel
def t160950 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t160950_ok : checkTreeNode 11 72 12 [1,8,7,10,3,0,5,0,2,4] [11] [] t160950 = true := by
  decide +kernel
def t160949 : CertTree := (.branch false t190631 [(2,t190632),(5,t190633)])
theorem t160949_ok : checkTreeNode 11 72 12 [1,7,0,10,3,0,5,9,2,4] [] [] t160949 = true := by
  dsimp only [t160949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190631_ok,t190632_ok,t190633_ok]
  decide +kernel
def t160948 : CertTree := (.branch false t190628 [(3,t190629),(5,t190630)])
theorem t160948_ok : checkTreeNode 11 72 12 [1,7,10,0,3,0,5,9,2,4] [] [] t160948 = true := by
  dsimp only [t160948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190628_ok,t190629_ok,t190630_ok]
  decide +kernel
def t160947 : CertTree := (.conflictDup 4 7 7 10)
theorem t160947_ok : checkTreeNode 11 72 12 [1,7,0,10,3,9,5,11,2,4] [] [] t160947 = true := by
  decide +kernel
def t160946 : CertTree := (.advance 4 6 t190627)
theorem t160946_ok : checkTreeNode 11 72 12 [1,7,11,10,3,9,5,0,2,4] [] [] t160946 = true := by
  dsimp only [t160946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190627_ok]
  decide +kernel
def t160945 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t160945_ok : checkTreeNode 11 72 12 [1,7,0,10,3,9,5,0,2,4] [11] [] t160945 = true := by
  decide +kernel
def t160944 : CertTree := (.conflictDup 4 6 7 9)
theorem t160944_ok : checkTreeNode 11 72 12 [1,7,0,9,3,10,5,11,2,4] [] [] t160944 = true := by
  decide +kernel
def t160943 : CertTree := (.conflictDup 1 3 4 7)
theorem t160943_ok : checkTreeNode 11 72 12 [1,7,11,9,3,10,5,0,2,4] [] [] t160943 = true := by
  decide +kernel
def t160942 : CertTree := (.advance 3 5 t190626)
theorem t160942_ok : checkTreeNode 11 72 12 [1,7,0,9,3,10,5,0,2,4] [11] [] t160942 = true := by
  dsimp only [t160942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190626_ok]
  decide +kernel
def t160941 : CertTree := (.conflictDup 1 3 7 10)
theorem t160941_ok : checkTreeNode 11 72 12 [1,7,10,9,3,0,5,11,2,4] [] [] t160941 = true := by
  decide +kernel
def t160940 : CertTree := (.conflictDup 2 4 4 7)
theorem t160940_ok : checkTreeNode 11 72 12 [1,7,10,9,3,11,5,0,2,4] [] [] t160940 = true := by
  decide +kernel
def t160939 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t160939_ok : checkTreeNode 11 72 12 [1,7,10,9,3,0,5,0,2,4] [11] [] t160939 = true := by
  decide +kernel
def t160938 : CertTree := (.dual 2 [(1,p 0x34631418c6),(1,p 0x18c6)] [])
theorem t160938_ok : checkTreeNode 11 72 12 [1,7,0,9,3,0,5,11,2,4] [10] [] t160938 = true := by
  decide +kernel
def t160937 : CertTree := (.advance 3 5 t190625)
theorem t160937_ok : checkTreeNode 11 72 12 [1,7,0,9,3,11,5,0,2,4] [10] [] t160937 = true := by
  dsimp only [t160937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190625_ok]
  decide +kernel
def t160936 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t160936_ok : checkTreeNode 11 72 12 [1,7,11,9,3,0,5,0,2,4] [10] [] t160936 = true := by
  decide +kernel
def t160935 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t160935_ok : checkTreeNode 11 72 12 [1,7,0,9,3,0,5,0,2,4] [11,10] [] t160935 = true := by
  decide +kernel
def t160934 : CertTree := (.conflictDup 0 3 7 10)
theorem t160934_ok : checkTreeNode 11 72 12 [1,7,9,0,3,10,5,11,2,4] [] [] t160934 = true := by
  decide +kernel
def t160933 : CertTree := (.branch false t190623 [(7,t190624)])
theorem t160933_ok : checkTreeNode 11 72 12 [1,7,9,11,3,10,5,0,2,4] [] [] t160933 = true := by
  dsimp only [t160933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190623_ok,t190624_ok]
  decide +kernel
def t160932 : CertTree := (.branch false t190620 [(3,t190621),(7,t190622)])
theorem t160932_ok : checkTreeNode 11 72 12 [1,7,9,0,3,10,5,0,2,4] [11] [] t160932 = true := by
  dsimp only [t160932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190620_ok,t190621_ok,t190622_ok]
  decide +kernel
def t160931 : CertTree := (.conflictDup 0 3 7 10)
theorem t160931_ok : checkTreeNode 11 72 12 [1,7,9,10,3,0,5,11,2,4] [] [] t160931 = true := by
  decide +kernel
def t160930 : CertTree := (.conflictDup 1 3 5 7)
theorem t160930_ok : checkTreeNode 11 72 12 [1,7,9,10,3,11,5,0,2,4] [] [] t160930 = true := by
  decide +kernel
def t160929 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t160929_ok : checkTreeNode 11 72 12 [1,7,9,10,3,0,5,0,2,4] [11] [] t160929 = true := by
  decide +kernel
def t160928 : CertTree := (.conflictDup 0 3 7 10)
theorem t160928_ok : checkTreeNode 11 72 12 [1,7,9,0,3,0,5,11,2,4] [10] [] t160928 = true := by
  decide +kernel
def t160927 : CertTree := (.conflictDup 1 3 5 7)
theorem t160927_ok : checkTreeNode 11 72 12 [1,7,9,0,3,11,5,0,2,4] [10] [] t160927 = true := by
  decide +kernel
def t160926 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t160926_ok : checkTreeNode 11 72 12 [1,7,9,11,3,0,5,0,2,4] [10] [] t160926 = true := by
  decide +kernel
def t160925 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t160925_ok : checkTreeNode 11 72 12 [1,7,9,0,3,0,5,0,2,4] [11,10] [] t160925 = true := by
  decide +kernel
def t124836 : CertTree := (.conflictDup 5 7 7 10)
theorem t124836_ok : checkTreeNode 11 72 11 [1,0,5,0,8,3,10,7,2,4] [] [] t124836 = true := by
  decide +kernel
def t124835 : CertTree := (.advance 4 6 t161180)
theorem t124835_ok : checkTreeNode 11 72 11 [1,0,5,10,8,3,0,7,2,4] [] [] t124835 = true := by
  dsimp only [t124835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161180_ok]
  decide +kernel
def t124834 : CertTree := (.conflictDup 0 2 4 6)
theorem t124834_ok : checkTreeNode 11 72 11 [1,10,5,0,8,3,0,7,2,4] [] [] t124834 = true := by
  decide +kernel
def t124833 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(476,p 0x78e730d14830e1882),(953,p 0x78e730910830e1882)] [])
theorem t124833_ok : checkTreeNode 11 72 11 [1,0,5,0,8,3,0,7,2,4] [10] [] t124833 = true := by
  decide +kernel
def t124832 : CertTree := (.advance 4 6 t161179)
theorem t124832_ok : checkTreeNode 11 72 11 [1,0,5,9,8,3,7,0,2,4] [] [] t124832 = true := by
  dsimp only [t124832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161179_ok]
  decide +kernel
def t124831 : CertTree := (.branch false t161176 [(1,t161177),(7,t161178)])
theorem t124831_ok : checkTreeNode 11 72 11 [1,0,5,8,9,3,7,0,2,4] [] [] t124831 = true := by
  dsimp only [t124831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161176_ok,t161177_ok,t161178_ok]
  decide +kernel
def t124830 : CertTree := (.branch false t161172 [(3,t161173),(4,t161174),(7,t161175)])
theorem t124830_ok : checkTreeNode 11 72 11 [1,8,5,0,0,3,7,0,2,4] [] [] t124830 = true := by
  dsimp only [t124830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161172_ok,t161173_ok,t161174_ok,t161175_ok]
  decide +kernel
def t124829 : CertTree := (.advance 5 7 t161171)
theorem t124829_ok : checkTreeNode 11 72 11 [1,0,5,9,7,3,8,0,2,4] [] [] t124829 = true := by
  dsimp only [t124829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161171_ok]
  decide +kernel
def t124828 : CertTree := (.branch false t161168 [(1,t161169),(7,t161170)])
theorem t124828_ok : checkTreeNode 11 72 11 [1,0,5,8,7,3,9,0,2,4] [] [] t124828 = true := by
  dsimp only [t124828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161168_ok,t161169_ok,t161170_ok]
  decide +kernel
def t124827 : CertTree := (.branch false t161164 [(3,t161165),(6,t161166),(7,t161167)])
theorem t124827_ok : checkTreeNode 11 72 11 [1,8,5,0,7,3,0,0,2,4] [] [] t124827 = true := by
  dsimp only [t124827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161164_ok,t161165_ok,t161166_ok,t161167_ok]
  decide +kernel
def t124826 : CertTree := (.advance 5 7 t161163)
theorem t124826_ok : checkTreeNode 11 72 11 [1,9,5,7,0,3,8,0,2,4] [] [] t124826 = true := by
  dsimp only [t124826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161163_ok]
  decide +kernel
def t124825 : CertTree := (.conflictDup 2 4 7 9)
theorem t124825_ok : checkTreeNode 11 72 11 [1,8,5,7,0,3,0,10,2,4] [] [] t124825 = true := by
  decide +kernel
def t124824 : CertTree := (.conflictDup 1 3 5 7)
theorem t124824_ok : checkTreeNode 11 72 11 [1,8,5,7,0,3,10,0,2,4] [] [] t124824 = true := by
  decide +kernel
def t124823 : CertTree := (.conflictDup 1 3 4 6)
theorem t124823_ok : checkTreeNode 11 72 11 [1,8,5,7,10,3,0,0,2,4] [] [] t124823 = true := by
  decide +kernel
def t124822 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t124822_ok : checkTreeNode 11 72 11 [1,8,5,7,0,3,0,0,2,4] [10] [] t124822 = true := by
  decide +kernel
def t124821 : CertTree := (.conflictDup 1 3 7 9)
theorem t124821_ok : checkTreeNode 11 72 11 [1,7,5,9,0,3,0,10,2,4] [] [] t124821 = true := by
  decide +kernel
def t124820 : CertTree := (.conflictDup 0 3 5 7)
theorem t124820_ok : checkTreeNode 11 72 11 [1,7,5,9,0,3,10,0,2,4] [] [] t124820 = true := by
  decide +kernel
def t124819 : CertTree := (.conflictDup 0 3 4 6)
theorem t124819_ok : checkTreeNode 11 72 11 [1,7,5,9,10,3,0,0,2,4] [] [] t124819 = true := by
  decide +kernel
def t124818 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t124818_ok : checkTreeNode 11 72 11 [1,7,5,9,0,3,0,0,2,4] [10] [] t124818 = true := by
  decide +kernel
def t124642 : CertTree := (.dual 10001 [(1667,p 0xd14830e1882),(833,p 0x14840e1882)] [])
theorem t124642_ok : checkTreeNode 11 72 11 [1,0,8,0,3,10,9,5,2,4] [] [] t124642 = true := by
  decide +kernel
def t124641 : CertTree := (.dual 2 [(1,p 0xd18c50a1082)] [])
theorem t124641_ok : checkTreeNode 11 72 11 [1,0,8,10,3,0,9,5,2,4] [] [] t124641 = true := by
  decide +kernel
def t124640 : CertTree := (.conflictDup 0 2 7 10)
theorem t124640_ok : checkTreeNode 11 72 11 [1,10,8,0,3,0,9,5,2,4] [] [] t124640 = true := by
  decide +kernel
def t124639 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t124639_ok : checkTreeNode 11 72 11 [1,0,8,0,3,0,9,5,2,4] [10] [] t124639 = true := by
  decide +kernel
def t124638 : CertTree := (.dual 10001 [(1667,p 0xd14830e1882),(833,p 0x14840e1882)] [])
theorem t124638_ok : checkTreeNode 11 72 11 [1,0,8,0,3,9,10,5,2,4] [] [] t124638 = true := by
  decide +kernel
def t124637 : CertTree := (.advance 7 10 t160968)
theorem t124637_ok : checkTreeNode 11 72 11 [1,0,8,10,3,9,0,5,2,4] [] [] t124637 = true := by
  dsimp only [t124637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160968_ok]
  decide +kernel
def t124636 : CertTree := (.conflictDup 0 2 7 10)
theorem t124636_ok : checkTreeNode 11 72 11 [1,10,8,0,3,9,0,5,2,4] [] [] t124636 = true := by
  decide +kernel
def t124635 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t124635_ok : checkTreeNode 11 72 11 [1,0,8,0,3,9,0,5,2,4] [10] [] t124635 = true := by
  decide +kernel
def t124634 : CertTree := (.conflictDup 2 4 6 9)
theorem t124634_ok : checkTreeNode 11 72 11 [1,0,8,9,3,0,10,5,2,4] [] [] t124634 = true := by
  decide +kernel
def t124633 : CertTree := (.advance 7 10 t160967)
theorem t124633_ok : checkTreeNode 11 72 11 [1,0,8,9,3,10,0,5,2,4] [] [] t124633 = true := by
  dsimp only [t124633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160967_ok]
  decide +kernel
def t124632 : CertTree := (.conflictDup 0 2 7 10)
theorem t124632_ok : checkTreeNode 11 72 11 [1,10,8,9,3,0,0,5,2,4] [] [] t124632 = true := by
  decide +kernel
def t124631 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t124631_ok : checkTreeNode 11 72 11 [1,0,8,9,3,0,0,5,2,4] [10] [] t124631 = true := by
  decide +kernel
def t124630 : CertTree := (.advance 7 10 t160966)
theorem t124630_ok : checkTreeNode 11 72 11 [1,9,8,0,3,0,0,5,2,4] [] [] t124630 = true := by
  dsimp only [t124630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160966_ok]
  decide +kernel
def t124629 : CertTree := (.advance 3 5 t160965)
theorem t124629_ok : checkTreeNode 11 72 11 [1,0,9,8,3,7,5,0,2,4] [] [] t124629 = true := by
  dsimp only [t124629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160965_ok]
  decide +kernel
def t124628 : CertTree := (.branch false t160961 [(2,t160962),(3,t160963),(7,t160964)])
theorem t124628_ok : checkTreeNode 11 72 11 [1,8,0,0,3,7,5,0,2,4] [] [] t124628 = true := by
  dsimp only [t124628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160961_ok,t160962_ok,t160963_ok,t160964_ok]
  decide +kernel
def t124627 : CertTree := (.branch false t160958 [(1,t160959),(7,t160960)])
theorem t124627_ok : checkTreeNode 11 72 11 [1,0,8,7,3,9,5,0,2,4] [] [] t124627 = true := by
  dsimp only [t124627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160958_ok,t160959_ok,t160960_ok]
  decide +kernel
def t124626 : CertTree := (.branch false t160954 [(2,t160955),(5,t160956),(7,t160957)])
theorem t124626_ok : checkTreeNode 11 72 11 [1,8,0,7,3,0,5,0,2,4] [] [] t124626 = true := by
  dsimp only [t124626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160954_ok,t160955_ok,t160956_ok,t160957_ok]
  decide +kernel
def t124625 : CertTree := (.conflictDup 4 6 7 9)
theorem t124625_ok : checkTreeNode 11 72 11 [1,0,7,8,3,9,5,10,2,4] [] [] t124625 = true := by
  decide +kernel
def t124624 : CertTree := (.conflictDup 1 3 4 7)
theorem t124624_ok : checkTreeNode 11 72 11 [1,10,7,8,3,9,5,0,2,4] [] [] t124624 = true := by
  decide +kernel
def t124623 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t124623_ok : checkTreeNode 11 72 11 [1,0,7,8,3,9,5,0,2,4] [10] [] t124623 = true := by
  decide +kernel
def t124622 : CertTree := (.advance 3 5 t160953)
theorem t124622_ok : checkTreeNode 11 72 11 [1,9,7,8,3,0,5,0,2,4] [] [] t124622 = true := by
  dsimp only [t124622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160953_ok]
  decide +kernel
def t124621 : CertTree := (.conflictDup 0 3 7 10)
theorem t124621_ok : checkTreeNode 11 72 11 [1,8,7,0,3,0,5,10,2,4] [] [] t124621 = true := by
  decide +kernel
def t124620 : CertTree := (.conflictDup 1 3 5 7)
theorem t124620_ok : checkTreeNode 11 72 11 [1,8,7,0,3,10,5,0,2,4] [] [] t124620 = true := by
  decide +kernel
def t124619 : CertTree := (.branch false t160950 [(5,t160951),(7,t160952)])
theorem t124619_ok : checkTreeNode 11 72 11 [1,8,7,10,3,0,5,0,2,4] [] [] t124619 = true := by
  dsimp only [t124619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160950_ok,t160951_ok,t160952_ok]
  decide +kernel
def t124618 : CertTree := (.dual 4 [(1,p 0xa90838f1cc5162906)] [])
theorem t124618_ok : checkTreeNode 11 72 11 [1,8,7,0,3,0,5,0,2,4] [10] [] t124618 = true := by
  decide +kernel
def t124617 : CertTree := (.conflictDup 5 7 7 10)
theorem t124617_ok : checkTreeNode 11 72 11 [1,7,0,0,3,10,5,9,2,4] [] [] t124617 = true := by
  decide +kernel
def t124616 : CertTree := (.advance 7 9 t160949)
theorem t124616_ok : checkTreeNode 11 72 11 [1,7,0,10,3,0,5,9,2,4] [] [] t124616 = true := by
  dsimp only [t124616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160949_ok]
  decide +kernel
def t124615 : CertTree := (.advance 7 9 t160948)
theorem t124615_ok : checkTreeNode 11 72 11 [1,7,10,0,3,0,5,9,2,4] [] [] t124615 = true := by
  dsimp only [t124615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160948_ok]
  decide +kernel
def t124614 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t124614_ok : checkTreeNode 11 72 11 [1,7,0,0,3,0,5,9,2,4] [10] [] t124614 = true := by
  decide +kernel
def t124613 : CertTree := (.conflictDup 4 6 7 9)
theorem t124613_ok : checkTreeNode 11 72 11 [1,7,0,0,3,9,5,10,2,4] [] [] t124613 = true := by
  decide +kernel
def t124612 : CertTree := (.branch false t160945 [(2,t160946),(7,t160947)])
theorem t124612_ok : checkTreeNode 11 72 11 [1,7,0,10,3,9,5,0,2,4] [] [] t124612 = true := by
  dsimp only [t124612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160945_ok,t160946_ok,t160947_ok]
  decide +kernel
def t124611 : CertTree := (.conflictDup 1 3 4 7)
theorem t124611_ok : checkTreeNode 11 72 11 [1,7,10,0,3,9,5,0,2,4] [] [] t124611 = true := by
  decide +kernel
def t124610 : CertTree := (.dual 5 [(1,p 0xa92838d24318818c2),(1,p 0x1218c6)] [])
theorem t124610_ok : checkTreeNode 11 72 11 [1,7,0,0,3,9,5,0,2,4] [10] [] t124610 = true := by
  decide +kernel
def t124609 : CertTree := (.conflictDup 3 5 7 9)
theorem t124609_ok : checkTreeNode 11 72 11 [1,7,0,9,3,0,5,10,2,4] [] [] t124609 = true := by
  decide +kernel
def t124608 : CertTree := (.branch false t160942 [(2,t160943),(7,t160944)])
theorem t124608_ok : checkTreeNode 11 72 11 [1,7,0,9,3,10,5,0,2,4] [] [] t124608 = true := by
  dsimp only [t124608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160942_ok,t160943_ok,t160944_ok]
  decide +kernel
def t124607 : CertTree := (.branch false t160939 [(5,t160940),(7,t160941)])
theorem t124607_ok : checkTreeNode 11 72 11 [1,7,10,9,3,0,5,0,2,4] [] [] t124607 = true := by
  dsimp only [t124607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160939_ok,t160940_ok,t160941_ok]
  decide +kernel
def t124606 : CertTree := (.branch false t160935 [(2,t160936),(5,t160937),(7,t160938)])
theorem t124606_ok : checkTreeNode 11 72 11 [1,7,0,9,3,0,5,0,2,4] [10] [] t124606 = true := by
  dsimp only [t124606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160935_ok,t160936_ok,t160937_ok,t160938_ok]
  decide +kernel
def t124605 : CertTree := (.conflictDup 1 3 7 10)
theorem t124605_ok : checkTreeNode 11 72 11 [1,7,9,0,3,0,5,10,2,4] [] [] t124605 = true := by
  decide +kernel
def t124604 : CertTree := (.branch false t160932 [(3,t160933),(7,t160934)])
theorem t124604_ok : checkTreeNode 11 72 11 [1,7,9,0,3,10,5,0,2,4] [] [] t124604 = true := by
  dsimp only [t124604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160932_ok,t160933_ok,t160934_ok]
  decide +kernel
def t124603 : CertTree := (.branch false t160929 [(5,t160930),(7,t160931)])
theorem t124603_ok : checkTreeNode 11 72 11 [1,7,9,10,3,0,5,0,2,4] [] [] t124603 = true := by
  dsimp only [t124603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160929_ok,t160930_ok,t160931_ok]
  decide +kernel
def t124602 : CertTree := (.branch false t160925 [(3,t160926),(5,t160927),(7,t160928)])
theorem t124602_ok : checkTreeNode 11 72 11 [1,7,9,0,3,0,5,0,2,4] [10] [] t124602 = true := by
  dsimp only [t124602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160925_ok,t160926_ok,t160927_ok,t160928_ok]
  decide +kernel
def t85934 : CertTree := (.branch false t124833 [(1,t124834),(3,t124835),(6,t124836)])
theorem t85934_ok : checkTreeNode 11 72 10 [1,0,5,0,8,3,0,7,2,4] [] [] t85934 = true := by
  dsimp only [t85934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124833_ok,t124834_ok,t124835_ok,t124836_ok]
  decide +kernel
def t85933 : CertTree := (.conflictDup 4 6 7 9)
theorem t85933_ok : checkTreeNode 11 72 10 [1,0,5,0,8,3,7,9,2,4] [] [] t85933 = true := by
  decide +kernel
def t85932 : CertTree := (.advance 5 7 t124832)
theorem t85932_ok : checkTreeNode 11 72 10 [1,0,5,9,8,3,7,0,2,4] [] [] t85932 = true := by
  dsimp only [t85932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124832_ok]
  decide +kernel
def t85931 : CertTree := (.conflictDup 0 2 5 7)
theorem t85931_ok : checkTreeNode 11 72 10 [1,9,5,0,8,3,7,0,2,4] [] [] t85931 = true := by
  decide +kernel
def t85930 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(1667,p 0xa1082)] [])
theorem t85930_ok : checkTreeNode 11 72 10 [1,0,5,0,8,3,7,0,2,4] [9] [] t85930 = true := by
  decide +kernel
def t85929 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t85929_ok : checkTreeNode 11 72 10 [1,0,5,8,0,3,7,9,2,4] [] [] t85929 = true := by
  decide +kernel
def t85928 : CertTree := (.advance 5 7 t124831)
theorem t85928_ok : checkTreeNode 11 72 10 [1,0,5,8,9,3,7,0,2,4] [] [] t85928 = true := by
  dsimp only [t85928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124831_ok]
  decide +kernel
def t85927 : CertTree := (.conflictDup 0 2 5 7)
theorem t85927_ok : checkTreeNode 11 72 10 [1,9,5,8,0,3,7,0,2,4] [] [] t85927 = true := by
  decide +kernel
def t85926 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85926_ok : checkTreeNode 11 72 10 [1,0,5,8,0,3,7,0,2,4] [9] [] t85926 = true := by
  decide +kernel
def t85925 : CertTree := (.advance 5 7 t124830)
theorem t85925_ok : checkTreeNode 11 72 10 [1,8,5,0,0,3,7,0,2,4] [] [] t85925 = true := by
  dsimp only [t85925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124830_ok]
  decide +kernel
def t85924 : CertTree := (.conflictDup 5 7 7 9)
theorem t85924_ok : checkTreeNode 11 72 10 [1,0,5,0,7,3,8,9,2,4] [] [] t85924 = true := by
  decide +kernel
def t85923 : CertTree := (.advance 4 6 t124829)
theorem t85923_ok : checkTreeNode 11 72 10 [1,0,5,9,7,3,8,0,2,4] [] [] t85923 = true := by
  dsimp only [t85923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124829_ok]
  decide +kernel
def t85922 : CertTree := (.conflictDup 0 2 4 6)
theorem t85922_ok : checkTreeNode 11 72 10 [1,9,5,0,7,3,8,0,2,4] [] [] t85922 = true := by
  decide +kernel
def t85921 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(1667,p 0xa1082)] [])
theorem t85921_ok : checkTreeNode 11 72 10 [1,0,5,0,7,3,8,0,2,4] [9] [] t85921 = true := by
  decide +kernel
def t85920 : CertTree := (.conflictDup 3 5 7 10)
theorem t85920_ok : checkTreeNode 11 72 10 [1,0,5,8,7,3,0,9,2,4] [] [] t85920 = true := by
  decide +kernel
def t85919 : CertTree := (.advance 4 6 t124828)
theorem t85919_ok : checkTreeNode 11 72 10 [1,0,5,8,7,3,9,0,2,4] [] [] t85919 = true := by
  dsimp only [t85919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124828_ok]
  decide +kernel
def t85918 : CertTree := (.conflictDup 0 2 4 6)
theorem t85918_ok : checkTreeNode 11 72 10 [1,9,5,8,7,3,0,0,2,4] [] [] t85918 = true := by
  decide +kernel
def t85917 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85917_ok : checkTreeNode 11 72 10 [1,0,5,8,7,3,0,0,2,4] [9] [] t85917 = true := by
  decide +kernel
def t85916 : CertTree := (.advance 4 6 t124827)
theorem t85916_ok : checkTreeNode 11 72 10 [1,8,5,0,7,3,0,0,2,4] [] [] t85916 = true := by
  dsimp only [t85916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124827_ok]
  decide +kernel
def t85915 : CertTree := (.conflictDup 2 4 5 7)
theorem t85915_ok : checkTreeNode 11 72 10 [1,0,5,7,0,3,9,8,2,4] [] [] t85915 = true := by
  decide +kernel
def t85914 : CertTree := (.conflictDup 2 4 4 6)
theorem t85914_ok : checkTreeNode 11 72 10 [1,0,5,7,9,3,0,8,2,4] [] [] t85914 = true := by
  decide +kernel
def t85913 : CertTree := (.conflictDup 1 3 7 10)
theorem t85913_ok : checkTreeNode 11 72 10 [1,9,5,7,0,3,0,8,2,4] [] [] t85913 = true := by
  decide +kernel
def t85912 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t85912_ok : checkTreeNode 11 72 10 [1,0,5,7,0,3,0,8,2,4] [9] [] t85912 = true := by
  decide +kernel
def t85911 : CertTree := (.conflictDup 5 7 7 9)
theorem t85911_ok : checkTreeNode 11 72 10 [1,0,5,7,0,3,8,9,2,4] [] [] t85911 = true := by
  decide +kernel
def t85910 : CertTree := (.conflictDup 2 4 4 6)
theorem t85910_ok : checkTreeNode 11 72 10 [1,0,5,7,9,3,8,0,2,4] [] [] t85910 = true := by
  decide +kernel
def t85909 : CertTree := (.advance 0 2 t124826)
theorem t85909_ok : checkTreeNode 11 72 10 [1,9,5,7,0,3,8,0,2,4] [] [] t85909 = true := by
  dsimp only [t85909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124826_ok]
  decide +kernel
def t85908 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85908_ok : checkTreeNode 11 72 10 [1,0,5,7,0,3,8,0,2,4] [9] [] t85908 = true := by
  decide +kernel
def t85907 : CertTree := (.conflictDup 3 5 7 10)
theorem t85907_ok : checkTreeNode 11 72 10 [1,0,5,7,8,3,0,9,2,4] [] [] t85907 = true := by
  decide +kernel
def t85906 : CertTree := (.conflictDup 2 4 5 7)
theorem t85906_ok : checkTreeNode 11 72 10 [1,0,5,7,8,3,9,0,2,4] [] [] t85906 = true := by
  decide +kernel
def t85905 : CertTree := (.conflictDup 0 3 3 5)
theorem t85905_ok : checkTreeNode 11 72 10 [1,9,5,7,8,3,0,0,2,4] [] [] t85905 = true := by
  decide +kernel
def t85904 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85904_ok : checkTreeNode 11 72 10 [1,0,5,7,8,3,0,0,2,4] [9] [] t85904 = true := by
  decide +kernel
def t85903 : CertTree := (.branch false t124822 [(4,t124823),(6,t124824),(7,t124825)])
theorem t85903_ok : checkTreeNode 11 72 10 [1,8,5,7,0,3,0,0,2,4] [] [] t85903 = true := by
  dsimp only [t85903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124822_ok,t124823_ok,t124824_ok,t124825_ok]
  decide +kernel
def t85902 : CertTree := (.dual 2 [(1,p 0x3c73986922106)] [])
theorem t85902_ok : checkTreeNode 11 72 10 [1,7,5,0,0,3,0,9,2,4] [] [] t85902 = true := by
  decide +kernel
def t85901 : CertTree := (.conflictDup 1 3 5 7)
theorem t85901_ok : checkTreeNode 11 72 10 [1,7,5,0,0,3,9,0,2,4] [] [] t85901 = true := by
  decide +kernel
def t85900 : CertTree := (.conflictDup 1 3 4 6)
theorem t85900_ok : checkTreeNode 11 72 10 [1,7,5,0,9,3,0,0,2,4] [] [] t85900 = true := by
  decide +kernel
def t85899 : CertTree := (.branch false t124818 [(4,t124819),(6,t124820),(7,t124821)])
theorem t85899_ok : checkTreeNode 11 72 10 [1,7,5,9,0,3,0,0,2,4] [] [] t85899 = true := by
  dsimp only [t85899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124818_ok,t124819_ok,t124820_ok,t124821_ok]
  decide +kernel
def t85898 : CertTree := (.dual 2 [(1,p 0x133c73986922106)] [])
theorem t85898_ok : checkTreeNode 11 72 10 [1,7,5,0,0,3,0,0,2,4] [9] [] t85898 = true := by
  decide +kernel
def t85751 : CertTree := (.branch false t124639 [(1,t124640),(3,t124641),(5,t124642)])
theorem t85751_ok : checkTreeNode 11 72 10 [1,0,8,0,3,0,9,5,2,4] [] [] t85751 = true := by
  dsimp only [t85751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124639_ok,t124640_ok,t124641_ok,t124642_ok]
  decide +kernel
def t85750 : CertTree := (.branch false t124635 [(1,t124636),(3,t124637),(6,t124638)])
theorem t85750_ok : checkTreeNode 11 72 10 [1,0,8,0,3,9,0,5,2,4] [] [] t85750 = true := by
  dsimp only [t85750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124635_ok,t124636_ok,t124637_ok,t124638_ok]
  decide +kernel
def t85749 : CertTree := (.branch false t124631 [(1,t124632),(5,t124633),(6,t124634)])
theorem t85749_ok : checkTreeNode 11 72 10 [1,0,8,9,3,0,0,5,2,4] [] [] t85749 = true := by
  dsimp only [t85749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124631_ok,t124632_ok,t124633_ok,t124634_ok]
  decide +kernel
def t85748 : CertTree := (.advance 0 2 t124630)
theorem t85748_ok : checkTreeNode 11 72 10 [1,9,8,0,3,0,0,5,2,4] [] [] t85748 = true := by
  dsimp only [t85748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124630_ok]
  decide +kernel
def t85747 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t85747_ok : checkTreeNode 11 72 10 [1,0,8,0,3,0,0,5,2,4] [9] [] t85747 = true := by
  decide +kernel
def t85746 : CertTree := (.conflictDup 4 7 7 10)
theorem t85746_ok : checkTreeNode 11 72 10 [1,0,0,8,3,7,5,9,2,4] [] [] t85746 = true := by
  decide +kernel
def t85745 : CertTree := (.advance 4 6 t124629)
theorem t85745_ok : checkTreeNode 11 72 10 [1,0,9,8,3,7,5,0,2,4] [] [] t85745 = true := by
  dsimp only [t85745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124629_ok]
  decide +kernel
def t85744 : CertTree := (.conflictDup 0 2 4 6)
theorem t85744_ok : checkTreeNode 11 72 10 [1,9,0,8,3,7,5,0,2,4] [] [] t85744 = true := by
  decide +kernel
def t85743 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t85743_ok : checkTreeNode 11 72 10 [1,0,0,8,3,7,5,0,2,4] [9] [] t85743 = true := by
  decide +kernel
def t85742 : CertTree := (.conflictDup 4 7 7 10)
theorem t85742_ok : checkTreeNode 11 72 10 [1,0,8,0,3,7,5,9,2,4] [] [] t85742 = true := by
  decide +kernel
def t85741 : CertTree := (.conflictDup 3 5 5 7)
theorem t85741_ok : checkTreeNode 11 72 10 [1,0,8,9,3,7,5,0,2,4] [] [] t85741 = true := by
  decide +kernel
def t85740 : CertTree := (.conflictDup 0 2 4 6)
theorem t85740_ok : checkTreeNode 11 72 10 [1,9,8,0,3,7,5,0,2,4] [] [] t85740 = true := by
  decide +kernel
def t85739 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t85739_ok : checkTreeNode 11 72 10 [1,0,8,0,3,7,5,0,2,4] [9] [] t85739 = true := by
  decide +kernel
def t85738 : CertTree := (.advance 4 6 t124628)
theorem t85738_ok : checkTreeNode 11 72 10 [1,8,0,0,3,7,5,0,2,4] [] [] t85738 = true := by
  dsimp only [t85738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124628_ok]
  decide +kernel
def t85737 : CertTree := (.conflictDup 4 6 7 9)
theorem t85737_ok : checkTreeNode 11 72 10 [1,0,0,7,3,8,5,9,2,4] [] [] t85737 = true := by
  decide +kernel
def t85736 : CertTree := (.conflictDup 2 4 4 7)
theorem t85736_ok : checkTreeNode 11 72 10 [1,0,9,7,3,8,5,0,2,4] [] [] t85736 = true := by
  decide +kernel
def t85735 : CertTree := (.conflictDup 0 2 3 5)
theorem t85735_ok : checkTreeNode 11 72 10 [1,9,0,7,3,8,5,0,2,4] [] [] t85735 = true := by
  decide +kernel
def t85734 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t85734_ok : checkTreeNode 11 72 10 [1,0,0,7,3,8,5,0,2,4] [9] [] t85734 = true := by
  decide +kernel
def t85733 : CertTree := (.conflictDup 2 4 7 10)
theorem t85733_ok : checkTreeNode 11 72 10 [1,0,8,7,3,0,5,9,2,4] [] [] t85733 = true := by
  decide +kernel
def t85732 : CertTree := (.advance 3 5 t124627)
theorem t85732_ok : checkTreeNode 11 72 10 [1,0,8,7,3,9,5,0,2,4] [] [] t85732 = true := by
  dsimp only [t85732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124627_ok]
  decide +kernel
def t85731 : CertTree := (.conflictDup 0 2 3 5)
theorem t85731_ok : checkTreeNode 11 72 10 [1,9,8,7,3,0,5,0,2,4] [] [] t85731 = true := by
  decide +kernel
def t85730 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t85730_ok : checkTreeNode 11 72 10 [1,0,8,7,3,0,5,0,2,4] [9] [] t85730 = true := by
  decide +kernel
def t85729 : CertTree := (.advance 3 5 t124626)
theorem t85729_ok : checkTreeNode 11 72 10 [1,8,0,7,3,0,5,0,2,4] [] [] t85729 = true := by
  dsimp only [t85729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124626_ok]
  decide +kernel
def t85728 : CertTree := (.conflictDup 4 6 7 9)
theorem t85728_ok : checkTreeNode 11 72 10 [1,0,7,0,3,8,5,9,2,4] [] [] t85728 = true := by
  decide +kernel
def t85727 : CertTree := (.conflictDup 2 4 4 7)
theorem t85727_ok : checkTreeNode 11 72 10 [1,0,7,9,3,8,5,0,2,4] [] [] t85727 = true := by
  decide +kernel
def t85726 : CertTree := (.conflictDup 1 3 4 7)
theorem t85726_ok : checkTreeNode 11 72 10 [1,9,7,0,3,8,5,0,2,4] [] [] t85726 = true := by
  decide +kernel
def t85725 : CertTree := (.dual 8 [(1,p 0xa92838b14830e1882),(1,p 0x14840b14830e1882)] [])
theorem t85725_ok : checkTreeNode 11 72 10 [1,0,7,0,3,8,5,0,2,4] [9] [] t85725 = true := by
  decide +kernel
def t85724 : CertTree := (.conflictDup 2 4 7 10)
theorem t85724_ok : checkTreeNode 11 72 10 [1,0,7,8,3,0,5,9,2,4] [] [] t85724 = true := by
  decide +kernel
def t85723 : CertTree := (.branch false t124623 [(1,t124624),(7,t124625)])
theorem t85723_ok : checkTreeNode 11 72 10 [1,0,7,8,3,9,5,0,2,4] [] [] t85723 = true := by
  dsimp only [t85723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124623_ok,t124624_ok,t124625_ok]
  decide +kernel
def t85722 : CertTree := (.advance 0 2 t124622)
theorem t85722_ok : checkTreeNode 11 72 10 [1,9,7,8,3,0,5,0,2,4] [] [] t85722 = true := by
  dsimp only [t85722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124622_ok]
  decide +kernel
def t85721 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t85721_ok : checkTreeNode 11 72 10 [1,0,7,8,3,0,5,0,2,4] [9] [] t85721 = true := by
  decide +kernel
def t85720 : CertTree := (.branch false t124618 [(3,t124619),(5,t124620),(7,t124621)])
theorem t85720_ok : checkTreeNode 11 72 10 [1,8,7,0,3,0,5,0,2,4] [] [] t85720 = true := by
  dsimp only [t85720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124618_ok,t124619_ok,t124620_ok,t124621_ok]
  decide +kernel
def t85719 : CertTree := (.branch false t124614 [(2,t124615),(3,t124616),(5,t124617)])
theorem t85719_ok : checkTreeNode 11 72 10 [1,7,0,0,3,0,5,9,2,4] [] [] t85719 = true := by
  dsimp only [t85719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124614_ok,t124615_ok,t124616_ok,t124617_ok]
  decide +kernel
def t85718 : CertTree := (.branch false t124610 [(2,t124611),(3,t124612),(7,t124613)])
theorem t85718_ok : checkTreeNode 11 72 10 [1,7,0,0,3,9,5,0,2,4] [] [] t85718 = true := by
  dsimp only [t85718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124610_ok,t124611_ok,t124612_ok,t124613_ok]
  decide +kernel
def t85717 : CertTree := (.branch false t124606 [(2,t124607),(5,t124608),(7,t124609)])
theorem t85717_ok : checkTreeNode 11 72 10 [1,7,0,9,3,0,5,0,2,4] [] [] t85717 = true := by
  dsimp only [t85717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124606_ok,t124607_ok,t124608_ok,t124609_ok]
  decide +kernel
def t85716 : CertTree := (.branch false t124602 [(3,t124603),(5,t124604),(7,t124605)])
theorem t85716_ok : checkTreeNode 11 72 10 [1,7,9,0,3,0,5,0,2,4] [] [] t85716 = true := by
  dsimp only [t85716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124602_ok,t124603_ok,t124604_ok,t124605_ok]
  decide +kernel
def t85715 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628d2c318818c2),(1666,p 0x18c61218c6)] [])
theorem t85715_ok : checkTreeNode 11 72 10 [1,7,0,0,3,0,5,0,2,4] [9] [] t85715 = true := by
  decide +kernel
def t51556 : CertTree := (.dual 10 [(1,p 0x3cd1483122082),(1,p 0x3cb10830e1882)] [])
theorem t51556_ok : checkTreeNode 11 72 9 [1,0,5,0,0,3,8,7,2,4] [] [] t51556 = true := by
  decide +kernel
def t51555 : CertTree := (.advance 7 9 t85934)
theorem t51555_ok : checkTreeNode 11 72 9 [1,0,5,0,8,3,0,7,2,4] [] [] t51555 = true := by
  dsimp only [t51555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85934_ok]
  decide +kernel
def t51554 : CertTree := (.conflictDup 2 4 7 10)
theorem t51554_ok : checkTreeNode 11 72 9 [1,0,5,8,0,3,0,7,2,4] [] [] t51554 = true := by
  decide +kernel
def t51553 : CertTree := (.conflictDup 1 3 7 10)
theorem t51553_ok : checkTreeNode 11 72 9 [1,8,5,0,0,3,0,7,2,4] [] [] t51553 = true := by
  decide +kernel
def t51552 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t51552_ok : checkTreeNode 11 72 9 [1,0,5,0,0,3,0,7,2,4] [8] [] t51552 = true := by
  decide +kernel
def t51551 : CertTree := (.conflictDup 5 7 7 9)
theorem t51551_ok : checkTreeNode 11 72 9 [1,0,5,0,0,3,7,8,2,4] [] [] t51551 = true := by
  decide +kernel
def t51550 : CertTree := (.branch false t85930 [(1,t85931),(3,t85932),(7,t85933)])
theorem t51550_ok : checkTreeNode 11 72 9 [1,0,5,0,8,3,7,0,2,4] [] [] t51550 = true := by
  dsimp only [t51550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85930_ok,t85931_ok,t85932_ok,t85933_ok]
  decide +kernel
def t51549 : CertTree := (.branch false t85926 [(1,t85927),(4,t85928),(7,t85929)])
theorem t51549_ok : checkTreeNode 11 72 9 [1,0,5,8,0,3,7,0,2,4] [] [] t51549 = true := by
  dsimp only [t51549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85926_ok,t85927_ok,t85928_ok,t85929_ok]
  decide +kernel
def t51548 : CertTree := (.advance 0 2 t85925)
theorem t51548_ok : checkTreeNode 11 72 9 [1,8,5,0,0,3,7,0,2,4] [] [] t51548 = true := by
  dsimp only [t51548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85925_ok]
  decide +kernel
def t51547 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd1883122082),(1,p 0x4a1034910830e1882)] [])
theorem t51547_ok : checkTreeNode 11 72 9 [1,0,5,0,0,3,7,0,2,4] [8] [] t51547 = true := by
  decide +kernel
def t51546 : CertTree := (.conflictDup 4 6 7 9)
theorem t51546_ok : checkTreeNode 11 72 9 [1,0,5,0,7,3,0,8,2,4] [] [] t51546 = true := by
  decide +kernel
def t51545 : CertTree := (.branch false t85921 [(1,t85922),(3,t85923),(7,t85924)])
theorem t51545_ok : checkTreeNode 11 72 9 [1,0,5,0,7,3,8,0,2,4] [] [] t51545 = true := by
  dsimp only [t51545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85921_ok,t85922_ok,t85923_ok,t85924_ok]
  decide +kernel
def t51544 : CertTree := (.branch false t85917 [(1,t85918),(6,t85919),(7,t85920)])
theorem t51544_ok : checkTreeNode 11 72 9 [1,0,5,8,7,3,0,0,2,4] [] [] t51544 = true := by
  dsimp only [t51544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85917_ok,t85918_ok,t85919_ok,t85920_ok]
  decide +kernel
def t51543 : CertTree := (.advance 0 2 t85916)
theorem t51543_ok : checkTreeNode 11 72 9 [1,8,5,0,7,3,0,0,2,4] [] [] t51543 = true := by
  dsimp only [t51543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85916_ok]
  decide +kernel
def t51542 : CertTree := (.dual 10005 [(556,p 0x55528e614728f18831a3082),(555,p 0x153c739839ca18840e1882),(556,p 0xa9e39cc14840e1882)] [])
theorem t51542_ok : checkTreeNode 11 72 9 [1,0,5,0,7,3,0,0,2,4] [8] [] t51542 = true := by
  decide +kernel
def t51541 : CertTree := (.branch false t85912 [(1,t85913),(4,t85914),(6,t85915)])
theorem t51541_ok : checkTreeNode 11 72 9 [1,0,5,7,0,3,0,8,2,4] [] [] t51541 = true := by
  dsimp only [t51541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85912_ok,t85913_ok,t85914_ok,t85915_ok]
  decide +kernel
def t51540 : CertTree := (.branch false t85908 [(1,t85909),(4,t85910),(7,t85911)])
theorem t51540_ok : checkTreeNode 11 72 9 [1,0,5,7,0,3,8,0,2,4] [] [] t51540 = true := by
  dsimp only [t51540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85908_ok,t85909_ok,t85910_ok,t85911_ok]
  decide +kernel
def t51539 : CertTree := (.branch false t85904 [(1,t85905),(6,t85906),(7,t85907)])
theorem t51539_ok : checkTreeNode 11 72 9 [1,0,5,7,8,3,0,0,2,4] [] [] t51539 = true := by
  dsimp only [t51539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85904_ok,t85905_ok,t85906_ok,t85907_ok]
  decide +kernel
def t51538 : CertTree := (.advance 0 2 t85903)
theorem t51538_ok : checkTreeNode 11 72 9 [1,8,5,7,0,3,0,0,2,4] [] [] t51538 = true := by
  dsimp only [t51538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85903_ok]
  decide +kernel
def t51537 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51537_ok : checkTreeNode 11 72 9 [1,0,5,7,0,3,0,0,2,4] [8] [] t51537 = true := by
  decide +kernel
def t51536 : CertTree := (.branch false t85898 [(3,t85899),(4,t85900),(6,t85901),(7,t85902)])
theorem t51536_ok : checkTreeNode 11 72 9 [1,7,5,0,0,3,0,0,2,4] [] [] t51536 = true := by
  dsimp only [t51536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85898_ok,t85899_ok,t85900_ok,t85901_ok,t85902_ok]
  decide +kernel
def t51395 : CertTree := (.dual 10000 [(294,p 0x1320c51a58e1882),(1177,p 0xf18c51648e1882),(882,p 0xd18c51648a1082),(1176,p 0xd18c51638a1082)] [])
theorem t51395_ok : checkTreeNode 11 72 9 [1,0,0,0,3,0,8,5,2,4] [] [] t51395 = true := by
  decide +kernel
def t51394 : CertTree := (.conflictDup 4 6 7 10)
theorem t51394_ok : checkTreeNode 11 72 9 [1,0,0,0,3,8,0,5,2,4] [] [] t51394 = true := by
  decide +kernel
def t51393 : CertTree := (.conflictDup 3 5 7 10)
theorem t51393_ok : checkTreeNode 11 72 9 [1,0,0,8,3,0,0,5,2,4] [] [] t51393 = true := by
  decide +kernel
def t51392 : CertTree := (.branch false t85747 [(1,t85748),(3,t85749),(5,t85750),(6,t85751)])
theorem t51392_ok : checkTreeNode 11 72 9 [1,0,8,0,3,0,0,5,2,4] [] [] t51392 = true := by
  dsimp only [t51392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85747_ok,t85748_ok,t85749_ok,t85750_ok,t85751_ok]
  decide +kernel
def t51391 : CertTree := (.dual 8 [(1,p 0x2668c628b1c318818c2),(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6),(1,p 0x3cd18c51618c6)] [])
theorem t51391_ok : checkTreeNode 11 72 9 [1,8,0,0,3,0,0,5,2,4] [] [] t51391 = true := by
  decide +kernel
def t51390 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t51390_ok : checkTreeNode 11 72 9 [1,0,0,0,3,0,0,5,2,4] [8] [] t51390 = true := by
  decide +kernel
def t51389 : CertTree := (.conflictDup 4 6 7 9)
theorem t51389_ok : checkTreeNode 11 72 9 [1,0,0,0,3,7,5,8,2,4] [] [] t51389 = true := by
  decide +kernel
def t51388 : CertTree := (.branch false t85743 [(1,t85744),(2,t85745),(7,t85746)])
theorem t51388_ok : checkTreeNode 11 72 9 [1,0,0,8,3,7,5,0,2,4] [] [] t51388 = true := by
  dsimp only [t51388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85743_ok,t85744_ok,t85745_ok,t85746_ok]
  decide +kernel
def t51387 : CertTree := (.branch false t85739 [(1,t85740),(3,t85741),(7,t85742)])
theorem t51387_ok : checkTreeNode 11 72 9 [1,0,8,0,3,7,5,0,2,4] [] [] t51387 = true := by
  dsimp only [t51387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85739_ok,t85740_ok,t85741_ok,t85742_ok]
  decide +kernel
def t51386 : CertTree := (.advance 0 2 t85738)
theorem t51386_ok : checkTreeNode 11 72 9 [1,8,0,0,3,7,5,0,2,4] [] [] t51386 = true := by
  dsimp only [t51386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85738_ok]
  decide +kernel
def t51385 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e6962882),(2,p 0x2a520e21061a5922082),(2,p 0x29081638e1882),(1,p 0x10840a1082)] [])
theorem t51385_ok : checkTreeNode 11 72 9 [1,0,0,0,3,7,5,0,2,4] [8] [] t51385 = true := by
  decide +kernel
def t51384 : CertTree := (.conflictDup 3 5 7 9)
theorem t51384_ok : checkTreeNode 11 72 9 [1,0,0,7,3,0,5,8,2,4] [] [] t51384 = true := by
  decide +kernel
def t51383 : CertTree := (.branch false t85734 [(1,t85735),(2,t85736),(7,t85737)])
theorem t51383_ok : checkTreeNode 11 72 9 [1,0,0,7,3,8,5,0,2,4] [] [] t51383 = true := by
  dsimp only [t51383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85734_ok,t85735_ok,t85736_ok,t85737_ok]
  decide +kernel
def t51382 : CertTree := (.branch false t85730 [(1,t85731),(5,t85732),(7,t85733)])
theorem t51382_ok : checkTreeNode 11 72 9 [1,0,8,7,3,0,5,0,2,4] [] [] t51382 = true := by
  dsimp only [t51382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85730_ok,t85731_ok,t85732_ok,t85733_ok]
  decide +kernel
def t51381 : CertTree := (.advance 0 2 t85729)
theorem t51381_ok : checkTreeNode 11 72 9 [1,8,0,7,3,0,5,0,2,4] [] [] t51381 = true := by
  dsimp only [t51381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85729_ok]
  decide +kernel
def t51380 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t51380_ok : checkTreeNode 11 72 9 [1,0,0,7,3,0,5,0,2,4] [8] [] t51380 = true := by
  decide +kernel
def t51379 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t51379_ok : checkTreeNode 11 72 9 [1,0,7,0,3,0,5,8,2,4] [] [] t51379 = true := by
  decide +kernel
def t51378 : CertTree := (.branch false t85725 [(1,t85726),(3,t85727),(7,t85728)])
theorem t51378_ok : checkTreeNode 11 72 9 [1,0,7,0,3,8,5,0,2,4] [] [] t51378 = true := by
  dsimp only [t51378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85725_ok,t85726_ok,t85727_ok,t85728_ok]
  decide +kernel
def t51377 : CertTree := (.branch false t85721 [(1,t85722),(5,t85723),(7,t85724)])
theorem t51377_ok : checkTreeNode 11 72 9 [1,0,7,8,3,0,5,0,2,4] [] [] t51377 = true := by
  dsimp only [t51377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85721_ok,t85722_ok,t85723_ok,t85724_ok]
  decide +kernel
def t51376 : CertTree := (.advance 0 2 t85720)
theorem t51376_ok : checkTreeNode 11 72 9 [1,8,7,0,3,0,5,0,2,4] [] [] t51376 = true := by
  dsimp only [t51376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85720_ok]
  decide +kernel
def t51375 : CertTree := (.dual 10001 [(714,p 0x54a41c88e628d1483122082),(715,p 0x54941c78e628b14830e1882),(714,p 0x44841c78e628b10830e1882)] [])
theorem t51375_ok : checkTreeNode 11 72 9 [1,0,7,0,3,0,5,0,2,4] [8] [] t51375 = true := by
  decide +kernel
def t51374 : CertTree := (.branch false t85715 [(2,t85716),(3,t85717),(5,t85718),(7,t85719)])
theorem t51374_ok : checkTreeNode 11 72 9 [1,7,0,0,3,0,5,0,2,4] [] [] t51374 = true := by
  dsimp only [t51374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85715_ok,t85716_ok,t85717_ok,t85718_ok,t85719_ok]
  decide +kernel
def t26438 : CertTree := (.branch false t51552 [(1,t51553),(3,t51554),(4,t51555),(6,t51556)])
theorem t26438_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,0,7,2,4] [] [] t26438 = true := by
  dsimp only [t26438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51552_ok,t51553_ok,t51554_ok,t51555_ok,t51556_ok]
  decide +kernel
def t26437 : CertTree := (.branch false t51547 [(1,t51548),(3,t51549),(4,t51550),(7,t51551)])
theorem t26437_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,7,0,2,4] [] [] t26437 = true := by
  dsimp only [t26437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51547_ok,t51548_ok,t51549_ok,t51550_ok,t51551_ok]
  decide +kernel
def t26436 : CertTree := (.branch false t51542 [(1,t51543),(3,t51544),(6,t51545),(7,t51546)])
theorem t26436_ok : checkTreeNode 11 72 8 [1,0,5,0,7,3,0,0,2,4] [] [] t26436 = true := by
  dsimp only [t26436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51542_ok,t51543_ok,t51544_ok,t51545_ok,t51546_ok]
  decide +kernel
def t26435 : CertTree := (.branch false t51537 [(1,t51538),(4,t51539),(6,t51540),(7,t51541)])
theorem t26435_ok : checkTreeNode 11 72 8 [1,0,5,7,0,3,0,0,2,4] [] [] t26435 = true := by
  dsimp only [t26435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51537_ok,t51538_ok,t51539_ok,t51540_ok,t51541_ok]
  decide +kernel
def t26434 : CertTree := (.advance 0 2 t51536)
theorem t26434_ok : checkTreeNode 11 72 8 [1,7,5,0,0,3,0,0,2,4] [] [] t26434 = true := by
  dsimp only [t26434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51536_ok]
  decide +kernel
def t26433 : CertTree := (.dual 10 [(1,p 0xaaa49cc3cd1883122082),(1,p 0x99e39cc34910830e1882)] [])
theorem t26433_ok : checkTreeNode 11 72 8 [1,0,5,0,0,3,0,0,2,4] [7] [] t26433 = true := by
  decide +kernel
def t26352 : CertTree := (.branch false t51390 [(1,t51391),(2,t51392),(3,t51393),(5,t51394),(6,t51395)])
theorem t26352_ok : checkTreeNode 11 72 8 [1,0,0,0,3,0,0,5,2,4] [] [] t26352 = true := by
  dsimp only [t26352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51390_ok,t51391_ok,t51392_ok,t51393_ok,t51394_ok,t51395_ok]
  decide +kernel
def t26351 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t26351_ok : checkTreeNode 11 72 8 [1,0,0,0,3,0,5,7,2,4] [] [] t26351 = true := by
  decide +kernel
def t26350 : CertTree := (.branch false t51385 [(1,t51386),(2,t51387),(3,t51388),(7,t51389)])
theorem t26350_ok : checkTreeNode 11 72 8 [1,0,0,0,3,7,5,0,2,4] [] [] t26350 = true := by
  dsimp only [t26350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51385_ok,t51386_ok,t51387_ok,t51388_ok,t51389_ok]
  decide +kernel
def t26349 : CertTree := (.branch false t51380 [(1,t51381),(2,t51382),(5,t51383),(7,t51384)])
theorem t26349_ok : checkTreeNode 11 72 8 [1,0,0,7,3,0,5,0,2,4] [] [] t26349 = true := by
  dsimp only [t26349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51380_ok,t51381_ok,t51382_ok,t51383_ok,t51384_ok]
  decide +kernel
def t26348 : CertTree := (.branch false t51375 [(1,t51376),(3,t51377),(5,t51378),(7,t51379)])
theorem t26348_ok : checkTreeNode 11 72 8 [1,0,7,0,3,0,5,0,2,4] [] [] t26348 = true := by
  dsimp only [t26348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51375_ok,t51376_ok,t51377_ok,t51378_ok,t51379_ok]
  decide +kernel
def t26347 : CertTree := (.advance 0 2 t51374)
theorem t26347_ok : checkTreeNode 11 72 8 [1,7,0,0,3,0,5,0,2,4] [] [] t26347 = true := by
  dsimp only [t26347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51374_ok]
  decide +kernel
def t26346 : CertTree := (.dual 10002 [(513,p 0xa94839520c51e6962882),(513,p 0xa9483911cc51a5922082),(256,p 0xa92838f1cc51648e1882),(256,p 0x631838a1082)] [])
theorem t26346_ok : checkTreeNode 11 72 8 [1,0,0,0,3,0,5,0,2,4] [7] [] t26346 = true := by
  decide +kernel
def t10888 : CertTree := (.branch false t26433 [(1,t26434),(3,t26435),(4,t26436),(6,t26437),(7,t26438)])
theorem t10888_ok : checkTreeNode 11 72 7 [1,0,5,0,0,3,0,0,2,4] [] [] t10888 = true := by
  dsimp only [t10888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26433_ok,t26434_ok,t26435_ok,t26436_ok,t26437_ok,t26438_ok]
  decide +kernel
def t10801 : CertTree := (.advance 7 9 t26352)
theorem t10801_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,0,5,2,4] [] [] t10801 = true := by
  dsimp only [t10801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26352_ok]
  decide +kernel
def t10800 : CertTree := (.branch false t26346 [(1,t26347),(2,t26348),(3,t26349),(5,t26350),(7,t26351)])
theorem t10800_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,5,0,2,4] [] [] t10800 = true := by
  dsimp only [t10800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26346_ok,t26347_ok,t26348_ok,t26349_ok,t26350_ok,t26351_ok]
  decide +kernel
def t3478 : CertTree := (.advance 8 10 t10888)
theorem t3478_ok : checkTreeNode 11 72 6 [1,0,5,0,0,3,0,0,2,4] [] [] t3478 = true := by
  dsimp only [t3478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10888_ok]
  decide +kernel
def t3477 : CertTree := (.conflictDup 0 2 8 10)
theorem t3477_ok : checkTreeNode 11 72 6 [1,5,0,0,0,3,0,0,2,4] [] [] t3477 = true := by
  decide +kernel
def t3476 : CertTree := (.dual 30 [(1,p 0x1554a39889e6962882),(2,p 0x1554839879a5922082),(2,p 0x153c739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t3476_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,0,0,2,4] [5] [] t3476 = true := by
  decide +kernel
def t3439 : CertTree := (.advance 8 10 t10801)
theorem t3439_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,0,5,2,4] [] [] t3439 = true := by
  dsimp only [t3439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10801_ok]
  decide +kernel
def t3438 : CertTree := (.advance 8 10 t10800)
theorem t3438_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,5,0,2,4] [] [] t3438 = true := by
  dsimp only [t3438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10800_ok]
  decide +kernel
end Pure11L72
