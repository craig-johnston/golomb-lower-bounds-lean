import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221124 : CertTree := (.conflictDup 0 3 7 10)
theorem t221124_ok : checkTreeNode 11 72 15 [1,3,14,9,8,2,13,7,5,6] [] [] t221124 = true := by
  decide +kernel
def t221123 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221123_ok : checkTreeNode 11 72 15 [1,3,0,9,8,2,13,7,5,6] [14] [] t221123 = true := by
  decide +kernel
def t221122 : CertTree := (.conflictDup 3 6 7 10)
theorem t221122_ok : checkTreeNode 11 72 15 [1,3,12,14,8,2,7,13,5,6] [] [] t221122 = true := by
  decide +kernel
def t221121 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t221121_ok : checkTreeNode 11 72 15 [1,3,12,0,8,2,7,13,5,6] [14] [] t221121 = true := by
  decide +kernel
def t221120 : CertTree := (.conflictDup 2 4 7 10)
theorem t221120_ok : checkTreeNode 11 72 15 [1,3,12,13,8,2,7,14,5,6] [] [] t221120 = true := by
  decide +kernel
def t221119 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t221119_ok : checkTreeNode 11 72 15 [1,3,12,13,8,2,7,0,5,6] [14] [] t221119 = true := by
  decide +kernel
def t221118 : CertTree := (.conflictDup 0 4 7 10)
theorem t221118_ok : checkTreeNode 11 72 15 [1,3,13,8,10,2,7,14,5,6] [] [] t221118 = true := by
  decide +kernel
def t221117 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a)] [])
theorem t221117_ok : checkTreeNode 11 72 15 [1,3,13,8,10,2,7,0,5,6] [14] [] t221117 = true := by
  decide +kernel
def t221116 : CertTree := (.conflictDup 2 4 6 9)
theorem t221116_ok : checkTreeNode 11 72 15 [1,3,12,14,7,2,8,13,5,6] [] [] t221116 = true := by
  decide +kernel
def t221115 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t221115_ok : checkTreeNode 11 72 15 [1,3,12,0,7,2,8,13,5,6] [14] [] t221115 = true := by
  decide +kernel
def t221114 : CertTree := (.conflictDup 2 4 7 10)
theorem t221114_ok : checkTreeNode 11 72 15 [1,3,12,13,7,2,8,14,5,6] [] [] t221114 = true := by
  decide +kernel
def t221113 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t221113_ok : checkTreeNode 11 72 15 [1,3,12,13,7,2,8,0,5,6] [14] [] t221113 = true := by
  decide +kernel
def t221112 : CertTree := (.conflictDup 0 3 7 9)
theorem t221112_ok : checkTreeNode 11 72 15 [1,3,14,8,7,2,10,13,5,6] [] [] t221112 = true := by
  decide +kernel
def t221111 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221111_ok : checkTreeNode 11 72 15 [1,3,0,8,7,2,10,13,5,6] [14] [] t221111 = true := by
  decide +kernel
def t221110 : CertTree := (.conflictDup 1 4 7 9)
theorem t221110_ok : checkTreeNode 11 72 15 [1,3,9,7,0,2,8,14,5,6] [] [] t221110 = true := by
  decide +kernel
def t221109 : CertTree := (.conflictDup 2 4 4 6)
theorem t221109_ok : checkTreeNode 11 72 15 [1,3,9,7,14,2,8,0,5,6] [] [] t221109 = true := by
  decide +kernel
def t221108 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t221108_ok : checkTreeNode 11 72 15 [1,3,9,7,0,2,8,0,5,6] [14] [] t221108 = true := by
  decide +kernel
def t209460 : CertTree := (.conflictDup 3 7 7 10)
theorem t209460_ok : checkTreeNode 11 72 14 [1,3,0,6,9,2,8,13,7,5] [] [] t209460 = true := by
  decide +kernel
def t209459 : CertTree := (.conflictDup 2 4 4 7)
theorem t209459_ok : checkTreeNode 11 72 14 [1,3,13,6,9,2,8,0,7,5] [] [] t209459 = true := by
  decide +kernel
def t209458 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t209458_ok : checkTreeNode 11 72 14 [1,3,0,6,9,2,8,0,7,5] [13] [] t209458 = true := by
  decide +kernel
def t209457 : CertTree := (.conflictDup 3 7 7 10)
theorem t209457_ok : checkTreeNode 11 72 14 [1,3,0,6,8,2,9,13,7,5] [] [] t209457 = true := by
  decide +kernel
def t209456 : CertTree := (.conflictDup 2 4 4 7)
theorem t209456_ok : checkTreeNode 11 72 14 [1,3,13,6,8,2,9,0,7,5] [] [] t209456 = true := by
  decide +kernel
def t209455 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t209455_ok : checkTreeNode 11 72 14 [1,3,0,6,8,2,9,0,7,5] [13] [] t209455 = true := by
  decide +kernel
def t209454 : CertTree := (.branch false t221123 [(2,t221124)])
theorem t209454_ok : checkTreeNode 11 72 14 [1,3,0,9,8,2,13,7,5,6] [] [] t209454 = true := by
  dsimp only [t209454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221123_ok,t221124_ok]
  decide +kernel
def t209453 : CertTree := (.conflictDup 0 3 3 5)
theorem t209453_ok : checkTreeNode 11 72 14 [1,3,13,9,8,2,0,7,5,6] [] [] t209453 = true := by
  decide +kernel
def t209452 : CertTree := (.dual 9 [(1,p 0x4c939839ca24418820c2),(1,p 0x1e39cc1c318818c2)] [])
theorem t209452_ok : checkTreeNode 11 72 14 [1,3,0,9,8,2,0,7,5,6] [13] [] t209452 = true := by
  decide +kernel
def t209451 : CertTree := (.conflictDup 3 5 6 8)
theorem t209451_ok : checkTreeNode 11 72 14 [1,3,0,12,8,2,7,13,5,6] [] [] t209451 = true := by
  decide +kernel
def t209450 : CertTree := (.conflictDup 0 3 4 7)
theorem t209450_ok : checkTreeNode 11 72 14 [1,3,13,12,8,2,7,0,5,6] [] [] t209450 = true := by
  decide +kernel
def t209449 : CertTree := (.dual 1 [] [])
theorem t209449_ok : checkTreeNode 11 72 14 [1,3,0,12,8,2,7,0,5,6] [13] [] t209449 = true := by
  decide +kernel
def t209448 : CertTree := (.branch false t221121 [(3,t221122)])
theorem t209448_ok : checkTreeNode 11 72 14 [1,3,12,0,8,2,7,13,5,6] [] [] t209448 = true := by
  dsimp only [t209448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221121_ok,t221122_ok]
  decide +kernel
def t209447 : CertTree := (.branch false t221119 [(7,t221120)])
theorem t209447_ok : checkTreeNode 11 72 14 [1,3,12,13,8,2,7,0,5,6] [] [] t209447 = true := by
  dsimp only [t209447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221119_ok,t221120_ok]
  decide +kernel
def t209446 : CertTree := (.dual 1 [] [])
theorem t209446_ok : checkTreeNode 11 72 14 [1,3,12,0,8,2,7,0,5,6] [13] [] t209446 = true := by
  decide +kernel
def t209445 : CertTree := (.conflictDup 3 5 7 9)
theorem t209445_ok : checkTreeNode 11 72 14 [1,3,0,8,10,2,7,13,5,6] [] [] t209445 = true := by
  decide +kernel
def t209444 : CertTree := (.branch false t221117 [(7,t221118)])
theorem t209444_ok : checkTreeNode 11 72 14 [1,3,13,8,10,2,7,0,5,6] [] [] t209444 = true := by
  dsimp only [t209444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221117_ok,t221118_ok]
  decide +kernel
def t209443 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t209443_ok : checkTreeNode 11 72 14 [1,3,0,8,10,2,7,0,5,6] [13] [] t209443 = true := by
  decide +kernel
def t209442 : CertTree := (.conflictDup 3 6 6 8)
theorem t209442_ok : checkTreeNode 11 72 14 [1,3,0,12,7,2,8,13,5,6] [] [] t209442 = true := by
  decide +kernel
def t209441 : CertTree := (.conflictDup 0 3 4 7)
theorem t209441_ok : checkTreeNode 11 72 14 [1,3,13,12,7,2,8,0,5,6] [] [] t209441 = true := by
  decide +kernel
def t209440 : CertTree := (.dual 1 [] [])
theorem t209440_ok : checkTreeNode 11 72 14 [1,3,0,12,7,2,8,0,5,6] [13] [] t209440 = true := by
  decide +kernel
def t209439 : CertTree := (.branch false t221115 [(3,t221116)])
theorem t209439_ok : checkTreeNode 11 72 14 [1,3,12,0,7,2,8,13,5,6] [] [] t209439 = true := by
  dsimp only [t209439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221115_ok,t221116_ok]
  decide +kernel
def t209438 : CertTree := (.branch false t221113 [(7,t221114)])
theorem t209438_ok : checkTreeNode 11 72 14 [1,3,12,13,7,2,8,0,5,6] [] [] t209438 = true := by
  dsimp only [t209438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221113_ok,t221114_ok]
  decide +kernel
def t209437 : CertTree := (.dual 1 [] [])
theorem t209437_ok : checkTreeNode 11 72 14 [1,3,12,0,7,2,8,0,5,6] [13] [] t209437 = true := by
  decide +kernel
def t209436 : CertTree := (.branch false t221111 [(2,t221112)])
theorem t209436_ok : checkTreeNode 11 72 14 [1,3,0,8,7,2,10,13,5,6] [] [] t209436 = true := by
  dsimp only [t209436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221111_ok,t221112_ok]
  decide +kernel
def t209435 : CertTree := (.conflictDup 0 3 3 6)
theorem t209435_ok : checkTreeNode 11 72 14 [1,3,13,8,7,2,10,0,5,6] [] [] t209435 = true := by
  decide +kernel
def t209434 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t209434_ok : checkTreeNode 11 72 14 [1,3,0,8,7,2,10,0,5,6] [13] [] t209434 = true := by
  decide +kernel
def t209433 : CertTree := (.branch false t221108 [(4,t221109),(7,t221110)])
theorem t209433_ok : checkTreeNode 11 72 14 [1,3,9,7,0,2,8,0,5,6] [] [] t209433 = true := by
  dsimp only [t209433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221108_ok,t221109_ok,t221110_ok]
  decide +kernel
def t187080 : CertTree := (.branch false t209458 [(2,t209459),(7,t209460)])
theorem t187080_ok : checkTreeNode 11 72 13 [1,3,0,6,9,2,8,0,7,5] [] [] t187080 = true := by
  dsimp only [t187080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209458_ok,t209459_ok,t209460_ok]
  decide +kernel
def t187079 : CertTree := (.branch false t209455 [(2,t209456),(7,t209457)])
theorem t187079_ok : checkTreeNode 11 72 13 [1,3,0,6,8,2,9,0,7,5] [] [] t187079 = true := by
  dsimp only [t187079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209455_ok,t209456_ok,t209457_ok]
  decide +kernel
def t187078 : CertTree := (.branch false t209452 [(2,t209453),(6,t209454)])
theorem t187078_ok : checkTreeNode 11 72 13 [1,3,0,9,8,2,0,7,5,6] [] [] t187078 = true := by
  dsimp only [t187078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209452_ok,t209453_ok,t209454_ok]
  decide +kernel
def t187077 : CertTree := (.conflictDup 4 7 7 9)
theorem t187077_ok : checkTreeNode 11 72 13 [1,3,0,0,8,2,7,12,5,6] [] [] t187077 = true := by
  decide +kernel
def t187076 : CertTree := (.branch false t209449 [(2,t209450),(7,t209451)])
theorem t187076_ok : checkTreeNode 11 72 13 [1,3,0,12,8,2,7,0,5,6] [] [] t187076 = true := by
  dsimp only [t187076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209449_ok,t209450_ok,t209451_ok]
  decide +kernel
def t187075 : CertTree := (.branch false t209446 [(3,t209447),(7,t209448)])
theorem t187075_ok : checkTreeNode 11 72 13 [1,3,12,0,8,2,7,0,5,6] [] [] t187075 = true := by
  dsimp only [t187075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209446_ok,t209447_ok,t209448_ok]
  decide +kernel
def t187074 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t187074_ok : checkTreeNode 11 72 13 [1,3,0,0,8,2,7,0,5,6] [12] [] t187074 = true := by
  decide +kernel
def t187073 : CertTree := (.conflictDup 4 7 7 10)
theorem t187073_ok : checkTreeNode 11 72 13 [1,3,0,8,12,2,7,10,5,6] [] [] t187073 = true := by
  decide +kernel
def t187072 : CertTree := (.conflictDup 1 3 7 9)
theorem t187072_ok : checkTreeNode 11 72 13 [1,3,12,8,0,2,7,10,5,6] [] [] t187072 = true := by
  decide +kernel
def t187071 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187071_ok : checkTreeNode 11 72 13 [1,3,0,8,0,2,7,10,5,6] [12] [] t187071 = true := by
  decide +kernel
def t187070 : CertTree := (.branch false t209443 [(2,t209444),(7,t209445)])
theorem t187070_ok : checkTreeNode 11 72 13 [1,3,0,8,10,2,7,0,5,6] [] [] t187070 = true := by
  dsimp only [t187070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209443_ok,t209444_ok,t209445_ok]
  decide +kernel
def t187069 : CertTree := (.conflictDup 1 4 5 8)
theorem t187069_ok : checkTreeNode 11 72 13 [1,3,10,8,0,2,7,12,5,6] [] [] t187069 = true := by
  decide +kernel
def t187068 : CertTree := (.conflictDup 1 4 4 7)
theorem t187068_ok : checkTreeNode 11 72 13 [1,3,10,8,12,2,7,0,5,6] [] [] t187068 = true := by
  decide +kernel
def t187067 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t187067_ok : checkTreeNode 11 72 13 [1,3,10,8,0,2,7,0,5,6] [12] [] t187067 = true := by
  decide +kernel
def t187066 : CertTree := (.conflictDup 4 7 7 9)
theorem t187066_ok : checkTreeNode 11 72 13 [1,3,0,0,7,2,8,12,5,6] [] [] t187066 = true := by
  decide +kernel
def t187065 : CertTree := (.branch false t209440 [(2,t209441),(7,t209442)])
theorem t187065_ok : checkTreeNode 11 72 13 [1,3,0,12,7,2,8,0,5,6] [] [] t187065 = true := by
  dsimp only [t187065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209440_ok,t209441_ok,t209442_ok]
  decide +kernel
def t187064 : CertTree := (.branch false t209437 [(3,t209438),(7,t209439)])
theorem t187064_ok : checkTreeNode 11 72 13 [1,3,12,0,7,2,8,0,5,6] [] [] t187064 = true := by
  dsimp only [t187064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209437_ok,t209438_ok,t209439_ok]
  decide +kernel
def t187063 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t187063_ok : checkTreeNode 11 72 13 [1,3,0,0,7,2,8,0,5,6] [12] [] t187063 = true := by
  decide +kernel
def t187062 : CertTree := (.branch false t209434 [(2,t209435),(7,t209436)])
theorem t187062_ok : checkTreeNode 11 72 13 [1,3,0,8,7,2,10,0,5,6] [] [] t187062 = true := by
  dsimp only [t187062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209434_ok,t209435_ok,t209436_ok]
  decide +kernel
def t187061 : CertTree := (.conflictDup 4 6 7 9)
theorem t187061_ok : checkTreeNode 11 72 13 [1,3,0,7,12,2,8,9,5,6] [] [] t187061 = true := by
  decide +kernel
def t187060 : CertTree := (.conflictDup 1 4 6 9)
theorem t187060_ok : checkTreeNode 11 72 13 [1,3,12,7,0,2,8,9,5,6] [] [] t187060 = true := by
  decide +kernel
def t187059 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187059_ok : checkTreeNode 11 72 13 [1,3,0,7,0,2,8,9,5,6] [12] [] t187059 = true := by
  decide +kernel
def t187058 : CertTree := (.advance 0 3 t209433)
theorem t187058_ok : checkTreeNode 11 72 13 [1,3,9,7,0,2,8,0,5,6] [] [] t187058 = true := by
  dsimp only [t187058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209433_ok]
  decide +kernel
def t187057 : CertTree := (.conflictDup 5 7 7 9)
theorem t187057_ok : checkTreeNode 11 72 13 [1,3,0,7,8,2,12,9,5,6] [] [] t187057 = true := by
  decide +kernel
def t187056 : CertTree := (.conflictDup 1 3 3 5)
theorem t187056_ok : checkTreeNode 11 72 13 [1,3,12,7,8,2,0,9,5,6] [] [] t187056 = true := by
  decide +kernel
def t187055 : CertTree := (.dual 2 [(1,p 0xf1ce60e18c4)] [])
theorem t187055_ok : checkTreeNode 11 72 13 [1,3,0,7,8,2,0,9,5,6] [12] [] t187055 = true := by
  decide +kernel
def t155979 : CertTree := (.conflictDup 4 7 7 10)
theorem t155979_ok : checkTreeNode 11 72 12 [1,3,0,6,11,2,8,9,7,5] [] [] t155979 = true := by
  decide +kernel
def t155978 : CertTree := (.conflictDup 0 4 7 10)
theorem t155978_ok : checkTreeNode 11 72 12 [1,3,11,6,0,2,8,9,7,5] [] [] t155978 = true := by
  decide +kernel
def t155977 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t155977_ok : checkTreeNode 11 72 12 [1,3,0,6,0,2,8,9,7,5] [11] [] t155977 = true := by
  decide +kernel
def t155976 : CertTree := (.advance 8 10 t187080)
theorem t155976_ok : checkTreeNode 11 72 12 [1,3,0,6,9,2,8,0,7,5] [] [] t155976 = true := by
  dsimp only [t155976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187080_ok]
  decide +kernel
def t155975 : CertTree := (.advance 8 10 t187079)
theorem t155975_ok : checkTreeNode 11 72 12 [1,3,0,6,8,2,9,0,7,5] [] [] t155975 = true := by
  dsimp only [t155975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187079_ok]
  decide +kernel
def t155974 : CertTree := (.conflictDup 4 7 7 10)
theorem t155974_ok : checkTreeNode 11 72 12 [1,3,0,6,11,2,8,7,9,5] [] [] t155974 = true := by
  decide +kernel
def t155973 : CertTree := (.conflictDup 1 3 8 10)
theorem t155973_ok : checkTreeNode 11 72 12 [1,3,11,6,0,2,8,7,9,5] [] [] t155973 = true := by
  decide +kernel
def t155972 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t155972_ok : checkTreeNode 11 72 12 [1,3,0,6,0,2,8,7,9,5] [11] [] t155972 = true := by
  decide +kernel
def t155971 : CertTree := (.conflictDup 4 6 8 10)
theorem t155971_ok : checkTreeNode 11 72 12 [1,3,0,6,11,2,7,10,8,5] [] [] t155971 = true := by
  decide +kernel
def t155970 : CertTree := (.conflictDup 2 4 6 8)
theorem t155970_ok : checkTreeNode 11 72 12 [1,3,11,6,0,2,7,10,8,5] [] [] t155970 = true := by
  decide +kernel
def t155969 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t155969_ok : checkTreeNode 11 72 12 [1,3,0,6,0,2,7,10,8,5] [11] [] t155969 = true := by
  decide +kernel
def t155968 : CertTree := (.conflictDup 4 7 7 9)
theorem t155968_ok : checkTreeNode 11 72 12 [1,3,0,6,10,2,7,11,8,5] [] [] t155968 = true := by
  decide +kernel
def t155967 : CertTree := (.dual 2 [(1,p 0x4a10)] [])
theorem t155967_ok : checkTreeNode 11 72 12 [1,3,11,6,10,2,7,0,8,5] [] [] t155967 = true := by
  decide +kernel
def t155966 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t155966_ok : checkTreeNode 11 72 12 [1,3,0,6,10,2,7,0,8,5] [11] [] t155966 = true := by
  decide +kernel
def t155965 : CertTree := (.conflictDup 3 5 8 10)
theorem t155965_ok : checkTreeNode 11 72 12 [1,3,0,6,10,2,7,8,11,5] [] [] t155965 = true := by
  decide +kernel
def t155964 : CertTree := (.conflictDup 0 3 6 8)
theorem t155964_ok : checkTreeNode 11 72 12 [1,3,11,6,10,2,7,8,0,5] [] [] t155964 = true := by
  decide +kernel
def t155963 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t155963_ok : checkTreeNode 11 72 12 [1,3,0,6,10,2,7,8,0,5] [11] [] t155963 = true := by
  decide +kernel
def t155962 : CertTree := (.conflictDup 2 4 8 10)
theorem t155962_ok : checkTreeNode 11 72 12 [1,3,10,6,0,2,7,8,11,5] [] [] t155962 = true := by
  decide +kernel
def t155961 : CertTree := (.conflictDup 3 5 5 8)
theorem t155961_ok : checkTreeNode 11 72 12 [1,3,10,6,11,2,7,8,0,5] [] [] t155961 = true := by
  decide +kernel
def t155960 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t155960_ok : checkTreeNode 11 72 12 [1,3,10,6,0,2,7,8,0,5] [11] [] t155960 = true := by
  decide +kernel
def t155959 : CertTree := (.conflictDup 4 7 7 9)
theorem t155959_ok : checkTreeNode 11 72 12 [1,3,0,6,7,2,10,8,11,5] [] [] t155959 = true := by
  decide +kernel
def t155958 : CertTree := (.conflictDup 1 4 5 8)
theorem t155958_ok : checkTreeNode 11 72 12 [1,3,11,6,7,2,10,8,0,5] [] [] t155958 = true := by
  decide +kernel
def t155957 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t155957_ok : checkTreeNode 11 72 12 [1,3,0,6,7,2,10,8,0,5] [11] [] t155957 = true := by
  decide +kernel
def t155956 : CertTree := (.conflictDup 5 7 8 10)
theorem t155956_ok : checkTreeNode 11 72 12 [1,3,6,0,0,2,11,7,8,5] [] [] t155956 = true := by
  decide +kernel
def t155955 : CertTree := (.conflictDup 4 6 8 10)
theorem t155955_ok : checkTreeNode 11 72 12 [1,3,6,0,11,2,0,7,8,5] [] [] t155955 = true := by
  decide +kernel
def t155954 : CertTree := (.conflictDup 1 4 7 10)
theorem t155954_ok : checkTreeNode 11 72 12 [1,3,6,11,0,2,0,7,8,5] [] [] t155954 = true := by
  decide +kernel
def t155953 : CertTree := (.dual 2 [(1,p 0x3c7398314a)] [])
theorem t155953_ok : checkTreeNode 11 72 12 [1,3,6,0,0,2,0,7,8,5] [11] [] t155953 = true := by
  decide +kernel
def t155952 : CertTree := (.advance 7 9 t187078)
theorem t155952_ok : checkTreeNode 11 72 12 [1,3,0,9,8,2,0,7,5,6] [] [] t155952 = true := by
  dsimp only [t155952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187078_ok]
  decide +kernel
def t155951 : CertTree := (.branch false t187074 [(2,t187075),(3,t187076),(7,t187077)])
theorem t155951_ok : checkTreeNode 11 72 12 [1,3,0,0,8,2,7,0,5,6] [] [] t155951 = true := by
  dsimp only [t155951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187074_ok,t187075_ok,t187076_ok,t187077_ok]
  decide +kernel
def t155950 : CertTree := (.branch false t187071 [(2,t187072),(4,t187073)])
theorem t155950_ok : checkTreeNode 11 72 12 [1,3,0,8,0,2,7,10,5,6] [] [] t155950 = true := by
  dsimp only [t155950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187071_ok,t187072_ok,t187073_ok]
  decide +kernel
def t155949 : CertTree := (.advance 4 6 t187070)
theorem t155949_ok : checkTreeNode 11 72 12 [1,3,0,8,10,2,7,0,5,6] [] [] t155949 = true := by
  dsimp only [t155949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187070_ok]
  decide +kernel
def t155948 : CertTree := (.branch false t187067 [(4,t187068),(7,t187069)])
theorem t155948_ok : checkTreeNode 11 72 12 [1,3,10,8,0,2,7,0,5,6] [] [] t155948 = true := by
  dsimp only [t155948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187067_ok,t187068_ok,t187069_ok]
  decide +kernel
def t155947 : CertTree := (.branch false t187063 [(2,t187064),(3,t187065),(7,t187066)])
theorem t155947_ok : checkTreeNode 11 72 12 [1,3,0,0,7,2,8,0,5,6] [] [] t155947 = true := by
  dsimp only [t155947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187063_ok,t187064_ok,t187065_ok,t187066_ok]
  decide +kernel
def t155946 : CertTree := (.advance 5 7 t187062)
theorem t155946_ok : checkTreeNode 11 72 12 [1,3,0,8,7,2,10,0,5,6] [] [] t155946 = true := by
  dsimp only [t155946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187062_ok]
  decide +kernel
def t155945 : CertTree := (.branch false t187059 [(2,t187060),(4,t187061)])
theorem t155945_ok : checkTreeNode 11 72 12 [1,3,0,7,0,2,8,9,5,6] [] [] t155945 = true := by
  dsimp only [t155945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187059_ok,t187060_ok,t187061_ok]
  decide +kernel
def t155944 : CertTree := (.advance 1 3 t187058)
theorem t155944_ok : checkTreeNode 11 72 12 [1,3,9,7,0,2,8,0,5,6] [] [] t155944 = true := by
  dsimp only [t155944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187058_ok]
  decide +kernel
def t155943 : CertTree := (.branch false t187055 [(2,t187056),(6,t187057)])
theorem t155943_ok : checkTreeNode 11 72 12 [1,3,0,7,8,2,0,9,5,6] [] [] t155943 = true := by
  dsimp only [t155943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187055_ok,t187056_ok,t187057_ok]
  decide +kernel
def t118689 : CertTree := (.conflictDup 4 6 8 10)
theorem t118689_ok : checkTreeNode 11 72 11 [1,3,0,6,10,2,9,8,7,5] [] [] t118689 = true := by
  decide +kernel
def t118688 : CertTree := (.conflictDup 0 4 7 10)
theorem t118688_ok : checkTreeNode 11 72 11 [1,3,10,6,0,2,9,8,7,5] [] [] t118688 = true := by
  decide +kernel
def t118687 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t118687_ok : checkTreeNode 11 72 11 [1,3,0,6,0,2,9,8,7,5] [10] [] t118687 = true := by
  decide +kernel
def t118686 : CertTree := (.branch false t155977 [(2,t155978),(4,t155979)])
theorem t118686_ok : checkTreeNode 11 72 11 [1,3,0,6,0,2,8,9,7,5] [] [] t118686 = true := by
  dsimp only [t118686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155977_ok,t155978_ok,t155979_ok]
  decide +kernel
def t118685 : CertTree := (.advance 4 6 t155976)
theorem t118685_ok : checkTreeNode 11 72 11 [1,3,0,6,9,2,8,0,7,5] [] [] t118685 = true := by
  dsimp only [t118685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155976_ok]
  decide +kernel
def t118684 : CertTree := (.advance 5 7 t155975)
theorem t118684_ok : checkTreeNode 11 72 11 [1,3,0,6,8,2,9,0,7,5] [] [] t118684 = true := by
  dsimp only [t118684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155975_ok]
  decide +kernel
def t118683 : CertTree := (.conflictDup 3 5 6 8)
theorem t118683_ok : checkTreeNode 11 72 11 [1,3,0,6,10,2,9,7,8,5] [] [] t118683 = true := by
  decide +kernel
def t118682 : CertTree := (.conflictDup 1 3 8 10)
theorem t118682_ok : checkTreeNode 11 72 11 [1,3,10,6,0,2,9,7,8,5] [] [] t118682 = true := by
  decide +kernel
def t118681 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t118681_ok : checkTreeNode 11 72 11 [1,3,0,6,0,2,9,7,8,5] [10] [] t118681 = true := by
  decide +kernel
def t118680 : CertTree := (.branch false t155972 [(2,t155973),(4,t155974)])
theorem t118680_ok : checkTreeNode 11 72 11 [1,3,0,6,0,2,8,7,9,5] [] [] t118680 = true := by
  dsimp only [t118680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155972_ok,t155973_ok,t155974_ok]
  decide +kernel
def t118679 : CertTree := (.branch false t155969 [(2,t155970),(4,t155971)])
theorem t118679_ok : checkTreeNode 11 72 11 [1,3,0,6,0,2,7,10,8,5] [] [] t118679 = true := by
  dsimp only [t118679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155969_ok,t155970_ok,t155971_ok]
  decide +kernel
def t118678 : CertTree := (.branch false t155966 [(2,t155967),(7,t155968)])
theorem t118678_ok : checkTreeNode 11 72 11 [1,3,0,6,10,2,7,0,8,5] [] [] t118678 = true := by
  dsimp only [t118678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155966_ok,t155967_ok,t155968_ok]
  decide +kernel
def t118677 : CertTree := (.conflictDup 1 3 8 10)
theorem t118677_ok : checkTreeNode 11 72 11 [1,3,10,6,0,2,7,0,8,5] [] [] t118677 = true := by
  decide +kernel
def t118676 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t118676_ok : checkTreeNode 11 72 11 [1,3,0,6,0,2,7,0,8,5] [10] [] t118676 = true := by
  decide +kernel
def t118675 : CertTree := (.conflictDup 6 8 8 10)
theorem t118675_ok : checkTreeNode 11 72 11 [1,3,0,6,0,2,7,8,10,5] [] [] t118675 = true := by
  decide +kernel
def t118674 : CertTree := (.branch false t155963 [(2,t155964),(8,t155965)])
theorem t118674_ok : checkTreeNode 11 72 11 [1,3,0,6,10,2,7,8,0,5] [] [] t118674 = true := by
  dsimp only [t118674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155963_ok,t155964_ok,t155965_ok]
  decide +kernel
def t118673 : CertTree := (.branch false t155960 [(4,t155961),(8,t155962)])
theorem t118673_ok : checkTreeNode 11 72 11 [1,3,10,6,0,2,7,8,0,5] [] [] t118673 = true := by
  dsimp only [t118673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155960_ok,t155961_ok,t155962_ok]
  decide +kernel
def t118672 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t118672_ok : checkTreeNode 11 72 11 [1,3,0,6,0,2,7,8,0,5] [10] [] t118672 = true := by
  decide +kernel
def t118671 : CertTree := (.conflictDup 3 6 8 10)
theorem t118671_ok : checkTreeNode 11 72 11 [1,3,0,6,7,2,0,8,10,5] [] [] t118671 = true := by
  decide +kernel
def t118670 : CertTree := (.branch false t155957 [(2,t155958),(8,t155959)])
theorem t118670_ok : checkTreeNode 11 72 11 [1,3,0,6,7,2,10,8,0,5] [] [] t118670 = true := by
  dsimp only [t118670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155957_ok,t155958_ok,t155959_ok]
  decide +kernel
def t118669 : CertTree := (.conflictDup 1 3 3 5)
theorem t118669_ok : checkTreeNode 11 72 11 [1,3,10,6,7,2,0,8,0,5] [] [] t118669 = true := by
  decide +kernel
def t118668 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t118668_ok : checkTreeNode 11 72 11 [1,3,0,6,7,2,0,8,0,5] [10] [] t118668 = true := by
  decide +kernel
def t118667 : CertTree := (.branch false t155953 [(3,t155954),(4,t155955),(6,t155956)])
theorem t118667_ok : checkTreeNode 11 72 11 [1,3,6,0,0,2,0,7,8,5] [] [] t118667 = true := by
  dsimp only [t118667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155953_ok,t155954_ok,t155955_ok,t155956_ok]
  decide +kernel
def t118666 : CertTree := (.advance 8 10 t155952)
theorem t118666_ok : checkTreeNode 11 72 11 [1,3,0,9,8,2,0,7,5,6] [] [] t118666 = true := by
  dsimp only [t118666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155952_ok]
  decide +kernel
def t118665 : CertTree := (.advance 8 10 t155951)
theorem t118665_ok : checkTreeNode 11 72 11 [1,3,0,0,8,2,7,0,5,6] [] [] t118665 = true := by
  dsimp only [t118665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155951_ok]
  decide +kernel
def t118664 : CertTree := (.advance 8 10 t155950)
theorem t118664_ok : checkTreeNode 11 72 11 [1,3,0,8,0,2,7,10,5,6] [] [] t118664 = true := by
  dsimp only [t118664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155950_ok]
  decide +kernel
def t118663 : CertTree := (.advance 8 10 t155949)
theorem t118663_ok : checkTreeNode 11 72 11 [1,3,0,8,10,2,7,0,5,6] [] [] t118663 = true := by
  dsimp only [t118663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155949_ok]
  decide +kernel
def t118662 : CertTree := (.advance 8 10 t155948)
theorem t118662_ok : checkTreeNode 11 72 11 [1,3,10,8,0,2,7,0,5,6] [] [] t118662 = true := by
  dsimp only [t118662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155948_ok]
  decide +kernel
def t118661 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t118661_ok : checkTreeNode 11 72 11 [1,3,0,8,0,2,7,0,5,6] [10] [] t118661 = true := by
  decide +kernel
def t118660 : CertTree := (.conflictDup 4 7 7 10)
theorem t118660_ok : checkTreeNode 11 72 11 [1,3,0,0,7,2,10,8,5,6] [] [] t118660 = true := by
  decide +kernel
def t118659 : CertTree := (.conflictDup 3 6 7 10)
theorem t118659_ok : checkTreeNode 11 72 11 [1,3,0,10,7,2,0,8,5,6] [] [] t118659 = true := by
  decide +kernel
def t118658 : CertTree := (.conflictDup 1 3 7 9)
theorem t118658_ok : checkTreeNode 11 72 11 [1,3,10,0,7,2,0,8,5,6] [] [] t118658 = true := by
  decide +kernel
def t118657 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118657_ok : checkTreeNode 11 72 11 [1,3,0,0,7,2,0,8,5,6] [10] [] t118657 = true := by
  decide +kernel
def t118656 : CertTree := (.advance 8 10 t155947)
theorem t118656_ok : checkTreeNode 11 72 11 [1,3,0,0,7,2,8,0,5,6] [] [] t118656 = true := by
  dsimp only [t118656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155947_ok]
  decide +kernel
def t118655 : CertTree := (.conflictDup 3 5 7 9)
theorem t118655_ok : checkTreeNode 11 72 11 [1,3,0,8,7,2,0,10,5,6] [] [] t118655 = true := by
  decide +kernel
def t118654 : CertTree := (.advance 8 10 t155946)
theorem t118654_ok : checkTreeNode 11 72 11 [1,3,0,8,7,2,10,0,5,6] [] [] t118654 = true := by
  dsimp only [t118654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155946_ok]
  decide +kernel
def t118653 : CertTree := (.dual 2 [(1,p 0x99e39cc)] [])
theorem t118653_ok : checkTreeNode 11 72 11 [1,3,10,8,7,2,0,0,5,6] [] [] t118653 = true := by
  decide +kernel
def t118652 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t118652_ok : checkTreeNode 11 72 11 [1,3,0,8,7,2,0,0,5,6] [10] [] t118652 = true := by
  decide +kernel
def t118651 : CertTree := (.advance 8 10 t155945)
theorem t118651_ok : checkTreeNode 11 72 11 [1,3,0,7,0,2,8,9,5,6] [] [] t118651 = true := by
  dsimp only [t118651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155945_ok]
  decide +kernel
def t118650 : CertTree := (.advance 8 10 t155944)
theorem t118650_ok : checkTreeNode 11 72 11 [1,3,9,7,0,2,8,0,5,6] [] [] t118650 = true := by
  dsimp only [t118650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155944_ok]
  decide +kernel
def t118649 : CertTree := (.advance 8 10 t155943)
theorem t118649_ok : checkTreeNode 11 72 11 [1,3,0,7,8,2,0,9,5,6] [] [] t118649 = true := by
  dsimp only [t118649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155943_ok]
  decide +kernel
def t80144 : CertTree := (.branch false t118687 [(2,t118688),(4,t118689)])
theorem t80144_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,9,8,7,5] [] [] t80144 = true := by
  dsimp only [t80144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118687_ok,t118688_ok,t118689_ok]
  decide +kernel
def t80143 : CertTree := (.conflictDup 3 5 7 9)
theorem t80143_ok : checkTreeNode 11 72 10 [1,3,0,6,9,2,0,8,7,5] [] [] t80143 = true := by
  decide +kernel
def t80142 : CertTree := (.conflictDup 1 3 8 10)
theorem t80142_ok : checkTreeNode 11 72 10 [1,3,9,6,0,2,0,8,7,5] [] [] t80142 = true := by
  decide +kernel
def t80141 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t80141_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,0,8,7,5] [9] [] t80141 = true := by
  decide +kernel
def t80140 : CertTree := (.advance 5 7 t118686)
theorem t80140_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,8,9,7,5] [] [] t80140 = true := by
  dsimp only [t80140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118686_ok]
  decide +kernel
def t80139 : CertTree := (.advance 5 7 t118685)
theorem t80139_ok : checkTreeNode 11 72 10 [1,3,0,6,9,2,8,0,7,5] [] [] t80139 = true := by
  dsimp only [t80139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118685_ok]
  decide +kernel
def t80138 : CertTree := (.conflictDup 1 3 8 10)
theorem t80138_ok : checkTreeNode 11 72 10 [1,3,9,6,0,2,8,0,7,5] [] [] t80138 = true := by
  decide +kernel
def t80137 : CertTree := (.dual 10001 [(641,p 0x2a520e290622394834518828c2),(385,p 0x2a520e21061e31482c418820c2),(128,p 0x29081a31482c418820c2)] [])
theorem t80137_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,8,0,7,5] [9] [] t80137 = true := by
  decide +kernel
def t80136 : CertTree := (.conflictDup 3 6 7 9)
theorem t80136_ok : checkTreeNode 11 72 10 [1,3,0,6,8,2,0,9,7,5] [] [] t80136 = true := by
  decide +kernel
def t80135 : CertTree := (.advance 4 6 t118684)
theorem t80135_ok : checkTreeNode 11 72 10 [1,3,0,6,8,2,9,0,7,5] [] [] t80135 = true := by
  dsimp only [t80135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118684_ok]
  decide +kernel
def t80134 : CertTree := (.conflictDup 1 3 8 10)
theorem t80134_ok : checkTreeNode 11 72 10 [1,3,9,6,8,2,0,0,7,5] [] [] t80134 = true := by
  decide +kernel
def t80133 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t80133_ok : checkTreeNode 11 72 10 [1,3,0,6,8,2,0,0,7,5] [9] [] t80133 = true := by
  decide +kernel
def t80132 : CertTree := (.branch false t118681 [(2,t118682),(4,t118683)])
theorem t80132_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,9,7,8,5] [] [] t80132 = true := by
  dsimp only [t80132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118681_ok,t118682_ok,t118683_ok]
  decide +kernel
def t80131 : CertTree := (.conflictDup 3 5 7 9)
theorem t80131_ok : checkTreeNode 11 72 10 [1,3,0,6,9,2,0,7,8,5] [] [] t80131 = true := by
  decide +kernel
def t80130 : CertTree := (.conflictDup 0 3 8 10)
theorem t80130_ok : checkTreeNode 11 72 10 [1,3,9,6,0,2,0,7,8,5] [] [] t80130 = true := by
  decide +kernel
def t80129 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t80129_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,0,7,8,5] [9] [] t80129 = true := by
  decide +kernel
def t80128 : CertTree := (.advance 5 7 t118680)
theorem t80128_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,8,7,9,5] [] [] t80128 = true := by
  dsimp only [t80128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118680_ok]
  decide +kernel
def t80127 : CertTree := (.conflictDup 3 5 6 8)
theorem t80127_ok : checkTreeNode 11 72 10 [1,3,0,6,9,2,8,7,0,5] [] [] t80127 = true := by
  decide +kernel
def t80126 : CertTree := (.conflictDup 2 4 6 8)
theorem t80126_ok : checkTreeNode 11 72 10 [1,3,9,6,0,2,8,7,0,5] [] [] t80126 = true := by
  decide +kernel
def t80125 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t80125_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,8,7,0,5] [9] [] t80125 = true := by
  decide +kernel
def t80124 : CertTree := (.conflictDup 3 5 8 10)
theorem t80124_ok : checkTreeNode 11 72 10 [1,3,0,6,8,2,0,7,9,5] [] [] t80124 = true := by
  decide +kernel
def t80123 : CertTree := (.conflictDup 3 6 6 8)
theorem t80123_ok : checkTreeNode 11 72 10 [1,3,0,6,8,2,9,7,0,5] [] [] t80123 = true := by
  decide +kernel
def t80122 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t80122_ok : checkTreeNode 11 72 10 [1,3,9,6,8,2,0,7,0,5] [] [] t80122 = true := by
  decide +kernel
def t80121 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t80121_ok : checkTreeNode 11 72 10 [1,3,0,6,8,2,0,7,0,5] [9] [] t80121 = true := by
  decide +kernel
def t80120 : CertTree := (.branch false t118676 [(2,t118677),(4,t118678),(7,t118679)])
theorem t80120_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,7,0,8,5] [] [] t80120 = true := by
  dsimp only [t80120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118676_ok,t118677_ok,t118678_ok,t118679_ok]
  decide +kernel
def t80119 : CertTree := (.branch false t118672 [(2,t118673),(4,t118674),(8,t118675)])
theorem t80119_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,7,8,0,5] [] [] t80119 = true := by
  dsimp only [t80119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118672_ok,t118673_ok,t118674_ok,t118675_ok]
  decide +kernel
def t80118 : CertTree := (.branch false t118668 [(2,t118669),(6,t118670),(8,t118671)])
theorem t80118_ok : checkTreeNode 11 72 10 [1,3,0,6,7,2,0,8,0,5] [] [] t80118 = true := by
  dsimp only [t80118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118668_ok,t118669_ok,t118670_ok,t118671_ok]
  decide +kernel
def t80117 : CertTree := (.advance 0 3 t118667)
theorem t80117_ok : checkTreeNode 11 72 10 [1,3,6,0,0,2,0,7,8,5] [] [] t80117 = true := by
  dsimp only [t80117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118667_ok]
  decide +kernel
def t80116 : CertTree := (.conflictDup 5 7 8 10)
theorem t80116_ok : checkTreeNode 11 72 10 [1,3,0,0,8,2,9,7,5,6] [] [] t80116 = true := by
  decide +kernel
def t80115 : CertTree := (.advance 4 6 t118666)
theorem t80115_ok : checkTreeNode 11 72 10 [1,3,0,9,8,2,0,7,5,6] [] [] t80115 = true := by
  dsimp only [t80115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118666_ok]
  decide +kernel
def t80114 : CertTree := (.conflictDup 1 3 7 9)
theorem t80114_ok : checkTreeNode 11 72 10 [1,3,9,0,8,2,0,7,5,6] [] [] t80114 = true := by
  decide +kernel
def t80113 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t80113_ok : checkTreeNode 11 72 10 [1,3,0,0,8,2,0,7,5,6] [9] [] t80113 = true := by
  decide +kernel
def t80112 : CertTree := (.conflictDup 5 7 8 10)
theorem t80112_ok : checkTreeNode 11 72 10 [1,3,0,8,0,2,9,7,5,6] [] [] t80112 = true := by
  decide +kernel
def t80111 : CertTree := (.conflictDup 4 6 8 10)
theorem t80111_ok : checkTreeNode 11 72 10 [1,3,0,8,9,2,0,7,5,6] [] [] t80111 = true := by
  decide +kernel
def t80110 : CertTree := (.conflictDup 1 3 7 9)
theorem t80110_ok : checkTreeNode 11 72 10 [1,3,9,8,0,2,0,7,5,6] [] [] t80110 = true := by
  decide +kernel
def t80109 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80109_ok : checkTreeNode 11 72 10 [1,3,0,8,0,2,0,7,5,6] [9] [] t80109 = true := by
  decide +kernel
def t80108 : CertTree := (.advance 4 6 t118665)
theorem t80108_ok : checkTreeNode 11 72 10 [1,3,0,0,8,2,7,0,5,6] [] [] t80108 = true := by
  dsimp only [t80108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118665_ok]
  decide +kernel
def t80107 : CertTree := (.branch false t118661 [(2,t118662),(4,t118663),(7,t118664)])
theorem t80107_ok : checkTreeNode 11 72 10 [1,3,0,8,0,2,7,0,5,6] [] [] t80107 = true := by
  dsimp only [t80107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118661_ok,t118662_ok,t118663_ok,t118664_ok]
  decide +kernel
def t80106 : CertTree := (.branch false t118657 [(2,t118658),(3,t118659),(6,t118660)])
theorem t80106_ok : checkTreeNode 11 72 10 [1,3,0,0,7,2,0,8,5,6] [] [] t80106 = true := by
  dsimp only [t80106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118657_ok,t118658_ok,t118659_ok,t118660_ok]
  decide +kernel
def t80105 : CertTree := (.advance 5 7 t118656)
theorem t80105_ok : checkTreeNode 11 72 10 [1,3,0,0,7,2,8,0,5,6] [] [] t80105 = true := by
  dsimp only [t80105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118656_ok]
  decide +kernel
def t80104 : CertTree := (.branch false t118652 [(2,t118653),(6,t118654),(7,t118655)])
theorem t80104_ok : checkTreeNode 11 72 10 [1,3,0,8,7,2,0,0,5,6] [] [] t80104 = true := by
  dsimp only [t80104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118652_ok,t118653_ok,t118654_ok,t118655_ok]
  decide +kernel
def t80103 : CertTree := (.conflictDup 5 7 8 10)
theorem t80103_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,9,8,5,6] [] [] t80103 = true := by
  decide +kernel
def t80102 : CertTree := (.conflictDup 4 6 8 10)
theorem t80102_ok : checkTreeNode 11 72 10 [1,3,0,7,9,2,0,8,5,6] [] [] t80102 = true := by
  decide +kernel
def t80101 : CertTree := (.conflictDup 1 4 7 10)
theorem t80101_ok : checkTreeNode 11 72 10 [1,3,9,7,0,2,0,8,5,6] [] [] t80101 = true := by
  decide +kernel
def t80100 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80100_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,0,8,5,6] [9] [] t80100 = true := by
  decide +kernel
def t80099 : CertTree := (.advance 5 7 t118651)
theorem t80099_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,8,9,5,6] [] [] t80099 = true := by
  dsimp only [t80099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118651_ok]
  decide +kernel
def t80098 : CertTree := (.conflictDup 4 6 8 10)
theorem t80098_ok : checkTreeNode 11 72 10 [1,3,0,7,9,2,8,0,5,6] [] [] t80098 = true := by
  decide +kernel
def t80097 : CertTree := (.advance 5 7 t118650)
theorem t80097_ok : checkTreeNode 11 72 10 [1,3,9,7,0,2,8,0,5,6] [] [] t80097 = true := by
  dsimp only [t80097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118650_ok]
  decide +kernel
def t80096 : CertTree := (.dual 10001 [(641,p 0x2a520e290622394834518828c2),(385,p 0x2a520e21061e31482c418820c2),(128,p 0x29081a31482c418820c2)] [])
theorem t80096_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,8,0,5,6] [9] [] t80096 = true := by
  decide +kernel
def t80095 : CertTree := (.advance 4 6 t118649)
theorem t80095_ok : checkTreeNode 11 72 10 [1,3,0,7,8,2,0,9,5,6] [] [] t80095 = true := by
  dsimp only [t80095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118649_ok]
  decide +kernel
def t80094 : CertTree := (.conflictDup 5 7 8 10)
theorem t80094_ok : checkTreeNode 11 72 10 [1,3,0,7,8,2,9,0,5,6] [] [] t80094 = true := by
  decide +kernel
def t80093 : CertTree := (.dual 1 [(1,p 0x2239ce)] [])
theorem t80093_ok : checkTreeNode 11 72 10 [1,3,9,7,8,2,0,0,5,6] [] [] t80093 = true := by
  decide +kernel
def t80092 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t80092_ok : checkTreeNode 11 72 10 [1,3,0,7,8,2,0,0,5,6] [9] [] t80092 = true := by
  decide +kernel
def t46514 : CertTree := (.branch false t80141 [(2,t80142),(4,t80143),(6,t80144)])
theorem t46514_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,0,8,7,5] [] [] t46514 = true := by
  dsimp only [t46514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80141_ok,t80142_ok,t80143_ok,t80144_ok]
  decide +kernel
def t46513 : CertTree := (.branch false t80137 [(2,t80138),(4,t80139),(7,t80140)])
theorem t46513_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,8,0,7,5] [] [] t46513 = true := by
  dsimp only [t46513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80137_ok,t80138_ok,t80139_ok,t80140_ok]
  decide +kernel
def t46512 : CertTree := (.branch false t80133 [(2,t80134),(6,t80135),(7,t80136)])
theorem t46512_ok : checkTreeNode 11 72 9 [1,3,0,6,8,2,0,0,7,5] [] [] t46512 = true := by
  dsimp only [t46512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80133_ok,t80134_ok,t80135_ok,t80136_ok]
  decide +kernel
def t46511 : CertTree := (.conflictDup 0 3 8 10)
theorem t46511_ok : checkTreeNode 11 72 9 [1,3,8,6,0,2,0,0,7,5] [] [] t46511 = true := by
  decide +kernel
def t46510 : CertTree := (.dual 7 [(1,p 0x55320e61e39482c418820c2)] [])
theorem t46510_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,0,0,7,5] [8] [] t46510 = true := by
  decide +kernel
def t46509 : CertTree := (.branch false t80129 [(2,t80130),(4,t80131),(6,t80132)])
theorem t46509_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,0,7,8,5] [] [] t46509 = true := by
  dsimp only [t46509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80129_ok,t80130_ok,t80131_ok,t80132_ok]
  decide +kernel
def t46508 : CertTree := (.branch false t80125 [(2,t80126),(4,t80127),(8,t80128)])
theorem t46508_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,8,7,0,5] [] [] t46508 = true := by
  dsimp only [t46508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80125_ok,t80126_ok,t80127_ok,t80128_ok]
  decide +kernel
def t46507 : CertTree := (.branch false t80121 [(2,t80122),(6,t80123),(8,t80124)])
theorem t46507_ok : checkTreeNode 11 72 9 [1,3,0,6,8,2,0,7,0,5] [] [] t46507 = true := by
  dsimp only [t46507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80121_ok,t80122_ok,t80123_ok,t80124_ok]
  decide +kernel
def t46506 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t46506_ok : checkTreeNode 11 72 9 [1,3,8,6,0,2,0,7,0,5] [] [] t46506 = true := by
  decide +kernel
def t46505 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t46505_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,0,7,0,5] [8] [] t46505 = true := by
  decide +kernel
def t46504 : CertTree := (.advance 5 7 t80120)
theorem t46504_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,7,0,8,5] [] [] t46504 = true := by
  dsimp only [t46504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80120_ok]
  decide +kernel
def t46503 : CertTree := (.advance 5 7 t80119)
theorem t46503_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,7,8,0,5] [] [] t46503 = true := by
  dsimp only [t46503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80119_ok]
  decide +kernel
def t46502 : CertTree := (.dual 10005 [(667,p 0x555290714830941442083c718838c2),(2000,p 0x264210),(2000,p 0x4a52)] [])
theorem t46502_ok : checkTreeNode 11 72 9 [1,3,0,6,8,2,7,0,0,5] [] [] t46502 = true := by
  decide +kernel
def t46501 : CertTree := (.dual 2 [(1,p 0x1544841c314a)] [])
theorem t46501_ok : checkTreeNode 11 72 9 [1,3,8,6,0,2,7,0,0,5] [] [] t46501 = true := by
  decide +kernel
def t46500 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t46500_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,7,0,0,5] [8] [] t46500 = true := by
  decide +kernel
def t46499 : CertTree := (.conflictDup 3 5 8 10)
theorem t46499_ok : checkTreeNode 11 72 9 [1,3,0,6,7,2,0,0,8,5] [] [] t46499 = true := by
  decide +kernel
def t46498 : CertTree := (.advance 4 6 t80118)
theorem t46498_ok : checkTreeNode 11 72 9 [1,3,0,6,7,2,0,8,0,5] [] [] t46498 = true := by
  dsimp only [t46498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80118_ok]
  decide +kernel
def t46497 : CertTree := (.dual 10005 [(667,p 0x555290714830941442083c718838c2),(2000,p 0x264210),(2000,p 0x4a52)] [])
theorem t46497_ok : checkTreeNode 11 72 9 [1,3,0,6,7,2,8,0,0,5] [] [] t46497 = true := by
  decide +kernel
def t46496 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t46496_ok : checkTreeNode 11 72 9 [1,3,8,6,7,2,0,0,0,5] [] [] t46496 = true := by
  decide +kernel
def t46495 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t46495_ok : checkTreeNode 11 72 9 [1,3,0,6,7,2,0,0,0,5] [8] [] t46495 = true := by
  decide +kernel
def t46494 : CertTree := (.advance 1 3 t80117)
theorem t46494_ok : checkTreeNode 11 72 9 [1,3,6,0,0,2,0,7,8,5] [] [] t46494 = true := by
  dsimp only [t46494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80117_ok]
  decide +kernel
def t46493 : CertTree := (.conflictDup 0 3 5 7)
theorem t46493_ok : checkTreeNode 11 72 9 [1,3,6,0,0,2,8,7,0,5] [] [] t46493 = true := by
  decide +kernel
def t46492 : CertTree := (.conflictDup 0 3 4 6)
theorem t46492_ok : checkTreeNode 11 72 9 [1,3,6,0,8,2,0,7,0,5] [] [] t46492 = true := by
  decide +kernel
def t46491 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t46491_ok : checkTreeNode 11 72 9 [1,3,6,8,0,2,0,7,0,5] [] [] t46491 = true := by
  decide +kernel
def t46490 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t46490_ok : checkTreeNode 11 72 9 [1,3,6,0,0,2,0,7,0,5] [8] [] t46490 = true := by
  decide +kernel
def t46489 : CertTree := (.dual 10000 [(667,p 0x44f24418820c2),(666,p 0x3cd24418820c2),(667,p 0x34b1c318818c2)] [])
theorem t46489_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,8,7,5,6] [] [] t46489 = true := by
  decide +kernel
def t46488 : CertTree := (.branch false t80113 [(2,t80114),(3,t80115),(6,t80116)])
theorem t46488_ok : checkTreeNode 11 72 9 [1,3,0,0,8,2,0,7,5,6] [] [] t46488 = true := by
  dsimp only [t46488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80113_ok,t80114_ok,t80115_ok,t80116_ok]
  decide +kernel
def t46487 : CertTree := (.branch false t80109 [(2,t80110),(4,t80111),(6,t80112)])
theorem t46487_ok : checkTreeNode 11 72 9 [1,3,0,8,0,2,0,7,5,6] [] [] t46487 = true := by
  dsimp only [t46487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80109_ok,t80110_ok,t80111_ok,t80112_ok]
  decide +kernel
def t46486 : CertTree := (.conflictDup 1 3 8 10)
theorem t46486_ok : checkTreeNode 11 72 9 [1,3,8,0,0,2,0,7,5,6] [] [] t46486 = true := by
  decide +kernel
def t46485 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t46485_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,0,7,5,6] [8] [] t46485 = true := by
  decide +kernel
def t46484 : CertTree := (.dual 10000 [(667,p 0x44f24418820c2),(666,p 0x3cd24418820c2),(667,p 0x34b1c318818c2)] [])
theorem t46484_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,7,8,5,6] [] [] t46484 = true := by
  decide +kernel
def t46483 : CertTree := (.advance 5 7 t80108)
theorem t46483_ok : checkTreeNode 11 72 9 [1,3,0,0,8,2,7,0,5,6] [] [] t46483 = true := by
  dsimp only [t46483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80108_ok]
  decide +kernel
def t46482 : CertTree := (.advance 5 7 t80107)
theorem t46482_ok : checkTreeNode 11 72 9 [1,3,0,8,0,2,7,0,5,6] [] [] t46482 = true := by
  dsimp only [t46482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80107_ok]
  decide +kernel
def t46481 : CertTree := (.conflictDup 1 3 8 10)
theorem t46481_ok : checkTreeNode 11 72 9 [1,3,8,0,0,2,7,0,5,6] [] [] t46481 = true := by
  decide +kernel
def t46480 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t46480_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,7,0,5,6] [8] [] t46480 = true := by
  decide +kernel
def t46479 : CertTree := (.advance 4 6 t80106)
theorem t46479_ok : checkTreeNode 11 72 9 [1,3,0,0,7,2,0,8,5,6] [] [] t46479 = true := by
  dsimp only [t46479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80106_ok]
  decide +kernel
def t46478 : CertTree := (.advance 4 6 t80105)
theorem t46478_ok : checkTreeNode 11 72 9 [1,3,0,0,7,2,8,0,5,6] [] [] t46478 = true := by
  dsimp only [t46478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80105_ok]
  decide +kernel
def t46477 : CertTree := (.advance 4 6 t80104)
theorem t46477_ok : checkTreeNode 11 72 9 [1,3,0,8,7,2,0,0,5,6] [] [] t46477 = true := by
  dsimp only [t46477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80104_ok]
  decide +kernel
def t46476 : CertTree := (.conflictDup 1 3 8 10)
theorem t46476_ok : checkTreeNode 11 72 9 [1,3,8,0,7,2,0,0,5,6] [] [] t46476 = true := by
  decide +kernel
def t46475 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t46475_ok : checkTreeNode 11 72 9 [1,3,0,0,7,2,0,0,5,6] [8] [] t46475 = true := by
  decide +kernel
def t46474 : CertTree := (.branch false t80100 [(2,t80101),(4,t80102),(6,t80103)])
theorem t46474_ok : checkTreeNode 11 72 9 [1,3,0,7,0,2,0,8,5,6] [] [] t46474 = true := by
  dsimp only [t46474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80100_ok,t80101_ok,t80102_ok,t80103_ok]
  decide +kernel
def t46473 : CertTree := (.branch false t80096 [(2,t80097),(4,t80098),(7,t80099)])
theorem t46473_ok : checkTreeNode 11 72 9 [1,3,0,7,0,2,8,0,5,6] [] [] t46473 = true := by
  dsimp only [t46473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80096_ok,t80097_ok,t80098_ok,t80099_ok]
  decide +kernel
def t46472 : CertTree := (.branch false t80092 [(2,t80093),(6,t80094),(7,t80095)])
theorem t46472_ok : checkTreeNode 11 72 9 [1,3,0,7,8,2,0,0,5,6] [] [] t46472 = true := by
  dsimp only [t46472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80092_ok,t80093_ok,t80094_ok,t80095_ok]
  decide +kernel
def t46471 : CertTree := (.conflictDup 1 3 8 10)
theorem t46471_ok : checkTreeNode 11 72 9 [1,3,8,7,0,2,0,0,5,6] [] [] t46471 = true := by
  decide +kernel
def t46470 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t46470_ok : checkTreeNode 11 72 9 [1,3,0,7,0,2,0,0,5,6] [8] [] t46470 = true := by
  decide +kernel
def t23117 : CertTree := (.branch false t46510 [(2,t46511),(4,t46512),(6,t46513),(7,t46514)])
theorem t23117_ok : checkTreeNode 11 72 8 [1,3,0,6,0,2,0,0,7,5] [] [] t23117 = true := by
  dsimp only [t23117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46510_ok,t46511_ok,t46512_ok,t46513_ok,t46514_ok]
  decide +kernel
def t23116 : CertTree := (.branch false t46505 [(2,t46506),(4,t46507),(6,t46508),(8,t46509)])
theorem t23116_ok : checkTreeNode 11 72 8 [1,3,0,6,0,2,0,7,0,5] [] [] t23116 = true := by
  dsimp only [t23116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46505_ok,t46506_ok,t46507_ok,t46508_ok,t46509_ok]
  decide +kernel
def t23115 : CertTree := (.branch false t46500 [(2,t46501),(4,t46502),(7,t46503),(8,t46504)])
theorem t23115_ok : checkTreeNode 11 72 8 [1,3,0,6,0,2,7,0,0,5] [] [] t23115 = true := by
  dsimp only [t23115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46500_ok,t46501_ok,t46502_ok,t46503_ok,t46504_ok]
  decide +kernel
def t23114 : CertTree := (.branch false t46495 [(2,t46496),(6,t46497),(7,t46498),(8,t46499)])
theorem t23114_ok : checkTreeNode 11 72 8 [1,3,0,6,7,2,0,0,0,5] [] [] t23114 = true := by
  dsimp only [t23114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46495_ok,t46496_ok,t46497_ok,t46498_ok,t46499_ok]
  decide +kernel
def t23113 : CertTree := (.dual 3 [(1,p 0x154d11ce61a2948)] [])
theorem t23113_ok : checkTreeNode 11 72 8 [1,3,7,6,0,2,0,0,0,5] [] [] t23113 = true := by
  decide +kernel
def t23112 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t23112_ok : checkTreeNode 11 72 8 [1,3,0,6,0,2,0,0,0,5] [7] [] t23112 = true := by
  decide +kernel
def t23111 : CertTree := (.dual 2 [(1,p 0x133c73986922106)] [])
theorem t23111_ok : checkTreeNode 11 72 8 [1,3,6,0,0,2,0,0,7,5] [] [] t23111 = true := by
  decide +kernel
def t23110 : CertTree := (.branch false t46490 [(3,t46491),(4,t46492),(6,t46493),(8,t46494)])
theorem t23110_ok : checkTreeNode 11 72 8 [1,3,6,0,0,2,0,7,0,5] [] [] t23110 = true := by
  dsimp only [t23110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46490_ok,t46491_ok,t46492_ok,t46493_ok,t46494_ok]
  decide +kernel
def t23109 : CertTree := (.conflictDup 1 3 5 7)
theorem t23109_ok : checkTreeNode 11 72 8 [1,3,6,0,0,2,7,0,0,5] [] [] t23109 = true := by
  decide +kernel
def t23108 : CertTree := (.conflictDup 1 3 4 6)
theorem t23108_ok : checkTreeNode 11 72 8 [1,3,6,0,7,2,0,0,0,5] [] [] t23108 = true := by
  decide +kernel
def t23107 : CertTree := (.dual 3 [(1,p 0x154d11ce61a2948)] [])
theorem t23107_ok : checkTreeNode 11 72 8 [1,3,6,7,0,2,0,0,0,5] [] [] t23107 = true := by
  decide +kernel
def t23106 : CertTree := (.dual 30 [(1,p 0x1555528e62278c41852082902),(2,p 0x1555520e61e68a41842082102),(2,p 0x1554f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t23106_ok : checkTreeNode 11 72 8 [1,3,6,0,0,2,0,0,0,5] [7] [] t23106 = true := by
  decide +kernel
def t23105 : CertTree := (.branch false t46485 [(2,t46486),(3,t46487),(4,t46488),(6,t46489)])
theorem t23105_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,0,7,5,6] [] [] t23105 = true := by
  dsimp only [t23105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46485_ok,t46486_ok,t46487_ok,t46488_ok,t46489_ok]
  decide +kernel
def t23104 : CertTree := (.branch false t46480 [(2,t46481),(3,t46482),(4,t46483),(7,t46484)])
theorem t23104_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,7,0,5,6] [] [] t23104 = true := by
  dsimp only [t23104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46480_ok,t46481_ok,t46482_ok,t46483_ok,t46484_ok]
  decide +kernel
def t23103 : CertTree := (.branch false t46475 [(2,t46476),(3,t46477),(6,t46478),(7,t46479)])
theorem t23103_ok : checkTreeNode 11 72 8 [1,3,0,0,7,2,0,0,5,6] [] [] t23103 = true := by
  dsimp only [t23103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46475_ok,t46476_ok,t46477_ok,t46478_ok,t46479_ok]
  decide +kernel
def t23102 : CertTree := (.branch false t46470 [(2,t46471),(4,t46472),(6,t46473),(7,t46474)])
theorem t23102_ok : checkTreeNode 11 72 8 [1,3,0,7,0,2,0,0,5,6] [] [] t23102 = true := by
  dsimp only [t23102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46470_ok,t46471_ok,t46472_ok,t46473_ok,t46474_ok]
  decide +kernel
def t23101 : CertTree := (.conflictDup 0 3 8 10)
theorem t23101_ok : checkTreeNode 11 72 8 [1,3,7,0,0,2,0,0,5,6] [] [] t23101 = true := by
  decide +kernel
def t23100 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t23100_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,0,0,5,6] [7] [] t23100 = true := by
  decide +kernel
def t8935 : CertTree := (.branch false t23112 [(2,t23113),(4,t23114),(6,t23115),(7,t23116),(8,t23117)])
theorem t8935_ok : checkTreeNode 11 72 7 [1,3,0,6,0,2,0,0,0,5] [] [] t8935 = true := by
  dsimp only [t8935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23112_ok,t23113_ok,t23114_ok,t23115_ok,t23116_ok,t23117_ok]
  decide +kernel
def t8934 : CertTree := (.branch false t23106 [(3,t23107),(4,t23108),(6,t23109),(7,t23110),(8,t23111)])
theorem t8934_ok : checkTreeNode 11 72 7 [1,3,6,0,0,2,0,0,0,5] [] [] t8934 = true := by
  dsimp only [t8934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23106_ok,t23107_ok,t23108_ok,t23109_ok,t23110_ok,t23111_ok]
  decide +kernel
def t8933 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f34518828c2),(2,p 0x2aaaa41cc3cd2c418820c2),(2,p 0x2aa9e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t8933_ok : checkTreeNode 11 72 7 [1,3,0,0,0,2,0,0,0,5] [6] [] t8933 = true := by
  decide +kernel
def t8932 : CertTree := (.branch false t23100 [(2,t23101),(3,t23102),(4,t23103),(6,t23104),(7,t23105)])
theorem t8932_ok : checkTreeNode 11 72 7 [1,3,0,0,0,2,0,0,5,6] [] [] t8932 = true := by
  dsimp only [t8932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23100_ok,t23101_ok,t23102_ok,t23103_ok,t23104_ok,t23105_ok]
  decide +kernel
end Pure11L72
