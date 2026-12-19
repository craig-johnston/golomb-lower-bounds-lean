import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230271 : CertTree := (.conflictDup 1 4 7 10)
theorem t230271_ok : checkTreeNode 11 72 18 [4,8,15,1,10,3,6,17,5,2] [] [] t230271 = true := by
  decide +kernel
def t230270 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230270_ok : checkTreeNode 11 72 18 [4,8,15,1,10,3,6,0,5,2] [17] [] t230270 = true := by
  decide +kernel
def t229712 : CertTree := (.branch false t230270 [(7,t230271)])
theorem t229712_ok : checkTreeNode 11 72 17 [4,8,15,1,10,3,6,0,5,2] [] [] t229712 = true := by
  dsimp only [t229712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230270_ok,t230271_ok]
  decide +kernel
def t228239 : CertTree := (.conflictDup 3 7 7 9)
theorem t228239_ok : checkTreeNode 11 72 16 [4,8,0,1,10,3,6,15,5,2] [] [] t228239 = true := by
  decide +kernel
def t228238 : CertTree := (.advance 2 4 t229712)
theorem t228238_ok : checkTreeNode 11 72 16 [4,8,15,1,10,3,6,0,5,2] [] [] t228238 = true := by
  dsimp only [t228238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229712_ok]
  decide +kernel
def t228237 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t228237_ok : checkTreeNode 11 72 16 [4,8,0,1,10,3,6,0,5,2] [15] [] t228237 = true := by
  decide +kernel
def t228236 : CertTree := (.conflictDup 0 5 6 10)
theorem t228236_ok : checkTreeNode 11 72 16 [4,6,15,1,8,3,14,13,5,2] [] [] t228236 = true := by
  decide +kernel
def t228235 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228235_ok : checkTreeNode 11 72 16 [4,6,0,1,8,3,14,13,5,2] [15] [] t228235 = true := by
  decide +kernel
def t225271 : CertTree := (.conflictDup 1 3 5 7)
theorem t225271_ok : checkTreeNode 11 72 15 [4,8,9,1,0,3,14,6,5,2] [] [] t225271 = true := by
  decide +kernel
def t225270 : CertTree := (.conflictDup 1 3 4 6)
theorem t225270_ok : checkTreeNode 11 72 15 [4,8,9,1,14,3,0,6,5,2] [] [] t225270 = true := by
  decide +kernel
def t225269 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t225269_ok : checkTreeNode 11 72 15 [4,8,9,1,0,3,0,6,5,2] [14] [] t225269 = true := by
  decide +kernel
def t225268 : CertTree := (.branch false t228237 [(2,t228238),(7,t228239)])
theorem t225268_ok : checkTreeNode 11 72 15 [4,8,0,1,10,3,6,0,5,2] [] [] t225268 = true := by
  dsimp only [t225268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228237_ok,t228238_ok,t228239_ok]
  decide +kernel
def t225267 : CertTree := (.branch false t228235 [(2,t228236)])
theorem t225267_ok : checkTreeNode 11 72 15 [4,6,0,1,8,3,14,13,5,2] [] [] t225267 = true := by
  dsimp only [t225267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228235_ok,t228236_ok]
  decide +kernel
def t225266 : CertTree := (.conflictDup 1 3 7 10)
theorem t225266_ok : checkTreeNode 11 72 15 [4,6,14,1,8,3,0,13,5,2] [] [] t225266 = true := by
  decide +kernel
def t225265 : CertTree := (.dual 1 [] [])
theorem t225265_ok : checkTreeNode 11 72 15 [4,6,0,1,8,3,0,13,5,2] [14] [] t225265 = true := by
  decide +kernel
def t225264 : CertTree := (.conflictDup 1 3 7 10)
theorem t225264_ok : checkTreeNode 11 72 15 [4,5,14,1,12,3,7,11,6,2] [] [] t225264 = true := by
  decide +kernel
def t225263 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225263_ok : checkTreeNode 11 72 15 [4,5,0,1,12,3,7,11,6,2] [14] [] t225263 = true := by
  decide +kernel
def t219073 : CertTree := (.branch false t225269 [(4,t225270),(6,t225271)])
theorem t219073_ok : checkTreeNode 11 72 14 [4,8,9,1,0,3,0,6,5,2] [] [] t219073 = true := by
  dsimp only [t219073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225269_ok,t225270_ok,t225271_ok]
  decide +kernel
def t219072 : CertTree := (.advance 3 6 t225268)
theorem t219072_ok : checkTreeNode 11 72 14 [4,8,0,1,10,3,6,0,5,2] [] [] t219072 = true := by
  dsimp only [t219072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225268_ok]
  decide +kernel
def t219071 : CertTree := (.conflictDup 1 3 7 9)
theorem t219071_ok : checkTreeNode 11 72 14 [4,8,10,1,0,3,6,13,5,2] [] [] t219071 = true := by
  decide +kernel
def t219070 : CertTree := (.conflictDup 0 3 4 7)
theorem t219070_ok : checkTreeNode 11 72 14 [4,8,10,1,13,3,6,0,5,2] [] [] t219070 = true := by
  decide +kernel
def t219069 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t219069_ok : checkTreeNode 11 72 14 [4,8,10,1,0,3,6,0,5,2] [13] [] t219069 = true := by
  decide +kernel
def t219068 : CertTree := (.branch false t225265 [(2,t225266),(6,t225267)])
theorem t219068_ok : checkTreeNode 11 72 14 [4,6,0,1,8,3,0,13,5,2] [] [] t219068 = true := by
  dsimp only [t219068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225265_ok,t225266_ok,t225267_ok]
  decide +kernel
def t219067 : CertTree := (.dual 2 [(1,p 0x842020c6)] [])
theorem t219067_ok : checkTreeNode 11 72 14 [4,6,0,1,8,3,13,0,5,2] [] [] t219067 = true := by
  decide +kernel
def t219066 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t219066_ok : checkTreeNode 11 72 14 [4,6,13,1,8,3,0,0,5,2] [] [] t219066 = true := by
  decide +kernel
def t219065 : CertTree := (.dual 2 [(1,p 0x842020c6)] [])
theorem t219065_ok : checkTreeNode 11 72 14 [4,6,0,1,8,3,0,0,5,2] [13] [] t219065 = true := by
  decide +kernel
def t219064 : CertTree := (.conflictDup 3 7 7 9)
theorem t219064_ok : checkTreeNode 11 72 14 [4,6,0,1,11,3,5,13,7,2] [] [] t219064 = true := by
  decide +kernel
def t219063 : CertTree := (.conflictDup 1 3 4 7)
theorem t219063_ok : checkTreeNode 11 72 14 [4,6,13,1,11,3,5,0,7,2] [] [] t219063 = true := by
  decide +kernel
def t219062 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219062_ok : checkTreeNode 11 72 14 [4,6,0,1,11,3,5,0,7,2] [13] [] t219062 = true := by
  decide +kernel
def t219061 : CertTree := (.conflictDup 0 4 7 10)
theorem t219061_ok : checkTreeNode 11 72 14 [4,6,11,1,0,3,5,13,7,2] [] [] t219061 = true := by
  decide +kernel
def t219060 : CertTree := (.conflictDup 0 3 4 7)
theorem t219060_ok : checkTreeNode 11 72 14 [4,6,11,1,13,3,5,0,7,2] [] [] t219060 = true := by
  decide +kernel
def t219059 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t219059_ok : checkTreeNode 11 72 14 [4,6,11,1,0,3,5,0,7,2] [13] [] t219059 = true := by
  decide +kernel
def t219058 : CertTree := (.branch false t225263 [(2,t225264)])
theorem t219058_ok : checkTreeNode 11 72 14 [4,5,0,1,12,3,7,11,6,2] [] [] t219058 = true := by
  dsimp only [t219058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225263_ok,t225264_ok]
  decide +kernel
def t219057 : CertTree := (.conflictDup 4 7 7 10)
theorem t219057_ok : checkTreeNode 11 72 14 [4,5,0,1,11,3,7,13,6,2] [] [] t219057 = true := by
  decide +kernel
def t219056 : CertTree := (.conflictDup 2 4 4 6)
theorem t219056_ok : checkTreeNode 11 72 14 [4,5,13,1,11,3,7,0,6,2] [] [] t219056 = true := by
  decide +kernel
def t219055 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219055_ok : checkTreeNode 11 72 14 [4,5,0,1,11,3,7,0,6,2] [13] [] t219055 = true := by
  decide +kernel
def t219054 : CertTree := (.conflictDup 0 4 7 10)
theorem t219054_ok : checkTreeNode 11 72 14 [4,5,11,1,0,3,7,13,6,2] [] [] t219054 = true := by
  decide +kernel
def t219053 : CertTree := (.conflictDup 1 3 4 6)
theorem t219053_ok : checkTreeNode 11 72 14 [4,5,11,1,13,3,7,0,6,2] [] [] t219053 = true := by
  decide +kernel
def t219052 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t219052_ok : checkTreeNode 11 72 14 [4,5,11,1,0,3,7,0,6,2] [13] [] t219052 = true := by
  decide +kernel
def t205491 : CertTree := (.conflictDup 0 4 6 9)
theorem t205491_ok : checkTreeNode 11 72 13 [4,10,8,1,0,3,12,6,5,2] [] [] t205491 = true := by
  decide +kernel
def t205490 : CertTree := (.conflictDup 3 5 7 10)
theorem t205490_ok : checkTreeNode 11 72 13 [4,10,8,1,12,3,0,6,5,2] [] [] t205490 = true := by
  decide +kernel
def t205489 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t205489_ok : checkTreeNode 11 72 13 [4,10,8,1,0,3,0,6,5,2] [12] [] t205489 = true := by
  decide +kernel
def t205488 : CertTree := (.advance 7 10 t219073)
theorem t205488_ok : checkTreeNode 11 72 13 [4,8,9,1,0,3,0,6,5,2] [] [] t205488 = true := by
  dsimp only [t205488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219073_ok]
  decide +kernel
def t205487 : CertTree := (.advance 4 6 t219072)
theorem t205487_ok : checkTreeNode 11 72 13 [4,8,0,1,10,3,6,0,5,2] [] [] t205487 = true := by
  dsimp only [t205487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219072_ok]
  decide +kernel
def t205486 : CertTree := (.branch false t219069 [(4,t219070),(7,t219071)])
theorem t205486_ok : checkTreeNode 11 72 13 [4,8,10,1,0,3,6,0,5,2] [] [] t205486 = true := by
  dsimp only [t205486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219069_ok,t219070_ok,t219071_ok]
  decide +kernel
def t205485 : CertTree := (.branch false t219065 [(2,t219066),(6,t219067),(7,t219068)])
theorem t205485_ok : checkTreeNode 11 72 13 [4,6,0,1,8,3,0,0,5,2] [] [] t205485 = true := by
  dsimp only [t205485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219065_ok,t219066_ok,t219067_ok,t219068_ok]
  decide +kernel
def t205484 : CertTree := (.branch false t219062 [(2,t219063),(7,t219064)])
theorem t205484_ok : checkTreeNode 11 72 13 [4,6,0,1,11,3,5,0,7,2] [] [] t205484 = true := by
  dsimp only [t205484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219062_ok,t219063_ok,t219064_ok]
  decide +kernel
def t205483 : CertTree := (.branch false t219059 [(4,t219060),(7,t219061)])
theorem t205483_ok : checkTreeNode 11 72 13 [4,6,11,1,0,3,5,0,7,2] [] [] t205483 = true := by
  dsimp only [t205483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219059_ok,t219060_ok,t219061_ok]
  decide +kernel
def t205482 : CertTree := (.conflictDup 0 3 7 9)
theorem t205482_ok : checkTreeNode 11 72 13 [4,10,5,1,0,3,8,12,7,2] [] [] t205482 = true := by
  decide +kernel
def t205481 : CertTree := (.conflictDup 1 3 4 6)
theorem t205481_ok : checkTreeNode 11 72 13 [4,10,5,1,12,3,8,0,7,2] [] [] t205481 = true := by
  decide +kernel
def t205480 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t205480_ok : checkTreeNode 11 72 13 [4,10,5,1,0,3,8,0,7,2] [12] [] t205480 = true := by
  decide +kernel
def t205479 : CertTree := (.advance 3 5 t219058)
theorem t205479_ok : checkTreeNode 11 72 13 [4,5,0,1,12,3,7,11,6,2] [] [] t205479 = true := by
  dsimp only [t205479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219058_ok]
  decide +kernel
def t205478 : CertTree := (.conflictDup 1 3 7 9)
theorem t205478_ok : checkTreeNode 11 72 13 [4,5,12,1,0,3,7,11,6,2] [] [] t205478 = true := by
  decide +kernel
def t205477 : CertTree := (.dual 10004 [(78,p 0x26494834618828c2),(310,p 0x1e31482c418820c2),(930,p 0x1a31482c418820c2),(232,p 0x34629020c6),(698,p 0x162948)] [])
theorem t205477_ok : checkTreeNode 11 72 13 [4,5,0,1,0,3,7,11,6,2] [12] [] t205477 = true := by
  decide +kernel
def t205476 : CertTree := (.branch false t219055 [(2,t219056),(7,t219057)])
theorem t205476_ok : checkTreeNode 11 72 13 [4,5,0,1,11,3,7,0,6,2] [] [] t205476 = true := by
  dsimp only [t205476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219055_ok,t219056_ok,t219057_ok]
  decide +kernel
def t205475 : CertTree := (.branch false t219052 [(4,t219053),(7,t219054)])
theorem t205475_ok : checkTreeNode 11 72 13 [4,5,11,1,0,3,7,0,6,2] [] [] t205475 = true := by
  dsimp only [t205475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219052_ok,t219053_ok,t219054_ok]
  decide +kernel
def t180483 : CertTree := (.branch false t205489 [(4,t205490),(6,t205491)])
theorem t180483_ok : checkTreeNode 11 72 12 [4,10,8,1,0,3,0,6,5,2] [] [] t180483 = true := by
  dsimp only [t180483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205489_ok,t205490_ok,t205491_ok]
  decide +kernel
def t180482 : CertTree := (.advance 0 2 t205488)
theorem t180482_ok : checkTreeNode 11 72 12 [4,8,9,1,0,3,0,6,5,2] [] [] t180482 = true := by
  dsimp only [t180482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205488_ok]
  decide +kernel
def t180481 : CertTree := (.advance 0 2 t205487)
theorem t180481_ok : checkTreeNode 11 72 12 [4,8,0,1,10,3,6,0,5,2] [] [] t180481 = true := by
  dsimp only [t180481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205487_ok]
  decide +kernel
def t180480 : CertTree := (.advance 0 2 t205486)
theorem t180480_ok : checkTreeNode 11 72 12 [4,8,10,1,0,3,6,0,5,2] [] [] t180480 = true := by
  dsimp only [t180480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205486_ok]
  decide +kernel
def t180479 : CertTree := (.conflictDup 3 6 7 10)
theorem t180479_ok : checkTreeNode 11 72 12 [4,6,0,1,11,3,9,8,5,2] [] [] t180479 = true := by
  decide +kernel
def t180478 : CertTree := (.conflictDup 0 4 6 9)
theorem t180478_ok : checkTreeNode 11 72 12 [4,6,11,1,0,3,9,8,5,2] [] [] t180478 = true := by
  decide +kernel
def t180477 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180477_ok : checkTreeNode 11 72 12 [4,6,0,1,0,3,9,8,5,2] [11] [] t180477 = true := by
  decide +kernel
def t180476 : CertTree := (.advance 3 6 t205485)
theorem t180476_ok : checkTreeNode 11 72 12 [4,6,0,1,8,3,0,0,5,2] [] [] t180476 = true := by
  dsimp only [t180476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205485_ok]
  decide +kernel
def t180475 : CertTree := (.conflictDup 0 3 7 10)
theorem t180475_ok : checkTreeNode 11 72 12 [4,6,8,1,0,3,0,11,5,2] [] [] t180475 = true := by
  decide +kernel
def t180474 : CertTree := (.conflictDup 1 3 5 7)
theorem t180474_ok : checkTreeNode 11 72 12 [4,6,8,1,0,3,11,0,5,2] [] [] t180474 = true := by
  decide +kernel
def t180473 : CertTree := (.conflictDup 1 3 4 6)
theorem t180473_ok : checkTreeNode 11 72 12 [4,6,8,1,11,3,0,0,5,2] [] [] t180473 = true := by
  decide +kernel
def t180472 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t180472_ok : checkTreeNode 11 72 12 [4,6,8,1,0,3,0,0,5,2] [11] [] t180472 = true := by
  decide +kernel
def t180471 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t180471_ok : checkTreeNode 11 72 12 [4,6,0,1,0,3,5,11,7,2] [] [] t180471 = true := by
  decide +kernel
def t180470 : CertTree := (.advance 3 5 t205484)
theorem t180470_ok : checkTreeNode 11 72 12 [4,6,0,1,11,3,5,0,7,2] [] [] t180470 = true := by
  dsimp only [t180470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205484_ok]
  decide +kernel
def t180469 : CertTree := (.advance 2 4 t205483)
theorem t180469_ok : checkTreeNode 11 72 12 [4,6,11,1,0,3,5,0,7,2] [] [] t180469 = true := by
  dsimp only [t180469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205483_ok]
  decide +kernel
def t180468 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t180468_ok : checkTreeNode 11 72 12 [4,6,0,1,0,3,5,0,7,2] [11] [] t180468 = true := by
  decide +kernel
def t180467 : CertTree := (.branch false t205480 [(4,t205481),(7,t205482)])
theorem t180467_ok : checkTreeNode 11 72 12 [4,10,5,1,0,3,8,0,7,2] [] [] t180467 = true := by
  dsimp only [t180467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205480_ok,t205481_ok,t205482_ok]
  decide +kernel
def t180466 : CertTree := (.branch false t205477 [(2,t205478),(4,t205479)])
theorem t180466_ok : checkTreeNode 11 72 12 [4,5,0,1,0,3,7,11,6,2] [] [] t180466 = true := by
  dsimp only [t180466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205477_ok,t205478_ok,t205479_ok]
  decide +kernel
def t180465 : CertTree := (.advance 3 5 t205476)
theorem t180465_ok : checkTreeNode 11 72 12 [4,5,0,1,11,3,7,0,6,2] [] [] t180465 = true := by
  dsimp only [t180465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205476_ok]
  decide +kernel
def t180464 : CertTree := (.advance 2 4 t205475)
theorem t180464_ok : checkTreeNode 11 72 12 [4,5,11,1,0,3,7,0,6,2] [] [] t180464 = true := by
  dsimp only [t180464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205475_ok]
  decide +kernel
def t180463 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t180463_ok : checkTreeNode 11 72 12 [4,5,0,1,0,3,7,0,6,2] [11] [] t180463 = true := by
  decide +kernel
def t146807 : CertTree := (.conflictDup 5 7 7 10)
theorem t146807_ok : checkTreeNode 11 72 11 [4,0,8,1,0,3,10,6,5,2] [] [] t146807 = true := by
  decide +kernel
def t146806 : CertTree := (.conflictDup 4 6 7 10)
theorem t146806_ok : checkTreeNode 11 72 11 [4,0,8,1,10,3,0,6,5,2] [] [] t146806 = true := by
  decide +kernel
def t146805 : CertTree := (.advance 7 9 t180483)
theorem t146805_ok : checkTreeNode 11 72 11 [4,10,8,1,0,3,0,6,5,2] [] [] t146805 = true := by
  dsimp only [t146805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180483_ok]
  decide +kernel
def t146804 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t146804_ok : checkTreeNode 11 72 11 [4,0,8,1,0,3,0,6,5,2] [10] [] t146804 = true := by
  decide +kernel
def t146803 : CertTree := (.advance 7 9 t180482)
theorem t146803_ok : checkTreeNode 11 72 11 [4,8,9,1,0,3,0,6,5,2] [] [] t146803 = true := by
  dsimp only [t146803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180482_ok]
  decide +kernel
def t146802 : CertTree := (.dual 11 [(1,p 0x1e39482c418820c2),(1,p 0xd18a41220c4)] [])
theorem t146802_ok : checkTreeNode 11 72 11 [4,8,0,1,0,3,6,10,5,2] [] [] t146802 = true := by
  decide +kernel
def t146801 : CertTree := (.advance 3 5 t180481)
theorem t146801_ok : checkTreeNode 11 72 11 [4,8,0,1,10,3,6,0,5,2] [] [] t146801 = true := by
  dsimp only [t146801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180481_ok]
  decide +kernel
def t146800 : CertTree := (.advance 2 4 t180480)
theorem t146800_ok : checkTreeNode 11 72 11 [4,8,10,1,0,3,6,0,5,2] [] [] t146800 = true := by
  dsimp only [t146800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180480_ok]
  decide +kernel
def t146799 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t146799_ok : checkTreeNode 11 72 11 [4,8,0,1,0,3,6,0,5,2] [10] [] t146799 = true := by
  decide +kernel
def t146798 : CertTree := (.branch false t180477 [(2,t180478),(4,t180479)])
theorem t146798_ok : checkTreeNode 11 72 11 [4,6,0,1,0,3,9,8,5,2] [] [] t146798 = true := by
  dsimp only [t146798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180477_ok,t180478_ok,t180479_ok]
  decide +kernel
def t146797 : CertTree := (.advance 4 6 t180476)
theorem t146797_ok : checkTreeNode 11 72 11 [4,6,0,1,8,3,0,0,5,2] [] [] t146797 = true := by
  dsimp only [t146797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180476_ok]
  decide +kernel
def t146796 : CertTree := (.branch false t180472 [(4,t180473),(6,t180474),(7,t180475)])
theorem t146796_ok : checkTreeNode 11 72 11 [4,6,8,1,0,3,0,0,5,2] [] [] t146796 = true := by
  dsimp only [t146796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180472_ok,t180473_ok,t180474_ok,t180475_ok]
  decide +kernel
def t146795 : CertTree := (.branch false t180468 [(2,t180469),(4,t180470),(7,t180471)])
theorem t146795_ok : checkTreeNode 11 72 11 [4,6,0,1,0,3,5,0,7,2] [] [] t146795 = true := by
  dsimp only [t146795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180468_ok,t180469_ok,t180470_ok,t180471_ok]
  decide +kernel
def t146794 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t146794_ok : checkTreeNode 11 72 11 [4,0,5,1,0,3,8,10,7,2] [] [] t146794 = true := by
  decide +kernel
def t146793 : CertTree := (.conflictDup 3 5 5 7)
theorem t146793_ok : checkTreeNode 11 72 11 [4,0,5,1,10,3,8,0,7,2] [] [] t146793 = true := by
  decide +kernel
def t146792 : CertTree := (.advance 5 7 t180467)
theorem t146792_ok : checkTreeNode 11 72 11 [4,10,5,1,0,3,8,0,7,2] [] [] t146792 = true := by
  dsimp only [t146792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180467_ok]
  decide +kernel
def t146791 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146791_ok : checkTreeNode 11 72 11 [4,0,5,1,0,3,8,0,7,2] [10] [] t146791 = true := by
  decide +kernel
def t146790 : CertTree := (.conflictDup 5 7 7 9)
theorem t146790_ok : checkTreeNode 11 72 11 [4,5,0,1,0,3,10,7,6,2] [] [] t146790 = true := by
  decide +kernel
def t146789 : CertTree := (.conflictDup 4 6 7 9)
theorem t146789_ok : checkTreeNode 11 72 11 [4,5,0,1,10,3,0,7,6,2] [] [] t146789 = true := by
  decide +kernel
def t146788 : CertTree := (.conflictDup 1 3 7 10)
theorem t146788_ok : checkTreeNode 11 72 11 [4,5,10,1,0,3,0,7,6,2] [] [] t146788 = true := by
  decide +kernel
def t146787 : CertTree := (.dual 11 [(1,p 0x1520e61e39482c418820c2),(1,p 0x88e730d18a41220c4)] [])
theorem t146787_ok : checkTreeNode 11 72 11 [4,5,0,1,0,3,0,7,6,2] [10] [] t146787 = true := by
  decide +kernel
def t146786 : CertTree := (.branch false t180463 [(2,t180464),(4,t180465),(7,t180466)])
theorem t146786_ok : checkTreeNode 11 72 11 [4,5,0,1,0,3,7,0,6,2] [] [] t146786 = true := by
  dsimp only [t146786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180463_ok,t180464_ok,t180465_ok,t180466_ok]
  decide +kernel
def t107597 : CertTree := (.branch false t146804 [(1,t146805),(4,t146806),(6,t146807)])
theorem t107597_ok : checkTreeNode 11 72 10 [4,0,8,1,0,3,0,6,5,2] [] [] t107597 = true := by
  dsimp only [t107597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146804_ok,t146805_ok,t146806_ok,t146807_ok]
  decide +kernel
def t107596 : CertTree := (.conflictDup 0 2 5 7)
theorem t107596_ok : checkTreeNode 11 72 10 [4,8,0,1,0,3,9,6,5,2] [] [] t107596 = true := by
  decide +kernel
def t107595 : CertTree := (.conflictDup 3 6 7 10)
theorem t107595_ok : checkTreeNode 11 72 10 [4,8,0,1,9,3,0,6,5,2] [] [] t107595 = true := by
  decide +kernel
def t107594 : CertTree := (.advance 2 4 t146803)
theorem t107594_ok : checkTreeNode 11 72 10 [4,8,9,1,0,3,0,6,5,2] [] [] t107594 = true := by
  dsimp only [t107594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146803_ok]
  decide +kernel
def t107593 : CertTree := (.dual 9998 [(1034,p 0x1520e61e39482c418820c2),(345,p 0x111ce61a314824418820c2),(345,p 0x1e39cc34629020c6)] [])
theorem t107593_ok : checkTreeNode 11 72 10 [4,8,0,1,0,3,0,6,5,2] [9] [] t107593 = true := by
  decide +kernel
def t107592 : CertTree := (.branch false t146799 [(2,t146800),(4,t146801),(7,t146802)])
theorem t107592_ok : checkTreeNode 11 72 10 [4,8,0,1,0,3,6,0,5,2] [] [] t107592 = true := by
  dsimp only [t107592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146799_ok,t146800_ok,t146801_ok,t146802_ok]
  decide +kernel
def t107591 : CertTree := (.advance 0 2 t146798)
theorem t107591_ok : checkTreeNode 11 72 10 [4,6,0,1,0,3,9,8,5,2] [] [] t107591 = true := by
  dsimp only [t107591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146798_ok]
  decide +kernel
def t107590 : CertTree := (.conflictDup 3 6 7 9)
theorem t107590_ok : checkTreeNode 11 72 10 [4,6,0,1,9,3,0,8,5,2] [] [] t107590 = true := by
  decide +kernel
def t107589 : CertTree := (.conflictDup 1 3 7 10)
theorem t107589_ok : checkTreeNode 11 72 10 [4,6,9,1,0,3,0,8,5,2] [] [] t107589 = true := by
  decide +kernel
def t107588 : CertTree := (.dual 9998 [(1034,p 0x1520e61e39482c418820c2),(345,p 0x111ce61a314824418820c2),(345,p 0x1e39cc34629020c6)] [])
theorem t107588_ok : checkTreeNode 11 72 10 [4,6,0,1,0,3,0,8,5,2] [9] [] t107588 = true := by
  decide +kernel
def t107587 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t107587_ok : checkTreeNode 11 72 10 [4,6,0,1,0,3,8,9,5,2] [] [] t107587 = true := by
  decide +kernel
def t107586 : CertTree := (.conflictDup 0 2 3 5)
theorem t107586_ok : checkTreeNode 11 72 10 [4,6,0,1,9,3,8,0,5,2] [] [] t107586 = true := by
  decide +kernel
def t107585 : CertTree := (.conflictDup 0 2 2 4)
theorem t107585_ok : checkTreeNode 11 72 10 [4,6,9,1,0,3,8,0,5,2] [] [] t107585 = true := by
  decide +kernel
def t107584 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107584_ok : checkTreeNode 11 72 10 [4,6,0,1,0,3,8,0,5,2] [9] [] t107584 = true := by
  decide +kernel
def t107583 : CertTree := (.advance 0 2 t146797)
theorem t107583_ok : checkTreeNode 11 72 10 [4,6,0,1,8,3,0,0,5,2] [] [] t107583 = true := by
  dsimp only [t107583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146797_ok]
  decide +kernel
def t107582 : CertTree := (.advance 0 2 t146796)
theorem t107582_ok : checkTreeNode 11 72 10 [4,6,8,1,0,3,0,0,5,2] [] [] t107582 = true := by
  dsimp only [t107582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146796_ok]
  decide +kernel
def t107581 : CertTree := (.advance 0 2 t146795)
theorem t107581_ok : checkTreeNode 11 72 10 [4,6,0,1,0,3,5,0,7,2] [] [] t107581 = true := by
  dsimp only [t107581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146795_ok]
  decide +kernel
def t107580 : CertTree := (.branch false t146791 [(1,t146792),(4,t146793),(7,t146794)])
theorem t107580_ok : checkTreeNode 11 72 10 [4,0,5,1,0,3,8,0,7,2] [] [] t107580 = true := by
  dsimp only [t107580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146791_ok,t146792_ok,t146793_ok,t146794_ok]
  decide +kernel
def t107579 : CertTree := (.branch false t146787 [(2,t146788),(4,t146789),(6,t146790)])
theorem t107579_ok : checkTreeNode 11 72 10 [4,5,0,1,0,3,0,7,6,2] [] [] t107579 = true := by
  dsimp only [t107579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146787_ok,t146788_ok,t146789_ok,t146790_ok]
  decide +kernel
def t107578 : CertTree := (.advance 5 7 t146786)
theorem t107578_ok : checkTreeNode 11 72 10 [4,5,0,1,0,3,7,0,6,2] [] [] t107578 = true := by
  dsimp only [t107578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146786_ok]
  decide +kernel
def t68162 : CertTree := (.conflictDup 5 7 7 9)
theorem t68162_ok : checkTreeNode 11 72 9 [4,0,0,1,0,3,8,6,5,2] [] [] t68162 = true := by
  decide +kernel
def t68161 : CertTree := (.conflictDup 4 6 7 9)
theorem t68161_ok : checkTreeNode 11 72 9 [4,0,0,1,8,3,0,6,5,2] [] [] t68161 = true := by
  decide +kernel
def t68160 : CertTree := (.advance 2 4 t107597)
theorem t68160_ok : checkTreeNode 11 72 9 [4,0,8,1,0,3,0,6,5,2] [] [] t68160 = true := by
  dsimp only [t68160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107597_ok]
  decide +kernel
def t68159 : CertTree := (.branch false t107593 [(2,t107594),(4,t107595),(6,t107596)])
theorem t68159_ok : checkTreeNode 11 72 9 [4,8,0,1,0,3,0,6,5,2] [] [] t68159 = true := by
  dsimp only [t68159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107593_ok,t107594_ok,t107595_ok,t107596_ok]
  decide +kernel
def t68158 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68158_ok : checkTreeNode 11 72 9 [4,0,0,1,0,3,0,6,5,2] [8] [] t68158 = true := by
  decide +kernel
def t68157 : CertTree := (.dual 16 [(2,p 0x3c62905922082),(1,p 0x34629048a1082),(2,p 0x1084)] [])
theorem t68157_ok : checkTreeNode 11 72 9 [4,0,0,1,0,3,6,8,5,2] [] [] t68157 = true := by
  decide +kernel
def t68156 : CertTree := (.conflictDup 3 5 5 7)
theorem t68156_ok : checkTreeNode 11 72 9 [4,0,0,1,8,3,6,0,5,2] [] [] t68156 = true := by
  decide +kernel
def t68155 : CertTree := (.conflictDup 2 4 5 7)
theorem t68155_ok : checkTreeNode 11 72 9 [4,0,8,1,0,3,6,0,5,2] [] [] t68155 = true := by
  decide +kernel
def t68154 : CertTree := (.advance 5 7 t107592)
theorem t68154_ok : checkTreeNode 11 72 9 [4,8,0,1,0,3,6,0,5,2] [] [] t68154 = true := by
  dsimp only [t68154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107592_ok]
  decide +kernel
def t68153 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t68153_ok : checkTreeNode 11 72 9 [4,0,0,1,0,3,6,0,5,2] [8] [] t68153 = true := by
  decide +kernel
def t68152 : CertTree := (.branch false t107588 [(2,t107589),(4,t107590),(6,t107591)])
theorem t68152_ok : checkTreeNode 11 72 9 [4,6,0,1,0,3,0,8,5,2] [] [] t68152 = true := by
  dsimp only [t68152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107588_ok,t107589_ok,t107590_ok,t107591_ok]
  decide +kernel
def t68151 : CertTree := (.branch false t107584 [(2,t107585),(4,t107586),(7,t107587)])
theorem t68151_ok : checkTreeNode 11 72 9 [4,6,0,1,0,3,8,0,5,2] [] [] t68151 = true := by
  dsimp only [t68151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107584_ok,t107585_ok,t107586_ok,t107587_ok]
  decide +kernel
def t68150 : CertTree := (.advance 3 5 t107583)
theorem t68150_ok : checkTreeNode 11 72 9 [4,6,0,1,8,3,0,0,5,2] [] [] t68150 = true := by
  dsimp only [t68150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107583_ok]
  decide +kernel
def t68149 : CertTree := (.advance 2 4 t107582)
theorem t68149_ok : checkTreeNode 11 72 9 [4,6,8,1,0,3,0,0,5,2] [] [] t68149 = true := by
  dsimp only [t68149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107582_ok]
  decide +kernel
def t68148 : CertTree := (.dual 10002 [(373,p 0x55528e622394834518828c2),(821,p 0x55520e61e31482c418820c2),(75,p 0x54f1ce61a31482c418820c2),(298,p 0x2108162948)] [])
theorem t68148_ok : checkTreeNode 11 72 9 [4,6,0,1,0,3,0,0,5,2] [8] [] t68148 = true := by
  decide +kernel
def t68147 : CertTree := (.dual 16 [(2,p 0x1e31482c418820c2),(1,p 0x34629020c6)] [])
theorem t68147_ok : checkTreeNode 11 72 9 [4,6,0,1,0,3,8,5,7,2] [] [] t68147 = true := by
  decide +kernel
def t68146 : CertTree := (.conflictDup 3 5 8 10)
theorem t68146_ok : checkTreeNode 11 72 9 [4,6,0,1,8,3,0,5,7,2] [] [] t68146 = true := by
  decide +kernel
def t68145 : CertTree := (.conflictDup 2 4 8 10)
theorem t68145_ok : checkTreeNode 11 72 9 [4,6,8,1,0,3,0,5,7,2] [] [] t68145 = true := by
  decide +kernel
def t68144 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t68144_ok : checkTreeNode 11 72 9 [4,6,0,1,0,3,0,5,7,2] [8] [] t68144 = true := by
  decide +kernel
def t68143 : CertTree := (.advance 8 10 t107581)
theorem t68143_ok : checkTreeNode 11 72 9 [4,6,0,1,0,3,5,0,7,2] [] [] t68143 = true := by
  dsimp only [t68143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107581_ok]
  decide +kernel
def t68142 : CertTree := (.dual 10002 [(1111,p 0x1524e61a314818a3122082),(556,p 0x1120e61a314818a3122082)] [])
theorem t68142_ok : checkTreeNode 11 72 9 [4,0,5,1,0,3,0,8,7,2] [] [] t68142 = true := by
  decide +kernel
def t68141 : CertTree := (.advance 8 10 t107580)
theorem t68141_ok : checkTreeNode 11 72 9 [4,0,5,1,0,3,8,0,7,2] [] [] t68141 = true := by
  dsimp only [t68141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107580_ok]
  decide +kernel
def t68140 : CertTree := (.conflictDup 3 5 8 10)
theorem t68140_ok : checkTreeNode 11 72 9 [4,0,5,1,8,3,0,0,7,2] [] [] t68140 = true := by
  decide +kernel
def t68139 : CertTree := (.dual 5 [(1,p 0xaa239cc3462902946),(1,p 0x89e39cc)] [])
theorem t68139_ok : checkTreeNode 11 72 9 [4,8,5,1,0,3,0,0,7,2] [] [] t68139 = true := by
  decide +kernel
def t68138 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68138_ok : checkTreeNode 11 72 9 [4,0,5,1,0,3,0,0,7,2] [8] [] t68138 = true := by
  decide +kernel
def t68137 : CertTree := (.conflictDup 5 7 8 10)
theorem t68137_ok : checkTreeNode 11 72 9 [4,0,5,1,0,3,7,0,8,2] [] [] t68137 = true := by
  decide +kernel
def t68136 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e29261e394818a3122082),(1111,p 0x2a525025271a314814a3122082)] [])
theorem t68136_ok : checkTreeNode 11 72 9 [4,0,5,1,0,3,7,8,0,2] [] [] t68136 = true := by
  decide +kernel
def t68135 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t68135_ok : checkTreeNode 11 72 9 [4,0,5,1,8,3,7,0,0,2] [] [] t68135 = true := by
  decide +kernel
def t68134 : CertTree := (.dual 10005 [(455,p 0x555290714830f1ca40e51862882942),(909,p 0x1554841c420c3462902946),(1363,p 0x2a4210)] [])
theorem t68134_ok : checkTreeNode 11 72 9 [4,8,5,1,0,3,7,0,0,2] [] [] t68134 = true := by
  decide +kernel
def t68133 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t68133_ok : checkTreeNode 11 72 9 [4,0,5,1,0,3,7,0,0,2] [8] [] t68133 = true := by
  decide +kernel
def t68132 : CertTree := (.advance 0 2 t107579)
theorem t68132_ok : checkTreeNode 11 72 9 [4,5,0,1,0,3,0,7,6,2] [] [] t68132 = true := by
  dsimp only [t68132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107579_ok]
  decide +kernel
def t68131 : CertTree := (.advance 0 2 t107578)
theorem t68131_ok : checkTreeNode 11 72 9 [4,5,0,1,0,3,7,0,6,2] [] [] t68131 = true := by
  dsimp only [t68131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107578_ok]
  decide +kernel
def t68130 : CertTree := (.conflictDup 5 7 8 10)
theorem t68130_ok : checkTreeNode 11 72 9 [4,5,0,1,0,3,7,6,8,2] [] [] t68130 = true := by
  decide +kernel
def t68129 : CertTree := (.conflictDup 0 2 3 5)
theorem t68129_ok : checkTreeNode 11 72 9 [4,5,0,1,8,3,7,6,0,2] [] [] t68129 = true := by
  decide +kernel
def t68128 : CertTree := (.conflictDup 1 3 6 8)
theorem t68128_ok : checkTreeNode 11 72 9 [4,5,8,1,0,3,7,6,0,2] [] [] t68128 = true := by
  decide +kernel
def t68127 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t68127_ok : checkTreeNode 11 72 9 [4,5,0,1,0,3,7,6,0,2] [8] [] t68127 = true := by
  decide +kernel
def t36563 : CertTree := (.branch false t68158 [(1,t68159),(2,t68160),(4,t68161),(6,t68162)])
theorem t36563_ok : checkTreeNode 11 72 8 [4,0,0,1,0,3,0,6,5,2] [] [] t36563 = true := by
  dsimp only [t36563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68158_ok,t68159_ok,t68160_ok,t68161_ok,t68162_ok]
  decide +kernel
def t36562 : CertTree := (.branch false t68153 [(1,t68154),(2,t68155),(4,t68156),(7,t68157)])
theorem t36562_ok : checkTreeNode 11 72 8 [4,0,0,1,0,3,6,0,5,2] [] [] t36562 = true := by
  dsimp only [t36562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68153_ok,t68154_ok,t68155_ok,t68156_ok,t68157_ok]
  decide +kernel
def t36561 : CertTree := (.branch false t68148 [(2,t68149),(4,t68150),(6,t68151),(7,t68152)])
theorem t36561_ok : checkTreeNode 11 72 8 [4,6,0,1,0,3,0,0,5,2] [] [] t36561 = true := by
  dsimp only [t36561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68148_ok,t68149_ok,t68150_ok,t68151_ok,t68152_ok]
  decide +kernel
def t36560 : CertTree := (.dual 9999 [(769,p 0x3c72905922082),(2308,p 0x2c529048a1082),(769,p 0x1084)] [])
theorem t36560_ok : checkTreeNode 11 72 8 [4,0,0,1,0,3,7,5,6,2] [] [] t36560 = true := by
  decide +kernel
def t36559 : CertTree := (.conflictDup 3 5 8 10)
theorem t36559_ok : checkTreeNode 11 72 8 [4,0,0,1,7,3,0,5,6,2] [] [] t36559 = true := by
  decide +kernel
def t36558 : CertTree := (.conflictDup 2 4 8 10)
theorem t36558_ok : checkTreeNode 11 72 8 [4,0,7,1,0,3,0,5,6,2] [] [] t36558 = true := by
  decide +kernel
def t36557 : CertTree := (.conflictDup 0 2 7 9)
theorem t36557_ok : checkTreeNode 11 72 8 [4,7,0,1,0,3,0,5,6,2] [] [] t36557 = true := by
  decide +kernel
def t36556 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36556_ok : checkTreeNode 11 72 8 [4,0,0,1,0,3,0,5,6,2] [7] [] t36556 = true := by
  decide +kernel
def t36555 : CertTree := (.branch false t68144 [(2,t68145),(4,t68146),(6,t68147)])
theorem t36555_ok : checkTreeNode 11 72 8 [4,6,0,1,0,3,0,5,7,2] [] [] t36555 = true := by
  dsimp only [t36555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68144_ok,t68145_ok,t68146_ok,t68147_ok]
  decide +kernel
def t36554 : CertTree := (.conflictDup 0 2 5 7)
theorem t36554_ok : checkTreeNode 11 72 8 [4,6,0,1,0,3,7,5,0,2] [] [] t36554 = true := by
  decide +kernel
def t36553 : CertTree := (.conflictDup 0 2 4 6)
theorem t36553_ok : checkTreeNode 11 72 8 [4,6,0,1,7,3,0,5,0,2] [] [] t36553 = true := by
  decide +kernel
def t36552 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t36552_ok : checkTreeNode 11 72 8 [4,6,7,1,0,3,0,5,0,2] [] [] t36552 = true := by
  decide +kernel
def t36551 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36551_ok : checkTreeNode 11 72 8 [4,6,0,1,0,3,0,5,0,2] [7] [] t36551 = true := by
  decide +kernel
def t36550 : CertTree := (.advance 5 7 t68143)
theorem t36550_ok : checkTreeNode 11 72 8 [4,6,0,1,0,3,5,0,7,2] [] [] t36550 = true := by
  dsimp only [t36550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68143_ok]
  decide +kernel
def t36549 : CertTree := (.dual 7 [(1,p 0x54a4a0524e25261e39482c418820c2)] [])
theorem t36549_ok : checkTreeNode 11 72 8 [4,6,0,1,0,3,5,7,0,2] [] [] t36549 = true := by
  decide +kernel
def t36548 : CertTree := (.conflictDup 3 5 5 7)
theorem t36548_ok : checkTreeNode 11 72 8 [4,6,0,1,7,3,5,0,0,2] [] [] t36548 = true := by
  decide +kernel
def t36547 : CertTree := (.conflictDup 2 4 5 7)
theorem t36547_ok : checkTreeNode 11 72 8 [4,6,7,1,0,3,5,0,0,2] [] [] t36547 = true := by
  decide +kernel
def t36546 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t36546_ok : checkTreeNode 11 72 8 [4,6,0,1,0,3,5,0,0,2] [7] [] t36546 = true := by
  decide +kernel
def t36545 : CertTree := (.branch false t68138 [(1,t68139),(4,t68140),(6,t68141),(7,t68142)])
theorem t36545_ok : checkTreeNode 11 72 8 [4,0,5,1,0,3,0,0,7,2] [] [] t36545 = true := by
  dsimp only [t36545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68138_ok,t68139_ok,t68140_ok,t68141_ok,t68142_ok]
  decide +kernel
def t36544 : CertTree := (.dual 10002 [(833,p 0xa94941524e61a314818a3122082),(834,p 0xa94941320e61a314818a3122082)] [])
theorem t36544_ok : checkTreeNode 11 72 8 [4,0,5,1,0,3,0,7,0,2] [] [] t36544 = true := by
  decide +kernel
def t36543 : CertTree := (.branch false t68133 [(1,t68134),(4,t68135),(7,t68136),(8,t68137)])
theorem t36543_ok : checkTreeNode 11 72 8 [4,0,5,1,0,3,7,0,0,2] [] [] t36543 = true := by
  dsimp only [t36543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68133_ok,t68134_ok,t68135_ok,t68136_ok,t68137_ok]
  decide +kernel
def t36542 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t36542_ok : checkTreeNode 11 72 8 [4,0,5,1,7,3,0,0,0,2] [] [] t36542 = true := by
  decide +kernel
def t36541 : CertTree := (.dual 10001 [(833,p 0x2aaa241cc3462903146),(834,p 0x1555120e6162948),(1666,p 0x1544f1ce6162948)] [])
theorem t36541_ok : checkTreeNode 11 72 8 [4,7,5,1,0,3,0,0,0,2] [] [] t36541 = true := by
  decide +kernel
def t36540 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t36540_ok : checkTreeNode 11 72 8 [4,0,5,1,0,3,0,0,0,2] [7] [] t36540 = true := by
  decide +kernel
def t36539 : CertTree := (.advance 8 10 t68132)
theorem t36539_ok : checkTreeNode 11 72 8 [4,5,0,1,0,3,0,7,6,2] [] [] t36539 = true := by
  dsimp only [t36539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68132_ok]
  decide +kernel
def t36538 : CertTree := (.advance 8 10 t68131)
theorem t36538_ok : checkTreeNode 11 72 8 [4,5,0,1,0,3,7,0,6,2] [] [] t36538 = true := by
  dsimp only [t36538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68131_ok]
  decide +kernel
def t36537 : CertTree := (.conflictDup 3 5 8 10)
theorem t36537_ok : checkTreeNode 11 72 8 [4,5,0,1,7,3,0,0,6,2] [] [] t36537 = true := by
  decide +kernel
def t36536 : CertTree := (.conflictDup 2 4 8 10)
theorem t36536_ok : checkTreeNode 11 72 8 [4,5,7,1,0,3,0,0,6,2] [] [] t36536 = true := by
  decide +kernel
def t36535 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t36535_ok : checkTreeNode 11 72 8 [4,5,0,1,0,3,0,0,6,2] [7] [] t36535 = true := by
  decide +kernel
def t36534 : CertTree := (.conflictDup 0 2 8 10)
theorem t36534_ok : checkTreeNode 11 72 8 [4,5,0,1,0,3,0,6,7,2] [] [] t36534 = true := by
  decide +kernel
def t36533 : CertTree := (.branch false t68127 [(2,t68128),(4,t68129),(8,t68130)])
theorem t36533_ok : checkTreeNode 11 72 8 [4,5,0,1,0,3,7,6,0,2] [] [] t36533 = true := by
  dsimp only [t36533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68127_ok,t68128_ok,t68129_ok,t68130_ok]
  decide +kernel
def t36532 : CertTree := (.dual 11 [(1,p 0x54a4a0a90730839441c834618828c2),(1,p 0xa4a439ce),(3,p 0x4a52)] [])
theorem t36532_ok : checkTreeNode 11 72 8 [4,5,0,1,7,3,0,6,0,2] [] [] t36532 = true := by
  decide +kernel
def t36531 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t36531_ok : checkTreeNode 11 72 8 [4,5,7,1,0,3,0,6,0,2] [] [] t36531 = true := by
  decide +kernel
def t36530 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36530_ok : checkTreeNode 11 72 8 [4,5,0,1,0,3,0,6,0,2] [7] [] t36530 = true := by
  decide +kernel
def t16977 : CertTree := (.advance 8 10 t36563)
theorem t16977_ok : checkTreeNode 11 72 7 [4,0,0,1,0,3,0,6,5,2] [] [] t16977 = true := by
  dsimp only [t16977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36563_ok]
  decide +kernel
def t16976 : CertTree := (.advance 8 10 t36562)
theorem t16976_ok : checkTreeNode 11 72 7 [4,0,0,1,0,3,6,0,5,2] [] [] t16976 = true := by
  dsimp only [t16976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36562_ok]
  decide +kernel
def t16975 : CertTree := (.conflictDup 3 5 8 10)
theorem t16975_ok : checkTreeNode 11 72 7 [4,0,0,1,6,3,0,0,5,2] [] [] t16975 = true := by
  decide +kernel
def t16974 : CertTree := (.conflictDup 2 4 8 10)
theorem t16974_ok : checkTreeNode 11 72 7 [4,0,6,1,0,3,0,0,5,2] [] [] t16974 = true := by
  decide +kernel
def t16973 : CertTree := (.advance 8 10 t36561)
theorem t16973_ok : checkTreeNode 11 72 7 [4,6,0,1,0,3,0,0,5,2] [] [] t16973 = true := by
  dsimp only [t16973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36561_ok]
  decide +kernel
def t16972 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t16972_ok : checkTreeNode 11 72 7 [4,0,0,1,0,3,0,0,5,2] [6] [] t16972 = true := by
  decide +kernel
def t16971 : CertTree := (.branch false t36556 [(1,t36557),(2,t36558),(4,t36559),(6,t36560)])
theorem t16971_ok : checkTreeNode 11 72 7 [4,0,0,1,0,3,0,5,6,2] [] [] t16971 = true := by
  dsimp only [t16971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36556_ok,t36557_ok,t36558_ok,t36559_ok,t36560_ok]
  decide +kernel
def t16970 : CertTree := (.dual 10001 [(417,p 0xa94940a49c524c4482906922082),(833,p 0xa94940a49c524c3c72905922082),(417,p 0x48a1082)] [])
theorem t16970_ok : checkTreeNode 11 72 7 [4,0,0,1,0,3,6,5,0,2] [] [] t16970 = true := by
  decide +kernel
def t16969 : CertTree := (.dual 10000 [(312,p 0xa94941528e612728939079a3082),(313,p 0xa94941524e610728839069a3082),(938,p 0xa92940739c48a1082),(156,p 0x14948739c48a1082),(781,p 0x52521ce70a1082)] [])
theorem t16969_ok : checkTreeNode 11 72 7 [4,0,0,1,6,3,0,5,0,2] [] [] t16969 = true := by
  decide +kernel
def t16968 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t16968_ok : checkTreeNode 11 72 7 [4,0,6,1,0,3,0,5,0,2] [] [] t16968 = true := by
  decide +kernel
def t16967 : CertTree := (.branch false t36551 [(2,t36552),(4,t36553),(6,t36554),(8,t36555)])
theorem t16967_ok : checkTreeNode 11 72 7 [4,6,0,1,0,3,0,5,0,2] [] [] t16967 = true := by
  dsimp only [t16967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36551_ok,t36552_ok,t36553_ok,t36554_ok,t36555_ok]
  decide +kernel
def t16966 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t16966_ok : checkTreeNode 11 72 7 [4,0,0,1,0,3,0,5,0,2] [6] [] t16966 = true := by
  decide +kernel
def t16965 : CertTree := (.conflictDup 5 7 8 10)
theorem t16965_ok : checkTreeNode 11 72 7 [4,0,0,1,0,3,5,0,6,2] [] [] t16965 = true := by
  decide +kernel
def t16964 : CertTree := (.dual 10001 [(417,p 0xa94940a49c524c4482906922082),(833,p 0xa94940a49c524c3c72905922082),(417,p 0x48a1082)] [])
theorem t16964_ok : checkTreeNode 11 72 7 [4,0,0,1,0,3,5,6,0,2] [] [] t16964 = true := by
  decide +kernel
def t16963 : CertTree := (.dual 10000 [(312,p 0xaaa520e290612828941079a3082),(313,p 0xaaa520e250610828841069a3082),(938,p 0x54942048a1082),(156,p 0x54842048a1082),(781,p 0x1521080a1082)] [])
theorem t16963_ok : checkTreeNode 11 72 7 [4,0,0,1,6,3,5,0,0,2] [] [] t16963 = true := by
  decide +kernel
def t16962 : CertTree := (.dual 10000 [(556,p 0xaaa520e29061e39481ca3162082),(555,p 0xaaa520e29061e394818a3122082),(556,p 0xa4a41084),(2222,p 0x1084)] [])
theorem t16962_ok : checkTreeNode 11 72 7 [4,0,6,1,0,3,5,0,0,2] [] [] t16962 = true := by
  decide +kernel
def t16961 : CertTree := (.branch false t36546 [(2,t36547),(4,t36548),(7,t36549),(8,t36550)])
theorem t16961_ok : checkTreeNode 11 72 7 [4,6,0,1,0,3,5,0,0,2] [] [] t16961 = true := by
  dsimp only [t16961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36546_ok,t36547_ok,t36548_ok,t36549_ok,t36550_ok]
  decide +kernel
def t16960 : CertTree := (.dual 30 [(1,p 0x1554a41c520c4472906962882),(2,p 0x1554a41c420c3c62905922082),(2,p 0x2a521034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t16960_ok : checkTreeNode 11 72 7 [4,0,0,1,0,3,5,0,0,2] [6] [] t16960 = true := by
  decide +kernel
def t16959 : CertTree := (.branch false t36540 [(1,t36541),(4,t36542),(6,t36543),(7,t36544),(8,t36545)])
theorem t16959_ok : checkTreeNode 11 72 7 [4,0,5,1,0,3,0,0,0,2] [] [] t16959 = true := by
  dsimp only [t16959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36540_ok,t36541_ok,t36542_ok,t36543_ok,t36544_ok,t36545_ok]
  decide +kernel
def t16958 : CertTree := (.branch false t36535 [(2,t36536),(4,t36537),(6,t36538),(7,t36539)])
theorem t16958_ok : checkTreeNode 11 72 7 [4,5,0,1,0,3,0,0,6,2] [] [] t16958 = true := by
  dsimp only [t16958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36535_ok,t36536_ok,t36537_ok,t36538_ok,t36539_ok]
  decide +kernel
def t16957 : CertTree := (.branch false t36530 [(2,t36531),(4,t36532),(6,t36533),(8,t36534)])
theorem t16957_ok : checkTreeNode 11 72 7 [4,5,0,1,0,3,0,6,0,2] [] [] t16957 = true := by
  dsimp only [t16957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36530_ok,t36531_ok,t36532_ok,t36533_ok,t36534_ok]
  decide +kernel
def t16956 : CertTree := (.conflictDup 0 2 5 7)
theorem t16956_ok : checkTreeNode 11 72 7 [4,5,0,1,0,3,6,0,0,2] [] [] t16956 = true := by
  decide +kernel
def t16955 : CertTree := (.conflictDup 0 2 4 6)
theorem t16955_ok : checkTreeNode 11 72 7 [4,5,0,1,6,3,0,0,0,2] [] [] t16955 = true := by
  decide +kernel
def t16954 : CertTree := (.dual 10000 [(227,p 0x2aaa241cc3c72903146),(909,p 0x1555120e61a3148),(455,p 0x154d120e61a3148),(909,p 0x154cf1ce61a2948),(682,p 0x2a89e39cc)] [])
theorem t16954_ok : checkTreeNode 11 72 7 [4,5,6,1,0,3,0,0,0,2] [] [] t16954 = true := by
  decide +kernel
def t16953 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t16953_ok : checkTreeNode 11 72 7 [4,5,0,1,0,3,0,0,0,2] [6] [] t16953 = true := by
  decide +kernel
def t5994 : CertTree := (.branch false t16972 [(1,t16973),(2,t16974),(4,t16975),(6,t16976),(7,t16977)])
theorem t5994_ok : checkTreeNode 11 72 6 [4,0,0,1,0,3,0,0,5,2] [] [] t5994 = true := by
  dsimp only [t5994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16972_ok,t16973_ok,t16974_ok,t16975_ok,t16976_ok,t16977_ok]
  decide +kernel
def t5993 : CertTree := (.branch false t16966 [(1,t16967),(2,t16968),(4,t16969),(6,t16970),(8,t16971)])
theorem t5993_ok : checkTreeNode 11 72 6 [4,0,0,1,0,3,0,5,0,2] [] [] t5993 = true := by
  dsimp only [t5993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16966_ok,t16967_ok,t16968_ok,t16969_ok,t16970_ok,t16971_ok]
  decide +kernel
def t5992 : CertTree := (.branch false t16960 [(1,t16961),(2,t16962),(4,t16963),(7,t16964),(8,t16965)])
theorem t5992_ok : checkTreeNode 11 72 6 [4,0,0,1,0,3,5,0,0,2] [] [] t5992 = true := by
  dsimp only [t5992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16960_ok,t16961_ok,t16962_ok,t16963_ok,t16964_ok,t16965_ok]
  decide +kernel
def t5991 : CertTree := (.dual 9999 [(118,p 0x1555528e614728a39079a3082),(558,p 0x1555528e610728839069a3082),(883,p 0x154c739c48a1082),(323,p 0x5511ce70a1082),(89,p 0x52521ce70a1082),(323,p 0x29290a1082)] [])
theorem t5991_ok : checkTreeNode 11 72 6 [4,0,0,1,5,3,0,0,0,2] [] [] t5991 = true := by
  decide +kernel
def t5990 : CertTree := (.advance 2 4 t16959)
theorem t5990_ok : checkTreeNode 11 72 6 [4,0,5,1,0,3,0,0,0,2] [] [] t5990 = true := by
  dsimp only [t5990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16959_ok]
  decide +kernel
def t5989 : CertTree := (.branch false t16953 [(2,t16954),(4,t16955),(6,t16956),(7,t16957),(8,t16958)])
theorem t5989_ok : checkTreeNode 11 72 6 [4,5,0,1,0,3,0,0,0,2] [] [] t5989 = true := by
  dsimp only [t5989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16953_ok,t16954_ok,t16955_ok,t16956_ok,t16957_ok,t16958_ok]
  decide +kernel
def t5988 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc4472906962882),(2,p 0x2aaaa41cc3c62905922082),(2,p 0x2aa9e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t5988_ok : checkTreeNode 11 72 6 [4,0,0,1,0,3,0,0,0,2] [5] [] t5988 = true := by
  decide +kernel
def t1652 : CertTree := (.branch false t5988 [(1,t5989),(2,t5990),(4,t5991),(6,t5992),(7,t5993),(8,t5994)])
theorem t1652_ok : checkTreeNode 11 72 5 [4,0,0,1,0,3,0,0,0,2] [] [] t1652 = true := by
  dsimp only [t1652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5988_ok,t5989_ok,t5990_ok,t5991_ok,t5992_ok,t5993_ok,t5994_ok]
  decide +kernel
end Pure11L72
