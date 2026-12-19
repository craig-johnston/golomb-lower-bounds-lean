import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228846 : CertTree := (.conflictDup 1 5 6 10)
theorem t228846_ok : checkTreeNode 11 72 17 [1,4,8,14,7,3,16,2,9,6] [] [] t228846 = true := by
  decide +kernel
def t228845 : CertTree := (.dual 7 [(1,p 0x4c839841ca)] [])
theorem t228845_ok : checkTreeNode 11 72 17 [1,4,8,14,7,3,0,2,9,6] [16] [] t228845 = true := by
  decide +kernel
def t226442 : CertTree := (.branch false t228845 [(6,t228846)])
theorem t226442_ok : checkTreeNode 11 72 16 [1,4,8,14,7,3,0,2,9,6] [] [] t226442 = true := by
  dsimp only [t226442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228845_ok,t228846_ok]
  decide +kernel
def t221659 : CertTree := (.conflictDup 1 3 6 8)
theorem t221659_ok : checkTreeNode 11 72 15 [1,4,12,10,8,3,14,2,7,6] [] [] t221659 = true := by
  decide +kernel
def t221658 : CertTree := (.dual 5 [(1,p 0x2641cc)] [])
theorem t221658_ok : checkTreeNode 11 72 15 [1,4,12,10,8,3,0,2,7,6] [14] [] t221658 = true := by
  decide +kernel
def t221657 : CertTree := (.conflictDup 5 7 7 10)
theorem t221657_ok : checkTreeNode 11 72 15 [1,4,8,0,7,3,14,2,9,6] [] [] t221657 = true := by
  decide +kernel
def t221656 : CertTree := (.advance 8 10 t226442)
theorem t221656_ok : checkTreeNode 11 72 15 [1,4,8,14,7,3,0,2,9,6] [] [] t221656 = true := by
  dsimp only [t221656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226442_ok]
  decide +kernel
def t221655 : CertTree := (.dual 1 [(1,p 0x841c2108)] [])
theorem t221655_ok : checkTreeNode 11 72 15 [1,4,8,0,7,3,0,2,9,6] [14] [] t221655 = true := by
  decide +kernel
def t210628 : CertTree := (.branch false t221658 [(6,t221659)])
theorem t210628_ok : checkTreeNode 11 72 14 [1,4,12,10,8,3,0,2,7,6] [] [] t210628 = true := by
  dsimp only [t210628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221658_ok,t221659_ok]
  decide +kernel
def t210627 : CertTree := (.branch false t221655 [(3,t221656),(6,t221657)])
theorem t210627_ok : checkTreeNode 11 72 14 [1,4,8,0,7,3,0,2,9,6] [] [] t210627 = true := by
  dsimp only [t210627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221655_ok,t221656_ok,t221657_ok]
  decide +kernel
def t189247 : CertTree := (.conflictDup 5 7 7 10)
theorem t189247_ok : checkTreeNode 11 72 13 [1,4,0,10,8,3,12,2,7,6] [] [] t189247 = true := by
  decide +kernel
def t189246 : CertTree := (.advance 8 10 t210628)
theorem t189246_ok : checkTreeNode 11 72 13 [1,4,12,10,8,3,0,2,7,6] [] [] t189246 = true := by
  dsimp only [t189246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210628_ok]
  decide +kernel
def t189245 : CertTree := (.dual 9 [(1,p 0x4c939839ca24418820c2),(1,p 0x1e39cc1c318818c2)] [])
theorem t189245_ok : checkTreeNode 11 72 13 [1,4,0,10,8,3,0,2,7,6] [12] [] t189245 = true := by
  decide +kernel
def t189244 : CertTree := (.advance 0 3 t210627)
theorem t189244_ok : checkTreeNode 11 72 13 [1,4,8,0,7,3,0,2,9,6] [] [] t189244 = true := by
  dsimp only [t189244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210627_ok]
  decide +kernel
def t189243 : CertTree := (.conflictDup 5 7 8 10)
theorem t189243_ok : checkTreeNode 11 72 13 [1,4,0,11,7,3,12,2,6,9] [] [] t189243 = true := by
  decide +kernel
def t189242 : CertTree := (.conflictDup 0 3 7 10)
theorem t189242_ok : checkTreeNode 11 72 13 [1,4,12,11,7,3,0,2,6,9] [] [] t189242 = true := by
  decide +kernel
def t189241 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t189241_ok : checkTreeNode 11 72 13 [1,4,0,11,7,3,0,2,6,9] [12] [] t189241 = true := by
  decide +kernel
def t159051 : CertTree := (.branch false t189245 [(2,t189246),(6,t189247)])
theorem t159051_ok : checkTreeNode 11 72 12 [1,4,0,10,8,3,0,2,7,6] [] [] t159051 = true := by
  dsimp only [t159051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189245_ok,t189246_ok,t189247_ok]
  decide +kernel
def t159050 : CertTree := (.advance 1 3 t189244)
theorem t159050_ok : checkTreeNode 11 72 12 [1,4,8,0,7,3,0,2,9,6] [] [] t159050 = true := by
  dsimp only [t159050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189244_ok]
  decide +kernel
def t159049 : CertTree := (.conflictDup 6 8 8 10)
theorem t159049_ok : checkTreeNode 11 72 12 [1,4,0,10,9,3,11,2,6,7] [] [] t159049 = true := by
  decide +kernel
def t159048 : CertTree := (.conflictDup 1 3 7 10)
theorem t159048_ok : checkTreeNode 11 72 12 [1,4,11,10,9,3,0,2,6,7] [] [] t159048 = true := by
  decide +kernel
def t159047 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t159047_ok : checkTreeNode 11 72 12 [1,4,0,10,9,3,0,2,6,7] [11] [] t159047 = true := by
  decide +kernel
def t159046 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t159046_ok : checkTreeNode 11 72 12 [1,4,0,0,7,3,11,2,6,9] [] [] t159046 = true := by
  decide +kernel
def t159045 : CertTree := (.branch false t189241 [(2,t189242),(6,t189243)])
theorem t159045_ok : checkTreeNode 11 72 12 [1,4,0,11,7,3,0,2,6,9] [] [] t159045 = true := by
  dsimp only [t159045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189241_ok,t189242_ok,t189243_ok]
  decide +kernel
def t159044 : CertTree := (.conflictDup 1 3 8 10)
theorem t159044_ok : checkTreeNode 11 72 12 [1,4,11,0,7,3,0,2,6,9] [] [] t159044 = true := by
  decide +kernel
def t159043 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t159043_ok : checkTreeNode 11 72 12 [1,4,0,0,7,3,0,2,6,9] [11] [] t159043 = true := by
  decide +kernel
def t159042 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t159042_ok : checkTreeNode 11 72 12 [1,4,0,0,6,3,11,2,8,7] [] [] t159042 = true := by
  decide +kernel
def t159041 : CertTree := (.conflictDup 3 5 7 10)
theorem t159041_ok : checkTreeNode 11 72 12 [1,4,0,11,6,3,0,2,8,7] [] [] t159041 = true := by
  decide +kernel
def t159040 : CertTree := (.conflictDup 1 3 8 10)
theorem t159040_ok : checkTreeNode 11 72 12 [1,4,11,0,6,3,0,2,8,7] [] [] t159040 = true := by
  decide +kernel
def t159039 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t159039_ok : checkTreeNode 11 72 12 [1,4,0,0,6,3,0,2,8,7] [11] [] t159039 = true := by
  decide +kernel
def t159038 : CertTree := (.conflictDup 4 6 6 8)
theorem t159038_ok : checkTreeNode 11 72 12 [1,4,0,6,10,3,11,2,7,8] [] [] t159038 = true := by
  decide +kernel
def t159037 : CertTree := (.conflictDup 1 3 8 10)
theorem t159037_ok : checkTreeNode 11 72 12 [1,4,11,6,10,3,0,2,7,8] [] [] t159037 = true := by
  decide +kernel
def t159036 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t159036_ok : checkTreeNode 11 72 12 [1,4,0,6,10,3,0,2,7,8] [11] [] t159036 = true := by
  decide +kernel
def t122471 : CertTree := (.conflictDup 5 7 8 10)
theorem t122471_ok : checkTreeNode 11 72 11 [1,4,0,0,8,3,10,2,7,6] [] [] t122471 = true := by
  decide +kernel
def t122470 : CertTree := (.advance 4 6 t159051)
theorem t122470_ok : checkTreeNode 11 72 11 [1,4,0,10,8,3,0,2,7,6] [] [] t122470 = true := by
  dsimp only [t122470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159051_ok]
  decide +kernel
def t122469 : CertTree := (.conflictDup 0 3 7 10)
theorem t122469_ok : checkTreeNode 11 72 11 [1,4,10,0,8,3,0,2,7,6] [] [] t122469 = true := by
  decide +kernel
def t122468 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122468_ok : checkTreeNode 11 72 11 [1,4,0,0,8,3,0,2,7,6] [10] [] t122468 = true := by
  decide +kernel
def t122467 : CertTree := (.conflictDup 5 7 8 10)
theorem t122467_ok : checkTreeNode 11 72 11 [1,4,0,8,0,3,10,2,7,6] [] [] t122467 = true := by
  decide +kernel
def t122466 : CertTree := (.conflictDup 4 6 8 10)
theorem t122466_ok : checkTreeNode 11 72 11 [1,4,0,8,10,3,0,2,7,6] [] [] t122466 = true := by
  decide +kernel
def t122465 : CertTree := (.conflictDup 0 3 7 10)
theorem t122465_ok : checkTreeNode 11 72 11 [1,4,10,8,0,3,0,2,7,6] [] [] t122465 = true := by
  decide +kernel
def t122464 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122464_ok : checkTreeNode 11 72 11 [1,4,0,8,0,3,0,2,7,6] [10] [] t122464 = true := by
  decide +kernel
def t122463 : CertTree := (.advance 7 9 t159050)
theorem t122463_ok : checkTreeNode 11 72 11 [1,4,8,0,7,3,0,2,9,6] [] [] t122463 = true := by
  dsimp only [t122463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159050_ok]
  decide +kernel
def t122462 : CertTree := (.conflictDup 5 7 8 10)
theorem t122462_ok : checkTreeNode 11 72 11 [1,4,0,0,9,3,10,2,6,7] [] [] t122462 = true := by
  decide +kernel
def t122461 : CertTree := (.branch false t159047 [(2,t159048),(6,t159049)])
theorem t122461_ok : checkTreeNode 11 72 11 [1,4,0,10,9,3,0,2,6,7] [] [] t122461 = true := by
  dsimp only [t122461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159047_ok,t159048_ok,t159049_ok]
  decide +kernel
def t122460 : CertTree := (.conflictDup 0 3 7 10)
theorem t122460_ok : checkTreeNode 11 72 11 [1,4,10,0,9,3,0,2,6,7] [] [] t122460 = true := by
  decide +kernel
def t122459 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122459_ok : checkTreeNode 11 72 11 [1,4,0,0,9,3,0,2,6,7] [10] [] t122459 = true := by
  decide +kernel
def t122458 : CertTree := (.conflictDup 5 7 8 10)
theorem t122458_ok : checkTreeNode 11 72 11 [1,4,0,9,0,3,10,2,6,7] [] [] t122458 = true := by
  decide +kernel
def t122457 : CertTree := (.conflictDup 4 6 8 10)
theorem t122457_ok : checkTreeNode 11 72 11 [1,4,0,9,10,3,0,2,6,7] [] [] t122457 = true := by
  decide +kernel
def t122456 : CertTree := (.conflictDup 0 3 7 10)
theorem t122456_ok : checkTreeNode 11 72 11 [1,4,10,9,0,3,0,2,6,7] [] [] t122456 = true := by
  decide +kernel
def t122455 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122455_ok : checkTreeNode 11 72 11 [1,4,0,9,0,3,0,2,6,7] [10] [] t122455 = true := by
  decide +kernel
def t122454 : CertTree := (.branch false t159043 [(2,t159044),(3,t159045),(6,t159046)])
theorem t122454_ok : checkTreeNode 11 72 11 [1,4,0,0,7,3,0,2,6,9] [] [] t122454 = true := by
  dsimp only [t122454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159043_ok,t159044_ok,t159045_ok,t159046_ok]
  decide +kernel
def t122453 : CertTree := (.conflictDup 5 8 8 10)
theorem t122453_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,10,2,6,9] [] [] t122453 = true := by
  decide +kernel
def t122452 : CertTree := (.conflictDup 3 5 7 10)
theorem t122452_ok : checkTreeNode 11 72 11 [1,4,0,7,10,3,0,2,6,9] [] [] t122452 = true := by
  decide +kernel
def t122451 : CertTree := (.conflictDup 0 3 8 10)
theorem t122451_ok : checkTreeNode 11 72 11 [1,4,10,7,0,3,0,2,6,9] [] [] t122451 = true := by
  decide +kernel
def t122450 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122450_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,0,2,6,9] [10] [] t122450 = true := by
  decide +kernel
def t122449 : CertTree := (.branch false t159039 [(2,t159040),(3,t159041),(6,t159042)])
theorem t122449_ok : checkTreeNode 11 72 11 [1,4,0,0,6,3,0,2,8,7] [] [] t122449 = true := by
  dsimp only [t122449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159039_ok,t159040_ok,t159041_ok,t159042_ok]
  decide +kernel
def t122448 : CertTree := (.conflictDup 3 6 8 10)
theorem t122448_ok : checkTreeNode 11 72 11 [1,4,0,8,6,3,0,2,10,7] [] [] t122448 = true := by
  decide +kernel
def t122447 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t122447_ok : checkTreeNode 11 72 11 [1,4,0,8,6,3,10,2,0,7] [] [] t122447 = true := by
  decide +kernel
def t122446 : CertTree := (.conflictDup 1 3 3 5)
theorem t122446_ok : checkTreeNode 11 72 11 [1,4,10,8,6,3,0,2,0,7] [] [] t122446 = true := by
  decide +kernel
def t122445 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t122445_ok : checkTreeNode 11 72 11 [1,4,0,8,6,3,0,2,0,7] [10] [] t122445 = true := by
  decide +kernel
def t122444 : CertTree := (.conflictDup 1 3 7 9)
theorem t122444_ok : checkTreeNode 11 72 11 [1,4,8,0,6,3,0,2,10,7] [] [] t122444 = true := by
  decide +kernel
def t122443 : CertTree := (.conflictDup 1 3 6 8)
theorem t122443_ok : checkTreeNode 11 72 11 [1,4,8,0,6,3,10,2,0,7] [] [] t122443 = true := by
  decide +kernel
def t122442 : CertTree := (.dual 8 [(1,p 0x2a525044839839ca),(1,p 0x1529282239cc)] [])
theorem t122442_ok : checkTreeNode 11 72 11 [1,4,8,10,6,3,0,2,0,7] [] [] t122442 = true := by
  decide +kernel
def t122441 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t122441_ok : checkTreeNode 11 72 11 [1,4,8,0,6,3,0,2,0,7] [10] [] t122441 = true := by
  decide +kernel
def t122440 : CertTree := (.conflictDup 0 3 7 9)
theorem t122440_ok : checkTreeNode 11 72 11 [1,4,7,0,6,3,0,2,10,8] [] [] t122440 = true := by
  decide +kernel
def t122439 : CertTree := (.conflictDup 0 3 6 8)
theorem t122439_ok : checkTreeNode 11 72 11 [1,4,7,0,6,3,10,2,0,8] [] [] t122439 = true := by
  decide +kernel
def t122438 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t122438_ok : checkTreeNode 11 72 11 [1,4,7,10,6,3,0,2,0,8] [] [] t122438 = true := by
  decide +kernel
def t122437 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t122437_ok : checkTreeNode 11 72 11 [1,4,7,0,6,3,0,2,0,8] [10] [] t122437 = true := by
  decide +kernel
def t122436 : CertTree := (.conflictDup 5 8 8 10)
theorem t122436_ok : checkTreeNode 11 72 11 [1,4,0,6,0,3,10,2,7,8] [] [] t122436 = true := by
  decide +kernel
def t122435 : CertTree := (.branch false t159036 [(2,t159037),(6,t159038)])
theorem t122435_ok : checkTreeNode 11 72 11 [1,4,0,6,10,3,0,2,7,8] [] [] t122435 = true := by
  dsimp only [t122435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159036_ok,t159037_ok,t159038_ok]
  decide +kernel
def t122434 : CertTree := (.conflictDup 0 3 8 10)
theorem t122434_ok : checkTreeNode 11 72 11 [1,4,10,6,0,3,0,2,7,8] [] [] t122434 = true := by
  decide +kernel
def t122433 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122433_ok : checkTreeNode 11 72 11 [1,4,0,6,0,3,0,2,7,8] [10] [] t122433 = true := by
  decide +kernel
def t83800 : CertTree := (.branch false t122468 [(2,t122469),(3,t122470),(6,t122471)])
theorem t83800_ok : checkTreeNode 11 72 10 [1,4,0,0,8,3,0,2,7,6] [] [] t83800 = true := by
  dsimp only [t83800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122468_ok,t122469_ok,t122470_ok,t122471_ok]
  decide +kernel
def t83799 : CertTree := (.branch false t122464 [(2,t122465),(4,t122466),(6,t122467)])
theorem t83799_ok : checkTreeNode 11 72 10 [1,4,0,8,0,3,0,2,7,6] [] [] t83799 = true := by
  dsimp only [t83799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122464_ok,t122465_ok,t122466_ok,t122467_ok]
  decide +kernel
def t83798 : CertTree := (.conflictDup 3 5 8 10)
theorem t83798_ok : checkTreeNode 11 72 10 [1,4,0,8,7,3,0,2,9,6] [] [] t83798 = true := by
  decide +kernel
def t83797 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t83797_ok : checkTreeNode 11 72 10 [1,4,0,8,7,3,9,2,0,6] [] [] t83797 = true := by
  decide +kernel
def t83796 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t83796_ok : checkTreeNode 11 72 10 [1,4,9,8,7,3,0,2,0,6] [] [] t83796 = true := by
  decide +kernel
def t83795 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83795_ok : checkTreeNode 11 72 10 [1,4,0,8,7,3,0,2,0,6] [9] [] t83795 = true := by
  decide +kernel
def t83794 : CertTree := (.advance 4 6 t122463)
theorem t83794_ok : checkTreeNode 11 72 10 [1,4,8,0,7,3,0,2,9,6] [] [] t83794 = true := by
  dsimp only [t83794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122463_ok]
  decide +kernel
def t83793 : CertTree := (.conflictDup 1 3 5 7)
theorem t83793_ok : checkTreeNode 11 72 10 [1,4,8,0,7,3,9,2,0,6] [] [] t83793 = true := by
  decide +kernel
def t83792 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t83792_ok : checkTreeNode 11 72 10 [1,4,8,9,7,3,0,2,0,6] [] [] t83792 = true := by
  decide +kernel
def t83791 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t83791_ok : checkTreeNode 11 72 10 [1,4,8,0,7,3,0,2,0,6] [9] [] t83791 = true := by
  decide +kernel
def t83790 : CertTree := (.conflictDup 5 8 8 10)
theorem t83790_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,9,2,8,6] [] [] t83790 = true := by
  decide +kernel
def t83789 : CertTree := (.conflictDup 3 5 7 10)
theorem t83789_ok : checkTreeNode 11 72 10 [1,4,0,7,9,3,0,2,8,6] [] [] t83789 = true := by
  decide +kernel
def t83788 : CertTree := (.conflictDup 0 3 8 10)
theorem t83788_ok : checkTreeNode 11 72 10 [1,4,9,7,0,3,0,2,8,6] [] [] t83788 = true := by
  decide +kernel
def t83787 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83787_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,0,2,8,6] [9] [] t83787 = true := by
  decide +kernel
def t83786 : CertTree := (.conflictDup 3 5 8 10)
theorem t83786_ok : checkTreeNode 11 72 10 [1,4,0,7,8,3,0,2,9,6] [] [] t83786 = true := by
  decide +kernel
def t83785 : CertTree := (.conflictDup 4 6 6 8)
theorem t83785_ok : checkTreeNode 11 72 10 [1,4,0,7,8,3,9,2,0,6] [] [] t83785 = true := by
  decide +kernel
def t83784 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t83784_ok : checkTreeNode 11 72 10 [1,4,9,7,8,3,0,2,0,6] [] [] t83784 = true := by
  decide +kernel
def t83783 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83783_ok : checkTreeNode 11 72 10 [1,4,0,7,8,3,0,2,0,6] [9] [] t83783 = true := by
  decide +kernel
def t83782 : CertTree := (.conflictDup 5 8 8 10)
theorem t83782_ok : checkTreeNode 11 72 10 [1,4,7,0,0,3,9,2,8,6] [] [] t83782 = true := by
  decide +kernel
def t83781 : CertTree := (.conflictDup 0 3 4 6)
theorem t83781_ok : checkTreeNode 11 72 10 [1,4,7,0,9,3,0,2,8,6] [] [] t83781 = true := by
  decide +kernel
def t83780 : CertTree := (.conflictDup 2 4 7 10)
theorem t83780_ok : checkTreeNode 11 72 10 [1,4,7,9,0,3,0,2,8,6] [] [] t83780 = true := by
  decide +kernel
def t83779 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t83779_ok : checkTreeNode 11 72 10 [1,4,7,0,0,3,0,2,8,6] [9] [] t83779 = true := by
  decide +kernel
def t83778 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t83778_ok : checkTreeNode 11 72 10 [1,4,0,0,0,3,9,2,6,7] [] [] t83778 = true := by
  decide +kernel
def t83777 : CertTree := (.branch false t122459 [(2,t122460),(3,t122461),(6,t122462)])
theorem t83777_ok : checkTreeNode 11 72 10 [1,4,0,0,9,3,0,2,6,7] [] [] t83777 = true := by
  dsimp only [t83777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122459_ok,t122460_ok,t122461_ok,t122462_ok]
  decide +kernel
def t83776 : CertTree := (.branch false t122455 [(2,t122456),(4,t122457),(6,t122458)])
theorem t83776_ok : checkTreeNode 11 72 10 [1,4,0,9,0,3,0,2,6,7] [] [] t83776 = true := by
  dsimp only [t83776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122455_ok,t122456_ok,t122457_ok,t122458_ok]
  decide +kernel
def t83775 : CertTree := (.conflictDup 1 3 8 10)
theorem t83775_ok : checkTreeNode 11 72 10 [1,4,9,0,0,3,0,2,6,7] [] [] t83775 = true := by
  decide +kernel
def t83774 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t83774_ok : checkTreeNode 11 72 10 [1,4,0,0,0,3,0,2,6,7] [9] [] t83774 = true := by
  decide +kernel
def t83773 : CertTree := (.advance 4 6 t122454)
theorem t83773_ok : checkTreeNode 11 72 10 [1,4,0,0,7,3,0,2,6,9] [] [] t83773 = true := by
  dsimp only [t83773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122454_ok]
  decide +kernel
def t83772 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t83772_ok : checkTreeNode 11 72 10 [1,4,0,0,7,3,9,2,6,0] [] [] t83772 = true := by
  decide +kernel
def t83771 : CertTree := (.dual 9999 [(769,p 0xa94a48a520a94730939441c834618830c2),(769,p 0xa52818c6),(5385,p 0x5294)] [])
theorem t83771_ok : checkTreeNode 11 72 10 [1,4,0,9,7,3,0,2,6,0] [] [] t83771 = true := by
  decide +kernel
def t83770 : CertTree := (.dual 5001 [(349,p 0xa94a48a520a94730939478c41862083102),(116,p 0x2a529229482649cc1ce51a2106),(2907,p 0x5294)] [])
theorem t83770_ok : checkTreeNode 11 72 10 [1,4,9,0,7,3,0,2,6,0] [] [] t83770 = true := by
  decide +kernel
def t83769 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t83769_ok : checkTreeNode 11 72 10 [1,4,0,0,7,3,0,2,6,0] [9] [] t83769 = true := by
  decide +kernel
def t83768 : CertTree := (.branch false t122450 [(2,t122451),(4,t122452),(6,t122453)])
theorem t83768_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,0,2,6,9] [] [] t83768 = true := by
  dsimp only [t83768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122450_ok,t122451_ok,t122452_ok,t122453_ok]
  decide +kernel
def t83767 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t83767_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,9,2,6,0] [] [] t83767 = true := by
  decide +kernel
def t83766 : CertTree := (.dual 9999 [(769,p 0xa94a48a520a94730939441c834618830c2),(769,p 0xa52818c6),(5385,p 0x5294)] [])
theorem t83766_ok : checkTreeNode 11 72 10 [1,4,0,7,9,3,0,2,6,0] [] [] t83766 = true := by
  decide +kernel
def t83765 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t83765_ok : checkTreeNode 11 72 10 [1,4,9,7,0,3,0,2,6,0] [] [] t83765 = true := by
  decide +kernel
def t83764 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t83764_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,0,2,6,0] [9] [] t83764 = true := by
  decide +kernel
def t83763 : CertTree := (.advance 7 9 t122449)
theorem t83763_ok : checkTreeNode 11 72 10 [1,4,0,0,6,3,0,2,8,7] [] [] t83763 = true := by
  dsimp only [t83763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122449_ok]
  decide +kernel
def t83762 : CertTree := (.branch false t122445 [(2,t122446),(6,t122447),(8,t122448)])
theorem t83762_ok : checkTreeNode 11 72 10 [1,4,0,8,6,3,0,2,0,7] [] [] t83762 = true := by
  dsimp only [t83762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122445_ok,t122446_ok,t122447_ok,t122448_ok]
  decide +kernel
def t83761 : CertTree := (.branch false t122441 [(3,t122442),(6,t122443),(8,t122444)])
theorem t83761_ok : checkTreeNode 11 72 10 [1,4,8,0,6,3,0,2,0,7] [] [] t83761 = true := by
  dsimp only [t83761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122441_ok,t122442_ok,t122443_ok,t122444_ok]
  decide +kernel
def t83760 : CertTree := (.branch false t122437 [(3,t122438),(6,t122439),(8,t122440)])
theorem t83760_ok : checkTreeNode 11 72 10 [1,4,7,0,6,3,0,2,0,8] [] [] t83760 = true := by
  dsimp only [t83760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122437_ok,t122438_ok,t122439_ok,t122440_ok]
  decide +kernel
def t83759 : CertTree := (.dual 10001 [(526,p 0x2239482c418820c2),(527,p 0x22394824418820c2),(526,p 0x1e294824418820c2)] [])
theorem t83759_ok : checkTreeNode 11 72 10 [1,4,0,6,0,3,9,2,8,7] [] [] t83759 = true := by
  decide +kernel
def t83758 : CertTree := (.conflictDup 3 5 8 10)
theorem t83758_ok : checkTreeNode 11 72 10 [1,4,0,6,9,3,0,2,8,7] [] [] t83758 = true := by
  decide +kernel
def t83757 : CertTree := (.conflictDup 2 4 8 10)
theorem t83757_ok : checkTreeNode 11 72 10 [1,4,9,6,0,3,0,2,8,7] [] [] t83757 = true := by
  decide +kernel
def t83756 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83756_ok : checkTreeNode 11 72 10 [1,4,0,6,0,3,0,2,8,7] [9] [] t83756 = true := by
  decide +kernel
def t83755 : CertTree := (.conflictDup 4 6 7 9)
theorem t83755_ok : checkTreeNode 11 72 10 [1,4,0,6,8,3,0,2,9,7] [] [] t83755 = true := by
  decide +kernel
def t83754 : CertTree := (.conflictDup 4 6 6 8)
theorem t83754_ok : checkTreeNode 11 72 10 [1,4,0,6,8,3,9,2,0,7] [] [] t83754 = true := by
  decide +kernel
def t83753 : CertTree := (.conflictDup 0 3 3 5)
theorem t83753_ok : checkTreeNode 11 72 10 [1,4,9,6,8,3,0,2,0,7] [] [] t83753 = true := by
  decide +kernel
def t83752 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83752_ok : checkTreeNode 11 72 10 [1,4,0,6,8,3,0,2,0,7] [9] [] t83752 = true := by
  decide +kernel
def t83751 : CertTree := (.branch false t122433 [(2,t122434),(4,t122435),(6,t122436)])
theorem t83751_ok : checkTreeNode 11 72 10 [1,4,0,6,0,3,0,2,7,8] [] [] t83751 = true := by
  dsimp only [t83751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122433_ok,t122434_ok,t122435_ok,t122436_ok]
  decide +kernel
def t49742 : CertTree := (.conflictDup 5 8 8 10)
theorem t49742_ok : checkTreeNode 11 72 9 [1,4,0,0,0,3,8,2,7,6] [] [] t49742 = true := by
  decide +kernel
def t49741 : CertTree := (.advance 7 9 t83800)
theorem t49741_ok : checkTreeNode 11 72 9 [1,4,0,0,8,3,0,2,7,6] [] [] t49741 = true := by
  dsimp only [t49741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83800_ok]
  decide +kernel
def t49740 : CertTree := (.advance 7 9 t83799)
theorem t49740_ok : checkTreeNode 11 72 9 [1,4,0,8,0,3,0,2,7,6] [] [] t49740 = true := by
  dsimp only [t49740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83799_ok]
  decide +kernel
def t49739 : CertTree := (.conflictDup 0 3 8 10)
theorem t49739_ok : checkTreeNode 11 72 9 [1,4,8,0,0,3,0,2,7,6] [] [] t49739 = true := by
  decide +kernel
def t49738 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t49738_ok : checkTreeNode 11 72 9 [1,4,0,0,0,3,0,2,7,6] [8] [] t49738 = true := by
  decide +kernel
def t49737 : CertTree := (.conflictDup 4 6 7 9)
theorem t49737_ok : checkTreeNode 11 72 9 [1,4,0,0,7,3,0,2,8,6] [] [] t49737 = true := by
  decide +kernel
def t49736 : CertTree := (.conflictDup 4 6 6 8)
theorem t49736_ok : checkTreeNode 11 72 9 [1,4,0,0,7,3,8,2,0,6] [] [] t49736 = true := by
  decide +kernel
def t49735 : CertTree := (.branch false t83795 [(2,t83796),(6,t83797),(8,t83798)])
theorem t49735_ok : checkTreeNode 11 72 9 [1,4,0,8,7,3,0,2,0,6] [] [] t49735 = true := by
  dsimp only [t49735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83795_ok,t83796_ok,t83797_ok,t83798_ok]
  decide +kernel
def t49734 : CertTree := (.branch false t83791 [(3,t83792),(6,t83793),(8,t83794)])
theorem t49734_ok : checkTreeNode 11 72 9 [1,4,8,0,7,3,0,2,0,6] [] [] t49734 = true := by
  dsimp only [t49734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83791_ok,t83792_ok,t83793_ok,t83794_ok]
  decide +kernel
def t49733 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t49733_ok : checkTreeNode 11 72 9 [1,4,0,0,7,3,0,2,0,6] [8] [] t49733 = true := by
  decide +kernel
def t49732 : CertTree := (.branch false t83787 [(2,t83788),(4,t83789),(6,t83790)])
theorem t49732_ok : checkTreeNode 11 72 9 [1,4,0,7,0,3,0,2,8,6] [] [] t49732 = true := by
  dsimp only [t49732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83787_ok,t83788_ok,t83789_ok,t83790_ok]
  decide +kernel
def t49731 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622314824418820c2),(526,p 0x2a525025271e314824418820c2)] [])
theorem t49731_ok : checkTreeNode 11 72 9 [1,4,0,7,0,3,8,2,0,6] [] [] t49731 = true := by
  decide +kernel
def t49730 : CertTree := (.branch false t83783 [(2,t83784),(6,t83785),(8,t83786)])
theorem t49730_ok : checkTreeNode 11 72 9 [1,4,0,7,8,3,0,2,0,6] [] [] t49730 = true := by
  dsimp only [t49730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83783_ok,t83784_ok,t83785_ok,t83786_ok]
  decide +kernel
def t49729 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t49729_ok : checkTreeNode 11 72 9 [1,4,8,7,0,3,0,2,0,6] [] [] t49729 = true := by
  decide +kernel
def t49728 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t49728_ok : checkTreeNode 11 72 9 [1,4,0,7,0,3,0,2,0,6] [8] [] t49728 = true := by
  decide +kernel
def t49727 : CertTree := (.branch false t83779 [(3,t83780),(4,t83781),(6,t83782)])
theorem t49727_ok : checkTreeNode 11 72 9 [1,4,7,0,0,3,0,2,8,6] [] [] t49727 = true := by
  dsimp only [t49727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83779_ok,t83780_ok,t83781_ok,t83782_ok]
  decide +kernel
def t49726 : CertTree := (.conflictDup 1 3 5 7)
theorem t49726_ok : checkTreeNode 11 72 9 [1,4,7,0,0,3,8,2,0,6] [] [] t49726 = true := by
  decide +kernel
def t49725 : CertTree := (.conflictDup 1 3 4 6)
theorem t49725_ok : checkTreeNode 11 72 9 [1,4,7,0,8,3,0,2,0,6] [] [] t49725 = true := by
  decide +kernel
def t49724 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t49724_ok : checkTreeNode 11 72 9 [1,4,7,8,0,3,0,2,0,6] [] [] t49724 = true := by
  decide +kernel
def t49723 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t49723_ok : checkTreeNode 11 72 9 [1,4,7,0,0,3,0,2,0,6] [8] [] t49723 = true := by
  decide +kernel
def t49722 : CertTree := (.branch false t83774 [(2,t83775),(3,t83776),(4,t83777),(6,t83778)])
theorem t49722_ok : checkTreeNode 11 72 9 [1,4,0,0,0,3,0,2,6,7] [] [] t49722 = true := by
  dsimp only [t49722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83774_ok,t83775_ok,t83776_ok,t83777_ok,t83778_ok]
  decide +kernel
def t49721 : CertTree := (.branch false t83769 [(2,t83770),(3,t83771),(6,t83772),(9,t83773)])
theorem t49721_ok : checkTreeNode 11 72 9 [1,4,0,0,7,3,0,2,6,0] [] [] t49721 = true := by
  dsimp only [t49721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83769_ok,t83770_ok,t83771_ok,t83772_ok,t83773_ok]
  decide +kernel
def t49720 : CertTree := (.branch false t83764 [(2,t83765),(4,t83766),(6,t83767),(9,t83768)])
theorem t49720_ok : checkTreeNode 11 72 9 [1,4,0,7,0,3,0,2,6,0] [] [] t49720 = true := by
  dsimp only [t49720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83764_ok,t83765_ok,t83766_ok,t83767_ok,t83768_ok]
  decide +kernel
def t49719 : CertTree := (.advance 4 6 t83763)
theorem t49719_ok : checkTreeNode 11 72 9 [1,4,0,0,6,3,0,2,8,7] [] [] t49719 = true := by
  dsimp only [t49719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83763_ok]
  decide +kernel
def t49718 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t49718_ok : checkTreeNode 11 72 9 [1,4,0,0,6,3,8,2,0,7] [] [] t49718 = true := by
  decide +kernel
def t49717 : CertTree := (.advance 4 6 t83762)
theorem t49717_ok : checkTreeNode 11 72 9 [1,4,0,8,6,3,0,2,0,7] [] [] t49717 = true := by
  dsimp only [t49717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83762_ok]
  decide +kernel
def t49716 : CertTree := (.advance 4 6 t83761)
theorem t49716_ok : checkTreeNode 11 72 9 [1,4,8,0,6,3,0,2,0,7] [] [] t49716 = true := by
  dsimp only [t49716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83761_ok]
  decide +kernel
def t49715 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t49715_ok : checkTreeNode 11 72 9 [1,4,0,0,6,3,0,2,0,7] [8] [] t49715 = true := by
  decide +kernel
def t49714 : CertTree := (.advance 4 6 t83760)
theorem t49714_ok : checkTreeNode 11 72 9 [1,4,7,0,6,3,0,2,0,8] [] [] t49714 = true := by
  dsimp only [t49714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83760_ok]
  decide +kernel
def t49713 : CertTree := (.dual 5 [(1,p 0x15294914a41320e6162106),(2,p 0xa5282108)] [])
theorem t49713_ok : checkTreeNode 11 72 9 [1,4,7,0,6,3,0,2,8,0] [] [] t49713 = true := by
  decide +kernel
def t49712 : CertTree := (.conflictDup 1 3 5 7)
theorem t49712_ok : checkTreeNode 11 72 9 [1,4,7,0,6,3,8,2,0,0] [] [] t49712 = true := by
  decide +kernel
def t49711 : CertTree := (.dual 30 [(1,p 0x1554a4a0a94730839439c8),(2,p 0xaaa525054839839ca),(2,p 0x55529281e39cc),(1,p 0x54a4a439ce),(9,p 0x5294)] [])
theorem t49711_ok : checkTreeNode 11 72 9 [1,4,7,8,6,3,0,2,0,0] [] [] t49711 = true := by
  decide +kernel
def t49710 : CertTree := (.dual 30 [(1,p 0x1554a4a0a94730839478c41852082902),(2,p 0x1554a4a0a90730739468a41842082102),(2,p 0xaaa52503c73982908),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t49710_ok : checkTreeNode 11 72 9 [1,4,7,0,6,3,0,2,0,0] [8] [] t49710 = true := by
  decide +kernel
def t49709 : CertTree := (.branch false t83756 [(2,t83757),(4,t83758),(6,t83759)])
theorem t49709_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,0,2,8,7] [] [] t49709 = true := by
  dsimp only [t49709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83756_ok,t83757_ok,t83758_ok,t83759_ok]
  decide +kernel
def t49708 : CertTree := (.dual 13 [(1,p 0x54a4a0524e29262241482c418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t49708_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,8,2,0,7] [] [] t49708 = true := by
  decide +kernel
def t49707 : CertTree := (.branch false t83752 [(2,t83753),(6,t83754),(8,t83755)])
theorem t49707_ok : checkTreeNode 11 72 9 [1,4,0,6,8,3,0,2,0,7] [] [] t49707 = true := by
  dsimp only [t49707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83752_ok,t83753_ok,t83754_ok,t83755_ok]
  decide +kernel
def t49706 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t49706_ok : checkTreeNode 11 72 9 [1,4,8,6,0,3,0,2,0,7] [] [] t49706 = true := by
  decide +kernel
def t49705 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t49705_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,0,2,0,7] [8] [] t49705 = true := by
  decide +kernel
def t49704 : CertTree := (.advance 7 9 t83751)
theorem t49704_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,0,2,7,8] [] [] t49704 = true := by
  dsimp only [t49704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83751_ok]
  decide +kernel
def t49703 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t49703_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,8,2,7,0] [] [] t49703 = true := by
  decide +kernel
def t49702 : CertTree := (.dual 10003 [(556,p 0xa94a48a520a94730939441c834618830c2),(555,p 0x2a529229482641cc24418820c2),(5556,p 0x5294)] [])
theorem t49702_ok : checkTreeNode 11 72 9 [1,4,0,6,8,3,0,2,7,0] [] [] t49702 = true := by
  decide +kernel
def t49701 : CertTree := (.dual 5 [(1,p 0x15294914a41320e61a2948),(2,p 0xa528294a)] [])
theorem t49701_ok : checkTreeNode 11 72 9 [1,4,8,6,0,3,0,2,7,0] [] [] t49701 = true := by
  decide +kernel
def t49700 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t49700_ok : checkTreeNode 11 72 9 [1,4,0,6,0,3,0,2,7,0] [8] [] t49700 = true := by
  decide +kernel
def t49699 : CertTree := (.conflictDup 1 3 7 9)
theorem t49699_ok : checkTreeNode 11 72 9 [1,4,6,0,0,3,0,2,8,7] [] [] t49699 = true := by
  decide +kernel
def t49698 : CertTree := (.conflictDup 1 3 6 8)
theorem t49698_ok : checkTreeNode 11 72 9 [1,4,6,0,0,3,8,2,0,7] [] [] t49698 = true := by
  decide +kernel
def t49697 : CertTree := (.conflictDup 0 3 4 6)
theorem t49697_ok : checkTreeNode 11 72 9 [1,4,6,0,8,3,0,2,0,7] [] [] t49697 = true := by
  decide +kernel
def t49696 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t49696_ok : checkTreeNode 11 72 9 [1,4,6,8,0,3,0,2,0,7] [] [] t49696 = true := by
  decide +kernel
def t49695 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t49695_ok : checkTreeNode 11 72 9 [1,4,6,0,0,3,0,2,0,7] [8] [] t49695 = true := by
  decide +kernel
def t25355 : CertTree := (.branch false t49738 [(2,t49739),(3,t49740),(4,t49741),(6,t49742)])
theorem t25355_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,0,2,7,6] [] [] t25355 = true := by
  dsimp only [t25355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49738_ok,t49739_ok,t49740_ok,t49741_ok,t49742_ok]
  decide +kernel
def t25354 : CertTree := (.dual 6 [(1,p 0xa94940949c4a4c44d24418820c2)] [])
theorem t25354_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,7,2,0,6] [] [] t25354 = true := by
  decide +kernel
def t25353 : CertTree := (.branch false t49733 [(2,t49734),(3,t49735),(6,t49736),(8,t49737)])
theorem t25353_ok : checkTreeNode 11 72 8 [1,4,0,0,7,3,0,2,0,6] [] [] t25353 = true := by
  dsimp only [t25353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49733_ok,t49734_ok,t49735_ok,t49736_ok,t49737_ok]
  decide +kernel
def t25352 : CertTree := (.branch false t49728 [(2,t49729),(4,t49730),(6,t49731),(8,t49732)])
theorem t25352_ok : checkTreeNode 11 72 8 [1,4,0,7,0,3,0,2,0,6] [] [] t25352 = true := by
  dsimp only [t25352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49728_ok,t49729_ok,t49730_ok,t49731_ok,t49732_ok]
  decide +kernel
def t25351 : CertTree := (.branch false t49723 [(3,t49724),(4,t49725),(6,t49726),(8,t49727)])
theorem t25351_ok : checkTreeNode 11 72 8 [1,4,7,0,0,3,0,2,0,6] [] [] t25351 = true := by
  dsimp only [t25351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49723_ok,t49724_ok,t49725_ok,t49726_ok,t49727_ok]
  decide +kernel
def t25350 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t25350_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,0,2,0,6] [7] [] t25350 = true := by
  decide +kernel
def t25349 : CertTree := (.advance 7 9 t49722)
theorem t25349_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,0,2,6,7] [] [] t25349 = true := by
  dsimp only [t25349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49722_ok]
  decide +kernel
def t25348 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t25348_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,7,2,6,0] [] [] t25348 = true := by
  decide +kernel
def t25347 : CertTree := (.advance 7 9 t49721)
theorem t25347_ok : checkTreeNode 11 72 8 [1,4,0,0,7,3,0,2,6,0] [] [] t25347 = true := by
  dsimp only [t25347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49721_ok]
  decide +kernel
def t25346 : CertTree := (.advance 7 9 t49720)
theorem t25346_ok : checkTreeNode 11 72 8 [1,4,0,7,0,3,0,2,6,0] [] [] t25346 = true := by
  dsimp only [t25346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49720_ok]
  decide +kernel
def t25345 : CertTree := (.dual 8 [(1,p 0x15294914a41324e61a68841842082102),(2,p 0x2a52921ce71a2108),(1,p 0x5294)] [])
theorem t25345_ok : checkTreeNode 11 72 8 [1,4,7,0,0,3,0,2,6,0] [] [] t25345 = true := by
  decide +kernel
def t25344 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t25344_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,0,2,6,0] [7] [] t25344 = true := by
  decide +kernel
def t25343 : CertTree := (.branch false t49715 [(2,t49716),(3,t49717),(6,t49718),(8,t49719)])
theorem t25343_ok : checkTreeNode 11 72 8 [1,4,0,0,6,3,0,2,0,7] [] [] t25343 = true := by
  dsimp only [t25343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49715_ok,t49716_ok,t49717_ok,t49718_ok,t49719_ok]
  decide +kernel
def t25342 : CertTree := (.conflictDup 4 6 7 9)
theorem t25342_ok : checkTreeNode 11 72 8 [1,4,0,0,6,3,0,2,7,0] [] [] t25342 = true := by
  decide +kernel
def t25341 : CertTree := (.conflictDup 4 6 6 8)
theorem t25341_ok : checkTreeNode 11 72 8 [1,4,0,0,6,3,7,2,0,0] [] [] t25341 = true := by
  decide +kernel
def t25340 : CertTree := (.dual 10000 [(455,p 0x1554a4a0a94730839441c834618830c2),(454,p 0x1554a4a0a92730839439c834518828c2),(1591,p 0xaa64a50)] [])
theorem t25340_ok : checkTreeNode 11 72 8 [1,4,0,7,6,3,0,2,0,0] [] [] t25340 = true := by
  decide +kernel
def t25339 : CertTree := (.branch false t49710 [(3,t49711),(6,t49712),(8,t49713),(9,t49714)])
theorem t25339_ok : checkTreeNode 11 72 8 [1,4,7,0,6,3,0,2,0,0] [] [] t25339 = true := by
  dsimp only [t25339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49710_ok,t49711_ok,t49712_ok,t49713_ok,t49714_ok]
  decide +kernel
def t25338 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t25338_ok : checkTreeNode 11 72 8 [1,4,0,0,6,3,0,2,0,0] [7] [] t25338 = true := by
  decide +kernel
def t25337 : CertTree := (.branch false t49705 [(2,t49706),(4,t49707),(6,t49708),(8,t49709)])
theorem t25337_ok : checkTreeNode 11 72 8 [1,4,0,6,0,3,0,2,0,7] [] [] t25337 = true := by
  dsimp only [t25337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49705_ok,t49706_ok,t49707_ok,t49708_ok,t49709_ok]
  decide +kernel
def t25336 : CertTree := (.branch false t49700 [(2,t49701),(4,t49702),(6,t49703),(9,t49704)])
theorem t25336_ok : checkTreeNode 11 72 8 [1,4,0,6,0,3,0,2,7,0] [] [] t25336 = true := by
  dsimp only [t25336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49700_ok,t49701_ok,t49702_ok,t49703_ok,t49704_ok]
  decide +kernel
def t25335 : CertTree := (.dual 10002 [(357,p 0x1554a4a0524e292622394834518828c2),(714,p 0x1554a4a0524e25261e394824418820c2),(358,p 0x1554a4a04a4e25261e314824418820c2)] [])
theorem t25335_ok : checkTreeNode 11 72 8 [1,4,0,6,0,3,7,2,0,0] [] [] t25335 = true := by
  decide +kernel
def t25334 : CertTree := (.dual 10000 [(455,p 0x1554a4a0a94730839441c834618830c2),(454,p 0x1554a4a0a92730839439c834518828c2),(1591,p 0xaa64a50)] [])
theorem t25334_ok : checkTreeNode 11 72 8 [1,4,0,6,7,3,0,2,0,0] [] [] t25334 = true := by
  decide +kernel
def t25333 : CertTree := (.dual 4 [(1,p 0x2aa94941120e61a3148)] [])
theorem t25333_ok : checkTreeNode 11 72 8 [1,4,7,6,0,3,0,2,0,0] [] [] t25333 = true := by
  decide +kernel
def t25332 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t25332_ok : checkTreeNode 11 72 8 [1,4,0,6,0,3,0,2,0,0] [7] [] t25332 = true := by
  decide +kernel
def t25331 : CertTree := (.branch false t49695 [(3,t49696),(4,t49697),(6,t49698),(8,t49699)])
theorem t25331_ok : checkTreeNode 11 72 8 [1,4,6,0,0,3,0,2,0,7] [] [] t25331 = true := by
  dsimp only [t25331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49695_ok,t49696_ok,t49697_ok,t49698_ok,t49699_ok]
  decide +kernel
def t25330 : CertTree := (.dual 10000 [(1111,p 0x15294914a41320e61a58841842082102),(2222,p 0x2a529220e71a2108),(2223,p 0x294a162108)] [])
theorem t25330_ok : checkTreeNode 11 72 8 [1,4,6,0,0,3,0,2,7,0] [] [] t25330 = true := by
  decide +kernel
def t25329 : CertTree := (.conflictDup 1 3 5 7)
theorem t25329_ok : checkTreeNode 11 72 8 [1,4,6,0,0,3,7,2,0,0] [] [] t25329 = true := by
  decide +kernel
def t25328 : CertTree := (.conflictDup 1 3 4 6)
theorem t25328_ok : checkTreeNode 11 72 8 [1,4,6,0,7,3,0,2,0,0] [] [] t25328 = true := by
  decide +kernel
def t25327 : CertTree := (.dual 4 [(1,p 0x2aa94941120e61a3148)] [])
theorem t25327_ok : checkTreeNode 11 72 8 [1,4,6,7,0,3,0,2,0,0] [] [] t25327 = true := by
  decide +kernel
def t25326 : CertTree := (.dual 30 [(1,p 0x2aa94941528e62278c41852082902),(2,p 0x2aa94941520e61e68a41842082102),(2,p 0x2aa94940f1ce61a2908),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t25326_ok : checkTreeNode 11 72 8 [1,4,6,0,0,3,0,2,0,0] [7] [] t25326 = true := by
  decide +kernel
def t10257 : CertTree := (.branch false t25350 [(2,t25351),(3,t25352),(4,t25353),(6,t25354),(8,t25355)])
theorem t10257_ok : checkTreeNode 11 72 7 [1,4,0,0,0,3,0,2,0,6] [] [] t10257 = true := by
  dsimp only [t10257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25350_ok,t25351_ok,t25352_ok,t25353_ok,t25354_ok,t25355_ok]
  decide +kernel
def t10256 : CertTree := (.branch false t25344 [(2,t25345),(3,t25346),(4,t25347),(6,t25348),(9,t25349)])
theorem t10256_ok : checkTreeNode 11 72 7 [1,4,0,0,0,3,0,2,6,0] [] [] t10256 = true := by
  dsimp only [t10256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25344_ok,t25345_ok,t25346_ok,t25347_ok,t25348_ok,t25349_ok]
  decide +kernel
def t10255 : CertTree := (.dual 10002 [(313,p 0x2aa94940a49c524c44f34518828c2),(937,p 0x2aa94940a49c524c44f24418820c2)] [])
theorem t10255_ok : checkTreeNode 11 72 7 [1,4,0,0,0,3,6,2,0,0] [] [] t10255 = true := by
  decide +kernel
def t10254 : CertTree := (.branch false t25338 [(2,t25339),(3,t25340),(6,t25341),(8,t25342),(9,t25343)])
theorem t10254_ok : checkTreeNode 11 72 7 [1,4,0,0,6,3,0,2,0,0] [] [] t10254 = true := by
  dsimp only [t10254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25338_ok,t25339_ok,t25340_ok,t25341_ok,t25342_ok,t25343_ok]
  decide +kernel
def t10253 : CertTree := (.branch false t25332 [(2,t25333),(4,t25334),(6,t25335),(8,t25336),(9,t25337)])
theorem t10253_ok : checkTreeNode 11 72 7 [1,4,0,6,0,3,0,2,0,0] [] [] t10253 = true := by
  dsimp only [t10253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25332_ok,t25333_ok,t25334_ok,t25335_ok,t25336_ok,t25337_ok]
  decide +kernel
def t10252 : CertTree := (.branch false t25326 [(3,t25327),(4,t25328),(6,t25329),(8,t25330),(9,t25331)])
theorem t10252_ok : checkTreeNode 11 72 7 [1,4,6,0,0,3,0,2,0,0] [] [] t10252 = true := by
  dsimp only [t10252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25326_ok,t25327_ok,t25328_ok,t25329_ok,t25330_ok,t25331_ok]
  decide +kernel
def t10251 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f34518828c2),(2,p 0x55529282a41cc3cd2c418820c2),(2,p 0x55529281e39cc34b1c318818c2),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t10251_ok : checkTreeNode 11 72 7 [1,4,0,0,0,3,0,2,0,0] [6] [] t10251 = true := by
  decide +kernel
def t3219 : CertTree := (.branch false t10251 [(2,t10252),(3,t10253),(4,t10254),(6,t10255),(8,t10256),(9,t10257)])
theorem t3219_ok : checkTreeNode 11 72 6 [1,4,0,0,0,3,0,2,0,0] [] [] t3219 = true := by
  dsimp only [t3219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10251_ok,t10252_ok,t10253_ok,t10254_ok,t10255_ok,t10256_ok,t10257_ok]
  decide +kernel
def t702 : CertTree := (.advance 0 2 t3219)
theorem t702_ok : checkTreeNode 11 72 5 [1,4,0,0,0,3,0,2,0,0] [] [] t702 = true := by
  dsimp only [t702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3219_ok]
  decide +kernel
end Pure11L72
