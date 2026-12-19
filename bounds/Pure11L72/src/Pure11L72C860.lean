import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224405 : CertTree := (.conflictDup 1 3 7 9)
theorem t224405_ok : checkTreeNode 11 72 15 [3,1,14,5,7,11,10,9,6,2] [13] [] t224405 = true := by
  decide +kernel
def t224404 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224404_ok : checkTreeNode 11 72 15 [3,1,0,5,7,11,10,9,6,2] [14,13] [] t224404 = true := by
  decide +kernel
def t216768 : CertTree := (.conflictDup 0 4 7 10)
theorem t216768_ok : checkTreeNode 11 72 14 [3,1,6,13,5,11,8,9,12,2] [] [] t216768 = true := by
  decide +kernel
def t216767 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t216767_ok : checkTreeNode 11 72 14 [3,1,6,0,5,11,8,9,12,2] [13] [] t216767 = true := by
  decide +kernel
def t216766 : CertTree := (.conflictDup 2 4 7 10)
theorem t216766_ok : checkTreeNode 11 72 14 [3,1,13,5,9,12,7,10,6,2] [11] [] t216766 = true := by
  decide +kernel
def t216765 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216765_ok : checkTreeNode 11 72 14 [3,1,0,5,9,12,7,10,6,2] [13,11] [] t216765 = true := by
  decide +kernel
def t216764 : CertTree := (.conflictDup 2 4 7 9)
theorem t216764_ok : checkTreeNode 11 72 14 [3,1,13,5,10,7,9,12,6,2] [11] [] t216764 = true := by
  decide +kernel
def t216763 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216763_ok : checkTreeNode 11 72 14 [3,1,0,5,10,7,9,12,6,2] [13,11] [] t216763 = true := by
  decide +kernel
def t216762 : CertTree := (.conflictDup 2 4 7 9)
theorem t216762_ok : checkTreeNode 11 72 14 [3,1,13,5,9,7,10,12,6,2] [11] [] t216762 = true := by
  decide +kernel
def t216761 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216761_ok : checkTreeNode 11 72 14 [3,1,0,5,9,7,10,12,6,2] [13,11] [] t216761 = true := by
  decide +kernel
def t216760 : CertTree := (.conflictDup 0 3 7 10)
theorem t216760_ok : checkTreeNode 11 72 14 [3,1,13,5,7,11,10,9,6,2] [] [] t216760 = true := by
  decide +kernel
def t216759 : CertTree := (.branch false t224404 [(2,t224405)])
theorem t216759_ok : checkTreeNode 11 72 14 [3,1,0,5,7,11,10,9,6,2] [13] [] t216759 = true := by
  dsimp only [t216759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224404_ok,t224405_ok]
  decide +kernel
def t201072 : CertTree := (.conflictDup 5 7 7 10)
theorem t201072_ok : checkTreeNode 11 72 13 [3,1,6,0,5,12,9,8,11,2] [] [] t201072 = true := by
  decide +kernel
def t201071 : CertTree := (.conflictDup 1 4 7 9)
theorem t201071_ok : checkTreeNode 11 72 13 [3,1,6,12,5,0,9,8,11,2] [] [] t201071 = true := by
  decide +kernel
def t201070 : CertTree := (.dual 2 [(2,p 0x318c)] [])
theorem t201070_ok : checkTreeNode 11 72 13 [3,1,6,0,5,0,9,8,11,2] [12] [] t201070 = true := by
  decide +kernel
def t201069 : CertTree := (.conflictDup 5 7 7 9)
theorem t201069_ok : checkTreeNode 11 72 13 [3,1,6,0,5,11,9,8,12,2] [] [] t201069 = true := by
  decide +kernel
def t201068 : CertTree := (.conflictDup 3 5 6 8)
theorem t201068_ok : checkTreeNode 11 72 13 [3,1,6,12,5,11,9,8,0,2] [] [] t201068 = true := by
  decide +kernel
def t201067 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t201067_ok : checkTreeNode 11 72 13 [3,1,6,0,5,11,9,8,0,2] [12] [] t201067 = true := by
  decide +kernel
def t201066 : CertTree := (.conflictDup 4 6 8 10)
theorem t201066_ok : checkTreeNode 11 72 13 [3,1,6,0,5,9,11,8,12,2] [] [] t201066 = true := by
  decide +kernel
def t201065 : CertTree := (.conflictDup 1 4 6 8)
theorem t201065_ok : checkTreeNode 11 72 13 [3,1,6,12,5,9,11,8,0,2] [] [] t201065 = true := by
  decide +kernel
def t201064 : CertTree := (.dual 2 [(1,p 0x2929122106)] [])
theorem t201064_ok : checkTreeNode 11 72 13 [3,1,6,0,5,9,11,8,0,2] [12] [] t201064 = true := by
  decide +kernel
def t201063 : CertTree := (.conflictDup 5 7 7 9)
theorem t201063_ok : checkTreeNode 11 72 13 [3,1,6,0,5,12,8,9,11,2] [] [] t201063 = true := by
  decide +kernel
def t201062 : CertTree := (.conflictDup 0 4 7 10)
theorem t201062_ok : checkTreeNode 11 72 13 [3,1,6,12,5,0,8,9,11,2] [] [] t201062 = true := by
  decide +kernel
def t201061 : CertTree := (.dual 2 [(2,p 0x318c)] [])
theorem t201061_ok : checkTreeNode 11 72 13 [3,1,6,0,5,0,8,9,11,2] [12] [] t201061 = true := by
  decide +kernel
def t201060 : CertTree := (.branch false t216767 [(3,t216768)])
theorem t201060_ok : checkTreeNode 11 72 13 [3,1,6,0,5,11,8,9,12,2] [] [] t201060 = true := by
  dsimp only [t201060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216767_ok,t216768_ok]
  decide +kernel
def t201059 : CertTree := (.conflictDup 3 5 6 8)
theorem t201059_ok : checkTreeNode 11 72 13 [3,1,6,12,5,11,8,9,0,2] [] [] t201059 = true := by
  decide +kernel
def t201058 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t201058_ok : checkTreeNode 11 72 13 [3,1,6,0,5,11,8,9,0,2] [12] [] t201058 = true := by
  decide +kernel
def t201057 : CertTree := (.conflictDup 4 6 8 10)
theorem t201057_ok : checkTreeNode 11 72 13 [3,1,6,0,5,9,8,11,12,2] [] [] t201057 = true := by
  decide +kernel
def t201056 : CertTree := (.conflictDup 1 4 6 8)
theorem t201056_ok : checkTreeNode 11 72 13 [3,1,6,12,5,9,8,11,0,2] [] [] t201056 = true := by
  decide +kernel
def t201055 : CertTree := (.dual 2 [(1,p 0x2929122106)] [])
theorem t201055_ok : checkTreeNode 11 72 13 [3,1,6,0,5,9,8,11,0,2] [12] [] t201055 = true := by
  decide +kernel
def t201054 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t201054_ok : checkTreeNode 11 72 13 [3,1,6,0,5,8,11,9,12,2] [] [] t201054 = true := by
  decide +kernel
def t201053 : CertTree := (.conflictDup 1 4 5 7)
theorem t201053_ok : checkTreeNode 11 72 13 [3,1,6,12,5,8,11,9,0,2] [] [] t201053 = true := by
  decide +kernel
def t201052 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t201052_ok : checkTreeNode 11 72 13 [3,1,6,0,5,8,11,9,0,2] [12] [] t201052 = true := by
  decide +kernel
def t201051 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t201051_ok : checkTreeNode 11 72 13 [3,1,6,0,5,8,9,11,12,2] [] [] t201051 = true := by
  decide +kernel
def t201050 : CertTree := (.conflictDup 3 5 5 7)
theorem t201050_ok : checkTreeNode 11 72 13 [3,1,6,12,5,8,9,11,0,2] [] [] t201050 = true := by
  decide +kernel
def t201049 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t201049_ok : checkTreeNode 11 72 13 [3,1,6,0,5,8,9,11,0,2] [12] [] t201049 = true := by
  decide +kernel
def t201048 : CertTree := (.conflictDup 4 6 6 8)
theorem t201048_ok : checkTreeNode 11 72 13 [3,1,0,5,10,9,7,12,6,2] [11] [] t201048 = true := by
  decide +kernel
def t201047 : CertTree := (.conflictDup 0 3 5 7)
theorem t201047_ok : checkTreeNode 11 72 13 [3,1,12,5,10,9,7,0,6,2] [11] [] t201047 = true := by
  decide +kernel
def t201046 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201046_ok : checkTreeNode 11 72 13 [3,1,0,5,10,9,7,0,6,2] [12,11] [] t201046 = true := by
  decide +kernel
def t201045 : CertTree := (.branch false t216765 [(2,t216766)])
theorem t201045_ok : checkTreeNode 11 72 13 [3,1,0,5,9,12,7,10,6,2] [11] [] t201045 = true := by
  dsimp only [t201045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216765_ok,t216766_ok]
  decide +kernel
def t201044 : CertTree := (.conflictDup 1 4 7 10)
theorem t201044_ok : checkTreeNode 11 72 13 [3,1,12,5,9,0,7,10,6,2] [11] [] t201044 = true := by
  decide +kernel
def t201043 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201043_ok : checkTreeNode 11 72 13 [3,1,0,5,9,0,7,10,6,2] [12,11] [] t201043 = true := by
  decide +kernel
def t201042 : CertTree := (.conflictDup 4 6 6 8)
theorem t201042_ok : checkTreeNode 11 72 13 [3,1,0,5,9,10,7,12,6,2] [11] [] t201042 = true := by
  decide +kernel
def t201041 : CertTree := (.conflictDup 2 4 5 7)
theorem t201041_ok : checkTreeNode 11 72 13 [3,1,12,5,9,10,7,0,6,2] [11] [] t201041 = true := by
  decide +kernel
def t201040 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201040_ok : checkTreeNode 11 72 13 [3,1,0,5,9,10,7,0,6,2] [12,11] [] t201040 = true := by
  decide +kernel
def t201039 : CertTree := (.branch false t216763 [(2,t216764)])
theorem t201039_ok : checkTreeNode 11 72 13 [3,1,0,5,10,7,9,12,6,2] [11] [] t201039 = true := by
  dsimp only [t201039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216763_ok,t216764_ok]
  decide +kernel
def t201038 : CertTree := (.conflictDup 0 3 5 7)
theorem t201038_ok : checkTreeNode 11 72 13 [3,1,12,5,10,7,9,0,6,2] [11] [] t201038 = true := by
  decide +kernel
def t201037 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201037_ok : checkTreeNode 11 72 13 [3,1,0,5,10,7,9,0,6,2] [12,11] [] t201037 = true := by
  decide +kernel
def t201036 : CertTree := (.branch false t216761 [(2,t216762)])
theorem t201036_ok : checkTreeNode 11 72 13 [3,1,0,5,9,7,10,12,6,2] [11] [] t201036 = true := by
  dsimp only [t201036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216761_ok,t216762_ok]
  decide +kernel
def t201035 : CertTree := (.conflictDup 2 4 5 7)
theorem t201035_ok : checkTreeNode 11 72 13 [3,1,12,5,9,7,10,0,6,2] [11] [] t201035 = true := by
  decide +kernel
def t201034 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201034_ok : checkTreeNode 11 72 13 [3,1,0,5,9,7,10,0,6,2] [12,11] [] t201034 = true := by
  decide +kernel
def t201033 : CertTree := (.branch false t216759 [(2,t216760)])
theorem t201033_ok : checkTreeNode 11 72 13 [3,1,0,5,7,11,10,9,6,2] [] [] t201033 = true := by
  dsimp only [t201033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216759_ok,t216760_ok]
  decide +kernel
def t174501 : CertTree := (.branch false t201070 [(3,t201071),(5,t201072)])
theorem t174501_ok : checkTreeNode 11 72 12 [3,1,6,0,5,0,9,8,11,2] [] [] t174501 = true := by
  dsimp only [t174501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201070_ok,t201071_ok,t201072_ok]
  decide +kernel
def t174500 : CertTree := (.branch false t201067 [(3,t201068),(8,t201069)])
theorem t174500_ok : checkTreeNode 11 72 12 [3,1,6,0,5,11,9,8,0,2] [] [] t174500 = true := by
  dsimp only [t174500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201067_ok,t201068_ok,t201069_ok]
  decide +kernel
def t174499 : CertTree := (.conflictDup 2 4 6 8)
theorem t174499_ok : checkTreeNode 11 72 12 [3,1,6,11,5,0,9,8,0,2] [] [] t174499 = true := by
  decide +kernel
def t174498 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x1494863182108)] [])
theorem t174498_ok : checkTreeNode 11 72 12 [3,1,6,0,5,0,9,8,0,2] [11] [] t174498 = true := by
  decide +kernel
def t174497 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t174497_ok : checkTreeNode 11 72 12 [3,1,6,0,5,9,0,8,11,2] [] [] t174497 = true := by
  decide +kernel
def t174496 : CertTree := (.branch false t201064 [(3,t201065),(8,t201066)])
theorem t174496_ok : checkTreeNode 11 72 12 [3,1,6,0,5,9,11,8,0,2] [] [] t174496 = true := by
  dsimp only [t174496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201064_ok,t201065_ok,t201066_ok]
  decide +kernel
def t174495 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca)] [])
theorem t174495_ok : checkTreeNode 11 72 12 [3,1,6,11,5,9,0,8,0,2] [] [] t174495 = true := by
  decide +kernel
def t174494 : CertTree := (.dual 9999 [(833,p 0x54a4a0890730739468a41842082102),(1667,p 0xa9294111ce6122106),(833,p 0x14948739c2108)] [])
theorem t174494_ok : checkTreeNode 11 72 12 [3,1,6,0,5,9,0,8,0,2] [11] [] t174494 = true := by
  decide +kernel
def t174493 : CertTree := (.branch false t201061 [(3,t201062),(5,t201063)])
theorem t174493_ok : checkTreeNode 11 72 12 [3,1,6,0,5,0,8,9,11,2] [] [] t174493 = true := by
  dsimp only [t174493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201061_ok,t201062_ok,t201063_ok]
  decide +kernel
def t174492 : CertTree := (.branch false t201058 [(3,t201059),(8,t201060)])
theorem t174492_ok : checkTreeNode 11 72 12 [3,1,6,0,5,11,8,9,0,2] [] [] t174492 = true := by
  dsimp only [t174492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201058_ok,t201059_ok,t201060_ok]
  decide +kernel
def t174491 : CertTree := (.conflictDup 2 4 6 8)
theorem t174491_ok : checkTreeNode 11 72 12 [3,1,6,11,5,0,8,9,0,2] [] [] t174491 = true := by
  decide +kernel
def t174490 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x1494863182108)] [])
theorem t174490_ok : checkTreeNode 11 72 12 [3,1,6,0,5,0,8,9,0,2] [11] [] t174490 = true := by
  decide +kernel
def t174489 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t174489_ok : checkTreeNode 11 72 12 [3,1,6,0,5,9,8,0,11,2] [] [] t174489 = true := by
  decide +kernel
def t174488 : CertTree := (.branch false t201055 [(3,t201056),(8,t201057)])
theorem t174488_ok : checkTreeNode 11 72 12 [3,1,6,0,5,9,8,11,0,2] [] [] t174488 = true := by
  dsimp only [t174488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201055_ok,t201056_ok,t201057_ok]
  decide +kernel
def t174487 : CertTree := (.conflictDup 2 4 5 7)
theorem t174487_ok : checkTreeNode 11 72 12 [3,1,6,11,5,9,8,0,0,2] [] [] t174487 = true := by
  decide +kernel
def t174486 : CertTree := (.dual 10000 [(667,p 0x555290710830841468a41852082902),(666,p 0xaaa4a0e2c520c2904),(1334,p 0x2a4210)] [])
theorem t174486_ok : checkTreeNode 11 72 12 [3,1,6,0,5,9,8,0,0,2] [11] [] t174486 = true := by
  decide +kernel
def t174485 : CertTree := (.conflictDup 4 6 8 10)
theorem t174485_ok : checkTreeNode 11 72 12 [3,1,6,0,5,8,0,9,11,2] [] [] t174485 = true := by
  decide +kernel
def t174484 : CertTree := (.branch false t201052 [(3,t201053),(8,t201054)])
theorem t174484_ok : checkTreeNode 11 72 12 [3,1,6,0,5,8,11,9,0,2] [] [] t174484 = true := by
  dsimp only [t174484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201052_ok,t201053_ok,t201054_ok]
  decide +kernel
def t174483 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca)] [])
theorem t174483_ok : checkTreeNode 11 72 12 [3,1,6,11,5,8,0,9,0,2] [] [] t174483 = true := by
  decide +kernel
def t174482 : CertTree := (.dual 9999 [(833,p 0x54a4a0890730739468a41842082102),(1667,p 0xa9294111ce6122106),(833,p 0x14948739c2108)] [])
theorem t174482_ok : checkTreeNode 11 72 12 [3,1,6,0,5,8,0,9,0,2] [11] [] t174482 = true := by
  decide +kernel
def t174481 : CertTree := (.conflictDup 4 6 8 10)
theorem t174481_ok : checkTreeNode 11 72 12 [3,1,6,0,5,8,9,0,11,2] [] [] t174481 = true := by
  decide +kernel
def t174480 : CertTree := (.branch false t201049 [(3,t201050),(8,t201051)])
theorem t174480_ok : checkTreeNode 11 72 12 [3,1,6,0,5,8,9,11,0,2] [] [] t174480 = true := by
  dsimp only [t174480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201049_ok,t201050_ok,t201051_ok]
  decide +kernel
def t174479 : CertTree := (.conflictDup 2 4 5 7)
theorem t174479_ok : checkTreeNode 11 72 12 [3,1,6,11,5,8,9,0,0,2] [] [] t174479 = true := by
  decide +kernel
def t174478 : CertTree := (.dual 2 [(1,p 0xa4a42108)] [])
theorem t174478_ok : checkTreeNode 11 72 12 [3,1,6,0,5,8,9,0,0,2] [11] [] t174478 = true := by
  decide +kernel
def t174477 : CertTree := (.conflictDup 3 5 6 8)
theorem t174477_ok : checkTreeNode 11 72 12 [3,1,0,5,11,10,9,7,6,2] [] [] t174477 = true := by
  decide +kernel
def t174476 : CertTree := (.conflictDup 0 3 7 10)
theorem t174476_ok : checkTreeNode 11 72 12 [3,1,11,5,0,10,9,7,6,2] [] [] t174476 = true := by
  decide +kernel
def t174475 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t174475_ok : checkTreeNode 11 72 12 [3,1,0,5,0,10,9,7,6,2] [11] [] t174475 = true := by
  decide +kernel
def t174474 : CertTree := (.conflictDup 3 6 6 10)
theorem t174474_ok : checkTreeNode 11 72 12 [3,1,0,5,11,9,10,7,6,2] [] [] t174474 = true := by
  decide +kernel
def t174473 : CertTree := (.conflictDup 0 3 7 10)
theorem t174473_ok : checkTreeNode 11 72 12 [3,1,11,5,0,9,10,7,6,2] [] [] t174473 = true := by
  decide +kernel
def t174472 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t174472_ok : checkTreeNode 11 72 12 [3,1,0,5,0,9,10,7,6,2] [11] [] t174472 = true := by
  decide +kernel
def t174471 : CertTree := (.conflictDup 3 6 6 10)
theorem t174471_ok : checkTreeNode 11 72 12 [3,1,0,5,9,11,10,7,6,2] [] [] t174471 = true := by
  decide +kernel
def t174470 : CertTree := (.conflictDup 0 3 7 10)
theorem t174470_ok : checkTreeNode 11 72 12 [3,1,11,5,9,0,10,7,6,2] [] [] t174470 = true := by
  decide +kernel
def t174469 : CertTree := (.dual 6 [(1,p 0x1e318a24418820c2)] [])
theorem t174469_ok : checkTreeNode 11 72 12 [3,1,0,5,9,0,10,7,6,2] [11] [] t174469 = true := by
  decide +kernel
def t174468 : CertTree := (.conflictDup 3 6 6 9)
theorem t174468_ok : checkTreeNode 11 72 12 [3,1,0,5,9,10,11,7,6,2] [] [] t174468 = true := by
  decide +kernel
def t174467 : CertTree := (.conflictDup 0 3 7 10)
theorem t174467_ok : checkTreeNode 11 72 12 [3,1,11,5,9,10,0,7,6,2] [] [] t174467 = true := by
  decide +kernel
def t174466 : CertTree := (.dual 6 [(1,p 0x2639cc24418820c2)] [])
theorem t174466_ok : checkTreeNode 11 72 12 [3,1,0,5,9,10,0,7,6,2] [11] [] t174466 = true := by
  decide +kernel
def t174465 : CertTree := (.conflictDup 4 6 7 10)
theorem t174465_ok : checkTreeNode 11 72 12 [3,1,0,5,10,9,7,11,6,2] [] [] t174465 = true := by
  decide +kernel
def t174464 : CertTree := (.conflictDup 2 4 5 7)
theorem t174464_ok : checkTreeNode 11 72 12 [3,1,11,5,10,9,7,0,6,2] [] [] t174464 = true := by
  decide +kernel
def t174463 : CertTree := (.branch false t201046 [(2,t201047),(7,t201048)])
theorem t174463_ok : checkTreeNode 11 72 12 [3,1,0,5,10,9,7,0,6,2] [11] [] t174463 = true := by
  dsimp only [t174463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201046_ok,t201047_ok,t201048_ok]
  decide +kernel
def t174462 : CertTree := (.dual 7 [(1,p 0x1e31482c418820c2)] [])
theorem t174462_ok : checkTreeNode 11 72 12 [3,1,0,5,0,9,7,11,6,2] [10] [] t174462 = true := by
  decide +kernel
def t174461 : CertTree := (.conflictDup 3 5 5 7)
theorem t174461_ok : checkTreeNode 11 72 12 [3,1,0,5,11,9,7,0,6,2] [10] [] t174461 = true := by
  decide +kernel
def t174460 : CertTree := (.conflictDup 2 4 5 7)
theorem t174460_ok : checkTreeNode 11 72 12 [3,1,11,5,0,9,7,0,6,2] [10] [] t174460 = true := by
  decide +kernel
def t174459 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t174459_ok : checkTreeNode 11 72 12 [3,1,0,5,0,9,7,0,6,2] [11,10] [] t174459 = true := by
  decide +kernel
def t174458 : CertTree := (.conflictDup 5 7 7 10)
theorem t174458_ok : checkTreeNode 11 72 12 [3,1,0,5,9,11,7,10,6,2] [] [] t174458 = true := by
  decide +kernel
def t174457 : CertTree := (.conflictDup 2 4 7 9)
theorem t174457_ok : checkTreeNode 11 72 12 [3,1,11,5,9,0,7,10,6,2] [] [] t174457 = true := by
  decide +kernel
def t174456 : CertTree := (.branch false t201043 [(2,t201044),(5,t201045)])
theorem t174456_ok : checkTreeNode 11 72 12 [3,1,0,5,9,0,7,10,6,2] [11] [] t174456 = true := by
  dsimp only [t174456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201043_ok,t201044_ok,t201045_ok]
  decide +kernel
def t174455 : CertTree := (.conflictDup 4 6 7 10)
theorem t174455_ok : checkTreeNode 11 72 12 [3,1,0,5,9,10,7,11,6,2] [] [] t174455 = true := by
  decide +kernel
def t174454 : CertTree := (.conflictDup 1 4 5 7)
theorem t174454_ok : checkTreeNode 11 72 12 [3,1,11,5,9,10,7,0,6,2] [] [] t174454 = true := by
  decide +kernel
def t174453 : CertTree := (.branch false t201040 [(2,t201041),(7,t201042)])
theorem t174453_ok : checkTreeNode 11 72 12 [3,1,0,5,9,10,7,0,6,2] [11] [] t174453 = true := by
  dsimp only [t174453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201040_ok,t201041_ok,t201042_ok]
  decide +kernel
def t174452 : CertTree := (.conflictDup 4 6 7 9)
theorem t174452_ok : checkTreeNode 11 72 12 [3,1,0,5,10,7,9,11,6,2] [] [] t174452 = true := by
  decide +kernel
def t174451 : CertTree := (.conflictDup 2 4 5 7)
theorem t174451_ok : checkTreeNode 11 72 12 [3,1,11,5,10,7,9,0,6,2] [] [] t174451 = true := by
  decide +kernel
def t174450 : CertTree := (.branch false t201037 [(2,t201038),(7,t201039)])
theorem t174450_ok : checkTreeNode 11 72 12 [3,1,0,5,10,7,9,0,6,2] [11] [] t174450 = true := by
  dsimp only [t174450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201037_ok,t201038_ok,t201039_ok]
  decide +kernel
def t174449 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t174449_ok : checkTreeNode 11 72 12 [3,1,0,5,0,7,9,11,6,2] [10] [] t174449 = true := by
  decide +kernel
def t174448 : CertTree := (.conflictDup 3 5 5 7)
theorem t174448_ok : checkTreeNode 11 72 12 [3,1,0,5,11,7,9,0,6,2] [10] [] t174448 = true := by
  decide +kernel
def t174447 : CertTree := (.conflictDup 2 4 5 7)
theorem t174447_ok : checkTreeNode 11 72 12 [3,1,11,5,0,7,9,0,6,2] [10] [] t174447 = true := by
  decide +kernel
def t174446 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t174446_ok : checkTreeNode 11 72 12 [3,1,0,5,0,7,9,0,6,2] [11,10] [] t174446 = true := by
  decide +kernel
def t174445 : CertTree := (.conflictDup 5 7 7 9)
theorem t174445_ok : checkTreeNode 11 72 12 [3,1,0,5,9,7,10,11,6,2] [] [] t174445 = true := by
  decide +kernel
def t174444 : CertTree := (.conflictDup 1 4 5 7)
theorem t174444_ok : checkTreeNode 11 72 12 [3,1,11,5,9,7,10,0,6,2] [] [] t174444 = true := by
  decide +kernel
def t174443 : CertTree := (.branch false t201034 [(2,t201035),(7,t201036)])
theorem t174443_ok : checkTreeNode 11 72 12 [3,1,0,5,9,7,10,0,6,2] [11] [] t174443 = true := by
  dsimp only [t174443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201034_ok,t201035_ok,t201036_ok]
  decide +kernel
def t174442 : CertTree := (.advance 3 5 t201033)
theorem t174442_ok : checkTreeNode 11 72 12 [3,1,0,5,7,11,10,9,6,2] [] [] t174442 = true := by
  dsimp only [t174442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201033_ok]
  decide +kernel
def t174441 : CertTree := (.conflictDup 1 4 7 10)
theorem t174441_ok : checkTreeNode 11 72 12 [3,1,11,5,7,0,10,9,6,2] [] [] t174441 = true := by
  decide +kernel
def t174440 : CertTree := (.dual 16 [(1,p 0x3c631431882c518828c2),(1,p 0x3c631431882c418820c2),(8,p 0x318c)] [])
theorem t174440_ok : checkTreeNode 11 72 12 [3,1,0,5,7,0,10,9,6,2] [11] [] t174440 = true := by
  decide +kernel
def t174439 : CertTree := (.conflictDup 4 6 7 10)
theorem t174439_ok : checkTreeNode 11 72 12 [3,1,0,5,7,11,9,10,6,2] [] [] t174439 = true := by
  decide +kernel
def t174438 : CertTree := (.conflictDup 2 4 7 9)
theorem t174438_ok : checkTreeNode 11 72 12 [3,1,11,5,7,0,9,10,6,2] [] [] t174438 = true := by
  decide +kernel
def t174437 : CertTree := (.dual 16 [(1,p 0x3c631431882c518828c2),(1,p 0x3c631431882c418820c2),(8,p 0x318c)] [])
theorem t174437_ok : checkTreeNode 11 72 12 [3,1,0,5,7,0,9,10,6,2] [11] [] t174437 = true := by
  decide +kernel
def t174436 : CertTree := (.conflictDup 5 7 7 10)
theorem t174436_ok : checkTreeNode 11 72 12 [3,1,0,5,7,10,9,11,6,2] [] [] t174436 = true := by
  decide +kernel
def t174435 : CertTree := (.conflictDup 1 4 4 6)
theorem t174435_ok : checkTreeNode 11 72 12 [3,1,11,5,7,10,9,0,6,2] [] [] t174435 = true := by
  decide +kernel
def t174434 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2),(2,p 0x4210)] [])
theorem t174434_ok : checkTreeNode 11 72 12 [3,1,0,5,7,10,9,0,6,2] [11] [] t174434 = true := by
  decide +kernel
def t174433 : CertTree := (.conflictDup 5 7 7 10)
theorem t174433_ok : checkTreeNode 11 72 12 [3,1,0,5,7,9,10,11,6,2] [] [] t174433 = true := by
  decide +kernel
def t174432 : CertTree := (.conflictDup 2 4 4 6)
theorem t174432_ok : checkTreeNode 11 72 12 [3,1,11,5,7,9,10,0,6,2] [] [] t174432 = true := by
  decide +kernel
def t174431 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2),(2,p 0x4210)] [])
theorem t174431_ok : checkTreeNode 11 72 12 [3,1,0,5,7,9,10,0,6,2] [11] [] t174431 = true := by
  decide +kernel
def t139739 : CertTree := (.branch false t174498 [(3,t174499),(5,t174500),(8,t174501)])
theorem t139739_ok : checkTreeNode 11 72 11 [3,1,6,0,5,0,9,8,0,2] [] [] t139739 = true := by
  dsimp only [t139739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174498_ok,t174499_ok,t174500_ok,t174501_ok]
  decide +kernel
def t139738 : CertTree := (.branch false t174494 [(3,t174495),(6,t174496),(8,t174497)])
theorem t139738_ok : checkTreeNode 11 72 11 [3,1,6,0,5,9,0,8,0,2] [] [] t139738 = true := by
  dsimp only [t139738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174494_ok,t174495_ok,t174496_ok,t174497_ok]
  decide +kernel
def t139737 : CertTree := (.branch false t174490 [(3,t174491),(5,t174492),(8,t174493)])
theorem t139737_ok : checkTreeNode 11 72 11 [3,1,6,0,5,0,8,9,0,2] [] [] t139737 = true := by
  dsimp only [t139737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174490_ok,t174491_ok,t174492_ok,t174493_ok]
  decide +kernel
def t139736 : CertTree := (.branch false t174486 [(3,t174487),(7,t174488),(8,t174489)])
theorem t139736_ok : checkTreeNode 11 72 11 [3,1,6,0,5,9,8,0,0,2] [] [] t139736 = true := by
  dsimp only [t139736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174486_ok,t174487_ok,t174488_ok,t174489_ok]
  decide +kernel
def t139735 : CertTree := (.branch false t174482 [(3,t174483),(6,t174484),(8,t174485)])
theorem t139735_ok : checkTreeNode 11 72 11 [3,1,6,0,5,8,0,9,0,2] [] [] t139735 = true := by
  dsimp only [t139735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174482_ok,t174483_ok,t174484_ok,t174485_ok]
  decide +kernel
def t139734 : CertTree := (.branch false t174478 [(3,t174479),(7,t174480),(8,t174481)])
theorem t139734_ok : checkTreeNode 11 72 11 [3,1,6,0,5,8,9,0,0,2] [] [] t139734 = true := by
  dsimp only [t139734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174478_ok,t174479_ok,t174480_ok,t174481_ok]
  decide +kernel
def t139733 : CertTree := (.branch false t174475 [(2,t174476),(4,t174477)])
theorem t139733_ok : checkTreeNode 11 72 11 [3,1,0,5,0,10,9,7,6,2] [] [] t139733 = true := by
  dsimp only [t139733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174475_ok,t174476_ok,t174477_ok]
  decide +kernel
def t139732 : CertTree := (.conflictDup 3 5 7 10)
theorem t139732_ok : checkTreeNode 11 72 11 [3,1,0,5,10,0,9,7,6,2] [] [] t139732 = true := by
  decide +kernel
def t139731 : CertTree := (.conflictDup 2 4 7 10)
theorem t139731_ok : checkTreeNode 11 72 11 [3,1,10,5,0,0,9,7,6,2] [] [] t139731 = true := by
  decide +kernel
def t139730 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t139730_ok : checkTreeNode 11 72 11 [3,1,0,5,0,0,9,7,6,2] [10] [] t139730 = true := by
  decide +kernel
def t139729 : CertTree := (.branch false t174472 [(2,t174473),(4,t174474)])
theorem t139729_ok : checkTreeNode 11 72 11 [3,1,0,5,0,9,10,7,6,2] [] [] t139729 = true := by
  dsimp only [t139729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174472_ok,t174473_ok,t174474_ok]
  decide +kernel
def t139728 : CertTree := (.conflictDup 3 5 7 10)
theorem t139728_ok : checkTreeNode 11 72 11 [3,1,0,5,10,9,0,7,6,2] [] [] t139728 = true := by
  decide +kernel
def t139727 : CertTree := (.conflictDup 2 4 7 10)
theorem t139727_ok : checkTreeNode 11 72 11 [3,1,10,5,0,9,0,7,6,2] [] [] t139727 = true := by
  decide +kernel
def t139726 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t139726_ok : checkTreeNode 11 72 11 [3,1,0,5,0,9,0,7,6,2] [10] [] t139726 = true := by
  decide +kernel
def t139725 : CertTree := (.branch false t174469 [(2,t174470),(5,t174471)])
theorem t139725_ok : checkTreeNode 11 72 11 [3,1,0,5,9,0,10,7,6,2] [] [] t139725 = true := by
  dsimp only [t139725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174469_ok,t174470_ok,t174471_ok]
  decide +kernel
def t139724 : CertTree := (.branch false t174466 [(2,t174467),(6,t174468)])
theorem t139724_ok : checkTreeNode 11 72 11 [3,1,0,5,9,10,0,7,6,2] [] [] t139724 = true := by
  dsimp only [t139724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174466_ok,t174467_ok,t174468_ok]
  decide +kernel
def t139723 : CertTree := (.conflictDup 2 4 7 10)
theorem t139723_ok : checkTreeNode 11 72 11 [3,1,10,5,9,0,0,7,6,2] [] [] t139723 = true := by
  decide +kernel
def t139722 : CertTree := (.dual 10002 [(1667,p 0x89e318a24418820c2),(5000,p 0x1e318c)] [])
theorem t139722_ok : checkTreeNode 11 72 11 [3,1,0,5,9,0,0,7,6,2] [10] [] t139722 = true := by
  decide +kernel
def t139721 : CertTree := (.conflictDup 5 7 7 10)
theorem t139721_ok : checkTreeNode 11 72 11 [3,1,0,5,0,10,7,9,6,2] [] [] t139721 = true := by
  decide +kernel
def t139720 : CertTree := (.conflictDup 3 5 7 9)
theorem t139720_ok : checkTreeNode 11 72 11 [3,1,0,5,10,0,7,9,6,2] [] [] t139720 = true := by
  decide +kernel
def t139719 : CertTree := (.conflictDup 2 4 7 9)
theorem t139719_ok : checkTreeNode 11 72 11 [3,1,10,5,0,0,7,9,6,2] [] [] t139719 = true := by
  decide +kernel
def t139718 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t139718_ok : checkTreeNode 11 72 11 [3,1,0,5,0,0,7,9,6,2] [10] [] t139718 = true := by
  decide +kernel
def t139717 : CertTree := (.conflictDup 5 7 7 9)
theorem t139717_ok : checkTreeNode 11 72 11 [3,1,0,5,0,9,7,10,6,2] [] [] t139717 = true := by
  decide +kernel
def t139716 : CertTree := (.branch false t174463 [(2,t174464),(7,t174465)])
theorem t139716_ok : checkTreeNode 11 72 11 [3,1,0,5,10,9,7,0,6,2] [] [] t139716 = true := by
  dsimp only [t139716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174463_ok,t174464_ok,t174465_ok]
  decide +kernel
def t139715 : CertTree := (.conflictDup 1 4 5 7)
theorem t139715_ok : checkTreeNode 11 72 11 [3,1,10,5,0,9,7,0,6,2] [] [] t139715 = true := by
  decide +kernel
def t139714 : CertTree := (.branch false t174459 [(2,t174460),(4,t174461),(7,t174462)])
theorem t139714_ok : checkTreeNode 11 72 11 [3,1,0,5,0,9,7,0,6,2] [10] [] t139714 = true := by
  dsimp only [t139714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174459_ok,t174460_ok,t174461_ok,t174462_ok]
  decide +kernel
def t139713 : CertTree := (.branch false t174456 [(2,t174457),(5,t174458)])
theorem t139713_ok : checkTreeNode 11 72 11 [3,1,0,5,9,0,7,10,6,2] [] [] t139713 = true := by
  dsimp only [t139713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174456_ok,t174457_ok,t174458_ok]
  decide +kernel
def t139712 : CertTree := (.branch false t174453 [(2,t174454),(7,t174455)])
theorem t139712_ok : checkTreeNode 11 72 11 [3,1,0,5,9,10,7,0,6,2] [] [] t139712 = true := by
  dsimp only [t139712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174453_ok,t174454_ok,t174455_ok]
  decide +kernel
def t139711 : CertTree := (.conflictDup 0 3 3 5)
theorem t139711_ok : checkTreeNode 11 72 11 [3,1,10,5,9,0,7,0,6,2] [] [] t139711 = true := by
  decide +kernel
def t139710 : CertTree := (.dual 8 [(1,p 0x2a520e44731431882c518820c2),(1,p 0x8420318c)] [])
theorem t139710_ok : checkTreeNode 11 72 11 [3,1,0,5,9,0,7,0,6,2] [10] [] t139710 = true := by
  decide +kernel
def t139709 : CertTree := (.conflictDup 5 7 7 10)
theorem t139709_ok : checkTreeNode 11 72 11 [3,1,0,5,0,7,10,9,6,2] [] [] t139709 = true := by
  decide +kernel
def t139708 : CertTree := (.conflictDup 4 6 7 10)
theorem t139708_ok : checkTreeNode 11 72 11 [3,1,0,5,10,7,0,9,6,2] [] [] t139708 = true := by
  decide +kernel
def t139707 : CertTree := (.conflictDup 2 4 7 9)
theorem t139707_ok : checkTreeNode 11 72 11 [3,1,10,5,0,7,0,9,6,2] [] [] t139707 = true := by
  decide +kernel
def t139706 : CertTree := (.dual 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t139706_ok : checkTreeNode 11 72 11 [3,1,0,5,0,7,0,9,6,2] [10] [] t139706 = true := by
  decide +kernel
def t139705 : CertTree := (.conflictDup 5 7 7 9)
theorem t139705_ok : checkTreeNode 11 72 11 [3,1,0,5,0,7,9,10,6,2] [] [] t139705 = true := by
  decide +kernel
def t139704 : CertTree := (.branch false t174450 [(2,t174451),(7,t174452)])
theorem t139704_ok : checkTreeNode 11 72 11 [3,1,0,5,10,7,9,0,6,2] [] [] t139704 = true := by
  dsimp only [t139704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174450_ok,t174451_ok,t174452_ok]
  decide +kernel
def t139703 : CertTree := (.conflictDup 1 4 5 7)
theorem t139703_ok : checkTreeNode 11 72 11 [3,1,10,5,0,7,9,0,6,2] [] [] t139703 = true := by
  decide +kernel
def t139702 : CertTree := (.branch false t174446 [(2,t174447),(4,t174448),(7,t174449)])
theorem t139702_ok : checkTreeNode 11 72 11 [3,1,0,5,0,7,9,0,6,2] [10] [] t139702 = true := by
  dsimp only [t139702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174446_ok,t174447_ok,t174448_ok,t174449_ok]
  decide +kernel
def t139701 : CertTree := (.conflictDup 4 6 7 9)
theorem t139701_ok : checkTreeNode 11 72 11 [3,1,0,5,9,7,0,10,6,2] [] [] t139701 = true := by
  decide +kernel
def t139700 : CertTree := (.branch false t174443 [(2,t174444),(7,t174445)])
theorem t139700_ok : checkTreeNode 11 72 11 [3,1,0,5,9,7,10,0,6,2] [] [] t139700 = true := by
  dsimp only [t139700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174443_ok,t174444_ok,t174445_ok]
  decide +kernel
def t139699 : CertTree := (.conflictDup 1 4 4 6)
theorem t139699_ok : checkTreeNode 11 72 11 [3,1,10,5,9,7,0,0,6,2] [] [] t139699 = true := by
  decide +kernel
def t139698 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t139698_ok : checkTreeNode 11 72 11 [3,1,0,5,9,7,0,0,6,2] [10] [] t139698 = true := by
  decide +kernel
def t139697 : CertTree := (.branch false t174440 [(2,t174441),(5,t174442)])
theorem t139697_ok : checkTreeNode 11 72 11 [3,1,0,5,7,0,10,9,6,2] [] [] t139697 = true := by
  dsimp only [t139697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174440_ok,t174441_ok,t174442_ok]
  decide +kernel
def t139696 : CertTree := (.conflictDup 4 6 7 10)
theorem t139696_ok : checkTreeNode 11 72 11 [3,1,0,5,7,10,0,9,6,2] [] [] t139696 = true := by
  decide +kernel
def t139695 : CertTree := (.conflictDup 2 4 7 9)
theorem t139695_ok : checkTreeNode 11 72 11 [3,1,10,5,7,0,0,9,6,2] [] [] t139695 = true := by
  decide +kernel
def t139694 : CertTree := (.dual 10 [(1,p 0x1544731431882c518828c2),(1,p 0xf34631418c6),(2,p 0x1e318c)] [])
theorem t139694_ok : checkTreeNode 11 72 11 [3,1,0,5,7,0,0,9,6,2] [10] [] t139694 = true := by
  decide +kernel
def t139693 : CertTree := (.branch false t174437 [(2,t174438),(5,t174439)])
theorem t139693_ok : checkTreeNode 11 72 11 [3,1,0,5,7,0,9,10,6,2] [] [] t139693 = true := by
  dsimp only [t139693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174437_ok,t174438_ok,t174439_ok]
  decide +kernel
def t139692 : CertTree := (.branch false t174434 [(2,t174435),(7,t174436)])
theorem t139692_ok : checkTreeNode 11 72 11 [3,1,0,5,7,10,9,0,6,2] [] [] t139692 = true := by
  dsimp only [t139692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174434_ok,t174435_ok,t174436_ok]
  decide +kernel
def t139691 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t139691_ok : checkTreeNode 11 72 11 [3,1,10,5,7,0,9,0,6,2] [] [] t139691 = true := by
  decide +kernel
def t139690 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2)] [])
theorem t139690_ok : checkTreeNode 11 72 11 [3,1,0,5,7,0,9,0,6,2] [10] [] t139690 = true := by
  decide +kernel
def t139689 : CertTree := (.conflictDup 4 6 7 9)
theorem t139689_ok : checkTreeNode 11 72 11 [3,1,0,5,7,9,0,10,6,2] [] [] t139689 = true := by
  decide +kernel
def t139688 : CertTree := (.branch false t174431 [(2,t174432),(7,t174433)])
theorem t139688_ok : checkTreeNode 11 72 11 [3,1,0,5,7,9,10,0,6,2] [] [] t139688 = true := by
  dsimp only [t139688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174431_ok,t174432_ok,t174433_ok]
  decide +kernel
def t139687 : CertTree := (.conflictDup 1 4 4 6)
theorem t139687_ok : checkTreeNode 11 72 11 [3,1,10,5,7,9,0,0,6,2] [] [] t139687 = true := by
  decide +kernel
def t139686 : CertTree := (.dual 8 [(1,p 0x1544739839ca2c518820c2),(4,p 0x2239ce)] [])
theorem t139686_ok : checkTreeNode 11 72 11 [3,1,0,5,7,9,0,0,6,2] [10] [] t139686 = true := by
  decide +kernel
def t100620 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t100620_ok : checkTreeNode 11 72 10 [3,1,6,0,5,0,0,8,9,2] [] [] t100620 = true := by
  decide +kernel
def t100619 : CertTree := (.advance 0 3 t139739)
theorem t100619_ok : checkTreeNode 11 72 10 [3,1,6,0,5,0,9,8,0,2] [] [] t100619 = true := by
  dsimp only [t100619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139739_ok]
  decide +kernel
def t100618 : CertTree := (.advance 0 3 t139738)
theorem t100618_ok : checkTreeNode 11 72 10 [3,1,6,0,5,9,0,8,0,2] [] [] t100618 = true := by
  dsimp only [t100618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139738_ok]
  decide +kernel
def t100617 : CertTree := (.dual 10000 [(147,p 0x54a4a0aa2418a1cc40c61863083182),(1029,p 0xa9494154473143188),(736,p 0xa9494113463143188)] [])
theorem t100617_ok : checkTreeNode 11 72 10 [3,1,6,9,5,0,0,8,0,2] [] [] t100617 = true := by
  decide +kernel
def t100616 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t100616_ok : checkTreeNode 11 72 10 [3,1,6,0,5,0,0,8,0,2] [9] [] t100616 = true := by
  decide +kernel
def t100615 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t100615_ok : checkTreeNode 11 72 10 [3,1,6,0,5,0,8,0,9,2] [] [] t100615 = true := by
  decide +kernel
def t100614 : CertTree := (.advance 0 3 t139737)
theorem t100614_ok : checkTreeNode 11 72 10 [3,1,6,0,5,0,8,9,0,2] [] [] t100614 = true := by
  dsimp only [t100614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139737_ok]
  decide +kernel
def t100613 : CertTree := (.advance 0 3 t139736)
theorem t100613_ok : checkTreeNode 11 72 10 [3,1,6,0,5,9,8,0,0,2] [] [] t100613 = true := by
  dsimp only [t100613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139736_ok]
  decide +kernel
def t100612 : CertTree := (.dual 16 [(2,p 0xaaa520e4473143188),(1,p 0x55121071e398a)] [])
theorem t100612_ok : checkTreeNode 11 72 10 [3,1,6,9,5,0,8,0,0,2] [] [] t100612 = true := by
  decide +kernel
def t100611 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t100611_ok : checkTreeNode 11 72 10 [3,1,6,0,5,0,8,0,0,2] [9] [] t100611 = true := by
  decide +kernel
def t100610 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t100610_ok : checkTreeNode 11 72 10 [3,1,6,0,5,8,0,0,9,2] [] [] t100610 = true := by
  decide +kernel
def t100609 : CertTree := (.advance 0 3 t139735)
theorem t100609_ok : checkTreeNode 11 72 10 [3,1,6,0,5,8,0,9,0,2] [] [] t100609 = true := by
  dsimp only [t100609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139735_ok]
  decide +kernel
def t100608 : CertTree := (.advance 0 3 t139734)
theorem t100608_ok : checkTreeNode 11 72 10 [3,1,6,0,5,8,9,0,0,2] [] [] t100608 = true := by
  dsimp only [t100608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139734_ok]
  decide +kernel
def t100607 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t100607_ok : checkTreeNode 11 72 10 [3,1,6,9,5,8,0,0,0,2] [] [] t100607 = true := by
  decide +kernel
def t100606 : CertTree := (.dual 10000 [(667,p 0xaaaa90730839468a41852082902),(666,p 0x5554c739839ca2c520c2904),(1334,p 0xaa239ce)] [])
theorem t100606_ok : checkTreeNode 11 72 10 [3,1,6,0,5,8,0,0,0,2] [9] [] t100606 = true := by
  decide +kernel
def t100605 : CertTree := (.branch false t139730 [(2,t139731),(4,t139732),(5,t139733)])
theorem t100605_ok : checkTreeNode 11 72 10 [3,1,0,5,0,0,9,7,6,2] [] [] t100605 = true := by
  dsimp only [t100605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139730_ok,t139731_ok,t139732_ok,t139733_ok]
  decide +kernel
def t100604 : CertTree := (.branch false t139726 [(2,t139727),(4,t139728),(6,t139729)])
theorem t100604_ok : checkTreeNode 11 72 10 [3,1,0,5,0,9,0,7,6,2] [] [] t100604 = true := by
  dsimp only [t100604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139726_ok,t139727_ok,t139728_ok,t139729_ok]
  decide +kernel
def t100603 : CertTree := (.branch false t139722 [(2,t139723),(5,t139724),(6,t139725)])
theorem t100603_ok : checkTreeNode 11 72 10 [3,1,0,5,9,0,0,7,6,2] [] [] t100603 = true := by
  dsimp only [t100603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139722_ok,t139723_ok,t139724_ok,t139725_ok]
  decide +kernel
def t100602 : CertTree := (.conflictDup 1 4 7 10)
theorem t100602_ok : checkTreeNode 11 72 10 [3,1,9,5,0,0,0,7,6,2] [] [] t100602 = true := by
  decide +kernel
def t100601 : CertTree := (.dual 7 [(1,p 0x2a89e31482c418820c2)] [])
theorem t100601_ok : checkTreeNode 11 72 10 [3,1,0,5,0,0,0,7,6,2] [9] [] t100601 = true := by
  decide +kernel
def t100600 : CertTree := (.branch false t139718 [(2,t139719),(4,t139720),(5,t139721)])
theorem t100600_ok : checkTreeNode 11 72 10 [3,1,0,5,0,0,7,9,6,2] [] [] t100600 = true := by
  dsimp only [t100600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139718_ok,t139719_ok,t139720_ok,t139721_ok]
  decide +kernel
def t100599 : CertTree := (.branch false t139714 [(2,t139715),(4,t139716),(7,t139717)])
theorem t100599_ok : checkTreeNode 11 72 10 [3,1,0,5,0,9,7,0,6,2] [] [] t100599 = true := by
  dsimp only [t100599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139714_ok,t139715_ok,t139716_ok,t139717_ok]
  decide +kernel
def t100598 : CertTree := (.branch false t139710 [(2,t139711),(5,t139712),(7,t139713)])
theorem t100598_ok : checkTreeNode 11 72 10 [3,1,0,5,9,0,7,0,6,2] [] [] t100598 = true := by
  dsimp only [t100598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139710_ok,t139711_ok,t139712_ok,t139713_ok]
  decide +kernel
def t100597 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t100597_ok : checkTreeNode 11 72 10 [3,1,9,5,0,0,7,0,6,2] [] [] t100597 = true := by
  decide +kernel
def t100596 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t100596_ok : checkTreeNode 11 72 10 [3,1,0,5,0,0,7,0,6,2] [9] [] t100596 = true := by
  decide +kernel
def t100595 : CertTree := (.branch false t139706 [(2,t139707),(4,t139708),(6,t139709)])
theorem t100595_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,0,9,6,2] [] [] t100595 = true := by
  dsimp only [t100595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139706_ok,t139707_ok,t139708_ok,t139709_ok]
  decide +kernel
def t100594 : CertTree := (.branch false t139702 [(2,t139703),(4,t139704),(7,t139705)])
theorem t100594_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,9,0,6,2] [] [] t100594 = true := by
  dsimp only [t100594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139702_ok,t139703_ok,t139704_ok,t139705_ok]
  decide +kernel
def t100593 : CertTree := (.branch false t139698 [(2,t139699),(6,t139700),(7,t139701)])
theorem t100593_ok : checkTreeNode 11 72 10 [3,1,0,5,9,7,0,0,6,2] [] [] t100593 = true := by
  dsimp only [t100593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139698_ok,t139699_ok,t139700_ok,t139701_ok]
  decide +kernel
def t100592 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t100592_ok : checkTreeNode 11 72 10 [3,1,9,5,0,7,0,0,6,2] [] [] t100592 = true := by
  decide +kernel
def t100591 : CertTree := (.dual 10002 [(1667,p 0x5511ce61a314824418820c2),(3333,p 0x44739c294a)] [])
theorem t100591_ok : checkTreeNode 11 72 10 [3,1,0,5,0,7,0,0,6,2] [9] [] t100591 = true := by
  decide +kernel
def t100590 : CertTree := (.branch false t139694 [(2,t139695),(5,t139696),(6,t139697)])
theorem t100590_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,0,9,6,2] [] [] t100590 = true := by
  dsimp only [t100590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139694_ok,t139695_ok,t139696_ok,t139697_ok]
  decide +kernel
def t100589 : CertTree := (.branch false t139690 [(2,t139691),(5,t139692),(7,t139693)])
theorem t100589_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,9,0,6,2] [] [] t100589 = true := by
  dsimp only [t100589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139690_ok,t139691_ok,t139692_ok,t139693_ok]
  decide +kernel
def t100588 : CertTree := (.branch false t139686 [(2,t139687),(6,t139688),(7,t139689)])
theorem t100588_ok : checkTreeNode 11 72 10 [3,1,0,5,7,9,0,0,6,2] [] [] t100588 = true := by
  dsimp only [t100588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139686_ok,t139687_ok,t139688_ok,t139689_ok]
  decide +kernel
def t100587 : CertTree := (.dual 4 [(1,p 0x5513c63143188),(1,p 0x39ce)] [])
theorem t100587_ok : checkTreeNode 11 72 10 [3,1,9,5,7,0,0,0,6,2] [] [] t100587 = true := by
  decide +kernel
def t100586 : CertTree := (.dual 10002 [(1667,p 0x5513c6314318824418820c2),(3333,p 0x89e318c)] [])
theorem t100586_ok : checkTreeNode 11 72 10 [3,1,0,5,7,0,0,0,6,2] [9] [] t100586 = true := by
  decide +kernel
def t62145 : CertTree := (.conflictDup 0 3 8 10)
theorem t62145_ok : checkTreeNode 11 72 9 [3,1,6,0,5,0,0,0,8,2] [] [] t62145 = true := by
  decide +kernel
def t62144 : CertTree := (.branch false t100616 [(3,t100617),(5,t100618),(6,t100619),(8,t100620)])
theorem t62144_ok : checkTreeNode 11 72 9 [3,1,6,0,5,0,0,8,0,2] [] [] t62144 = true := by
  dsimp only [t62144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100616_ok,t100617_ok,t100618_ok,t100619_ok,t100620_ok]
  decide +kernel
def t62143 : CertTree := (.branch false t100611 [(3,t100612),(5,t100613),(7,t100614),(8,t100615)])
theorem t62143_ok : checkTreeNode 11 72 9 [3,1,6,0,5,0,8,0,0,2] [] [] t62143 = true := by
  dsimp only [t62143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100611_ok,t100612_ok,t100613_ok,t100614_ok,t100615_ok]
  decide +kernel
def t62142 : CertTree := (.branch false t100606 [(3,t100607),(6,t100608),(7,t100609),(8,t100610)])
theorem t62142_ok : checkTreeNode 11 72 9 [3,1,6,0,5,8,0,0,0,2] [] [] t62142 = true := by
  dsimp only [t62142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100606_ok,t100607_ok,t100608_ok,t100609_ok,t100610_ok]
  decide +kernel
def t62141 : CertTree := (.dual 10001 [(667,p 0x155554483143188),(666,p 0xaaa99e398a),(1334,p 0xaa279a318a)] [])
theorem t62141_ok : checkTreeNode 11 72 9 [3,1,6,8,5,0,0,0,0,2] [] [] t62141 = true := by
  decide +kernel
def t62140 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t62140_ok : checkTreeNode 11 72 9 [3,1,6,0,5,0,0,0,0,2] [8] [] t62140 = true := by
  decide +kernel
def t62139 : CertTree := (.branch false t100601 [(2,t100602),(4,t100603),(5,t100604),(6,t100605)])
theorem t62139_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,0,7,6,2] [] [] t62139 = true := by
  dsimp only [t62139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100601_ok,t100602_ok,t100603_ok,t100604_ok,t100605_ok]
  decide +kernel
def t62138 : CertTree := (.branch false t100596 [(2,t100597),(4,t100598),(5,t100599),(7,t100600)])
theorem t62138_ok : checkTreeNode 11 72 9 [3,1,0,5,0,0,7,0,6,2] [] [] t62138 = true := by
  dsimp only [t62138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100596_ok,t100597_ok,t100598_ok,t100599_ok,t100600_ok]
  decide +kernel
def t62137 : CertTree := (.branch false t100591 [(2,t100592),(4,t100593),(6,t100594),(7,t100595)])
theorem t62137_ok : checkTreeNode 11 72 9 [3,1,0,5,0,7,0,0,6,2] [] [] t62137 = true := by
  dsimp only [t62137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100591_ok,t100592_ok,t100593_ok,t100594_ok,t100595_ok]
  decide +kernel
def t62136 : CertTree := (.branch false t100586 [(2,t100587),(5,t100588),(6,t100589),(7,t100590)])
theorem t62136_ok : checkTreeNode 11 72 9 [3,1,0,5,7,0,0,0,6,2] [] [] t62136 = true := by
  dsimp only [t62136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100586_ok,t100587_ok,t100588_ok,t100589_ok,t100590_ok]
  decide +kernel
def t31778 : CertTree := (.branch false t62140 [(3,t62141),(5,t62142),(6,t62143),(7,t62144),(8,t62145)])
theorem t31778_ok : checkTreeNode 11 72 8 [3,1,6,0,5,0,0,0,0,2] [] [] t31778 = true := by
  dsimp only [t31778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62140_ok,t62141_ok,t62142_ok,t62143_ok,t62144_ok,t62145_ok]
  decide +kernel
def t31777 : CertTree := (.advance 8 10 t62139)
theorem t31777_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,0,7,6,2] [] [] t31777 = true := by
  dsimp only [t31777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62139_ok]
  decide +kernel
def t31776 : CertTree := (.advance 8 10 t62138)
theorem t31776_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,7,0,6,2] [] [] t31776 = true := by
  dsimp only [t31776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62138_ok]
  decide +kernel
def t31775 : CertTree := (.advance 8 10 t62137)
theorem t31775_ok : checkTreeNode 11 72 8 [3,1,0,5,0,7,0,0,6,2] [] [] t31775 = true := by
  dsimp only [t31775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62137_ok]
  decide +kernel
def t31774 : CertTree := (.advance 8 10 t62136)
theorem t31774_ok : checkTreeNode 11 72 8 [3,1,0,5,7,0,0,0,6,2] [] [] t31774 = true := by
  dsimp only [t31774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62136_ok]
  decide +kernel
def t31773 : CertTree := (.conflictDup 1 3 8 10)
theorem t31773_ok : checkTreeNode 11 72 8 [3,1,7,5,0,0,0,0,6,2] [] [] t31773 = true := by
  decide +kernel
def t31772 : CertTree := (.dual 10 [(1,p 0xaaa89e31482c418820c2),(1,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t31772_ok : checkTreeNode 11 72 8 [3,1,0,5,0,0,0,0,6,2] [7] [] t31772 = true := by
  decide +kernel
def t13324 : CertTree := (.advance 1 3 t31778)
theorem t13324_ok : checkTreeNode 11 72 7 [3,1,6,0,5,0,0,0,0,2] [] [] t13324 = true := by
  dsimp only [t13324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31778_ok]
  decide +kernel
def t13323 : CertTree := (.dual 10003 [(625,p 0x2aaaa890628f2c518820c2),(313,p 0x2aaaa88e628d2c418820c2),(937,p 0x2aa9e78c628b1c318818c2),(313,p 0x52523c63182108)] [])
theorem t13323_ok : checkTreeNode 11 72 7 [3,1,0,0,5,0,0,0,0,2] [6] [] t13323 = true := by
  decide +kernel
def t13322 : CertTree := (.branch false t31772 [(2,t31773),(4,t31774),(5,t31775),(6,t31776),(7,t31777)])
theorem t13322_ok : checkTreeNode 11 72 7 [3,1,0,5,0,0,0,0,6,2] [] [] t13322 = true := by
  dsimp only [t13322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31772_ok,t31773_ok,t31774_ok,t31775_ok,t31776_ok,t31777_ok]
  decide +kernel
end Pure11L72
