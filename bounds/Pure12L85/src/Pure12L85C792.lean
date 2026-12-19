import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208925 : CertTree := (.conflictDup 5 8 8 11)
theorem t208925_ok : checkTreeNode 12 85 16 [1,3,0,9,5,6,7,12,15,8,2] [] [] t208925 = true := by
  decide +kernel
def t208924 : CertTree := (.conflictDup 0 3 6 8)
theorem t208924_ok : checkTreeNode 12 85 16 [1,3,15,9,5,6,7,12,0,8,2] [] [] t208924 = true := by
  decide +kernel
def t208923 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208923_ok : checkTreeNode 12 85 16 [1,3,0,9,5,6,7,12,0,8,2] [15] [] t208923 = true := by
  decide +kernel
def t204080 : CertTree := (.conflictDup 5 7 9 11)
theorem t204080_ok : checkTreeNode 12 85 15 [1,3,9,0,5,6,10,8,7,14,2] [] [] t204080 = true := by
  decide +kernel
def t204079 : CertTree := (.conflictDup 3 6 6 9)
theorem t204079_ok : checkTreeNode 12 85 15 [1,3,9,14,5,6,10,8,7,0,2] [] [] t204079 = true := by
  decide +kernel
def t204078 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204078_ok : checkTreeNode 12 85 15 [1,3,9,0,5,6,10,8,7,0,2] [14] [] t204078 = true := by
  decide +kernel
def t204077 : CertTree := (.conflictDup 5 8 8 10)
theorem t204077_ok : checkTreeNode 12 85 15 [1,3,0,12,5,6,7,9,14,8,2] [] [] t204077 = true := by
  decide +kernel
def t204076 : CertTree := (.conflictDup 0 3 4 7)
theorem t204076_ok : checkTreeNode 12 85 15 [1,3,14,12,5,6,7,9,0,8,2] [] [] t204076 = true := by
  decide +kernel
def t204075 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204075_ok : checkTreeNode 12 85 15 [1,3,0,12,5,6,7,9,0,8,2] [14] [] t204075 = true := by
  decide +kernel
def t204074 : CertTree := (.branch false t208923 [(2,t208924),(8,t208925)])
theorem t204074_ok : checkTreeNode 12 85 15 [1,3,0,9,5,6,7,12,0,8,2] [] [] t204074 = true := by
  dsimp only [t204074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208923_ok,t208924_ok,t208925_ok]
  decide +kernel
def t204073 : CertTree := (.conflictDup 3 7 7 11)
theorem t204073_ok : checkTreeNode 12 85 15 [1,3,0,7,5,6,14,13,9,8,2] [] [] t204073 = true := by
  decide +kernel
def t204072 : CertTree := (.conflictDup 1 3 8 10)
theorem t204072_ok : checkTreeNode 12 85 15 [1,3,14,7,5,6,0,13,9,8,2] [] [] t204072 = true := by
  decide +kernel
def t204071 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204071_ok : checkTreeNode 12 85 15 [1,3,0,7,5,6,0,13,9,8,2] [14] [] t204071 = true := by
  decide +kernel
def t204070 : CertTree := (.conflictDup 6 8 8 11)
theorem t204070_ok : checkTreeNode 12 85 15 [1,3,0,7,5,6,14,9,13,8,2] [] [] t204070 = true := by
  decide +kernel
def t204069 : CertTree := (.conflictDup 2 4 8 10)
theorem t204069_ok : checkTreeNode 12 85 15 [1,3,14,7,5,6,0,9,13,8,2] [] [] t204069 = true := by
  decide +kernel
def t204068 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204068_ok : checkTreeNode 12 85 15 [1,3,0,7,5,6,0,9,13,8,2] [14] [] t204068 = true := by
  decide +kernel
def t204067 : CertTree := (.conflictDup 4 7 8 11)
theorem t204067_ok : checkTreeNode 12 85 15 [1,3,0,7,5,6,13,9,14,8,2] [] [] t204067 = true := by
  decide +kernel
def t204066 : CertTree := (.conflictDup 1 4 4 7)
theorem t204066_ok : checkTreeNode 12 85 15 [1,3,14,7,5,6,13,9,0,8,2] [] [] t204066 = true := by
  decide +kernel
def t204065 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204065_ok : checkTreeNode 12 85 15 [1,3,0,7,5,6,13,9,0,8,2] [14] [] t204065 = true := by
  decide +kernel
def t204064 : CertTree := (.conflictDup 6 8 8 11)
theorem t204064_ok : checkTreeNode 12 85 15 [1,3,0,7,5,6,9,14,13,8,2] [] [] t204064 = true := by
  decide +kernel
def t204063 : CertTree := (.conflictDup 2 4 8 10)
theorem t204063_ok : checkTreeNode 12 85 15 [1,3,14,7,5,6,9,0,13,8,2] [] [] t204063 = true := by
  decide +kernel
def t204062 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204062_ok : checkTreeNode 12 85 15 [1,3,0,7,5,6,9,0,13,8,2] [14] [] t204062 = true := by
  decide +kernel
def t204061 : CertTree := (.conflictDup 6 8 8 10)
theorem t204061_ok : checkTreeNode 12 85 15 [1,3,0,7,5,6,9,13,14,8,2] [] [] t204061 = true := by
  decide +kernel
def t204060 : CertTree := (.conflictDup 0 3 3 6)
theorem t204060_ok : checkTreeNode 12 85 15 [1,3,14,7,5,6,9,13,0,8,2] [] [] t204060 = true := by
  decide +kernel
def t204059 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204059_ok : checkTreeNode 12 85 15 [1,3,0,7,5,6,9,13,0,8,2] [14] [] t204059 = true := by
  decide +kernel
def t192500 : CertTree := (.conflictDup 3 6 7 10)
theorem t192500_ok : checkTreeNode 12 85 14 [1,3,0,13,5,6,12,9,7,8,2] [] [] t192500 = true := by
  decide +kernel
def t192499 : CertTree := (.conflictDup 0 3 8 11)
theorem t192499_ok : checkTreeNode 12 85 14 [1,3,13,0,5,6,12,9,7,8,2] [] [] t192499 = true := by
  decide +kernel
def t192498 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t192498_ok : checkTreeNode 12 85 14 [1,3,0,0,5,6,12,9,7,8,2] [13] [] t192498 = true := by
  decide +kernel
def t192497 : CertTree := (.conflictDup 5 7 7 9)
theorem t192497_ok : checkTreeNode 12 85 14 [1,3,0,9,5,6,13,12,7,8,2] [] [] t192497 = true := by
  decide +kernel
def t192496 : CertTree := (.conflictDup 0 3 8 11)
theorem t192496_ok : checkTreeNode 12 85 14 [1,3,13,9,5,6,0,12,7,8,2] [] [] t192496 = true := by
  decide +kernel
def t192495 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192495_ok : checkTreeNode 12 85 14 [1,3,0,9,5,6,0,12,7,8,2] [13] [] t192495 = true := by
  decide +kernel
def t192494 : CertTree := (.conflictDup 3 6 7 9)
theorem t192494_ok : checkTreeNode 12 85 14 [1,3,0,9,5,6,12,13,7,8,2] [] [] t192494 = true := by
  decide +kernel
def t192493 : CertTree := (.conflictDup 0 3 8 11)
theorem t192493_ok : checkTreeNode 12 85 14 [1,3,13,9,5,6,12,0,7,8,2] [] [] t192493 = true := by
  decide +kernel
def t192492 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t192492_ok : checkTreeNode 12 85 14 [1,3,0,9,5,6,12,0,7,8,2] [13] [] t192492 = true := by
  decide +kernel
def t192491 : CertTree := (.conflictDup 5 7 8 11)
theorem t192491_ok : checkTreeNode 12 85 14 [1,3,0,9,5,6,13,8,7,10,2] [] [] t192491 = true := by
  decide +kernel
def t192490 : CertTree := (.conflictDup 0 3 8 10)
theorem t192490_ok : checkTreeNode 12 85 14 [1,3,13,9,5,6,0,8,7,10,2] [] [] t192490 = true := by
  decide +kernel
def t192489 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192489_ok : checkTreeNode 12 85 14 [1,3,0,9,5,6,0,8,7,10,2] [13] [] t192489 = true := by
  decide +kernel
def t192488 : CertTree := (.branch false t204078 [(3,t204079),(9,t204080)])
theorem t192488_ok : checkTreeNode 12 85 14 [1,3,9,0,5,6,10,8,7,0,2] [] [] t192488 = true := by
  dsimp only [t192488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204078_ok,t204079_ok,t204080_ok]
  decide +kernel
def t192487 : CertTree := (.conflictDup 3 6 8 11)
theorem t192487_ok : checkTreeNode 12 85 14 [1,3,0,12,5,6,9,7,13,8,2] [] [] t192487 = true := by
  decide +kernel
def t192486 : CertTree := (.conflictDup 1 3 6 8)
theorem t192486_ok : checkTreeNode 12 85 14 [1,3,13,12,5,6,9,7,0,8,2] [] [] t192486 = true := by
  decide +kernel
def t192485 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192485_ok : checkTreeNode 12 85 14 [1,3,0,12,5,6,9,7,0,8,2] [13] [] t192485 = true := by
  decide +kernel
def t192484 : CertTree := (.conflictDup 4 7 8 11)
theorem t192484_ok : checkTreeNode 12 85 14 [1,3,0,9,5,6,12,7,13,8,2] [] [] t192484 = true := by
  decide +kernel
def t192483 : CertTree := (.conflictDup 1 4 5 8)
theorem t192483_ok : checkTreeNode 12 85 14 [1,3,13,9,5,6,12,7,0,8,2] [] [] t192483 = true := by
  decide +kernel
def t192482 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192482_ok : checkTreeNode 12 85 14 [1,3,0,9,5,6,12,7,0,8,2] [13] [] t192482 = true := by
  decide +kernel
def t192481 : CertTree := (.branch false t204075 [(2,t204076),(8,t204077)])
theorem t192481_ok : checkTreeNode 12 85 14 [1,3,0,12,5,6,7,9,0,8,2] [] [] t192481 = true := by
  dsimp only [t192481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204075_ok,t204076_ok,t204077_ok]
  decide +kernel
def t192480 : CertTree := (.advance 3 5 t204074)
theorem t192480_ok : checkTreeNode 12 85 14 [1,3,0,9,5,6,7,12,0,8,2] [] [] t192480 = true := by
  dsimp only [t192480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204074_ok]
  decide +kernel
def t192479 : CertTree := (.branch false t204071 [(2,t204072),(6,t204073)])
theorem t192479_ok : checkTreeNode 12 85 14 [1,3,0,7,5,6,0,13,9,8,2] [] [] t192479 = true := by
  dsimp only [t192479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204071_ok,t204072_ok,t204073_ok]
  decide +kernel
def t192478 : CertTree := (.conflictDup 5 7 8 11)
theorem t192478_ok : checkTreeNode 12 85 14 [1,3,0,7,5,6,13,0,9,8,2] [] [] t192478 = true := by
  decide +kernel
def t192477 : CertTree := (.conflictDup 0 3 8 10)
theorem t192477_ok : checkTreeNode 12 85 14 [1,3,13,7,5,6,0,0,9,8,2] [] [] t192477 = true := by
  decide +kernel
def t192476 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t192476_ok : checkTreeNode 12 85 14 [1,3,0,7,5,6,0,0,9,8,2] [13] [] t192476 = true := by
  decide +kernel
def t192475 : CertTree := (.branch false t204068 [(2,t204069),(6,t204070)])
theorem t192475_ok : checkTreeNode 12 85 14 [1,3,0,7,5,6,0,9,13,8,2] [] [] t192475 = true := by
  dsimp only [t192475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204068_ok,t204069_ok,t204070_ok]
  decide +kernel
def t192474 : CertTree := (.branch false t204065 [(2,t204066),(8,t204067)])
theorem t192474_ok : checkTreeNode 12 85 14 [1,3,0,7,5,6,13,9,0,8,2] [] [] t192474 = true := by
  dsimp only [t192474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204065_ok,t204066_ok,t204067_ok]
  decide +kernel
def t192473 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t192473_ok : checkTreeNode 12 85 14 [1,3,13,7,5,6,0,9,0,8,2] [] [] t192473 = true := by
  decide +kernel
def t192472 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192472_ok : checkTreeNode 12 85 14 [1,3,0,7,5,6,0,9,0,8,2] [13] [] t192472 = true := by
  decide +kernel
def t192471 : CertTree := (.branch false t204062 [(2,t204063),(7,t204064)])
theorem t192471_ok : checkTreeNode 12 85 14 [1,3,0,7,5,6,9,0,13,8,2] [] [] t192471 = true := by
  dsimp only [t192471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204062_ok,t204063_ok,t204064_ok]
  decide +kernel
def t192470 : CertTree := (.branch false t204059 [(2,t204060),(8,t204061)])
theorem t192470_ok : checkTreeNode 12 85 14 [1,3,0,7,5,6,9,13,0,8,2] [] [] t192470 = true := by
  dsimp only [t192470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204059_ok,t204060_ok,t204061_ok]
  decide +kernel
def t192469 : CertTree := (.conflictDup 2 4 4 7)
theorem t192469_ok : checkTreeNode 12 85 14 [1,3,13,7,5,6,9,0,0,8,2] [] [] t192469 = true := by
  decide +kernel
def t192468 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t192468_ok : checkTreeNode 12 85 14 [1,3,0,7,5,6,9,0,0,8,2] [13] [] t192468 = true := by
  decide +kernel
def t168929 : CertTree := (.branch false t192498 [(2,t192499),(3,t192500)])
theorem t168929_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,12,9,7,8,2] [] [] t168929 = true := by
  dsimp only [t168929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192498_ok,t192499_ok,t192500_ok]
  decide +kernel
def t168928 : CertTree := (.conflictDup 3 5 8 11)
theorem t168928_ok : checkTreeNode 12 85 13 [1,3,0,12,5,6,0,9,7,8,2] [] [] t168928 = true := by
  decide +kernel
def t168927 : CertTree := (.conflictDup 1 3 8 10)
theorem t168927_ok : checkTreeNode 12 85 13 [1,3,12,0,5,6,0,9,7,8,2] [] [] t168927 = true := by
  decide +kernel
def t168926 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t168926_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,0,9,7,8,2] [12] [] t168926 = true := by
  decide +kernel
def t168925 : CertTree := (.branch false t192495 [(2,t192496),(6,t192497)])
theorem t168925_ok : checkTreeNode 12 85 13 [1,3,0,9,5,6,0,12,7,8,2] [] [] t168925 = true := by
  dsimp only [t168925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192495_ok,t192496_ok,t192497_ok]
  decide +kernel
def t168924 : CertTree := (.branch false t192492 [(2,t192493),(7,t192494)])
theorem t168924_ok : checkTreeNode 12 85 13 [1,3,0,9,5,6,12,0,7,8,2] [] [] t168924 = true := by
  dsimp only [t168924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192492_ok,t192493_ok,t192494_ok]
  decide +kernel
def t168923 : CertTree := (.conflictDup 1 3 8 10)
theorem t168923_ok : checkTreeNode 12 85 13 [1,3,12,9,5,6,0,0,7,8,2] [] [] t168923 = true := by
  decide +kernel
def t168922 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t168922_ok : checkTreeNode 12 85 13 [1,3,0,9,5,6,0,0,7,8,2] [12] [] t168922 = true := by
  decide +kernel
def t168921 : CertTree := (.branch false t192489 [(2,t192490),(6,t192491)])
theorem t168921_ok : checkTreeNode 12 85 13 [1,3,0,9,5,6,0,8,7,10,2] [] [] t168921 = true := by
  dsimp only [t168921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192489_ok,t192490_ok,t192491_ok]
  decide +kernel
def t168920 : CertTree := (.advance 0 3 t192488)
theorem t168920_ok : checkTreeNode 12 85 13 [1,3,9,0,5,6,10,8,7,0,2] [] [] t168920 = true := by
  dsimp only [t168920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192488_ok]
  decide +kernel
def t168919 : CertTree := (.conflictDup 6 8 8 11)
theorem t168919_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,12,7,9,8,2] [] [] t168919 = true := by
  decide +kernel
def t168918 : CertTree := (.conflictDup 3 5 8 10)
theorem t168918_ok : checkTreeNode 12 85 13 [1,3,0,12,5,6,0,7,9,8,2] [] [] t168918 = true := by
  decide +kernel
def t168917 : CertTree := (.conflictDup 0 3 7 9)
theorem t168917_ok : checkTreeNode 12 85 13 [1,3,12,0,5,6,0,7,9,8,2] [] [] t168917 = true := by
  decide +kernel
def t168916 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t168916_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,0,7,9,8,2] [12] [] t168916 = true := by
  decide +kernel
def t168915 : CertTree := (.conflictDup 5 8 8 11)
theorem t168915_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,9,7,12,8,2] [] [] t168915 = true := by
  decide +kernel
def t168914 : CertTree := (.branch false t192485 [(2,t192486),(8,t192487)])
theorem t168914_ok : checkTreeNode 12 85 13 [1,3,0,12,5,6,9,7,0,8,2] [] [] t168914 = true := by
  dsimp only [t168914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192485_ok,t192486_ok,t192487_ok]
  decide +kernel
def t168913 : CertTree := (.conflictDup 0 3 6 8)
theorem t168913_ok : checkTreeNode 12 85 13 [1,3,12,0,5,6,9,7,0,8,2] [] [] t168913 = true := by
  decide +kernel
def t168912 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t168912_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,9,7,0,8,2] [12] [] t168912 = true := by
  decide +kernel
def t168911 : CertTree := (.conflictDup 3 6 8 10)
theorem t168911_ok : checkTreeNode 12 85 13 [1,3,0,9,5,6,0,7,12,8,2] [] [] t168911 = true := by
  decide +kernel
def t168910 : CertTree := (.branch false t192482 [(2,t192483),(8,t192484)])
theorem t168910_ok : checkTreeNode 12 85 13 [1,3,0,9,5,6,12,7,0,8,2] [] [] t168910 = true := by
  dsimp only [t168910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192482_ok,t192483_ok,t192484_ok]
  decide +kernel
def t168909 : CertTree := (.dual 9 [(1,p 0x5cb4a0992730839439c8)] [])
theorem t168909_ok : checkTreeNode 12 85 13 [1,3,12,9,5,6,0,7,0,8,2] [] [] t168909 = true := by
  decide +kernel
def t168908 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t168908_ok : checkTreeNode 12 85 13 [1,3,0,9,5,6,0,7,0,8,2] [12] [] t168908 = true := by
  decide +kernel
def t168907 : CertTree := (.conflictDup 6 8 8 11)
theorem t168907_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,7,12,9,8,2] [] [] t168907 = true := by
  decide +kernel
def t168906 : CertTree := (.conflictDup 3 5 8 10)
theorem t168906_ok : checkTreeNode 12 85 13 [1,3,0,12,5,6,7,0,9,8,2] [] [] t168906 = true := by
  decide +kernel
def t168905 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t168905_ok : checkTreeNode 12 85 13 [1,3,12,0,5,6,7,0,9,8,2] [] [] t168905 = true := by
  decide +kernel
def t168904 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t168904_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,7,0,9,8,2] [12] [] t168904 = true := by
  decide +kernel
def t168903 : CertTree := (.conflictDup 5 8 8 11)
theorem t168903_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,7,9,12,8,2] [] [] t168903 = true := by
  decide +kernel
def t168902 : CertTree := (.advance 5 7 t192481)
theorem t168902_ok : checkTreeNode 12 85 13 [1,3,0,12,5,6,7,9,0,8,2] [] [] t168902 = true := by
  dsimp only [t168902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192481_ok]
  decide +kernel
def t168901 : CertTree := (.conflictDup 0 3 6 8)
theorem t168901_ok : checkTreeNode 12 85 13 [1,3,12,0,5,6,7,9,0,8,2] [] [] t168901 = true := by
  decide +kernel
def t168900 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t168900_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,7,9,0,8,2] [12] [] t168900 = true := by
  decide +kernel
def t168899 : CertTree := (.conflictDup 3 6 8 10)
theorem t168899_ok : checkTreeNode 12 85 13 [1,3,0,9,5,6,7,0,12,8,2] [] [] t168899 = true := by
  decide +kernel
def t168898 : CertTree := (.advance 5 7 t192480)
theorem t168898_ok : checkTreeNode 12 85 13 [1,3,0,9,5,6,7,12,0,8,2] [] [] t168898 = true := by
  dsimp only [t168898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192480_ok]
  decide +kernel
def t168897 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t168897_ok : checkTreeNode 12 85 13 [1,3,12,9,5,6,7,0,0,8,2] [] [] t168897 = true := by
  decide +kernel
def t168896 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t168896_ok : checkTreeNode 12 85 13 [1,3,0,9,5,6,7,0,0,8,2] [12] [] t168896 = true := by
  decide +kernel
def t168895 : CertTree := (.branch false t192476 [(2,t192477),(6,t192478),(7,t192479)])
theorem t168895_ok : checkTreeNode 12 85 13 [1,3,0,7,5,6,0,0,9,8,2] [] [] t168895 = true := by
  dsimp only [t168895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192476_ok,t192477_ok,t192478_ok,t192479_ok]
  decide +kernel
def t168894 : CertTree := (.branch false t192472 [(2,t192473),(6,t192474),(8,t192475)])
theorem t168894_ok : checkTreeNode 12 85 13 [1,3,0,7,5,6,0,9,0,8,2] [] [] t168894 = true := by
  dsimp only [t168894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192472_ok,t192473_ok,t192474_ok,t192475_ok]
  decide +kernel
def t168893 : CertTree := (.branch false t192468 [(2,t192469),(7,t192470),(8,t192471)])
theorem t168893_ok : checkTreeNode 12 85 13 [1,3,0,7,5,6,9,0,0,8,2] [] [] t168893 = true := by
  dsimp only [t168893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192468_ok,t192469_ok,t192470_ok,t192471_ok]
  decide +kernel
def t133495 : CertTree := (.branch false t168926 [(2,t168927),(3,t168928),(6,t168929)])
theorem t133495_ok : checkTreeNode 12 85 12 [1,3,0,0,5,6,0,9,7,8,2] [] [] t133495 = true := by
  dsimp only [t133495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168926_ok,t168927_ok,t168928_ok,t168929_ok]
  decide +kernel
def t133494 : CertTree := (.branch false t168922 [(2,t168923),(6,t168924),(7,t168925)])
theorem t133494_ok : checkTreeNode 12 85 12 [1,3,0,9,5,6,0,0,7,8,2] [] [] t133494 = true := by
  dsimp only [t133494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168922_ok,t168923_ok,t168924_ok,t168925_ok]
  decide +kernel
def t133493 : CertTree := (.advance 9 11 t168921)
theorem t133493_ok : checkTreeNode 12 85 12 [1,3,0,9,5,6,0,8,7,10,2] [] [] t133493 = true := by
  dsimp only [t133493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168921_ok]
  decide +kernel
def t133492 : CertTree := (.advance 1 3 t168920)
theorem t133492_ok : checkTreeNode 12 85 12 [1,3,9,0,5,6,10,8,7,0,2] [] [] t133492 = true := by
  dsimp only [t133492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168920_ok]
  decide +kernel
def t133491 : CertTree := (.branch false t168916 [(2,t168917),(3,t168918),(6,t168919)])
theorem t133491_ok : checkTreeNode 12 85 12 [1,3,0,0,5,6,0,7,9,8,2] [] [] t133491 = true := by
  dsimp only [t133491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168916_ok,t168917_ok,t168918_ok,t168919_ok]
  decide +kernel
def t133490 : CertTree := (.branch false t168912 [(2,t168913),(3,t168914),(8,t168915)])
theorem t133490_ok : checkTreeNode 12 85 12 [1,3,0,0,5,6,9,7,0,8,2] [] [] t133490 = true := by
  dsimp only [t133490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168912_ok,t168913_ok,t168914_ok,t168915_ok]
  decide +kernel
def t133489 : CertTree := (.branch false t168908 [(2,t168909),(6,t168910),(8,t168911)])
theorem t133489_ok : checkTreeNode 12 85 12 [1,3,0,9,5,6,0,7,0,8,2] [] [] t133489 = true := by
  dsimp only [t133489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168908_ok,t168909_ok,t168910_ok,t168911_ok]
  decide +kernel
def t133488 : CertTree := (.branch false t168904 [(2,t168905),(3,t168906),(7,t168907)])
theorem t133488_ok : checkTreeNode 12 85 12 [1,3,0,0,5,6,7,0,9,8,2] [] [] t133488 = true := by
  dsimp only [t133488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168904_ok,t168905_ok,t168906_ok,t168907_ok]
  decide +kernel
def t133487 : CertTree := (.branch false t168900 [(2,t168901),(3,t168902),(8,t168903)])
theorem t133487_ok : checkTreeNode 12 85 12 [1,3,0,0,5,6,7,9,0,8,2] [] [] t133487 = true := by
  dsimp only [t133487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168900_ok,t168901_ok,t168902_ok,t168903_ok]
  decide +kernel
def t133486 : CertTree := (.branch false t168896 [(2,t168897),(7,t168898),(8,t168899)])
theorem t133486_ok : checkTreeNode 12 85 12 [1,3,0,9,5,6,7,0,0,8,2] [] [] t133486 = true := by
  dsimp only [t133486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168896_ok,t168897_ok,t168898_ok,t168899_ok]
  decide +kernel
def t133485 : CertTree := (.advance 3 5 t168895)
theorem t133485_ok : checkTreeNode 12 85 12 [1,3,0,7,5,6,0,0,9,8,2] [] [] t133485 = true := by
  dsimp only [t133485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168895_ok]
  decide +kernel
def t133484 : CertTree := (.advance 3 5 t168894)
theorem t133484_ok : checkTreeNode 12 85 12 [1,3,0,7,5,6,0,9,0,8,2] [] [] t133484 = true := by
  dsimp only [t133484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168894_ok]
  decide +kernel
def t133483 : CertTree := (.advance 3 5 t168893)
theorem t133483_ok : checkTreeNode 12 85 12 [1,3,0,7,5,6,9,0,0,8,2] [] [] t133483 = true := by
  dsimp only [t133483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168893_ok]
  decide +kernel
def t95123 : CertTree := (.advance 4 6 t133495)
theorem t95123_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,0,9,7,8,2] [] [] t95123 = true := by
  dsimp only [t95123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133495_ok]
  decide +kernel
def t95122 : CertTree := (.advance 4 6 t133494)
theorem t95122_ok : checkTreeNode 12 85 11 [1,3,0,9,5,6,0,0,7,8,2] [] [] t95122 = true := by
  dsimp only [t95122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133494_ok]
  decide +kernel
def t95121 : CertTree := (.advance 4 6 t133493)
theorem t95121_ok : checkTreeNode 12 85 11 [1,3,0,9,5,6,0,8,7,10,2] [] [] t95121 = true := by
  dsimp only [t95121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133493_ok]
  decide +kernel
def t95120 : CertTree := (.dual 12 [(1,p 0x172d4916a40b51c5a8c34618830c2)] [])
theorem t95120_ok : checkTreeNode 12 85 11 [1,3,0,9,5,6,10,8,7,0,2] [] [] t95120 = true := by
  decide +kernel
def t95119 : CertTree := (.conflictDup 0 3 3 5)
theorem t95119_ok : checkTreeNode 12 85 11 [1,3,10,9,5,6,0,8,7,0,2] [] [] t95119 = true := by
  decide +kernel
def t95118 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95118_ok : checkTreeNode 12 85 11 [1,3,0,9,5,6,0,8,7,0,2] [10] [] t95118 = true := by
  decide +kernel
def t95117 : CertTree := (.conflictDup 1 3 9 11)
theorem t95117_ok : checkTreeNode 12 85 11 [1,3,9,0,5,6,0,8,7,10,2] [] [] t95117 = true := by
  decide +kernel
def t95116 : CertTree := (.advance 4 6 t133492)
theorem t95116_ok : checkTreeNode 12 85 11 [1,3,9,0,5,6,10,8,7,0,2] [] [] t95116 = true := by
  dsimp only [t95116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133492_ok]
  decide +kernel
def t95115 : CertTree := (.conflictDup 3 5 7 9)
theorem t95115_ok : checkTreeNode 12 85 11 [1,3,9,10,5,6,0,8,7,0,2] [] [] t95115 = true := by
  decide +kernel
def t95114 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t95114_ok : checkTreeNode 12 85 11 [1,3,9,0,5,6,0,8,7,0,2] [10] [] t95114 = true := by
  decide +kernel
def t95113 : CertTree := (.conflictDup 4 7 8 11)
theorem t95113_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,8,9,7,10,2] [] [] t95113 = true := by
  decide +kernel
def t95112 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t95112_ok : checkTreeNode 12 85 11 [1,3,0,10,5,6,8,9,7,0,2] [] [] t95112 = true := by
  decide +kernel
def t95111 : CertTree := (.conflictDup 0 3 5 7)
theorem t95111_ok : checkTreeNode 12 85 11 [1,3,10,0,5,6,8,9,7,0,2] [] [] t95111 = true := by
  decide +kernel
def t95110 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t95110_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,8,9,7,0,2] [10] [] t95110 = true := by
  decide +kernel
def t95109 : CertTree := (.conflictDup 1 3 9 11)
theorem t95109_ok : checkTreeNode 12 85 11 [1,3,9,0,5,6,8,0,7,10,2] [] [] t95109 = true := by
  decide +kernel
def t95108 : CertTree := (.dual 4999 [(263,p 0x172d4916a40a51c78c41862083102),(1579,p 0xb5282108)] [])
theorem t95108_ok : checkTreeNode 12 85 11 [1,3,9,0,5,6,8,10,7,0,2] [] [] t95108 = true := by
  decide +kernel
def t95107 : CertTree := (.conflictDup 2 4 4 7)
theorem t95107_ok : checkTreeNode 12 85 11 [1,3,9,10,5,6,8,0,7,0,2] [] [] t95107 = true := by
  decide +kernel
def t95106 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t95106_ok : checkTreeNode 12 85 11 [1,3,9,0,5,6,8,0,7,0,2] [10] [] t95106 = true := by
  decide +kernel
def t95105 : CertTree := (.conflictDup 3 6 8 11)
theorem t95105_ok : checkTreeNode 12 85 11 [1,3,0,8,5,6,0,9,7,10,2] [] [] t95105 = true := by
  decide +kernel
def t95104 : CertTree := (.conflictDup 5 7 7 9)
theorem t95104_ok : checkTreeNode 12 85 11 [1,3,0,8,5,6,10,9,7,0,2] [] [] t95104 = true := by
  decide +kernel
def t95103 : CertTree := (.conflictDup 1 3 3 5)
theorem t95103_ok : checkTreeNode 12 85 11 [1,3,10,8,5,6,0,9,7,0,2] [] [] t95103 = true := by
  decide +kernel
def t95102 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95102_ok : checkTreeNode 12 85 11 [1,3,0,8,5,6,0,9,7,0,2] [10] [] t95102 = true := by
  decide +kernel
def t95101 : CertTree := (.conflictDup 3 6 8 11)
theorem t95101_ok : checkTreeNode 12 85 11 [1,3,0,8,5,6,9,0,7,10,2] [] [] t95101 = true := by
  decide +kernel
def t95100 : CertTree := (.conflictDup 3 6 6 8)
theorem t95100_ok : checkTreeNode 12 85 11 [1,3,0,8,5,6,9,10,7,0,2] [] [] t95100 = true := by
  decide +kernel
def t95099 : CertTree := (.conflictDup 1 3 3 5)
theorem t95099_ok : checkTreeNode 12 85 11 [1,3,10,8,5,6,9,0,7,0,2] [] [] t95099 = true := by
  decide +kernel
def t95098 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95098_ok : checkTreeNode 12 85 11 [1,3,0,8,5,6,9,0,7,0,2] [10] [] t95098 = true := by
  decide +kernel
def t95097 : CertTree := (.advance 4 6 t133491)
theorem t95097_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,0,7,9,8,2] [] [] t95097 = true := by
  dsimp only [t95097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133491_ok]
  decide +kernel
def t95096 : CertTree := (.advance 4 6 t133490)
theorem t95096_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,9,7,0,8,2] [] [] t95096 = true := by
  dsimp only [t95096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133490_ok]
  decide +kernel
def t95095 : CertTree := (.advance 4 6 t133489)
theorem t95095_ok : checkTreeNode 12 85 11 [1,3,0,9,5,6,0,7,0,8,2] [] [] t95095 = true := by
  dsimp only [t95095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133489_ok]
  decide +kernel
def t95094 : CertTree := (.conflictDup 3 6 8 11)
theorem t95094_ok : checkTreeNode 12 85 11 [1,3,0,9,5,6,0,7,8,10,2] [] [] t95094 = true := by
  decide +kernel
def t95093 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t95093_ok : checkTreeNode 12 85 11 [1,3,0,9,5,6,10,7,8,0,2] [] [] t95093 = true := by
  decide +kernel
def t95092 : CertTree := (.conflictDup 0 3 3 5)
theorem t95092_ok : checkTreeNode 12 85 11 [1,3,10,9,5,6,0,7,8,0,2] [] [] t95092 = true := by
  decide +kernel
def t95091 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95091_ok : checkTreeNode 12 85 11 [1,3,0,9,5,6,0,7,8,0,2] [10] [] t95091 = true := by
  decide +kernel
def t95090 : CertTree := (.conflictDup 1 3 9 11)
theorem t95090_ok : checkTreeNode 12 85 11 [1,3,9,0,5,6,0,7,8,10,2] [] [] t95090 = true := by
  decide +kernel
def t95089 : CertTree := (.dual 4999 [(263,p 0x172d4916a40a51c78c41862083102),(1579,p 0xb5282108)] [])
theorem t95089_ok : checkTreeNode 12 85 11 [1,3,9,0,5,6,10,7,8,0,2] [] [] t95089 = true := by
  decide +kernel
def t95088 : CertTree := (.conflictDup 3 5 7 9)
theorem t95088_ok : checkTreeNode 12 85 11 [1,3,9,10,5,6,0,7,8,0,2] [] [] t95088 = true := by
  decide +kernel
def t95087 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t95087_ok : checkTreeNode 12 85 11 [1,3,9,0,5,6,0,7,8,0,2] [10] [] t95087 = true := by
  decide +kernel
def t95086 : CertTree := (.conflictDup 5 8 8 11)
theorem t95086_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,8,7,9,10,2] [] [] t95086 = true := by
  decide +kernel
def t95085 : CertTree := (.conflictDup 3 5 6 8)
theorem t95085_ok : checkTreeNode 12 85 11 [1,3,0,10,5,6,8,7,9,0,2] [] [] t95085 = true := by
  decide +kernel
def t95084 : CertTree := (.conflictDup 0 3 5 7)
theorem t95084_ok : checkTreeNode 12 85 11 [1,3,10,0,5,6,8,7,9,0,2] [] [] t95084 = true := by
  decide +kernel
def t95083 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t95083_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,8,7,9,0,2] [10] [] t95083 = true := by
  decide +kernel
def t95082 : CertTree := (.conflictDup 3 6 8 10)
theorem t95082_ok : checkTreeNode 12 85 11 [1,3,0,8,5,6,0,7,9,10,2] [] [] t95082 = true := by
  decide +kernel
def t95081 : CertTree := (.conflictDup 5 7 7 9)
theorem t95081_ok : checkTreeNode 12 85 11 [1,3,0,8,5,6,10,7,9,0,2] [] [] t95081 = true := by
  decide +kernel
def t95080 : CertTree := (.conflictDup 1 3 3 5)
theorem t95080_ok : checkTreeNode 12 85 11 [1,3,10,8,5,6,0,7,9,0,2] [] [] t95080 = true := by
  decide +kernel
def t95079 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95079_ok : checkTreeNode 12 85 11 [1,3,0,8,5,6,0,7,9,0,2] [10] [] t95079 = true := by
  decide +kernel
def t95078 : CertTree := (.advance 4 6 t133488)
theorem t95078_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,7,0,9,8,2] [] [] t95078 = true := by
  dsimp only [t95078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133488_ok]
  decide +kernel
def t95077 : CertTree := (.advance 4 6 t133487)
theorem t95077_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,7,9,0,8,2] [] [] t95077 = true := by
  dsimp only [t95077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133487_ok]
  decide +kernel
def t95076 : CertTree := (.advance 4 6 t133486)
theorem t95076_ok : checkTreeNode 12 85 11 [1,3,0,9,5,6,7,0,0,8,2] [] [] t95076 = true := by
  dsimp only [t95076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133486_ok]
  decide +kernel
def t95075 : CertTree := (.conflictDup 4 7 8 10)
theorem t95075_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,7,9,8,10,2] [] [] t95075 = true := by
  decide +kernel
def t95074 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t95074_ok : checkTreeNode 12 85 11 [1,3,0,10,5,6,7,9,8,0,2] [] [] t95074 = true := by
  decide +kernel
def t95073 : CertTree := (.conflictDup 1 3 5 7)
theorem t95073_ok : checkTreeNode 12 85 11 [1,3,10,0,5,6,7,9,8,0,2] [] [] t95073 = true := by
  decide +kernel
def t95072 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t95072_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,7,9,8,0,2] [10] [] t95072 = true := by
  decide +kernel
def t95071 : CertTree := (.conflictDup 3 6 8 11)
theorem t95071_ok : checkTreeNode 12 85 11 [1,3,0,9,5,6,7,0,8,10,2] [] [] t95071 = true := by
  decide +kernel
def t95070 : CertTree := (.conflictDup 4 7 7 9)
theorem t95070_ok : checkTreeNode 12 85 11 [1,3,0,9,5,6,7,10,8,0,2] [] [] t95070 = true := by
  decide +kernel
def t95069 : CertTree := (.conflictDup 1 3 5 7)
theorem t95069_ok : checkTreeNode 12 85 11 [1,3,10,9,5,6,7,0,8,0,2] [] [] t95069 = true := by
  decide +kernel
def t95068 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95068_ok : checkTreeNode 12 85 11 [1,3,0,9,5,6,7,0,8,0,2] [10] [] t95068 = true := by
  decide +kernel
def t95067 : CertTree := (.conflictDup 5 8 8 11)
theorem t95067_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,7,8,9,10,2] [] [] t95067 = true := by
  decide +kernel
def t95066 : CertTree := (.conflictDup 3 5 6 8)
theorem t95066_ok : checkTreeNode 12 85 11 [1,3,0,10,5,6,7,8,9,0,2] [] [] t95066 = true := by
  decide +kernel
def t95065 : CertTree := (.conflictDup 1 3 5 7)
theorem t95065_ok : checkTreeNode 12 85 11 [1,3,10,0,5,6,7,8,9,0,2] [] [] t95065 = true := by
  decide +kernel
def t95064 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t95064_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,7,8,9,0,2] [10] [] t95064 = true := by
  decide +kernel
def t95063 : CertTree := (.advance 4 6 t133485)
theorem t95063_ok : checkTreeNode 12 85 11 [1,3,0,7,5,6,0,0,9,8,2] [] [] t95063 = true := by
  dsimp only [t95063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133485_ok]
  decide +kernel
def t95062 : CertTree := (.advance 4 6 t133484)
theorem t95062_ok : checkTreeNode 12 85 11 [1,3,0,7,5,6,0,9,0,8,2] [] [] t95062 = true := by
  dsimp only [t95062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133484_ok]
  decide +kernel
def t95061 : CertTree := (.advance 4 6 t133483)
theorem t95061_ok : checkTreeNode 12 85 11 [1,3,0,7,5,6,9,0,0,8,2] [] [] t95061 = true := by
  dsimp only [t95061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133483_ok]
  decide +kernel
def t95060 : CertTree := (.conflictDup 3 5 9 11)
theorem t95060_ok : checkTreeNode 12 85 11 [1,3,0,7,5,6,0,9,8,10,2] [] [] t95060 = true := by
  decide +kernel
def t95059 : CertTree := (.dual 12 [(1,p 0x172d4916a40b51c5a8c34618830c2)] [])
theorem t95059_ok : checkTreeNode 12 85 11 [1,3,0,7,5,6,10,9,8,0,2] [] [] t95059 = true := by
  decide +kernel
def t95058 : CertTree := (.conflictDup 2 4 7 9)
theorem t95058_ok : checkTreeNode 12 85 11 [1,3,10,7,5,6,0,9,8,0,2] [] [] t95058 = true := by
  decide +kernel
def t95057 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95057_ok : checkTreeNode 12 85 11 [1,3,0,7,5,6,0,9,8,0,2] [10] [] t95057 = true := by
  decide +kernel
def t95056 : CertTree := (.conflictDup 3 5 9 11)
theorem t95056_ok : checkTreeNode 12 85 11 [1,3,0,7,5,6,9,0,8,10,2] [] [] t95056 = true := by
  decide +kernel
def t95055 : CertTree := (.conflictDup 3 6 7 9)
theorem t95055_ok : checkTreeNode 12 85 11 [1,3,0,7,5,6,9,10,8,0,2] [] [] t95055 = true := by
  decide +kernel
def t95054 : CertTree := (.conflictDup 1 4 4 7)
theorem t95054_ok : checkTreeNode 12 85 11 [1,3,10,7,5,6,9,0,8,0,2] [] [] t95054 = true := by
  decide +kernel
def t95053 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95053_ok : checkTreeNode 12 85 11 [1,3,0,7,5,6,9,0,8,0,2] [10] [] t95053 = true := by
  decide +kernel
def t95052 : CertTree := (.conflictDup 3 5 9 11)
theorem t95052_ok : checkTreeNode 12 85 11 [1,3,0,7,5,6,0,8,9,10,2] [] [] t95052 = true := by
  decide +kernel
def t95051 : CertTree := (.conflictDup 3 6 6 8)
theorem t95051_ok : checkTreeNode 12 85 11 [1,3,0,7,5,6,10,8,9,0,2] [] [] t95051 = true := by
  decide +kernel
def t95050 : CertTree := (.conflictDup 2 4 7 9)
theorem t95050_ok : checkTreeNode 12 85 11 [1,3,10,7,5,6,0,8,9,0,2] [] [] t95050 = true := by
  decide +kernel
def t95049 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95049_ok : checkTreeNode 12 85 11 [1,3,0,7,5,6,0,8,9,0,2] [10] [] t95049 = true := by
  decide +kernel
def t95048 : CertTree := (.conflictDup 3 5 9 11)
theorem t95048_ok : checkTreeNode 12 85 11 [1,3,0,7,5,6,8,0,9,10,2] [] [] t95048 = true := by
  decide +kernel
def t95047 : CertTree := (.conflictDup 4 7 7 9)
theorem t95047_ok : checkTreeNode 12 85 11 [1,3,0,7,5,6,8,10,9,0,2] [] [] t95047 = true := by
  decide +kernel
def t95046 : CertTree := (.conflictDup 0 3 5 7)
theorem t95046_ok : checkTreeNode 12 85 11 [1,3,10,7,5,6,8,0,9,0,2] [] [] t95046 = true := by
  decide +kernel
def t95045 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95045_ok : checkTreeNode 12 85 11 [1,3,0,7,5,6,8,0,9,0,2] [10] [] t95045 = true := by
  decide +kernel
def t58028 : CertTree := (.advance 9 11 t95123)
theorem t58028_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,0,9,7,8,2] [] [] t58028 = true := by
  dsimp only [t58028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95123_ok]
  decide +kernel
def t58027 : CertTree := (.conflictDup 5 7 8 10)
theorem t58027_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,9,0,7,8,2] [] [] t58027 = true := by
  decide +kernel
def t58026 : CertTree := (.advance 9 11 t95122)
theorem t58026_ok : checkTreeNode 12 85 10 [1,3,0,9,5,6,0,0,7,8,2] [] [] t58026 = true := by
  dsimp only [t58026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95122_ok]
  decide +kernel
def t58025 : CertTree := (.dual 4 [(1,p 0x44739c2908),(2,p 0x44739c2108),(1,p 0x2239ce)] [])
theorem t58025_ok : checkTreeNode 12 85 10 [1,3,9,0,5,6,0,0,7,8,2] [] [] t58025 = true := by
  decide +kernel
def t58024 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t58024_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,0,0,7,8,2] [9] [] t58024 = true := by
  decide +kernel
def t58023 : CertTree := (.conflictDup 4 6 9 11)
theorem t58023_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,0,8,7,9,2] [] [] t58023 = true := by
  decide +kernel
def t58022 : CertTree := (.conflictDup 5 7 7 9)
theorem t58022_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,9,8,7,0,2] [] [] t58022 = true := by
  decide +kernel
def t58021 : CertTree := (.branch false t95118 [(2,t95119),(6,t95120),(9,t95121)])
theorem t58021_ok : checkTreeNode 12 85 10 [1,3,0,9,5,6,0,8,7,0,2] [] [] t58021 = true := by
  dsimp only [t58021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95118_ok,t95119_ok,t95120_ok,t95121_ok]
  decide +kernel
def t58020 : CertTree := (.branch false t95114 [(3,t95115),(6,t95116),(9,t95117)])
theorem t58020_ok : checkTreeNode 12 85 10 [1,3,9,0,5,6,0,8,7,0,2] [] [] t58020 = true := by
  dsimp only [t58020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95114_ok,t95115_ok,t95116_ok,t95117_ok]
  decide +kernel
def t58019 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t58019_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,0,8,7,0,2] [9] [] t58019 = true := by
  decide +kernel
def t58018 : CertTree := (.conflictDup 4 6 9 11)
theorem t58018_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,8,0,7,9,2] [] [] t58018 = true := by
  decide +kernel
def t58017 : CertTree := (.branch false t95110 [(2,t95111),(3,t95112),(9,t95113)])
theorem t58017_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,8,9,7,0,2] [] [] t58017 = true := by
  dsimp only [t58017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95110_ok,t95111_ok,t95112_ok,t95113_ok]
  decide +kernel
def t58016 : CertTree := (.conflictDup 3 5 5 7)
theorem t58016_ok : checkTreeNode 12 85 10 [1,3,0,9,5,6,8,0,7,0,2] [] [] t58016 = true := by
  decide +kernel
def t58015 : CertTree := (.branch false t95106 [(3,t95107),(7,t95108),(9,t95109)])
theorem t58015_ok : checkTreeNode 12 85 10 [1,3,9,0,5,6,8,0,7,0,2] [] [] t58015 = true := by
  dsimp only [t58015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95106_ok,t95107_ok,t95108_ok,t95109_ok]
  decide +kernel
def t58014 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t58014_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,8,0,7,0,2] [9] [] t58014 = true := by
  decide +kernel
def t58013 : CertTree := (.conflictDup 4 6 9 11)
theorem t58013_ok : checkTreeNode 12 85 10 [1,3,0,8,5,6,0,0,7,9,2] [] [] t58013 = true := by
  decide +kernel
def t58012 : CertTree := (.branch false t95102 [(2,t95103),(6,t95104),(9,t95105)])
theorem t58012_ok : checkTreeNode 12 85 10 [1,3,0,8,5,6,0,9,7,0,2] [] [] t58012 = true := by
  dsimp only [t58012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95102_ok,t95103_ok,t95104_ok,t95105_ok]
  decide +kernel
def t58011 : CertTree := (.branch false t95098 [(2,t95099),(7,t95100),(9,t95101)])
theorem t58011_ok : checkTreeNode 12 85 10 [1,3,0,8,5,6,9,0,7,0,2] [] [] t58011 = true := by
  dsimp only [t58011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95098_ok,t95099_ok,t95100_ok,t95101_ok]
  decide +kernel
def t58010 : CertTree := (.conflictDup 0 3 3 5)
theorem t58010_ok : checkTreeNode 12 85 10 [1,3,9,8,5,6,0,0,7,0,2] [] [] t58010 = true := by
  decide +kernel
def t58009 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t58009_ok : checkTreeNode 12 85 10 [1,3,0,8,5,6,0,0,7,0,2] [9] [] t58009 = true := by
  decide +kernel
def t58008 : CertTree := (.advance 9 11 t95097)
theorem t58008_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,0,7,9,8,2] [] [] t58008 = true := by
  dsimp only [t58008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95097_ok]
  decide +kernel
def t58007 : CertTree := (.advance 9 11 t95096)
theorem t58007_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,9,7,0,8,2] [] [] t58007 = true := by
  dsimp only [t58007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95096_ok]
  decide +kernel
def t58006 : CertTree := (.advance 9 11 t95095)
theorem t58006_ok : checkTreeNode 12 85 10 [1,3,0,9,5,6,0,7,0,8,2] [] [] t58006 = true := by
  dsimp only [t58006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95095_ok]
  decide +kernel
def t58005 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t58005_ok : checkTreeNode 12 85 10 [1,3,9,0,5,6,0,7,0,8,2] [] [] t58005 = true := by
  decide +kernel
def t58004 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t58004_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,0,7,0,8,2] [9] [] t58004 = true := by
  decide +kernel
def t58003 : CertTree := (.conflictDup 4 6 9 11)
theorem t58003_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,0,7,8,9,2] [] [] t58003 = true := by
  decide +kernel
def t58002 : CertTree := (.conflictDup 5 7 7 9)
theorem t58002_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,9,7,8,0,2] [] [] t58002 = true := by
  decide +kernel
def t58001 : CertTree := (.branch false t95091 [(2,t95092),(6,t95093),(9,t95094)])
theorem t58001_ok : checkTreeNode 12 85 10 [1,3,0,9,5,6,0,7,8,0,2] [] [] t58001 = true := by
  dsimp only [t58001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95091_ok,t95092_ok,t95093_ok,t95094_ok]
  decide +kernel
def t58000 : CertTree := (.branch false t95087 [(3,t95088),(6,t95089),(9,t95090)])
theorem t58000_ok : checkTreeNode 12 85 10 [1,3,9,0,5,6,0,7,8,0,2] [] [] t58000 = true := by
  dsimp only [t58000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95087_ok,t95088_ok,t95089_ok,t95090_ok]
  decide +kernel
def t57999 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t57999_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,0,7,8,0,2] [9] [] t57999 = true := by
  decide +kernel
def t57998 : CertTree := (.conflictDup 4 6 9 11)
theorem t57998_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,8,7,0,9,2] [] [] t57998 = true := by
  decide +kernel
def t57997 : CertTree := (.branch false t95083 [(2,t95084),(3,t95085),(9,t95086)])
theorem t57997_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,8,7,9,0,2] [] [] t57997 = true := by
  dsimp only [t57997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95083_ok,t95084_ok,t95085_ok,t95086_ok]
  decide +kernel
def t57996 : CertTree := (.conflictDup 3 5 5 7)
theorem t57996_ok : checkTreeNode 12 85 10 [1,3,0,9,5,6,8,7,0,0,2] [] [] t57996 = true := by
  decide +kernel
def t57995 : CertTree := (.dual 40 [(2,p 0xbae5a502d2716930949488e41862083102),(7,p 0x174c94a02108),(3,p 0xb5282108)] [])
theorem t57995_ok : checkTreeNode 12 85 10 [1,3,9,0,5,6,8,7,0,0,2] [] [] t57995 = true := by
  decide +kernel
def t57994 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t57994_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,8,7,0,0,2] [9] [] t57994 = true := by
  decide +kernel
def t57993 : CertTree := (.conflictDup 4 6 9 11)
theorem t57993_ok : checkTreeNode 12 85 10 [1,3,0,8,5,6,0,7,0,9,2] [] [] t57993 = true := by
  decide +kernel
def t57992 : CertTree := (.branch false t95079 [(2,t95080),(6,t95081),(9,t95082)])
theorem t57992_ok : checkTreeNode 12 85 10 [1,3,0,8,5,6,0,7,9,0,2] [] [] t57992 = true := by
  dsimp only [t57992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95079_ok,t95080_ok,t95081_ok,t95082_ok]
  decide +kernel
def t57991 : CertTree := (.dual 9997 [(833,p 0x5d72d281693894984a4a34618830c2),(834,p 0x2e4a52)] [])
theorem t57991_ok : checkTreeNode 12 85 10 [1,3,0,8,5,6,9,7,0,0,2] [] [] t57991 = true := by
  decide +kernel
def t57990 : CertTree := (.conflictDup 0 3 3 5)
theorem t57990_ok : checkTreeNode 12 85 10 [1,3,9,8,5,6,0,7,0,0,2] [] [] t57990 = true := by
  decide +kernel
def t57989 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t57989_ok : checkTreeNode 12 85 10 [1,3,0,8,5,6,0,7,0,0,2] [9] [] t57989 = true := by
  decide +kernel
def t57988 : CertTree := (.advance 9 11 t95078)
theorem t57988_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,7,0,9,8,2] [] [] t57988 = true := by
  dsimp only [t57988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95078_ok]
  decide +kernel
def t57987 : CertTree := (.advance 9 11 t95077)
theorem t57987_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,7,9,0,8,2] [] [] t57987 = true := by
  dsimp only [t57987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95077_ok]
  decide +kernel
def t57986 : CertTree := (.advance 9 11 t95076)
theorem t57986_ok : checkTreeNode 12 85 10 [1,3,0,9,5,6,7,0,0,8,2] [] [] t57986 = true := by
  dsimp only [t57986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95076_ok]
  decide +kernel
def t57985 : CertTree := (.conflictDup 0 3 5 7)
theorem t57985_ok : checkTreeNode 12 85 10 [1,3,9,0,5,6,7,0,0,8,2] [] [] t57985 = true := by
  decide +kernel
def t57984 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t57984_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,7,0,0,8,2] [9] [] t57984 = true := by
  decide +kernel
def t57983 : CertTree := (.conflictDup 4 6 9 11)
theorem t57983_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,7,0,8,9,2] [] [] t57983 = true := by
  decide +kernel
def t57982 : CertTree := (.branch false t95072 [(2,t95073),(3,t95074),(9,t95075)])
theorem t57982_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,7,9,8,0,2] [] [] t57982 = true := by
  dsimp only [t57982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95072_ok,t95073_ok,t95074_ok,t95075_ok]
  decide +kernel
def t57981 : CertTree := (.branch false t95068 [(2,t95069),(7,t95070),(9,t95071)])
theorem t57981_ok : checkTreeNode 12 85 10 [1,3,0,9,5,6,7,0,8,0,2] [] [] t57981 = true := by
  dsimp only [t57981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95068_ok,t95069_ok,t95070_ok,t95071_ok]
  decide +kernel
def t57980 : CertTree := (.conflictDup 0 3 5 7)
theorem t57980_ok : checkTreeNode 12 85 10 [1,3,9,0,5,6,7,0,8,0,2] [] [] t57980 = true := by
  decide +kernel
def t57979 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t57979_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,7,0,8,0,2] [9] [] t57979 = true := by
  decide +kernel
def t57978 : CertTree := (.conflictDup 4 6 9 11)
theorem t57978_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,7,8,0,9,2] [] [] t57978 = true := by
  decide +kernel
def t57977 : CertTree := (.branch false t95064 [(2,t95065),(3,t95066),(9,t95067)])
theorem t57977_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,7,8,9,0,2] [] [] t57977 = true := by
  dsimp only [t57977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95064_ok,t95065_ok,t95066_ok,t95067_ok]
  decide +kernel
def t57976 : CertTree := (.dual 9997 [(833,p 0x5d72d281693894984a4a34618830c2),(834,p 0x2e4a52)] [])
theorem t57976_ok : checkTreeNode 12 85 10 [1,3,0,9,5,6,7,8,0,0,2] [] [] t57976 = true := by
  decide +kernel
def t57975 : CertTree := (.conflictDup 0 3 5 7)
theorem t57975_ok : checkTreeNode 12 85 10 [1,3,9,0,5,6,7,8,0,0,2] [] [] t57975 = true := by
  decide +kernel
def t57974 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t57974_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,7,8,0,0,2] [9] [] t57974 = true := by
  decide +kernel
def t57973 : CertTree := (.advance 9 11 t95063)
theorem t57973_ok : checkTreeNode 12 85 10 [1,3,0,7,5,6,0,0,9,8,2] [] [] t57973 = true := by
  dsimp only [t57973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95063_ok]
  decide +kernel
def t57972 : CertTree := (.advance 9 11 t95062)
theorem t57972_ok : checkTreeNode 12 85 10 [1,3,0,7,5,6,0,9,0,8,2] [] [] t57972 = true := by
  dsimp only [t57972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95062_ok]
  decide +kernel
def t57971 : CertTree := (.advance 9 11 t95061)
theorem t57971_ok : checkTreeNode 12 85 10 [1,3,0,7,5,6,9,0,0,8,2] [] [] t57971 = true := by
  dsimp only [t57971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95061_ok]
  decide +kernel
def t57970 : CertTree := (.conflictDup 1 3 3 5)
theorem t57970_ok : checkTreeNode 12 85 10 [1,3,9,7,5,6,0,0,0,8,2] [] [] t57970 = true := by
  decide +kernel
def t57969 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t57969_ok : checkTreeNode 12 85 10 [1,3,0,7,5,6,0,0,0,8,2] [9] [] t57969 = true := by
  decide +kernel
def t57968 : CertTree := (.conflictDup 4 6 9 11)
theorem t57968_ok : checkTreeNode 12 85 10 [1,3,0,7,5,6,0,0,8,9,2] [] [] t57968 = true := by
  decide +kernel
def t57967 : CertTree := (.branch false t95057 [(2,t95058),(6,t95059),(9,t95060)])
theorem t57967_ok : checkTreeNode 12 85 10 [1,3,0,7,5,6,0,9,8,0,2] [] [] t57967 = true := by
  dsimp only [t57967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95057_ok,t95058_ok,t95059_ok,t95060_ok]
  decide +kernel
def t57966 : CertTree := (.branch false t95053 [(2,t95054),(7,t95055),(9,t95056)])
theorem t57966_ok : checkTreeNode 12 85 10 [1,3,0,7,5,6,9,0,8,0,2] [] [] t57966 = true := by
  dsimp only [t57966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95053_ok,t95054_ok,t95055_ok,t95056_ok]
  decide +kernel
def t57965 : CertTree := (.conflictDup 1 3 3 5)
theorem t57965_ok : checkTreeNode 12 85 10 [1,3,9,7,5,6,0,0,8,0,2] [] [] t57965 = true := by
  decide +kernel
def t57964 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t57964_ok : checkTreeNode 12 85 10 [1,3,0,7,5,6,0,0,8,0,2] [9] [] t57964 = true := by
  decide +kernel
def t57963 : CertTree := (.conflictDup 4 6 9 11)
theorem t57963_ok : checkTreeNode 12 85 10 [1,3,0,7,5,6,0,8,0,9,2] [] [] t57963 = true := by
  decide +kernel
def t57962 : CertTree := (.branch false t95049 [(2,t95050),(6,t95051),(9,t95052)])
theorem t57962_ok : checkTreeNode 12 85 10 [1,3,0,7,5,6,0,8,9,0,2] [] [] t57962 = true := by
  dsimp only [t57962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95049_ok,t95050_ok,t95051_ok,t95052_ok]
  decide +kernel
def t57961 : CertTree := (.dual 9997 [(833,p 0x5d72d281693894984a4a34618830c2),(834,p 0x2e4a52)] [])
theorem t57961_ok : checkTreeNode 12 85 10 [1,3,0,7,5,6,9,8,0,0,2] [] [] t57961 = true := by
  decide +kernel
def t57960 : CertTree := (.conflictDup 1 3 3 5)
theorem t57960_ok : checkTreeNode 12 85 10 [1,3,9,7,5,6,0,8,0,0,2] [] [] t57960 = true := by
  decide +kernel
def t57959 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t57959_ok : checkTreeNode 12 85 10 [1,3,0,7,5,6,0,8,0,0,2] [9] [] t57959 = true := by
  decide +kernel
def t57958 : CertTree := (.conflictDup 4 6 9 11)
theorem t57958_ok : checkTreeNode 12 85 10 [1,3,0,7,5,6,8,0,0,9,2] [] [] t57958 = true := by
  decide +kernel
def t57957 : CertTree := (.branch false t95045 [(2,t95046),(7,t95047),(9,t95048)])
theorem t57957_ok : checkTreeNode 12 85 10 [1,3,0,7,5,6,8,0,9,0,2] [] [] t57957 = true := by
  dsimp only [t57957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95045_ok,t95046_ok,t95047_ok,t95048_ok]
  decide +kernel
def t57956 : CertTree := (.dual 9997 [(833,p 0x5d72d281693894984a4a34618830c2),(834,p 0x2e4a52)] [])
theorem t57956_ok : checkTreeNode 12 85 10 [1,3,0,7,5,6,8,9,0,0,2] [] [] t57956 = true := by
  decide +kernel
def t57955 : CertTree := (.conflictDup 1 4 4 7)
theorem t57955_ok : checkTreeNode 12 85 10 [1,3,9,7,5,6,8,0,0,0,2] [] [] t57955 = true := by
  decide +kernel
def t57954 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t57954_ok : checkTreeNode 12 85 10 [1,3,0,7,5,6,8,0,0,0,2] [9] [] t57954 = true := by
  decide +kernel
def t30873 : CertTree := (.branch false t58024 [(2,t58025),(3,t58026),(6,t58027),(7,t58028)])
theorem t30873_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,0,0,7,8,2] [] [] t30873 = true := by
  dsimp only [t30873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58024_ok,t58025_ok,t58026_ok,t58027_ok,t58028_ok]
  decide +kernel
def t30872 : CertTree := (.branch false t58019 [(2,t58020),(3,t58021),(6,t58022),(9,t58023)])
theorem t30872_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,0,8,7,0,2] [] [] t30872 = true := by
  dsimp only [t30872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58019_ok,t58020_ok,t58021_ok,t58022_ok,t58023_ok]
  decide +kernel
def t30871 : CertTree := (.branch false t58014 [(2,t58015),(3,t58016),(7,t58017),(9,t58018)])
theorem t30871_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,8,0,7,0,2] [] [] t30871 = true := by
  dsimp only [t30871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58014_ok,t58015_ok,t58016_ok,t58017_ok,t58018_ok]
  decide +kernel
def t30870 : CertTree := (.branch false t58009 [(2,t58010),(6,t58011),(7,t58012),(9,t58013)])
theorem t30870_ok : checkTreeNode 12 85 9 [1,3,0,8,5,6,0,0,7,0,2] [] [] t30870 = true := by
  dsimp only [t30870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58009_ok,t58010_ok,t58011_ok,t58012_ok,t58013_ok]
  decide +kernel
def t30869 : CertTree := (.conflictDup 1 3 4 6)
theorem t30869_ok : checkTreeNode 12 85 9 [1,3,8,0,5,6,0,0,7,0,2] [] [] t30869 = true := by
  decide +kernel
def t30868 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t30868_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,0,0,7,0,2] [8] [] t30868 = true := by
  decide +kernel
def t30867 : CertTree := (.branch false t58004 [(2,t58005),(3,t58006),(6,t58007),(8,t58008)])
theorem t30867_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,0,7,0,8,2] [] [] t30867 = true := by
  dsimp only [t30867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58004_ok,t58005_ok,t58006_ok,t58007_ok,t58008_ok]
  decide +kernel
def t30866 : CertTree := (.branch false t57999 [(2,t58000),(3,t58001),(6,t58002),(9,t58003)])
theorem t30866_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,0,7,8,0,2] [] [] t30866 = true := by
  dsimp only [t30866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57999_ok,t58000_ok,t58001_ok,t58002_ok,t58003_ok]
  decide +kernel
def t30865 : CertTree := (.branch false t57994 [(2,t57995),(3,t57996),(8,t57997),(9,t57998)])
theorem t30865_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,8,7,0,0,2] [] [] t30865 = true := by
  dsimp only [t30865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57994_ok,t57995_ok,t57996_ok,t57997_ok,t57998_ok]
  decide +kernel
def t30864 : CertTree := (.branch false t57989 [(2,t57990),(6,t57991),(8,t57992),(9,t57993)])
theorem t30864_ok : checkTreeNode 12 85 9 [1,3,0,8,5,6,0,7,0,0,2] [] [] t30864 = true := by
  dsimp only [t30864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57989_ok,t57990_ok,t57991_ok,t57992_ok,t57993_ok]
  decide +kernel
def t30863 : CertTree := (.conflictDup 1 3 4 6)
theorem t30863_ok : checkTreeNode 12 85 9 [1,3,8,0,5,6,0,7,0,0,2] [] [] t30863 = true := by
  decide +kernel
def t30862 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t30862_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,0,7,0,0,2] [8] [] t30862 = true := by
  decide +kernel
def t30861 : CertTree := (.branch false t57984 [(2,t57985),(3,t57986),(7,t57987),(8,t57988)])
theorem t30861_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,7,0,0,8,2] [] [] t30861 = true := by
  dsimp only [t30861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57984_ok,t57985_ok,t57986_ok,t57987_ok,t57988_ok]
  decide +kernel
def t30860 : CertTree := (.branch false t57979 [(2,t57980),(3,t57981),(7,t57982),(9,t57983)])
theorem t30860_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,7,0,8,0,2] [] [] t30860 = true := by
  dsimp only [t30860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57979_ok,t57980_ok,t57981_ok,t57982_ok,t57983_ok]
  decide +kernel
def t30859 : CertTree := (.branch false t57974 [(2,t57975),(3,t57976),(8,t57977),(9,t57978)])
theorem t30859_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,7,8,0,0,2] [] [] t30859 = true := by
  dsimp only [t30859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57974_ok,t57975_ok,t57976_ok,t57977_ok,t57978_ok]
  decide +kernel
def t30858 : CertTree := (.conflictDup 3 5 5 7)
theorem t30858_ok : checkTreeNode 12 85 9 [1,3,0,8,5,6,7,0,0,0,2] [] [] t30858 = true := by
  decide +kernel
def t30857 : CertTree := (.conflictDup 1 3 4 6)
theorem t30857_ok : checkTreeNode 12 85 9 [1,3,8,0,5,6,7,0,0,0,2] [] [] t30857 = true := by
  decide +kernel
def t30856 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t30856_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,7,0,0,0,2] [8] [] t30856 = true := by
  decide +kernel
def t30855 : CertTree := (.branch false t57969 [(2,t57970),(6,t57971),(7,t57972),(8,t57973)])
theorem t30855_ok : checkTreeNode 12 85 9 [1,3,0,7,5,6,0,0,0,8,2] [] [] t30855 = true := by
  dsimp only [t30855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57969_ok,t57970_ok,t57971_ok,t57972_ok,t57973_ok]
  decide +kernel
def t30854 : CertTree := (.branch false t57964 [(2,t57965),(6,t57966),(7,t57967),(9,t57968)])
theorem t30854_ok : checkTreeNode 12 85 9 [1,3,0,7,5,6,0,0,8,0,2] [] [] t30854 = true := by
  dsimp only [t30854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57964_ok,t57965_ok,t57966_ok,t57967_ok,t57968_ok]
  decide +kernel
def t30853 : CertTree := (.branch false t57959 [(2,t57960),(6,t57961),(8,t57962),(9,t57963)])
theorem t30853_ok : checkTreeNode 12 85 9 [1,3,0,7,5,6,0,8,0,0,2] [] [] t30853 = true := by
  dsimp only [t30853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57959_ok,t57960_ok,t57961_ok,t57962_ok,t57963_ok]
  decide +kernel
def t30852 : CertTree := (.branch false t57954 [(2,t57955),(7,t57956),(8,t57957),(9,t57958)])
theorem t30852_ok : checkTreeNode 12 85 9 [1,3,0,7,5,6,8,0,0,0,2] [] [] t30852 = true := by
  dsimp only [t30852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57954_ok,t57955_ok,t57956_ok,t57957_ok,t57958_ok]
  decide +kernel
def t30851 : CertTree := (.conflictDup 1 3 4 6)
theorem t30851_ok : checkTreeNode 12 85 9 [1,3,8,7,5,6,0,0,0,0,2] [] [] t30851 = true := by
  decide +kernel
def t30850 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t30850_ok : checkTreeNode 12 85 9 [1,3,0,7,5,6,0,0,0,0,2] [8] [] t30850 = true := by
  decide +kernel
def t15496 : CertTree := (.branch false t30868 [(2,t30869),(3,t30870),(6,t30871),(7,t30872),(9,t30873)])
theorem t15496_ok : checkTreeNode 12 85 8 [1,3,0,0,5,6,0,0,7,0,2] [] [] t15496 = true := by
  dsimp only [t15496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30868_ok,t30869_ok,t30870_ok,t30871_ok,t30872_ok,t30873_ok]
  decide +kernel
def t15495 : CertTree := (.branch false t30862 [(2,t30863),(3,t30864),(6,t30865),(8,t30866),(9,t30867)])
theorem t15495_ok : checkTreeNode 12 85 8 [1,3,0,0,5,6,0,7,0,0,2] [] [] t15495 = true := by
  dsimp only [t15495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30862_ok,t30863_ok,t30864_ok,t30865_ok,t30866_ok,t30867_ok]
  decide +kernel
def t15494 : CertTree := (.branch false t30856 [(2,t30857),(3,t30858),(7,t30859),(8,t30860),(9,t30861)])
theorem t15494_ok : checkTreeNode 12 85 8 [1,3,0,0,5,6,7,0,0,0,2] [] [] t15494 = true := by
  dsimp only [t15494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30856_ok,t30857_ok,t30858_ok,t30859_ok,t30860_ok,t30861_ok]
  decide +kernel
def t15493 : CertTree := (.branch false t30850 [(2,t30851),(6,t30852),(7,t30853),(8,t30854),(9,t30855)])
theorem t15493_ok : checkTreeNode 12 85 8 [1,3,0,7,5,6,0,0,0,0,2] [] [] t15493 = true := by
  dsimp only [t15493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30850_ok,t30851_ok,t30852_ok,t30853_ok,t30854_ok,t30855_ok]
  decide +kernel
end Pure12L85
