import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209447 : CertTree := (.conflictDup 1 4 7 10)
theorem t209447_ok : checkTreeNode 12 85 16 [1,10,8,6,0,3,9,4,15,5,2] [] [] t209447 = true := by
  decide +kernel
def t209446 : CertTree := (.conflictDup 1 3 4 6)
theorem t209446_ok : checkTreeNode 12 85 16 [1,10,8,6,15,3,9,4,0,5,2] [] [] t209446 = true := by
  decide +kernel
def t209445 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t209445_ok : checkTreeNode 12 85 16 [1,10,8,6,0,3,9,4,0,5,2] [15] [] t209445 = true := by
  decide +kernel
def t205544 : CertTree := (.branch false t209445 [(4,t209446),(8,t209447)])
theorem t205544_ok : checkTreeNode 12 85 15 [1,10,8,6,0,3,9,4,0,5,2] [] [] t205544 = true := by
  dsimp only [t205544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209445_ok,t209446_ok,t209447_ok]
  decide +kernel
def t195311 : CertTree := (.advance 2 4 t205544)
theorem t195311_ok : checkTreeNode 12 85 14 [1,10,8,6,0,3,9,4,0,5,2] [] [] t195311 = true := by
  dsimp only [t195311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205544_ok]
  decide +kernel
def t174401 : CertTree := (.conflictDup 3 6 8 10)
theorem t174401_ok : checkTreeNode 12 85 13 [1,10,0,8,6,3,0,4,12,5,2] [] [] t174401 = true := by
  decide +kernel
def t174400 : CertTree := (.dual 14 [(1,p 0x172d2816938b498524a3c618830c2)] [])
theorem t174400_ok : checkTreeNode 12 85 13 [1,10,0,8,6,3,12,4,0,5,2] [] [] t174400 = true := by
  decide +kernel
def t174399 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t174399_ok : checkTreeNode 12 85 13 [1,10,12,8,6,3,0,4,0,5,2] [] [] t174399 = true := by
  decide +kernel
def t174398 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t174398_ok : checkTreeNode 12 85 13 [1,10,0,8,6,3,0,4,0,5,2] [12] [] t174398 = true := by
  decide +kernel
def t174397 : CertTree := (.conflictDup 0 3 8 11)
theorem t174397_ok : checkTreeNode 12 85 13 [1,10,8,0,6,3,0,4,12,5,2] [] [] t174397 = true := by
  decide +kernel
def t174396 : CertTree := (.conflictDup 0 3 5 8)
theorem t174396_ok : checkTreeNode 12 85 13 [1,10,8,0,6,3,12,4,0,5,2] [] [] t174396 = true := by
  decide +kernel
def t174395 : CertTree := (.conflictDup 1 3 3 5)
theorem t174395_ok : checkTreeNode 12 85 13 [1,10,8,12,6,3,0,4,0,5,2] [] [] t174395 = true := by
  decide +kernel
def t174394 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174394_ok : checkTreeNode 12 85 13 [1,10,8,0,6,3,0,4,0,5,2] [12] [] t174394 = true := by
  decide +kernel
def t174393 : CertTree := (.conflictDup 3 6 8 10)
theorem t174393_ok : checkTreeNode 12 85 13 [1,9,0,6,8,3,0,4,12,5,2] [] [] t174393 = true := by
  decide +kernel
def t174392 : CertTree := (.dual 14 [(1,p 0x172d2816938b498524a3c618830c2)] [])
theorem t174392_ok : checkTreeNode 12 85 13 [1,9,0,6,8,3,12,4,0,5,2] [] [] t174392 = true := by
  decide +kernel
def t174391 : CertTree := (.dual 20 [(1,p 0x5cb4a0992730839441c8),(2,p 0x2e5a5044839839ca)] [])
theorem t174391_ok : checkTreeNode 12 85 13 [1,9,12,6,8,3,0,4,0,5,2] [] [] t174391 = true := by
  decide +kernel
def t174390 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t174390_ok : checkTreeNode 12 85 13 [1,9,0,6,8,3,0,4,0,5,2] [12] [] t174390 = true := by
  decide +kernel
def t174389 : CertTree := (.advance 6 8 t195311)
theorem t174389_ok : checkTreeNode 12 85 13 [1,10,8,6,0,3,9,4,0,5,2] [] [] t174389 = true := by
  dsimp only [t174389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195311_ok]
  decide +kernel
def t174388 : CertTree := (.conflictDup 0 3 8 11)
theorem t174388_ok : checkTreeNode 12 85 13 [1,8,10,6,11,3,0,4,12,5,2] [] [] t174388 = true := by
  decide +kernel
def t174387 : CertTree := (.conflictDup 2 4 6 8)
theorem t174387_ok : checkTreeNode 12 85 13 [1,8,10,6,11,3,12,4,0,5,2] [] [] t174387 = true := by
  decide +kernel
def t174386 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t174386_ok : checkTreeNode 12 85 13 [1,8,10,6,11,3,0,4,0,5,2] [12] [] t174386 = true := by
  decide +kernel
def t174385 : CertTree := (.conflictDup 0 3 7 9)
theorem t174385_ok : checkTreeNode 12 85 13 [1,9,6,0,8,3,0,4,12,5,2] [] [] t174385 = true := by
  decide +kernel
def t174384 : CertTree := (.conflictDup 0 3 6 8)
theorem t174384_ok : checkTreeNode 12 85 13 [1,9,6,0,8,3,12,4,0,5,2] [] [] t174384 = true := by
  decide +kernel
def t174383 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t174383_ok : checkTreeNode 12 85 13 [1,9,6,12,8,3,0,4,0,5,2] [] [] t174383 = true := by
  decide +kernel
def t174382 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174382_ok : checkTreeNode 12 85 13 [1,9,6,0,8,3,0,4,0,5,2] [12] [] t174382 = true := by
  decide +kernel
def t174381 : CertTree := (.conflictDup 2 4 8 10)
theorem t174381_ok : checkTreeNode 12 85 13 [1,8,6,11,10,3,0,4,12,5,2] [] [] t174381 = true := by
  decide +kernel
def t174380 : CertTree := (.conflictDup 0 3 5 7)
theorem t174380_ok : checkTreeNode 12 85 13 [1,8,6,11,10,3,12,4,0,5,2] [] [] t174380 = true := by
  decide +kernel
def t174379 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t174379_ok : checkTreeNode 12 85 13 [1,8,6,11,10,3,0,4,0,5,2] [12] [] t174379 = true := by
  decide +kernel
def t140504 : CertTree := (.branch false t174398 [(2,t174399),(6,t174400),(8,t174401)])
theorem t140504_ok : checkTreeNode 12 85 12 [1,10,0,8,6,3,0,4,0,5,2] [] [] t140504 = true := by
  dsimp only [t140504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174398_ok,t174399_ok,t174400_ok,t174401_ok]
  decide +kernel
def t140503 : CertTree := (.branch false t174394 [(3,t174395),(6,t174396),(8,t174397)])
theorem t140503_ok : checkTreeNode 12 85 12 [1,10,8,0,6,3,0,4,0,5,2] [] [] t140503 = true := by
  dsimp only [t140503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174394_ok,t174395_ok,t174396_ok,t174397_ok]
  decide +kernel
def t140502 : CertTree := (.branch false t174390 [(2,t174391),(6,t174392),(8,t174393)])
theorem t140502_ok : checkTreeNode 12 85 12 [1,9,0,6,8,3,0,4,0,5,2] [] [] t140502 = true := by
  dsimp only [t140502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174390_ok,t174391_ok,t174392_ok,t174393_ok]
  decide +kernel
def t140501 : CertTree := (.advance 5 7 t174389)
theorem t140501_ok : checkTreeNode 12 85 12 [1,10,8,6,0,3,9,4,0,5,2] [] [] t140501 = true := by
  dsimp only [t140501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174389_ok]
  decide +kernel
def t140500 : CertTree := (.conflictDup 0 3 8 11)
theorem t140500_ok : checkTreeNode 12 85 12 [1,9,8,6,0,3,0,4,11,5,2] [] [] t140500 = true := by
  decide +kernel
def t140499 : CertTree := (.conflictDup 0 3 5 8)
theorem t140499_ok : checkTreeNode 12 85 12 [1,9,8,6,0,3,11,4,0,5,2] [] [] t140499 = true := by
  decide +kernel
def t140498 : CertTree := (.conflictDup 2 4 4 6)
theorem t140498_ok : checkTreeNode 12 85 12 [1,9,8,6,11,3,0,4,0,5,2] [] [] t140498 = true := by
  decide +kernel
def t140497 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140497_ok : checkTreeNode 12 85 12 [1,9,8,6,0,3,0,4,0,5,2] [11] [] t140497 = true := by
  decide +kernel
def t140496 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t140496_ok : checkTreeNode 12 85 12 [1,8,0,6,0,3,10,4,11,5,2] [] [] t140496 = true := by
  decide +kernel
def t140495 : CertTree := (.conflictDup 4 6 6 8)
theorem t140495_ok : checkTreeNode 12 85 12 [1,8,0,6,11,3,10,4,0,5,2] [] [] t140495 = true := by
  decide +kernel
def t140494 : CertTree := (.conflictDup 2 4 5 8)
theorem t140494_ok : checkTreeNode 12 85 12 [1,8,11,6,0,3,10,4,0,5,2] [] [] t140494 = true := by
  decide +kernel
def t140493 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t140493_ok : checkTreeNode 12 85 12 [1,8,0,6,0,3,10,4,0,5,2] [11] [] t140493 = true := by
  decide +kernel
def t140492 : CertTree := (.conflictDup 3 5 8 10)
theorem t140492_ok : checkTreeNode 12 85 12 [1,8,0,6,10,3,0,4,11,5,2] [] [] t140492 = true := by
  decide +kernel
def t140491 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c618830c2)] [])
theorem t140491_ok : checkTreeNode 12 85 12 [1,8,0,6,10,3,11,4,0,5,2] [] [] t140491 = true := by
  decide +kernel
def t140490 : CertTree := (.conflictDup 1 3 3 6)
theorem t140490_ok : checkTreeNode 12 85 12 [1,8,11,6,10,3,0,4,0,5,2] [] [] t140490 = true := by
  decide +kernel
def t140489 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t140489_ok : checkTreeNode 12 85 12 [1,8,0,6,10,3,0,4,0,5,2] [11] [] t140489 = true := by
  decide +kernel
def t140488 : CertTree := (.conflictDup 1 3 8 11)
theorem t140488_ok : checkTreeNode 12 85 12 [1,8,10,6,0,3,0,4,11,5,2] [] [] t140488 = true := by
  decide +kernel
def t140487 : CertTree := (.conflictDup 1 3 5 8)
theorem t140487_ok : checkTreeNode 12 85 12 [1,8,10,6,0,3,11,4,0,5,2] [] [] t140487 = true := by
  decide +kernel
def t140486 : CertTree := (.branch false t174386 [(6,t174387),(8,t174388)])
theorem t140486_ok : checkTreeNode 12 85 12 [1,8,10,6,11,3,0,4,0,5,2] [] [] t140486 = true := by
  dsimp only [t140486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174386_ok,t174387_ok,t174388_ok]
  decide +kernel
def t140485 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140485_ok : checkTreeNode 12 85 12 [1,8,10,6,0,3,0,4,0,5,2] [11] [] t140485 = true := by
  decide +kernel
def t140484 : CertTree := (.branch false t174382 [(3,t174383),(6,t174384),(8,t174385)])
theorem t140484_ok : checkTreeNode 12 85 12 [1,9,6,0,8,3,0,4,0,5,2] [] [] t140484 = true := by
  dsimp only [t140484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174382_ok,t174383_ok,t174384_ok,t174385_ok]
  decide +kernel
def t140483 : CertTree := (.conflictDup 0 3 8 10)
theorem t140483_ok : checkTreeNode 12 85 12 [1,9,6,8,0,3,0,4,11,5,2] [] [] t140483 = true := by
  decide +kernel
def t140482 : CertTree := (.conflictDup 1 3 6 8)
theorem t140482_ok : checkTreeNode 12 85 12 [1,9,6,8,0,3,11,4,0,5,2] [] [] t140482 = true := by
  decide +kernel
def t140481 : CertTree := (.conflictDup 2 4 4 6)
theorem t140481_ok : checkTreeNode 12 85 12 [1,9,6,8,11,3,0,4,0,5,2] [] [] t140481 = true := by
  decide +kernel
def t140480 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140480_ok : checkTreeNode 12 85 12 [1,9,6,8,0,3,0,4,0,5,2] [11] [] t140480 = true := by
  decide +kernel
def t140479 : CertTree := (.conflictDup 0 3 7 9)
theorem t140479_ok : checkTreeNode 12 85 12 [1,8,6,0,10,3,0,4,11,5,2] [] [] t140479 = true := by
  decide +kernel
def t140478 : CertTree := (.conflictDup 0 3 6 8)
theorem t140478_ok : checkTreeNode 12 85 12 [1,8,6,0,10,3,11,4,0,5,2] [] [] t140478 = true := by
  decide +kernel
def t140477 : CertTree := (.branch false t174379 [(6,t174380),(8,t174381)])
theorem t140477_ok : checkTreeNode 12 85 12 [1,8,6,11,10,3,0,4,0,5,2] [] [] t140477 = true := by
  dsimp only [t140477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174379_ok,t174380_ok,t174381_ok]
  decide +kernel
def t140476 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t140476_ok : checkTreeNode 12 85 12 [1,8,6,0,10,3,0,4,0,5,2] [11] [] t140476 = true := by
  decide +kernel
def t140475 : CertTree := (.conflictDup 2 4 8 10)
theorem t140475_ok : checkTreeNode 12 85 12 [1,8,6,10,0,3,0,4,11,5,2] [] [] t140475 = true := by
  decide +kernel
def t140474 : CertTree := (.conflictDup 0 3 6 8)
theorem t140474_ok : checkTreeNode 12 85 12 [1,8,6,10,0,3,11,4,0,5,2] [] [] t140474 = true := by
  decide +kernel
def t140473 : CertTree := (.conflictDup 1 3 4 6)
theorem t140473_ok : checkTreeNode 12 85 12 [1,8,6,10,11,3,0,4,0,5,2] [] [] t140473 = true := by
  decide +kernel
def t140472 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140472_ok : checkTreeNode 12 85 12 [1,8,6,10,0,3,0,4,0,5,2] [11] [] t140472 = true := by
  decide +kernel
def t101637 : CertTree := (.conflictDup 3 6 8 11)
theorem t101637_ok : checkTreeNode 12 85 11 [1,0,0,8,6,3,0,4,10,5,2] [] [] t101637 = true := by
  decide +kernel
def t101636 : CertTree := (.conflictDup 3 5 6 8)
theorem t101636_ok : checkTreeNode 12 85 11 [1,0,0,8,6,3,10,4,0,5,2] [] [] t101636 = true := by
  decide +kernel
def t101635 : CertTree := (.dual 10002 [(556,p 0x2e5a5044839841ca1ce4162882),(555,p 0x172d282241cc20e5122082),(556,p 0x172d282241cc1ce50e1882)] [])
theorem t101635_ok : checkTreeNode 12 85 11 [1,0,10,8,6,3,0,4,0,5,2] [] [] t101635 = true := by
  decide +kernel
def t101634 : CertTree := (.advance 0 2 t140504)
theorem t101634_ok : checkTreeNode 12 85 11 [1,10,0,8,6,3,0,4,0,5,2] [] [] t101634 = true := by
  dsimp only [t101634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140504_ok]
  decide +kernel
def t101633 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t101633_ok : checkTreeNode 12 85 11 [1,0,0,8,6,3,0,4,0,5,2] [10] [] t101633 = true := by
  decide +kernel
def t101632 : CertTree := (.dual 10001 [(588,p 0x1320e610728d18830e1882),(588,p 0x1120e60e728d18830e1882),(589,p 0x1120e60e728d14830e1882)] [])
theorem t101632_ok : checkTreeNode 12 85 11 [1,0,8,0,6,3,0,4,10,5,2] [] [] t101632 = true := by
  decide +kernel
def t101631 : CertTree := (.dual 10004 [(455,p 0x5cb4a05a4e2d2616929120831a3082),(454,p 0x172d2812938d18830e1882)] [])
theorem t101631_ok : checkTreeNode 12 85 11 [1,0,8,0,6,3,10,4,0,5,2] [] [] t101631 = true := by
  decide +kernel
def t101630 : CertTree := (.dual 10002 [(556,p 0x2e5a5044839841ca1ce4162882),(555,p 0x172d282241cc20e5122082),(556,p 0x172d282241cc1ce50e1882)] [])
theorem t101630_ok : checkTreeNode 12 85 11 [1,0,8,10,6,3,0,4,0,5,2] [] [] t101630 = true := by
  decide +kernel
def t101629 : CertTree := (.advance 0 2 t140503)
theorem t101629_ok : checkTreeNode 12 85 11 [1,10,8,0,6,3,0,4,0,5,2] [] [] t101629 = true := by
  dsimp only [t101629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140503_ok]
  decide +kernel
def t101628 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t101628_ok : checkTreeNode 12 85 11 [1,0,8,0,6,3,0,4,0,5,2] [10] [] t101628 = true := by
  decide +kernel
def t101627 : CertTree := (.advance 4 6 t140502)
theorem t101627_ok : checkTreeNode 12 85 11 [1,9,0,6,8,3,0,4,0,5,2] [] [] t101627 = true := by
  dsimp only [t101627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140502_ok]
  decide +kernel
def t101626 : CertTree := (.conflictDup 2 4 7 9)
theorem t101626_ok : checkTreeNode 12 85 11 [1,0,8,6,0,3,9,4,10,5,2] [] [] t101626 = true := by
  decide +kernel
def t101625 : CertTree := (.conflictDup 4 6 6 8)
theorem t101625_ok : checkTreeNode 12 85 11 [1,0,8,6,10,3,9,4,0,5,2] [] [] t101625 = true := by
  decide +kernel
def t101624 : CertTree := (.advance 0 2 t140501)
theorem t101624_ok : checkTreeNode 12 85 11 [1,10,8,6,0,3,9,4,0,5,2] [] [] t101624 = true := by
  dsimp only [t101624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140501_ok]
  decide +kernel
def t101623 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101623_ok : checkTreeNode 12 85 11 [1,0,8,6,0,3,9,4,0,5,2] [10] [] t101623 = true := by
  decide +kernel
def t101622 : CertTree := (.branch false t140497 [(4,t140498),(6,t140499),(8,t140500)])
theorem t101622_ok : checkTreeNode 12 85 11 [1,9,8,6,0,3,0,4,0,5,2] [] [] t101622 = true := by
  dsimp only [t101622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140497_ok,t140498_ok,t140499_ok,t140500_ok]
  decide +kernel
def t101621 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t101621_ok : checkTreeNode 12 85 11 [1,8,0,6,0,3,0,4,10,5,2] [] [] t101621 = true := by
  decide +kernel
def t101620 : CertTree := (.branch false t140493 [(2,t140494),(4,t140495),(8,t140496)])
theorem t101620_ok : checkTreeNode 12 85 11 [1,8,0,6,0,3,10,4,0,5,2] [] [] t101620 = true := by
  dsimp only [t101620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140493_ok,t140494_ok,t140495_ok,t140496_ok]
  decide +kernel
def t101619 : CertTree := (.branch false t140489 [(2,t140490),(6,t140491),(8,t140492)])
theorem t101619_ok : checkTreeNode 12 85 11 [1,8,0,6,10,3,0,4,0,5,2] [] [] t101619 = true := by
  dsimp only [t101619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140489_ok,t140490_ok,t140491_ok,t140492_ok]
  decide +kernel
def t101618 : CertTree := (.branch false t140485 [(4,t140486),(6,t140487),(8,t140488)])
theorem t101618_ok : checkTreeNode 12 85 11 [1,8,10,6,0,3,0,4,0,5,2] [] [] t101618 = true := by
  dsimp only [t101618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140485_ok,t140486_ok,t140487_ok,t140488_ok]
  decide +kernel
def t101617 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101617_ok : checkTreeNode 12 85 11 [1,8,0,6,0,3,0,4,0,5,2] [10] [] t101617 = true := by
  decide +kernel
def t101616 : CertTree := (.advance 4 6 t140484)
theorem t101616_ok : checkTreeNode 12 85 11 [1,9,6,0,8,3,0,4,0,5,2] [] [] t101616 = true := by
  dsimp only [t101616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140484_ok]
  decide +kernel
def t101615 : CertTree := (.conflictDup 2 4 7 9)
theorem t101615_ok : checkTreeNode 12 85 11 [1,0,6,8,0,3,9,4,10,5,2] [] [] t101615 = true := by
  decide +kernel
def t101614 : CertTree := (.conflictDup 4 6 6 8)
theorem t101614_ok : checkTreeNode 12 85 11 [1,0,6,8,10,3,9,4,0,5,2] [] [] t101614 = true := by
  decide +kernel
def t101613 : CertTree := (.conflictDup 1 3 5 8)
theorem t101613_ok : checkTreeNode 12 85 11 [1,10,6,8,0,3,9,4,0,5,2] [] [] t101613 = true := by
  decide +kernel
def t101612 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101612_ok : checkTreeNode 12 85 11 [1,0,6,8,0,3,9,4,0,5,2] [10] [] t101612 = true := by
  decide +kernel
def t101611 : CertTree := (.branch false t140480 [(4,t140481),(6,t140482),(8,t140483)])
theorem t101611_ok : checkTreeNode 12 85 11 [1,9,6,8,0,3,0,4,0,5,2] [] [] t101611 = true := by
  dsimp only [t101611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140480_ok,t140481_ok,t140482_ok,t140483_ok]
  decide +kernel
def t101610 : CertTree := (.conflictDup 0 3 8 10)
theorem t101610_ok : checkTreeNode 12 85 11 [1,8,6,0,0,3,0,4,10,5,2] [] [] t101610 = true := by
  decide +kernel
def t101609 : CertTree := (.conflictDup 1 3 6 8)
theorem t101609_ok : checkTreeNode 12 85 11 [1,8,6,0,0,3,10,4,0,5,2] [] [] t101609 = true := by
  decide +kernel
def t101608 : CertTree := (.branch false t140476 [(3,t140477),(6,t140478),(8,t140479)])
theorem t101608_ok : checkTreeNode 12 85 11 [1,8,6,0,10,3,0,4,0,5,2] [] [] t101608 = true := by
  dsimp only [t101608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140476_ok,t140477_ok,t140478_ok,t140479_ok]
  decide +kernel
def t101607 : CertTree := (.branch false t140472 [(4,t140473),(6,t140474),(8,t140475)])
theorem t101607_ok : checkTreeNode 12 85 11 [1,8,6,10,0,3,0,4,0,5,2] [] [] t101607 = true := by
  dsimp only [t101607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140472_ok,t140473_ok,t140474_ok,t140475_ok]
  decide +kernel
def t101606 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t101606_ok : checkTreeNode 12 85 11 [1,8,6,0,0,3,0,4,0,5,2] [10] [] t101606 = true := by
  decide +kernel
def t63674 : CertTree := (.branch false t101633 [(1,t101634),(2,t101635),(6,t101636),(8,t101637)])
theorem t63674_ok : checkTreeNode 12 85 10 [1,0,0,8,6,3,0,4,0,5,2] [] [] t63674 = true := by
  dsimp only [t63674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101633_ok,t101634_ok,t101635_ok,t101636_ok,t101637_ok]
  decide +kernel
def t63673 : CertTree := (.branch false t101628 [(1,t101629),(3,t101630),(6,t101631),(8,t101632)])
theorem t63673_ok : checkTreeNode 12 85 10 [1,0,8,0,6,3,0,4,0,5,2] [] [] t63673 = true := by
  dsimp only [t63673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101628_ok,t101629_ok,t101630_ok,t101631_ok,t101632_ok]
  decide +kernel
def t63672 : CertTree := (.conflictDup 3 5 8 10)
theorem t63672_ok : checkTreeNode 12 85 10 [1,0,0,6,8,3,0,4,9,5,2] [] [] t63672 = true := by
  decide +kernel
def t63671 : CertTree := (.dual 48 [(2,p 0x172d281693894986962882),(1,p 0xb96940949c5922082),(2,p 0x5cb4a04922082),(3,p 0xb4a438e1882),(1,p 0xa1082)] [])
theorem t63671_ok : checkTreeNode 12 85 10 [1,0,0,6,8,3,9,4,0,5,2] [] [] t63671 = true := by
  decide +kernel
def t63670 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t63670_ok : checkTreeNode 12 85 10 [1,0,9,6,8,3,0,4,0,5,2] [] [] t63670 = true := by
  decide +kernel
def t63669 : CertTree := (.advance 0 2 t101627)
theorem t63669_ok : checkTreeNode 12 85 10 [1,9,0,6,8,3,0,4,0,5,2] [] [] t63669 = true := by
  dsimp only [t63669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101627_ok]
  decide +kernel
def t63668 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t63668_ok : checkTreeNode 12 85 10 [1,0,0,6,8,3,0,4,0,5,2] [9] [] t63668 = true := by
  decide +kernel
def t63667 : CertTree := (.conflictDup 2 4 8 10)
theorem t63667_ok : checkTreeNode 12 85 10 [1,0,8,6,0,3,0,4,9,5,2] [] [] t63667 = true := by
  decide +kernel
def t63666 : CertTree := (.branch false t101623 [(1,t101624),(4,t101625),(8,t101626)])
theorem t63666_ok : checkTreeNode 12 85 10 [1,0,8,6,0,3,9,4,0,5,2] [] [] t63666 = true := by
  dsimp only [t63666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101623_ok,t101624_ok,t101625_ok,t101626_ok]
  decide +kernel
def t63665 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t63665_ok : checkTreeNode 12 85 10 [1,0,8,6,9,3,0,4,0,5,2] [] [] t63665 = true := by
  decide +kernel
def t63664 : CertTree := (.advance 0 2 t101622)
theorem t63664_ok : checkTreeNode 12 85 10 [1,9,8,6,0,3,0,4,0,5,2] [] [] t63664 = true := by
  dsimp only [t63664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101622_ok]
  decide +kernel
def t63663 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t63663_ok : checkTreeNode 12 85 10 [1,0,8,6,0,3,0,4,0,5,2] [9] [] t63663 = true := by
  decide +kernel
def t63662 : CertTree := (.branch false t101617 [(2,t101618),(4,t101619),(6,t101620),(8,t101621)])
theorem t63662_ok : checkTreeNode 12 85 10 [1,8,0,6,0,3,0,4,0,5,2] [] [] t63662 = true := by
  dsimp only [t63662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101617_ok,t101618_ok,t101619_ok,t101620_ok,t101621_ok]
  decide +kernel
def t63661 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t63661_ok : checkTreeNode 12 85 10 [1,0,6,0,0,3,8,4,9,5,2] [] [] t63661 = true := by
  decide +kernel
def t63660 : CertTree := (.conflictDup 4 6 6 8)
theorem t63660_ok : checkTreeNode 12 85 10 [1,0,6,0,9,3,8,4,0,5,2] [] [] t63660 = true := by
  decide +kernel
def t63659 : CertTree := (.conflictDup 2 4 5 8)
theorem t63659_ok : checkTreeNode 12 85 10 [1,0,6,9,0,3,8,4,0,5,2] [] [] t63659 = true := by
  decide +kernel
def t63658 : CertTree := (.conflictDup 1 3 5 8)
theorem t63658_ok : checkTreeNode 12 85 10 [1,9,6,0,0,3,8,4,0,5,2] [] [] t63658 = true := by
  decide +kernel
def t63657 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t63657_ok : checkTreeNode 12 85 10 [1,0,6,0,0,3,8,4,0,5,2] [9] [] t63657 = true := by
  decide +kernel
def t63656 : CertTree := (.dual 10 [(2,p 0x1120e60e728d14830e1882),(1,p 0xa1082)] [])
theorem t63656_ok : checkTreeNode 12 85 10 [1,0,6,0,8,3,0,4,9,5,2] [] [] t63656 = true := by
  decide +kernel
def t63655 : CertTree := (.dual 9999 [(597,p 0x5cb4a05a4e2d2616929120831a3082),(149,p 0x5cb4a04a4e18840e1882),(1194,p 0xa1082)] [])
theorem t63655_ok : checkTreeNode 12 85 10 [1,0,6,0,8,3,9,4,0,5,2] [] [] t63655 = true := by
  decide +kernel
def t63654 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t63654_ok : checkTreeNode 12 85 10 [1,0,6,9,8,3,0,4,0,5,2] [] [] t63654 = true := by
  decide +kernel
def t63653 : CertTree := (.advance 0 2 t101616)
theorem t63653_ok : checkTreeNode 12 85 10 [1,9,6,0,8,3,0,4,0,5,2] [] [] t63653 = true := by
  dsimp only [t63653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101616_ok]
  decide +kernel
def t63652 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63652_ok : checkTreeNode 12 85 10 [1,0,6,0,8,3,0,4,0,5,2] [9] [] t63652 = true := by
  decide +kernel
def t63651 : CertTree := (.conflictDup 2 4 8 10)
theorem t63651_ok : checkTreeNode 12 85 10 [1,0,6,8,0,3,0,4,9,5,2] [] [] t63651 = true := by
  decide +kernel
def t63650 : CertTree := (.branch false t101612 [(1,t101613),(4,t101614),(8,t101615)])
theorem t63650_ok : checkTreeNode 12 85 10 [1,0,6,8,0,3,9,4,0,5,2] [] [] t63650 = true := by
  dsimp only [t63650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101612_ok,t101613_ok,t101614_ok,t101615_ok]
  decide +kernel
def t63649 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t63649_ok : checkTreeNode 12 85 10 [1,0,6,8,9,3,0,4,0,5,2] [] [] t63649 = true := by
  decide +kernel
def t63648 : CertTree := (.advance 0 2 t101611)
theorem t63648_ok : checkTreeNode 12 85 10 [1,9,6,8,0,3,0,4,0,5,2] [] [] t63648 = true := by
  dsimp only [t63648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101611_ok]
  decide +kernel
def t63647 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t63647_ok : checkTreeNode 12 85 10 [1,0,6,8,0,3,0,4,0,5,2] [9] [] t63647 = true := by
  decide +kernel
def t63646 : CertTree := (.branch false t101606 [(3,t101607),(4,t101608),(6,t101609),(8,t101610)])
theorem t63646_ok : checkTreeNode 12 85 10 [1,8,6,0,0,3,0,4,0,5,2] [] [] t63646 = true := by
  dsimp only [t63646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101606_ok,t101607_ok,t101608_ok,t101609_ok,t101610_ok]
  decide +kernel
def t33990 : CertTree := (.dual 4 [(1,p 0x2239cc1ce51a48e1882)] [])
theorem t33990_ok : checkTreeNode 12 85 9 [1,0,0,0,6,3,0,4,8,5,2] [] [] t33990 = true := by
  decide +kernel
def t33989 : CertTree := (.dual 9998 [(385,p 0xb96940b49c5a4c2525227962882),(384,p 0xb96940b49c5a4c2525226962882),(385,p 0x1238a1082),(1538,p 0x38a1082)] [])
theorem t33989_ok : checkTreeNode 12 85 9 [1,0,0,0,6,3,8,4,0,5,2] [] [] t33989 = true := by
  decide +kernel
def t33988 : CertTree := (.advance 4 6 t63674)
theorem t33988_ok : checkTreeNode 12 85 9 [1,0,0,8,6,3,0,4,0,5,2] [] [] t33988 = true := by
  dsimp only [t33988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63674_ok]
  decide +kernel
def t33987 : CertTree := (.advance 4 6 t63673)
theorem t33987_ok : checkTreeNode 12 85 9 [1,0,8,0,6,3,0,4,0,5,2] [] [] t33987 = true := by
  dsimp only [t33987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63673_ok]
  decide +kernel
def t33986 : CertTree := (.conflictDup 0 2 4 6)
theorem t33986_ok : checkTreeNode 12 85 9 [1,8,0,0,6,3,0,4,0,5,2] [] [] t33986 = true := by
  decide +kernel
def t33985 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t33985_ok : checkTreeNode 12 85 9 [1,0,0,0,6,3,0,4,0,5,2] [8] [] t33985 = true := by
  decide +kernel
def t33984 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t33984_ok : checkTreeNode 12 85 9 [1,0,0,6,0,3,0,4,8,5,2] [] [] t33984 = true := by
  decide +kernel
def t33983 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906922082),(417,p 0x529438a1082),(1667,p 0x38a1082)] [])
theorem t33983_ok : checkTreeNode 12 85 9 [1,0,0,6,0,3,8,4,0,5,2] [] [] t33983 = true := by
  decide +kernel
def t33982 : CertTree := (.branch false t63668 [(1,t63669),(2,t63670),(6,t63671),(8,t63672)])
theorem t33982_ok : checkTreeNode 12 85 9 [1,0,0,6,8,3,0,4,0,5,2] [] [] t33982 = true := by
  dsimp only [t33982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63668_ok,t63669_ok,t63670_ok,t63671_ok,t63672_ok]
  decide +kernel
def t33981 : CertTree := (.branch false t63663 [(1,t63664),(4,t63665),(6,t63666),(8,t63667)])
theorem t33981_ok : checkTreeNode 12 85 9 [1,0,8,6,0,3,0,4,0,5,2] [] [] t33981 = true := by
  dsimp only [t33981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63663_ok,t63664_ok,t63665_ok,t63666_ok,t63667_ok]
  decide +kernel
def t33980 : CertTree := (.advance 0 2 t63662)
theorem t33980_ok : checkTreeNode 12 85 9 [1,8,0,6,0,3,0,4,0,5,2] [] [] t33980 = true := by
  dsimp only [t33980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63662_ok]
  decide +kernel
def t33979 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t33979_ok : checkTreeNode 12 85 9 [1,0,0,6,0,3,0,4,0,5,2] [8] [] t33979 = true := by
  decide +kernel
def t33978 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t33978_ok : checkTreeNode 12 85 9 [1,0,6,0,0,3,0,4,8,5,2] [] [] t33978 = true := by
  decide +kernel
def t33977 : CertTree := (.branch false t63657 [(1,t63658),(3,t63659),(4,t63660),(8,t63661)])
theorem t33977_ok : checkTreeNode 12 85 9 [1,0,6,0,0,3,8,4,0,5,2] [] [] t33977 = true := by
  dsimp only [t33977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63657_ok,t63658_ok,t63659_ok,t63660_ok,t63661_ok]
  decide +kernel
def t33976 : CertTree := (.branch false t63652 [(1,t63653),(3,t63654),(6,t63655),(8,t63656)])
theorem t33976_ok : checkTreeNode 12 85 9 [1,0,6,0,8,3,0,4,0,5,2] [] [] t33976 = true := by
  dsimp only [t33976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63652_ok,t63653_ok,t63654_ok,t63655_ok,t63656_ok]
  decide +kernel
def t33975 : CertTree := (.branch false t63647 [(1,t63648),(4,t63649),(6,t63650),(8,t63651)])
theorem t33975_ok : checkTreeNode 12 85 9 [1,0,6,8,0,3,0,4,0,5,2] [] [] t33975 = true := by
  dsimp only [t33975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63647_ok,t63648_ok,t63649_ok,t63650_ok,t63651_ok]
  decide +kernel
def t33974 : CertTree := (.advance 0 2 t63646)
theorem t33974_ok : checkTreeNode 12 85 9 [1,8,6,0,0,3,0,4,0,5,2] [] [] t33974 = true := by
  dsimp only [t33974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63646_ok]
  decide +kernel
def t33973 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33973_ok : checkTreeNode 12 85 9 [1,0,6,0,0,3,0,4,0,5,2] [8] [] t33973 = true := by
  decide +kernel
def t17119 : CertTree := (.branch false t33985 [(1,t33986),(2,t33987),(3,t33988),(6,t33989),(8,t33990)])
theorem t17119_ok : checkTreeNode 12 85 8 [1,0,0,0,6,3,0,4,0,5,2] [] [] t17119 = true := by
  dsimp only [t17119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33985_ok,t33986_ok,t33987_ok,t33988_ok,t33989_ok,t33990_ok]
  decide +kernel
def t17118 : CertTree := (.branch false t33979 [(1,t33980),(2,t33981),(4,t33982),(6,t33983),(8,t33984)])
theorem t17118_ok : checkTreeNode 12 85 8 [1,0,0,6,0,3,0,4,0,5,2] [] [] t17118 = true := by
  dsimp only [t17118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33979_ok,t33980_ok,t33981_ok,t33982_ok,t33983_ok,t33984_ok]
  decide +kernel
def t17117 : CertTree := (.branch false t33973 [(1,t33974),(3,t33975),(4,t33976),(6,t33977),(8,t33978)])
theorem t17117_ok : checkTreeNode 12 85 8 [1,0,6,0,0,3,0,4,0,5,2] [] [] t17117 = true := by
  dsimp only [t17117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33973_ok,t33974_ok,t33975_ok,t33976_ok,t33977_ok,t33978_ok]
  decide +kernel
def t7985 : CertTree := (.dual 10002 [(76,p 0x5cb3989a26922082),(833,p 0x4c839879a5922082),(303,p 0x44739869a48e1882),(682,p 0x44739869638e1882),(303,p 0x44739869638a1082)] [])
theorem t7985_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,0,4,6,5,2] [] [] t7985 = true := by
  decide +kernel
def t7984 : CertTree := (.dual 10005 [(127,p 0x172d2816938b4989a289a3082),(696,p 0x172d2816938b49889e5922082),(2278,p 0x59238a1082)] [])
theorem t7984_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,6,4,0,5,2] [] [] t7984 = true := by
  decide +kernel
def t7983 : CertTree := (.advance 9 11 t17119)
theorem t7983_ok : checkTreeNode 12 85 7 [1,0,0,0,6,3,0,4,0,5,2] [] [] t7983 = true := by
  dsimp only [t7983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17119_ok]
  decide +kernel
def t7982 : CertTree := (.advance 9 11 t17118)
theorem t7982_ok : checkTreeNode 12 85 7 [1,0,0,6,0,3,0,4,0,5,2] [] [] t7982 = true := by
  dsimp only [t7982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17118_ok]
  decide +kernel
def t7981 : CertTree := (.advance 9 11 t17117)
theorem t7981_ok : checkTreeNode 12 85 7 [1,0,6,0,0,3,0,4,0,5,2] [] [] t7981 = true := by
  dsimp only [t7981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17117_ok]
  decide +kernel
def t7980 : CertTree := (.conflictDup 0 2 9 11)
theorem t7980_ok : checkTreeNode 12 85 7 [1,6,0,0,0,3,0,4,0,5,2] [] [] t7980 = true := by
  decide +kernel
def t7979 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t7979_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,0,4,0,5,2] [6] [] t7979 = true := by
  decide +kernel
def t3051 : CertTree := (.dual 48 [(2,p 0xb96a4975c939889e6962882),(1,p 0xb96a4974c839879a5922082),(2,p 0xb96a49744839879a4922082),(3,p 0xb96a49144739869638e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t3051_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,0,4,0,2] [5] [] t3051 = true := by
  decide +kernel
def t3050 : CertTree := (.branch false t7979 [(1,t7980),(2,t7981),(3,t7982),(4,t7983),(6,t7984),(8,t7985)])
theorem t3050_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,4,0,5,2] [] [] t3050 = true := by
  dsimp only [t3050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7979_ok,t7980_ok,t7981_ok,t7982_ok,t7983_ok,t7984_ok,t7985_ok]
  decide +kernel
end Pure12L85
