import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210603 : CertTree := (.conflictDup 5 7 8 11)
theorem t210603_ok : checkTreeNode 12 85 17 [1,4,10,13,9,3,16,7,11,6,2] [] [] t210603 = true := by
  decide +kernel
def t210602 : CertTree := (.dual 48 [(2,p 0xb92730839439c8),(1,p 0x4c839839ca),(2,p 0x44839839ca),(3,p 0x2239cc),(1,p 0x39ce)] [])
theorem t210602_ok : checkTreeNode 12 85 17 [1,4,10,13,9,3,0,7,11,6,2] [16] [] t210602 = true := by
  decide +kernel
def t209405 : CertTree := (.branch false t210602 [(6,t210603)])
theorem t209405_ok : checkTreeNode 12 85 16 [1,4,10,13,9,3,0,7,11,6,2] [] [] t209405 = true := by
  dsimp only [t209405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210602_ok,t210603_ok]
  decide +kernel
def t209404 : CertTree := (.conflictDup 0 3 8 11)
theorem t209404_ok : checkTreeNode 12 85 16 [1,4,15,9,7,3,11,13,12,6,2] [] [] t209404 = true := by
  decide +kernel
def t209403 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209403_ok : checkTreeNode 12 85 16 [1,4,0,9,7,3,11,13,12,6,2] [15] [] t209403 = true := by
  decide +kernel
def t205459 : CertTree := (.conflictDup 4 7 8 11)
theorem t205459_ok : checkTreeNode 12 85 15 [1,4,0,11,10,3,9,7,14,6,2] [] [] t205459 = true := by
  decide +kernel
def t205458 : CertTree := (.conflictDup 0 3 5 8)
theorem t205458_ok : checkTreeNode 12 85 15 [1,4,14,11,10,3,9,7,0,6,2] [] [] t205458 = true := by
  decide +kernel
def t205457 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205457_ok : checkTreeNode 12 85 15 [1,4,0,11,10,3,9,7,0,6,2] [14] [] t205457 = true := by
  decide +kernel
def t205456 : CertTree := (.advance 0 3 t209405)
theorem t205456_ok : checkTreeNode 12 85 15 [1,4,10,13,9,3,0,7,11,6,2] [] [] t205456 = true := by
  dsimp only [t205456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209405_ok]
  decide +kernel
def t205455 : CertTree := (.conflictDup 4 7 8 11)
theorem t205455_ok : checkTreeNode 12 85 15 [1,4,13,11,12,3,7,9,14,6,2] [] [] t205455 = true := by
  decide +kernel
def t205454 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t205454_ok : checkTreeNode 12 85 15 [1,4,13,11,12,3,7,9,0,6,2] [14] [] t205454 = true := by
  decide +kernel
def t205453 : CertTree := (.conflictDup 2 4 7 10)
theorem t205453_ok : checkTreeNode 12 85 15 [1,4,14,12,7,3,13,11,9,6,2] [] [] t205453 = true := by
  decide +kernel
def t205452 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t205452_ok : checkTreeNode 12 85 15 [1,4,0,12,7,3,13,11,9,6,2] [14] [] t205452 = true := by
  decide +kernel
def t205451 : CertTree := (.branch false t209403 [(2,t209404)])
theorem t205451_ok : checkTreeNode 12 85 15 [1,4,0,9,7,3,11,13,12,6,2] [] [] t205451 = true := by
  dsimp only [t205451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209403_ok,t209404_ok]
  decide +kernel
def t195120 : CertTree := (.branch false t205457 [(2,t205458),(8,t205459)])
theorem t195120_ok : checkTreeNode 12 85 14 [1,4,0,11,10,3,9,7,0,6,2] [] [] t195120 = true := by
  dsimp only [t195120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205457_ok,t205458_ok,t205459_ok]
  decide +kernel
def t195119 : CertTree := (.conflictDup 3 5 8 11)
theorem t195119_ok : checkTreeNode 12 85 14 [1,4,0,10,11,3,9,7,13,6,2] [] [] t195119 = true := by
  decide +kernel
def t195118 : CertTree := (.conflictDup 2 4 4 7)
theorem t195118_ok : checkTreeNode 12 85 14 [1,4,13,10,11,3,9,7,0,6,2] [] [] t195118 = true := by
  decide +kernel
def t195117 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195117_ok : checkTreeNode 12 85 14 [1,4,0,10,11,3,9,7,0,6,2] [13] [] t195117 = true := by
  decide +kernel
def t195116 : CertTree := (.conflictDup 2 4 8 11)
theorem t195116_ok : checkTreeNode 12 85 14 [1,4,10,11,0,3,9,7,13,6,2] [] [] t195116 = true := by
  decide +kernel
def t195115 : CertTree := (.conflictDup 4 6 6 8)
theorem t195115_ok : checkTreeNode 12 85 14 [1,4,10,11,13,3,9,7,0,6,2] [] [] t195115 = true := by
  decide +kernel
def t195114 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195114_ok : checkTreeNode 12 85 14 [1,4,10,11,0,3,9,7,0,6,2] [13] [] t195114 = true := by
  decide +kernel
def t195113 : CertTree := (.conflictDup 5 8 8 11)
theorem t195113_ok : checkTreeNode 12 85 14 [1,4,0,10,9,3,11,7,13,6,2] [] [] t195113 = true := by
  decide +kernel
def t195112 : CertTree := (.conflictDup 0 3 6 8)
theorem t195112_ok : checkTreeNode 12 85 14 [1,4,13,10,9,3,11,7,0,6,2] [] [] t195112 = true := by
  decide +kernel
def t195111 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195111_ok : checkTreeNode 12 85 14 [1,4,0,10,9,3,11,7,0,6,2] [13] [] t195111 = true := by
  decide +kernel
def t195110 : CertTree := (.conflictDup 2 4 8 11)
theorem t195110_ok : checkTreeNode 12 85 14 [1,4,11,10,9,3,0,7,13,6,2] [] [] t195110 = true := by
  decide +kernel
def t195109 : CertTree := (.conflictDup 0 3 5 7)
theorem t195109_ok : checkTreeNode 12 85 14 [1,4,11,10,9,3,13,7,0,6,2] [] [] t195109 = true := by
  decide +kernel
def t195108 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t195108_ok : checkTreeNode 12 85 14 [1,4,11,10,9,3,0,7,0,6,2] [13] [] t195108 = true := by
  decide +kernel
def t195107 : CertTree := (.dual 10000 [(10000,p 0x2108)] [])
theorem t195107_ok : checkTreeNode 12 85 14 [1,4,10,0,9,3,13,7,11,6,2] [] [] t195107 = true := by
  decide +kernel
def t195106 : CertTree := (.advance 1 3 t205456)
theorem t195106_ok : checkTreeNode 12 85 14 [1,4,10,13,9,3,0,7,11,6,2] [] [] t195106 = true := by
  dsimp only [t195106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205456_ok]
  decide +kernel
def t195105 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t195105_ok : checkTreeNode 12 85 14 [1,4,10,0,9,3,0,7,11,6,2] [13] [] t195105 = true := by
  decide +kernel
def t195104 : CertTree := (.conflictDup 2 4 8 11)
theorem t195104_ok : checkTreeNode 12 85 14 [1,4,10,11,9,3,0,7,13,6,2] [] [] t195104 = true := by
  decide +kernel
def t195103 : CertTree := (.conflictDup 3 5 6 8)
theorem t195103_ok : checkTreeNode 12 85 14 [1,4,10,11,9,3,13,7,0,6,2] [] [] t195103 = true := by
  decide +kernel
def t195102 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t195102_ok : checkTreeNode 12 85 14 [1,4,10,11,9,3,0,7,0,6,2] [13] [] t195102 = true := by
  decide +kernel
def t195101 : CertTree := (.conflictDup 3 6 7 11)
theorem t195101_ok : checkTreeNode 12 85 14 [1,4,0,12,13,3,7,11,9,6,2] [] [] t195101 = true := by
  decide +kernel
def t195100 : CertTree := (.conflictDup 1 3 8 11)
theorem t195100_ok : checkTreeNode 12 85 14 [1,4,13,12,0,3,7,11,9,6,2] [] [] t195100 = true := by
  decide +kernel
def t195099 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195099_ok : checkTreeNode 12 85 14 [1,4,0,12,0,3,7,11,9,6,2] [13] [] t195099 = true := by
  decide +kernel
def t195098 : CertTree := (.conflictDup 3 5 5 8)
theorem t195098_ok : checkTreeNode 12 85 14 [1,4,0,12,11,3,7,13,9,6,2] [] [] t195098 = true := by
  decide +kernel
def t195097 : CertTree := (.conflictDup 1 3 8 11)
theorem t195097_ok : checkTreeNode 12 85 14 [1,4,13,12,11,3,7,0,9,6,2] [] [] t195097 = true := by
  decide +kernel
def t195096 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t195096_ok : checkTreeNode 12 85 14 [1,4,0,12,11,3,7,0,9,6,2] [13] [] t195096 = true := by
  decide +kernel
def t195095 : CertTree := (.conflictDup 3 6 7 10)
theorem t195095_ok : checkTreeNode 12 85 14 [1,4,0,11,13,3,7,12,9,6,2] [] [] t195095 = true := by
  decide +kernel
def t195094 : CertTree := (.conflictDup 1 3 8 11)
theorem t195094_ok : checkTreeNode 12 85 14 [1,4,13,11,0,3,7,12,9,6,2] [] [] t195094 = true := by
  decide +kernel
def t195093 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195093_ok : checkTreeNode 12 85 14 [1,4,0,11,0,3,7,12,9,6,2] [13] [] t195093 = true := by
  decide +kernel
def t195092 : CertTree := (.conflictDup 4 7 8 11)
theorem t195092_ok : checkTreeNode 12 85 14 [1,4,0,12,11,3,7,9,13,6,2] [] [] t195092 = true := by
  decide +kernel
def t195091 : CertTree := (.conflictDup 0 4 4 8)
theorem t195091_ok : checkTreeNode 12 85 14 [1,4,13,12,11,3,7,9,0,6,2] [] [] t195091 = true := by
  decide +kernel
def t195090 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195090_ok : checkTreeNode 12 85 14 [1,4,0,12,11,3,7,9,0,6,2] [13] [] t195090 = true := by
  decide +kernel
def t195089 : CertTree := (.conflictDup 3 6 7 10)
theorem t195089_ok : checkTreeNode 12 85 14 [1,4,0,11,13,3,7,9,12,6,2] [] [] t195089 = true := by
  decide +kernel
def t195088 : CertTree := (.conflictDup 0 3 8 10)
theorem t195088_ok : checkTreeNode 12 85 14 [1,4,13,11,0,3,7,9,12,6,2] [] [] t195088 = true := by
  decide +kernel
def t195087 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195087_ok : checkTreeNode 12 85 14 [1,4,0,11,0,3,7,9,12,6,2] [13] [] t195087 = true := by
  decide +kernel
def t195086 : CertTree := (.conflictDup 5 8 8 10)
theorem t195086_ok : checkTreeNode 12 85 14 [1,4,0,11,12,3,7,9,13,6,2] [] [] t195086 = true := by
  decide +kernel
def t195085 : CertTree := (.branch false t205454 [(8,t205455)])
theorem t195085_ok : checkTreeNode 12 85 14 [1,4,13,11,12,3,7,9,0,6,2] [] [] t195085 = true := by
  dsimp only [t195085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205454_ok,t205455_ok]
  decide +kernel
def t195084 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195084_ok : checkTreeNode 12 85 14 [1,4,0,11,12,3,7,9,0,6,2] [13] [] t195084 = true := by
  decide +kernel
def t195083 : CertTree := (.conflictDup 3 6 7 9)
theorem t195083_ok : checkTreeNode 12 85 14 [1,4,0,9,12,3,7,13,11,6,2] [] [] t195083 = true := by
  decide +kernel
def t195082 : CertTree := (.conflictDup 1 3 8 10)
theorem t195082_ok : checkTreeNode 12 85 14 [1,4,13,9,12,3,7,0,11,6,2] [] [] t195082 = true := by
  decide +kernel
def t195081 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t195081_ok : checkTreeNode 12 85 14 [1,4,0,9,12,3,7,0,11,6,2] [13] [] t195081 = true := by
  decide +kernel
def t195080 : CertTree := (.conflictDup 4 7 8 11)
theorem t195080_ok : checkTreeNode 12 85 14 [1,4,0,9,11,3,7,12,13,6,2] [] [] t195080 = true := by
  decide +kernel
def t195079 : CertTree := (.conflictDup 2 4 5 8)
theorem t195079_ok : checkTreeNode 12 85 14 [1,4,13,9,11,3,7,12,0,6,2] [] [] t195079 = true := by
  decide +kernel
def t195078 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195078_ok : checkTreeNode 12 85 14 [1,4,0,9,11,3,7,12,0,6,2] [13] [] t195078 = true := by
  decide +kernel
def t195077 : CertTree := (.conflictDup 6 8 8 10)
theorem t195077_ok : checkTreeNode 12 85 14 [1,4,11,9,0,3,7,12,13,6,2] [] [] t195077 = true := by
  decide +kernel
def t195076 : CertTree := (.conflictDup 3 5 5 8)
theorem t195076_ok : checkTreeNode 12 85 14 [1,4,11,9,13,3,7,12,0,6,2] [] [] t195076 = true := by
  decide +kernel
def t195075 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195075_ok : checkTreeNode 12 85 14 [1,4,11,9,0,3,7,12,0,6,2] [13] [] t195075 = true := by
  decide +kernel
def t195074 : CertTree := (.branch false t205452 [(2,t205453)])
theorem t195074_ok : checkTreeNode 12 85 14 [1,4,0,12,7,3,13,11,9,6,2] [] [] t195074 = true := by
  dsimp only [t195074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205452_ok,t205453_ok]
  decide +kernel
def t195073 : CertTree := (.conflictDup 1 3 8 11)
theorem t195073_ok : checkTreeNode 12 85 14 [1,4,13,12,7,3,0,11,9,6,2] [] [] t195073 = true := by
  decide +kernel
def t195072 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t195072_ok : checkTreeNode 12 85 14 [1,4,0,12,7,3,0,11,9,6,2] [13] [] t195072 = true := by
  decide +kernel
def t195071 : CertTree := (.conflictDup 3 6 7 9)
theorem t195071_ok : checkTreeNode 12 85 14 [1,4,0,12,7,3,11,13,9,6,2] [] [] t195071 = true := by
  decide +kernel
def t195070 : CertTree := (.conflictDup 1 3 8 11)
theorem t195070_ok : checkTreeNode 12 85 14 [1,4,13,12,7,3,11,0,9,6,2] [] [] t195070 = true := by
  decide +kernel
def t195069 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t195069_ok : checkTreeNode 12 85 14 [1,4,0,12,7,3,11,0,9,6,2] [13] [] t195069 = true := by
  decide +kernel
def t195068 : CertTree := (.conflictDup 3 5 7 9)
theorem t195068_ok : checkTreeNode 12 85 14 [1,4,0,13,7,3,12,9,11,6,2] [] [] t195068 = true := by
  decide +kernel
def t195067 : CertTree := (.conflictDup 1 3 8 10)
theorem t195067_ok : checkTreeNode 12 85 14 [1,4,13,0,7,3,12,9,11,6,2] [] [] t195067 = true := by
  decide +kernel
def t195066 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t195066_ok : checkTreeNode 12 85 14 [1,4,0,0,7,3,12,9,11,6,2] [13] [] t195066 = true := by
  decide +kernel
def t195065 : CertTree := (.conflictDup 4 7 8 11)
theorem t195065_ok : checkTreeNode 12 85 14 [1,4,0,12,7,3,11,9,13,6,2] [] [] t195065 = true := by
  decide +kernel
def t195064 : CertTree := (.conflictDup 0 4 4 8)
theorem t195064_ok : checkTreeNode 12 85 14 [1,4,13,12,7,3,11,9,0,6,2] [] [] t195064 = true := by
  decide +kernel
def t195063 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195063_ok : checkTreeNode 12 85 14 [1,4,0,12,7,3,11,9,0,6,2] [13] [] t195063 = true := by
  decide +kernel
def t195062 : CertTree := (.conflictDup 4 7 8 11)
theorem t195062_ok : checkTreeNode 12 85 14 [1,4,12,0,7,3,11,9,13,6,2] [] [] t195062 = true := by
  decide +kernel
def t195061 : CertTree := (.conflictDup 3 5 6 8)
theorem t195061_ok : checkTreeNode 12 85 14 [1,4,12,13,7,3,11,9,0,6,2] [] [] t195061 = true := by
  decide +kernel
def t195060 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t195060_ok : checkTreeNode 12 85 14 [1,4,12,0,7,3,11,9,0,6,2] [13] [] t195060 = true := by
  decide +kernel
def t195059 : CertTree := (.conflictDup 3 6 8 11)
theorem t195059_ok : checkTreeNode 12 85 14 [1,4,12,11,7,3,0,9,13,6,2] [] [] t195059 = true := by
  decide +kernel
def t195058 : CertTree := (.conflictDup 1 3 5 7)
theorem t195058_ok : checkTreeNode 12 85 14 [1,4,12,11,7,3,13,9,0,6,2] [] [] t195058 = true := by
  decide +kernel
def t195057 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t195057_ok : checkTreeNode 12 85 14 [1,4,12,11,7,3,0,9,0,6,2] [13] [] t195057 = true := by
  decide +kernel
def t195056 : CertTree := (.conflictDup 0 3 5 7)
theorem t195056_ok : checkTreeNode 12 85 14 [1,4,11,0,7,3,13,9,12,6,2] [] [] t195056 = true := by
  decide +kernel
def t195055 : CertTree := (.conflictDup 3 5 8 11)
theorem t195055_ok : checkTreeNode 12 85 14 [1,4,11,13,7,3,0,9,12,6,2] [] [] t195055 = true := by
  decide +kernel
def t195054 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t195054_ok : checkTreeNode 12 85 14 [1,4,11,0,7,3,0,9,12,6,2] [13] [] t195054 = true := by
  decide +kernel
def t195053 : CertTree := (.conflictDup 3 5 8 10)
theorem t195053_ok : checkTreeNode 12 85 14 [1,4,11,12,7,3,0,9,13,6,2] [] [] t195053 = true := by
  decide +kernel
def t195052 : CertTree := (.conflictDup 3 6 6 8)
theorem t195052_ok : checkTreeNode 12 85 14 [1,4,11,12,7,3,13,9,0,6,2] [] [] t195052 = true := by
  decide +kernel
def t195051 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t195051_ok : checkTreeNode 12 85 14 [1,4,11,12,7,3,0,9,0,6,2] [13] [] t195051 = true := by
  decide +kernel
def t195050 : CertTree := (.conflictDup 4 7 7 9)
theorem t195050_ok : checkTreeNode 12 85 14 [1,4,0,9,7,3,13,11,12,6,2] [] [] t195050 = true := by
  decide +kernel
def t195049 : CertTree := (.conflictDup 0 3 8 10)
theorem t195049_ok : checkTreeNode 12 85 14 [1,4,13,9,7,3,0,11,12,6,2] [] [] t195049 = true := by
  decide +kernel
def t195048 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t195048_ok : checkTreeNode 12 85 14 [1,4,0,9,7,3,0,11,12,6,2] [13] [] t195048 = true := by
  decide +kernel
def t195047 : CertTree := (.conflictDup 3 6 8 10)
theorem t195047_ok : checkTreeNode 12 85 14 [1,4,0,9,7,3,12,11,13,6,2] [] [] t195047 = true := by
  decide +kernel
def t195046 : CertTree := (.conflictDup 1 4 5 8)
theorem t195046_ok : checkTreeNode 12 85 14 [1,4,13,9,7,3,12,11,0,6,2] [] [] t195046 = true := by
  decide +kernel
def t195045 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195045_ok : checkTreeNode 12 85 14 [1,4,0,9,7,3,12,11,0,6,2] [13] [] t195045 = true := by
  decide +kernel
def t195044 : CertTree := (.advance 5 7 t205451)
theorem t195044_ok : checkTreeNode 12 85 14 [1,4,0,9,7,3,11,13,12,6,2] [] [] t195044 = true := by
  dsimp only [t195044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205451_ok]
  decide +kernel
def t195043 : CertTree := (.conflictDup 0 3 8 10)
theorem t195043_ok : checkTreeNode 12 85 14 [1,4,13,9,7,3,11,0,12,6,2] [] [] t195043 = true := by
  decide +kernel
def t195042 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t195042_ok : checkTreeNode 12 85 14 [1,4,0,9,7,3,11,0,12,6,2] [13] [] t195042 = true := by
  decide +kernel
def t195041 : CertTree := (.conflictDup 4 7 8 11)
theorem t195041_ok : checkTreeNode 12 85 14 [1,4,0,9,7,3,11,12,13,6,2] [] [] t195041 = true := by
  decide +kernel
def t195040 : CertTree := (.conflictDup 1 4 5 8)
theorem t195040_ok : checkTreeNode 12 85 14 [1,4,13,9,7,3,11,12,0,6,2] [] [] t195040 = true := by
  decide +kernel
def t195039 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195039_ok : checkTreeNode 12 85 14 [1,4,0,9,7,3,11,12,0,6,2] [13] [] t195039 = true := by
  decide +kernel
def t173972 : CertTree := (.conflictDup 4 6 8 10)
theorem t173972_ok : checkTreeNode 12 85 13 [1,4,0,10,12,3,11,7,9,6,2] [] [] t173972 = true := by
  decide +kernel
def t173971 : CertTree := (.conflictDup 0 3 8 11)
theorem t173971_ok : checkTreeNode 12 85 13 [1,4,12,10,0,3,11,7,9,6,2] [] [] t173971 = true := by
  decide +kernel
def t173970 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173970_ok : checkTreeNode 12 85 13 [1,4,0,10,0,3,11,7,9,6,2] [12] [] t173970 = true := by
  decide +kernel
def t173969 : CertTree := (.advance 4 6 t195120)
theorem t173969_ok : checkTreeNode 12 85 13 [1,4,0,11,10,3,9,7,0,6,2] [] [] t173969 = true := by
  dsimp only [t173969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195120_ok]
  decide +kernel
def t173968 : CertTree := (.branch false t195117 [(2,t195118),(8,t195119)])
theorem t173968_ok : checkTreeNode 12 85 13 [1,4,0,10,11,3,9,7,0,6,2] [] [] t173968 = true := by
  dsimp only [t173968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195117_ok,t195118_ok,t195119_ok]
  decide +kernel
def t173967 : CertTree := (.branch false t195114 [(4,t195115),(8,t195116)])
theorem t173967_ok : checkTreeNode 12 85 13 [1,4,10,11,0,3,9,7,0,6,2] [] [] t173967 = true := by
  dsimp only [t173967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195114_ok,t195115_ok,t195116_ok]
  decide +kernel
def t173966 : CertTree := (.branch false t195111 [(2,t195112),(8,t195113)])
theorem t173966_ok : checkTreeNode 12 85 13 [1,4,0,10,9,3,11,7,0,6,2] [] [] t173966 = true := by
  dsimp only [t173966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195111_ok,t195112_ok,t195113_ok]
  decide +kernel
def t173965 : CertTree := (.branch false t195108 [(6,t195109),(8,t195110)])
theorem t173965_ok : checkTreeNode 12 85 13 [1,4,11,10,9,3,0,7,0,6,2] [] [] t173965 = true := by
  dsimp only [t173965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195108_ok,t195109_ok,t195110_ok]
  decide +kernel
def t173964 : CertTree := (.branch false t195105 [(3,t195106),(6,t195107)])
theorem t173964_ok : checkTreeNode 12 85 13 [1,4,10,0,9,3,0,7,11,6,2] [] [] t173964 = true := by
  dsimp only [t173964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195105_ok,t195106_ok,t195107_ok]
  decide +kernel
def t173963 : CertTree := (.branch false t195102 [(6,t195103),(8,t195104)])
theorem t173963_ok : checkTreeNode 12 85 13 [1,4,10,11,9,3,0,7,0,6,2] [] [] t173963 = true := by
  dsimp only [t173963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195102_ok,t195103_ok,t195104_ok]
  decide +kernel
def t173962 : CertTree := (.conflictDup 6 8 8 10)
theorem t173962_ok : checkTreeNode 12 85 13 [1,4,0,9,10,3,11,7,12,6,2] [] [] t173962 = true := by
  decide +kernel
def t173961 : CertTree := (.conflictDup 2 4 5 8)
theorem t173961_ok : checkTreeNode 12 85 13 [1,4,12,9,10,3,11,7,0,6,2] [] [] t173961 = true := by
  decide +kernel
def t173960 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t173960_ok : checkTreeNode 12 85 13 [1,4,0,9,10,3,11,7,0,6,2] [12] [] t173960 = true := by
  decide +kernel
def t173959 : CertTree := (.conflictDup 2 4 8 11)
theorem t173959_ok : checkTreeNode 12 85 13 [1,4,11,9,10,3,0,7,12,6,2] [] [] t173959 = true := by
  decide +kernel
def t173958 : CertTree := (.conflictDup 3 5 6 8)
theorem t173958_ok : checkTreeNode 12 85 13 [1,4,11,9,10,3,12,7,0,6,2] [] [] t173958 = true := by
  decide +kernel
def t173957 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t173957_ok : checkTreeNode 12 85 13 [1,4,11,9,10,3,0,7,0,6,2] [12] [] t173957 = true := by
  decide +kernel
def t173956 : CertTree := (.conflictDup 4 6 8 10)
theorem t173956_ok : checkTreeNode 12 85 13 [1,4,0,0,12,3,7,11,9,6,2] [] [] t173956 = true := by
  decide +kernel
def t173955 : CertTree := (.branch false t195099 [(2,t195100),(4,t195101)])
theorem t173955_ok : checkTreeNode 12 85 13 [1,4,0,12,0,3,7,11,9,6,2] [] [] t173955 = true := by
  dsimp only [t173955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195099_ok,t195100_ok,t195101_ok]
  decide +kernel
def t173954 : CertTree := (.conflictDup 0 3 8 11)
theorem t173954_ok : checkTreeNode 12 85 13 [1,4,12,0,0,3,7,11,9,6,2] [] [] t173954 = true := by
  decide +kernel
def t173953 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t173953_ok : checkTreeNode 12 85 13 [1,4,0,0,0,3,7,11,9,6,2] [12] [] t173953 = true := by
  decide +kernel
def t173952 : CertTree := (.conflictDup 4 7 7 9)
theorem t173952_ok : checkTreeNode 12 85 13 [1,4,0,0,11,3,7,12,9,6,2] [] [] t173952 = true := by
  decide +kernel
def t173951 : CertTree := (.branch false t195096 [(2,t195097),(7,t195098)])
theorem t173951_ok : checkTreeNode 12 85 13 [1,4,0,12,11,3,7,0,9,6,2] [] [] t173951 = true := by
  dsimp only [t173951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195096_ok,t195097_ok,t195098_ok]
  decide +kernel
def t173950 : CertTree := (.conflictDup 0 3 8 11)
theorem t173950_ok : checkTreeNode 12 85 13 [1,4,12,0,11,3,7,0,9,6,2] [] [] t173950 = true := by
  decide +kernel
def t173949 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t173949_ok : checkTreeNode 12 85 13 [1,4,0,0,11,3,7,0,9,6,2] [12] [] t173949 = true := by
  decide +kernel
def t173948 : CertTree := (.branch false t195093 [(2,t195094),(4,t195095)])
theorem t173948_ok : checkTreeNode 12 85 13 [1,4,0,11,0,3,7,12,9,6,2] [] [] t173948 = true := by
  dsimp only [t173948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195093_ok,t195094_ok,t195095_ok]
  decide +kernel
def t173947 : CertTree := (.conflictDup 4 6 8 10)
theorem t173947_ok : checkTreeNode 12 85 13 [1,4,0,11,12,3,7,0,9,6,2] [] [] t173947 = true := by
  decide +kernel
def t173946 : CertTree := (.conflictDup 0 3 8 11)
theorem t173946_ok : checkTreeNode 12 85 13 [1,4,12,11,0,3,7,0,9,6,2] [] [] t173946 = true := by
  decide +kernel
def t173945 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t173945_ok : checkTreeNode 12 85 13 [1,4,0,11,0,3,7,0,9,6,2] [12] [] t173945 = true := by
  decide +kernel
def t173944 : CertTree := (.conflictDup 4 7 7 9)
theorem t173944_ok : checkTreeNode 12 85 13 [1,4,0,0,11,3,7,9,12,6,2] [] [] t173944 = true := by
  decide +kernel
def t173943 : CertTree := (.branch false t195090 [(2,t195091),(8,t195092)])
theorem t173943_ok : checkTreeNode 12 85 13 [1,4,0,12,11,3,7,9,0,6,2] [] [] t173943 = true := by
  dsimp only [t173943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195090_ok,t195091_ok,t195092_ok]
  decide +kernel
def t173942 : CertTree := (.conflictDup 1 3 6 8)
theorem t173942_ok : checkTreeNode 12 85 13 [1,4,12,0,11,3,7,9,0,6,2] [] [] t173942 = true := by
  decide +kernel
def t173941 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t173941_ok : checkTreeNode 12 85 13 [1,4,0,0,11,3,7,9,0,6,2] [12] [] t173941 = true := by
  decide +kernel
def t173940 : CertTree := (.branch false t195087 [(2,t195088),(4,t195089)])
theorem t173940_ok : checkTreeNode 12 85 13 [1,4,0,11,0,3,7,9,12,6,2] [] [] t173940 = true := by
  dsimp only [t173940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195087_ok,t195088_ok,t195089_ok]
  decide +kernel
def t173939 : CertTree := (.branch false t195084 [(2,t195085),(8,t195086)])
theorem t173939_ok : checkTreeNode 12 85 13 [1,4,0,11,12,3,7,9,0,6,2] [] [] t173939 = true := by
  dsimp only [t173939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195084_ok,t195085_ok,t195086_ok]
  decide +kernel
def t173938 : CertTree := (.conflictDup 1 3 6 8)
theorem t173938_ok : checkTreeNode 12 85 13 [1,4,12,11,0,3,7,9,0,6,2] [] [] t173938 = true := by
  decide +kernel
def t173937 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t173937_ok : checkTreeNode 12 85 13 [1,4,0,11,0,3,7,9,0,6,2] [12] [] t173937 = true := by
  decide +kernel
def t173936 : CertTree := (.conflictDup 6 8 8 11)
theorem t173936_ok : checkTreeNode 12 85 13 [1,4,0,9,0,3,7,12,11,6,2] [] [] t173936 = true := by
  decide +kernel
def t173935 : CertTree := (.branch false t195081 [(2,t195082),(7,t195083)])
theorem t173935_ok : checkTreeNode 12 85 13 [1,4,0,9,12,3,7,0,11,6,2] [] [] t173935 = true := by
  dsimp only [t173935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195081_ok,t195082_ok,t195083_ok]
  decide +kernel
def t173934 : CertTree := (.conflictDup 0 3 8 10)
theorem t173934_ok : checkTreeNode 12 85 13 [1,4,12,9,0,3,7,0,11,6,2] [] [] t173934 = true := by
  decide +kernel
def t173933 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t173933_ok : checkTreeNode 12 85 13 [1,4,0,9,0,3,7,0,11,6,2] [12] [] t173933 = true := by
  decide +kernel
def t173932 : CertTree := (.conflictDup 6 8 8 10)
theorem t173932_ok : checkTreeNode 12 85 13 [1,4,0,9,0,3,7,11,12,6,2] [] [] t173932 = true := by
  decide +kernel
def t173931 : CertTree := (.conflictDup 3 5 5 8)
theorem t173931_ok : checkTreeNode 12 85 13 [1,4,0,9,12,3,7,11,0,6,2] [] [] t173931 = true := by
  decide +kernel
def t173930 : CertTree := (.conflictDup 2 4 5 8)
theorem t173930_ok : checkTreeNode 12 85 13 [1,4,12,9,0,3,7,11,0,6,2] [] [] t173930 = true := by
  decide +kernel
def t173929 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t173929_ok : checkTreeNode 12 85 13 [1,4,0,9,0,3,7,11,0,6,2] [12] [] t173929 = true := by
  decide +kernel
def t173928 : CertTree := (.conflictDup 3 5 8 11)
theorem t173928_ok : checkTreeNode 12 85 13 [1,4,0,9,11,3,7,0,12,6,2] [] [] t173928 = true := by
  decide +kernel
def t173927 : CertTree := (.branch false t195078 [(2,t195079),(8,t195080)])
theorem t173927_ok : checkTreeNode 12 85 13 [1,4,0,9,11,3,7,12,0,6,2] [] [] t173927 = true := by
  dsimp only [t173927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195078_ok,t195079_ok,t195080_ok]
  decide +kernel
def t173926 : CertTree := (.conflictDup 2 4 4 7)
theorem t173926_ok : checkTreeNode 12 85 13 [1,4,12,9,11,3,7,0,0,6,2] [] [] t173926 = true := by
  decide +kernel
def t173925 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t173925_ok : checkTreeNode 12 85 13 [1,4,0,9,11,3,7,0,0,6,2] [12] [] t173925 = true := by
  decide +kernel
def t173924 : CertTree := (.conflictDup 2 4 8 11)
theorem t173924_ok : checkTreeNode 12 85 13 [1,4,11,9,0,3,7,0,12,6,2] [] [] t173924 = true := by
  decide +kernel
def t173923 : CertTree := (.branch false t195075 [(4,t195076),(8,t195077)])
theorem t173923_ok : checkTreeNode 12 85 13 [1,4,11,9,0,3,7,12,0,6,2] [] [] t173923 = true := by
  dsimp only [t173923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195075_ok,t195076_ok,t195077_ok]
  decide +kernel
def t173922 : CertTree := (.conflictDup 1 3 4 6)
theorem t173922_ok : checkTreeNode 12 85 13 [1,4,11,9,12,3,7,0,0,6,2] [] [] t173922 = true := by
  decide +kernel
def t173921 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t173921_ok : checkTreeNode 12 85 13 [1,4,11,9,0,3,7,0,0,6,2] [12] [] t173921 = true := by
  decide +kernel
def t173920 : CertTree := (.conflictDup 5 7 8 10)
theorem t173920_ok : checkTreeNode 12 85 13 [1,4,0,0,7,3,12,11,9,6,2] [] [] t173920 = true := by
  decide +kernel
def t173919 : CertTree := (.branch false t195072 [(2,t195073),(6,t195074)])
theorem t173919_ok : checkTreeNode 12 85 13 [1,4,0,12,7,3,0,11,9,6,2] [] [] t173919 = true := by
  dsimp only [t173919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195072_ok,t195073_ok,t195074_ok]
  decide +kernel
def t173918 : CertTree := (.conflictDup 0 3 8 11)
theorem t173918_ok : checkTreeNode 12 85 13 [1,4,12,0,7,3,0,11,9,6,2] [] [] t173918 = true := by
  decide +kernel
def t173917 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173917_ok : checkTreeNode 12 85 13 [1,4,0,0,7,3,0,11,9,6,2] [12] [] t173917 = true := by
  decide +kernel
def t173916 : CertTree := (.conflictDup 4 7 7 9)
theorem t173916_ok : checkTreeNode 12 85 13 [1,4,0,0,7,3,11,12,9,6,2] [] [] t173916 = true := by
  decide +kernel
def t173915 : CertTree := (.branch false t195069 [(2,t195070),(7,t195071)])
theorem t173915_ok : checkTreeNode 12 85 13 [1,4,0,12,7,3,11,0,9,6,2] [] [] t173915 = true := by
  dsimp only [t173915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195069_ok,t195070_ok,t195071_ok]
  decide +kernel
def t173914 : CertTree := (.conflictDup 0 3 8 11)
theorem t173914_ok : checkTreeNode 12 85 13 [1,4,12,0,7,3,11,0,9,6,2] [] [] t173914 = true := by
  decide +kernel
def t173913 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t173913_ok : checkTreeNode 12 85 13 [1,4,0,0,7,3,11,0,9,6,2] [12] [] t173913 = true := by
  decide +kernel
def t173912 : CertTree := (.conflictDup 3 6 7 9)
theorem t173912_ok : checkTreeNode 12 85 13 [1,4,0,11,7,3,0,12,9,6,2] [] [] t173912 = true := by
  decide +kernel
def t173911 : CertTree := (.conflictDup 5 7 8 10)
theorem t173911_ok : checkTreeNode 12 85 13 [1,4,0,11,7,3,12,0,9,6,2] [] [] t173911 = true := by
  decide +kernel
def t173910 : CertTree := (.conflictDup 0 3 8 11)
theorem t173910_ok : checkTreeNode 12 85 13 [1,4,12,11,7,3,0,0,9,6,2] [] [] t173910 = true := by
  decide +kernel
def t173909 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t173909_ok : checkTreeNode 12 85 13 [1,4,0,11,7,3,0,0,9,6,2] [12] [] t173909 = true := by
  decide +kernel
def t173908 : CertTree := (.branch false t195066 [(2,t195067),(3,t195068)])
theorem t173908_ok : checkTreeNode 12 85 13 [1,4,0,0,7,3,12,9,11,6,2] [] [] t173908 = true := by
  dsimp only [t173908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195066_ok,t195067_ok,t195068_ok]
  decide +kernel
def t173907 : CertTree := (.conflictDup 3 5 8 11)
theorem t173907_ok : checkTreeNode 12 85 13 [1,4,0,12,7,3,0,9,11,6,2] [] [] t173907 = true := by
  decide +kernel
def t173906 : CertTree := (.conflictDup 0 3 8 10)
theorem t173906_ok : checkTreeNode 12 85 13 [1,4,12,0,7,3,0,9,11,6,2] [] [] t173906 = true := by
  decide +kernel
def t173905 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173905_ok : checkTreeNode 12 85 13 [1,4,0,0,7,3,0,9,11,6,2] [12] [] t173905 = true := by
  decide +kernel
def t173904 : CertTree := (.conflictDup 6 8 8 11)
theorem t173904_ok : checkTreeNode 12 85 13 [1,4,0,0,7,3,11,9,12,6,2] [] [] t173904 = true := by
  decide +kernel
def t173903 : CertTree := (.branch false t195063 [(2,t195064),(8,t195065)])
theorem t173903_ok : checkTreeNode 12 85 13 [1,4,0,12,7,3,11,9,0,6,2] [] [] t173903 = true := by
  dsimp only [t173903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195063_ok,t195064_ok,t195065_ok]
  decide +kernel
def t173902 : CertTree := (.branch false t195060 [(3,t195061),(8,t195062)])
theorem t173902_ok : checkTreeNode 12 85 13 [1,4,12,0,7,3,11,9,0,6,2] [] [] t173902 = true := by
  dsimp only [t173902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195060_ok,t195061_ok,t195062_ok]
  decide +kernel
def t173901 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t173901_ok : checkTreeNode 12 85 13 [1,4,0,0,7,3,11,9,0,6,2] [12] [] t173901 = true := by
  decide +kernel
def t173900 : CertTree := (.conflictDup 3 5 8 10)
theorem t173900_ok : checkTreeNode 12 85 13 [1,4,0,11,7,3,0,9,12,6,2] [] [] t173900 = true := by
  decide +kernel
def t173899 : CertTree := (.conflictDup 3 6 6 8)
theorem t173899_ok : checkTreeNode 12 85 13 [1,4,0,11,7,3,12,9,0,6,2] [] [] t173899 = true := by
  decide +kernel
def t173898 : CertTree := (.branch false t195057 [(6,t195058),(8,t195059)])
theorem t173898_ok : checkTreeNode 12 85 13 [1,4,12,11,7,3,0,9,0,6,2] [] [] t173898 = true := by
  dsimp only [t173898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195057_ok,t195058_ok,t195059_ok]
  decide +kernel
def t173897 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173897_ok : checkTreeNode 12 85 13 [1,4,0,11,7,3,0,9,0,6,2] [12] [] t173897 = true := by
  decide +kernel
def t173896 : CertTree := (.branch false t195054 [(3,t195055),(6,t195056)])
theorem t173896_ok : checkTreeNode 12 85 13 [1,4,11,0,7,3,0,9,12,6,2] [] [] t173896 = true := by
  dsimp only [t173896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195054_ok,t195055_ok,t195056_ok]
  decide +kernel
def t173895 : CertTree := (.conflictDup 1 3 5 7)
theorem t173895_ok : checkTreeNode 12 85 13 [1,4,11,0,7,3,12,9,0,6,2] [] [] t173895 = true := by
  decide +kernel
def t173894 : CertTree := (.branch false t195051 [(6,t195052),(8,t195053)])
theorem t173894_ok : checkTreeNode 12 85 13 [1,4,11,12,7,3,0,9,0,6,2] [] [] t173894 = true := by
  dsimp only [t173894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195051_ok,t195052_ok,t195053_ok]
  decide +kernel
def t173893 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173893_ok : checkTreeNode 12 85 13 [1,4,11,0,7,3,0,9,0,6,2] [12] [] t173893 = true := by
  decide +kernel
def t173892 : CertTree := (.branch false t195048 [(2,t195049),(6,t195050)])
theorem t173892_ok : checkTreeNode 12 85 13 [1,4,0,9,7,3,0,11,12,6,2] [] [] t173892 = true := by
  dsimp only [t173892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195048_ok,t195049_ok,t195050_ok]
  decide +kernel
def t173891 : CertTree := (.branch false t195045 [(2,t195046),(8,t195047)])
theorem t173891_ok : checkTreeNode 12 85 13 [1,4,0,9,7,3,12,11,0,6,2] [] [] t173891 = true := by
  dsimp only [t173891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195045_ok,t195046_ok,t195047_ok]
  decide +kernel
def t173890 : CertTree := (.conflictDup 1 3 3 5)
theorem t173890_ok : checkTreeNode 12 85 13 [1,4,12,9,7,3,0,11,0,6,2] [] [] t173890 = true := by
  decide +kernel
def t173889 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173889_ok : checkTreeNode 12 85 13 [1,4,0,9,7,3,0,11,0,6,2] [12] [] t173889 = true := by
  decide +kernel
def t173888 : CertTree := (.branch false t195042 [(2,t195043),(7,t195044)])
theorem t173888_ok : checkTreeNode 12 85 13 [1,4,0,9,7,3,11,0,12,6,2] [] [] t173888 = true := by
  dsimp only [t173888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195042_ok,t195043_ok,t195044_ok]
  decide +kernel
def t173887 : CertTree := (.branch false t195039 [(2,t195040),(8,t195041)])
theorem t173887_ok : checkTreeNode 12 85 13 [1,4,0,9,7,3,11,12,0,6,2] [] [] t173887 = true := by
  dsimp only [t173887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195039_ok,t195040_ok,t195041_ok]
  decide +kernel
def t173886 : CertTree := (.conflictDup 2 4 4 7)
theorem t173886_ok : checkTreeNode 12 85 13 [1,4,12,9,7,3,11,0,0,6,2] [] [] t173886 = true := by
  decide +kernel
def t173885 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t173885_ok : checkTreeNode 12 85 13 [1,4,0,9,7,3,11,0,0,6,2] [12] [] t173885 = true := by
  decide +kernel
def t139905 : CertTree := (.conflictDup 4 7 7 11)
theorem t139905_ok : checkTreeNode 12 85 12 [1,4,0,0,10,3,11,7,9,6,2] [] [] t139905 = true := by
  decide +kernel
def t139904 : CertTree := (.conflictDup 3 6 7 11)
theorem t139904_ok : checkTreeNode 12 85 12 [1,4,0,11,10,3,0,7,9,6,2] [] [] t139904 = true := by
  decide +kernel
def t139903 : CertTree := (.conflictDup 1 3 8 10)
theorem t139903_ok : checkTreeNode 12 85 12 [1,4,11,0,10,3,0,7,9,6,2] [] [] t139903 = true := by
  decide +kernel
def t139902 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t139902_ok : checkTreeNode 12 85 12 [1,4,0,0,10,3,0,7,9,6,2] [11] [] t139902 = true := by
  decide +kernel
def t139901 : CertTree := (.branch false t173970 [(2,t173971),(4,t173972)])
theorem t139901_ok : checkTreeNode 12 85 12 [1,4,0,10,0,3,11,7,9,6,2] [] [] t139901 = true := by
  dsimp only [t139901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173970_ok,t173971_ok,t173972_ok]
  decide +kernel
def t139900 : CertTree := (.conflictDup 3 6 7 11)
theorem t139900_ok : checkTreeNode 12 85 12 [1,4,0,10,11,3,0,7,9,6,2] [] [] t139900 = true := by
  decide +kernel
def t139899 : CertTree := (.conflictDup 1 3 8 10)
theorem t139899_ok : checkTreeNode 12 85 12 [1,4,11,10,0,3,0,7,9,6,2] [] [] t139899 = true := by
  decide +kernel
def t139898 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139898_ok : checkTreeNode 12 85 12 [1,4,0,10,0,3,0,7,9,6,2] [11] [] t139898 = true := by
  decide +kernel
def t139897 : CertTree := (.conflictDup 5 8 8 11)
theorem t139897_ok : checkTreeNode 12 85 12 [1,4,0,0,10,3,9,7,11,6,2] [] [] t139897 = true := by
  decide +kernel
def t139896 : CertTree := (.advance 5 7 t173969)
theorem t139896_ok : checkTreeNode 12 85 12 [1,4,0,11,10,3,9,7,0,6,2] [] [] t139896 = true := by
  dsimp only [t139896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173969_ok]
  decide +kernel
def t139895 : CertTree := (.conflictDup 0 3 6 8)
theorem t139895_ok : checkTreeNode 12 85 12 [1,4,11,0,10,3,9,7,0,6,2] [] [] t139895 = true := by
  decide +kernel
def t139894 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t139894_ok : checkTreeNode 12 85 12 [1,4,0,0,10,3,9,7,0,6,2] [11] [] t139894 = true := by
  decide +kernel
def t139893 : CertTree := (.conflictDup 5 8 8 11)
theorem t139893_ok : checkTreeNode 12 85 12 [1,4,0,10,0,3,9,7,11,6,2] [] [] t139893 = true := by
  decide +kernel
def t139892 : CertTree := (.advance 5 7 t173968)
theorem t139892_ok : checkTreeNode 12 85 12 [1,4,0,10,11,3,9,7,0,6,2] [] [] t139892 = true := by
  dsimp only [t139892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173968_ok]
  decide +kernel
def t139891 : CertTree := (.conflictDup 0 3 6 8)
theorem t139891_ok : checkTreeNode 12 85 12 [1,4,11,10,0,3,9,7,0,6,2] [] [] t139891 = true := by
  decide +kernel
def t139890 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t139890_ok : checkTreeNode 12 85 12 [1,4,0,10,0,3,9,7,0,6,2] [11] [] t139890 = true := by
  decide +kernel
def t139889 : CertTree := (.conflictDup 5 8 8 11)
theorem t139889_ok : checkTreeNode 12 85 12 [1,4,10,0,0,3,9,7,11,6,2] [] [] t139889 = true := by
  decide +kernel
def t139888 : CertTree := (.conflictDup 1 3 4 6)
theorem t139888_ok : checkTreeNode 12 85 12 [1,4,10,0,11,3,9,7,0,6,2] [] [] t139888 = true := by
  decide +kernel
def t139887 : CertTree := (.advance 5 7 t173967)
theorem t139887_ok : checkTreeNode 12 85 12 [1,4,10,11,0,3,9,7,0,6,2] [] [] t139887 = true := by
  dsimp only [t139887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173967_ok]
  decide +kernel
def t139886 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t139886_ok : checkTreeNode 12 85 12 [1,4,10,0,0,3,9,7,0,6,2] [11] [] t139886 = true := by
  decide +kernel
def t139885 : CertTree := (.conflictDup 6 8 8 11)
theorem t139885_ok : checkTreeNode 12 85 12 [1,4,0,0,9,3,11,7,10,6,2] [] [] t139885 = true := by
  decide +kernel
def t139884 : CertTree := (.conflictDup 3 6 7 10)
theorem t139884_ok : checkTreeNode 12 85 12 [1,4,0,11,9,3,0,7,10,6,2] [] [] t139884 = true := by
  decide +kernel
def t139883 : CertTree := (.conflictDup 0 3 8 10)
theorem t139883_ok : checkTreeNode 12 85 12 [1,4,11,0,9,3,0,7,10,6,2] [] [] t139883 = true := by
  decide +kernel
def t139882 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t139882_ok : checkTreeNode 12 85 12 [1,4,0,0,9,3,0,7,10,6,2] [11] [] t139882 = true := by
  decide +kernel
def t139881 : CertTree := (.conflictDup 6 8 8 10)
theorem t139881_ok : checkTreeNode 12 85 12 [1,4,0,0,9,3,10,7,11,6,2] [] [] t139881 = true := by
  decide +kernel
def t139880 : CertTree := (.conflictDup 3 5 5 8)
theorem t139880_ok : checkTreeNode 12 85 12 [1,4,0,11,9,3,10,7,0,6,2] [] [] t139880 = true := by
  decide +kernel
def t139879 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t139879_ok : checkTreeNode 12 85 12 [1,4,11,0,9,3,10,7,0,6,2] [] [] t139879 = true := by
  decide +kernel
def t139878 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t139878_ok : checkTreeNode 12 85 12 [1,4,0,0,9,3,10,7,0,6,2] [11] [] t139878 = true := by
  decide +kernel
def t139877 : CertTree := (.conflictDup 3 5 8 11)
theorem t139877_ok : checkTreeNode 12 85 12 [1,4,0,10,9,3,0,7,11,6,2] [] [] t139877 = true := by
  decide +kernel
def t139876 : CertTree := (.advance 4 6 t173966)
theorem t139876_ok : checkTreeNode 12 85 12 [1,4,0,10,9,3,11,7,0,6,2] [] [] t139876 = true := by
  dsimp only [t139876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173966_ok]
  decide +kernel
def t139875 : CertTree := (.advance 4 6 t173965)
theorem t139875_ok : checkTreeNode 12 85 12 [1,4,11,10,9,3,0,7,0,6,2] [] [] t139875 = true := by
  dsimp only [t139875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173965_ok]
  decide +kernel
def t139874 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t139874_ok : checkTreeNode 12 85 12 [1,4,0,10,9,3,0,7,0,6,2] [11] [] t139874 = true := by
  decide +kernel
def t139873 : CertTree := (.advance 4 6 t173964)
theorem t139873_ok : checkTreeNode 12 85 12 [1,4,10,0,9,3,0,7,11,6,2] [] [] t139873 = true := by
  dsimp only [t139873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173964_ok]
  decide +kernel
def t139872 : CertTree := (.conflictDup 1 3 5 7)
theorem t139872_ok : checkTreeNode 12 85 12 [1,4,10,0,9,3,11,7,0,6,2] [] [] t139872 = true := by
  decide +kernel
def t139871 : CertTree := (.advance 4 6 t173963)
theorem t139871_ok : checkTreeNode 12 85 12 [1,4,10,11,9,3,0,7,0,6,2] [] [] t139871 = true := by
  dsimp only [t139871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173963_ok]
  decide +kernel
def t139870 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t139870_ok : checkTreeNode 12 85 12 [1,4,10,0,9,3,0,7,0,6,2] [11] [] t139870 = true := by
  decide +kernel
def t139869 : CertTree := (.conflictDup 6 8 8 11)
theorem t139869_ok : checkTreeNode 12 85 12 [1,4,0,9,0,3,11,7,10,6,2] [] [] t139869 = true := by
  decide +kernel
def t139868 : CertTree := (.conflictDup 3 6 7 10)
theorem t139868_ok : checkTreeNode 12 85 12 [1,4,0,9,11,3,0,7,10,6,2] [] [] t139868 = true := by
  decide +kernel
def t139867 : CertTree := (.conflictDup 0 3 8 10)
theorem t139867_ok : checkTreeNode 12 85 12 [1,4,11,9,0,3,0,7,10,6,2] [] [] t139867 = true := by
  decide +kernel
def t139866 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139866_ok : checkTreeNode 12 85 12 [1,4,0,9,0,3,0,7,10,6,2] [11] [] t139866 = true := by
  decide +kernel
def t139865 : CertTree := (.conflictDup 6 8 8 10)
theorem t139865_ok : checkTreeNode 12 85 12 [1,4,0,9,0,3,10,7,11,6,2] [] [] t139865 = true := by
  decide +kernel
def t139864 : CertTree := (.conflictDup 3 5 5 8)
theorem t139864_ok : checkTreeNode 12 85 12 [1,4,0,9,11,3,10,7,0,6,2] [] [] t139864 = true := by
  decide +kernel
def t139863 : CertTree := (.conflictDup 2 4 5 8)
theorem t139863_ok : checkTreeNode 12 85 12 [1,4,11,9,0,3,10,7,0,6,2] [] [] t139863 = true := by
  decide +kernel
def t139862 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t139862_ok : checkTreeNode 12 85 12 [1,4,0,9,0,3,10,7,0,6,2] [11] [] t139862 = true := by
  decide +kernel
def t139861 : CertTree := (.conflictDup 3 5 8 11)
theorem t139861_ok : checkTreeNode 12 85 12 [1,4,0,9,10,3,0,7,11,6,2] [] [] t139861 = true := by
  decide +kernel
def t139860 : CertTree := (.branch false t173960 [(2,t173961),(8,t173962)])
theorem t139860_ok : checkTreeNode 12 85 12 [1,4,0,9,10,3,11,7,0,6,2] [] [] t139860 = true := by
  dsimp only [t139860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173960_ok,t173961_ok,t173962_ok]
  decide +kernel
def t139859 : CertTree := (.branch false t173957 [(6,t173958),(8,t173959)])
theorem t139859_ok : checkTreeNode 12 85 12 [1,4,11,9,10,3,0,7,0,6,2] [] [] t139859 = true := by
  dsimp only [t139859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173957_ok,t173958_ok,t173959_ok]
  decide +kernel
def t139858 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t139858_ok : checkTreeNode 12 85 12 [1,4,0,9,10,3,0,7,0,6,2] [11] [] t139858 = true := by
  decide +kernel
def t139857 : CertTree := (.conflictDup 2 4 8 11)
theorem t139857_ok : checkTreeNode 12 85 12 [1,4,10,9,0,3,0,7,11,6,2] [] [] t139857 = true := by
  decide +kernel
def t139856 : CertTree := (.conflictDup 1 3 5 7)
theorem t139856_ok : checkTreeNode 12 85 12 [1,4,10,9,0,3,11,7,0,6,2] [] [] t139856 = true := by
  decide +kernel
def t139855 : CertTree := (.conflictDup 1 3 4 6)
theorem t139855_ok : checkTreeNode 12 85 12 [1,4,10,9,11,3,0,7,0,6,2] [] [] t139855 = true := by
  decide +kernel
def t139854 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t139854_ok : checkTreeNode 12 85 12 [1,4,10,9,0,3,0,7,0,6,2] [11] [] t139854 = true := by
  decide +kernel
def t139853 : CertTree := (.conflictDup 6 8 8 11)
theorem t139853_ok : checkTreeNode 12 85 12 [1,4,9,0,0,3,11,7,10,6,2] [] [] t139853 = true := by
  decide +kernel
def t139852 : CertTree := (.conflictDup 0 3 4 6)
theorem t139852_ok : checkTreeNode 12 85 12 [1,4,9,0,11,3,0,7,10,6,2] [] [] t139852 = true := by
  decide +kernel
def t139851 : CertTree := (.conflictDup 0 4 7 11)
theorem t139851_ok : checkTreeNode 12 85 12 [1,4,9,11,0,3,0,7,10,6,2] [] [] t139851 = true := by
  decide +kernel
def t139850 : CertTree := (.dual 48 [(2,p 0x1724e62278c41852082902),(1,p 0x1320e61e68a41842082102),(2,p 0x1120e61e68841842082102),(3,p 0x111ce61a2908),(1,p 0x1ce7162108)] [])
theorem t139850_ok : checkTreeNode 12 85 12 [1,4,9,0,0,3,0,7,10,6,2] [11] [] t139850 = true := by
  decide +kernel
def t139849 : CertTree := (.conflictDup 2 4 8 11)
theorem t139849_ok : checkTreeNode 12 85 12 [1,4,9,10,0,3,0,7,11,6,2] [] [] t139849 = true := by
  decide +kernel
def t139848 : CertTree := (.conflictDup 0 3 5 7)
theorem t139848_ok : checkTreeNode 12 85 12 [1,4,9,10,0,3,11,7,0,6,2] [] [] t139848 = true := by
  decide +kernel
def t139847 : CertTree := (.conflictDup 0 3 4 6)
theorem t139847_ok : checkTreeNode 12 85 12 [1,4,9,10,11,3,0,7,0,6,2] [] [] t139847 = true := by
  decide +kernel
def t139846 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t139846_ok : checkTreeNode 12 85 12 [1,4,9,10,0,3,0,7,0,6,2] [11] [] t139846 = true := by
  decide +kernel
def t139845 : CertTree := (.branch false t173953 [(2,t173954),(3,t173955),(4,t173956)])
theorem t139845_ok : checkTreeNode 12 85 12 [1,4,0,0,0,3,7,11,9,6,2] [] [] t139845 = true := by
  dsimp only [t139845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173953_ok,t173954_ok,t173955_ok,t173956_ok]
  decide +kernel
def t139844 : CertTree := (.branch false t173949 [(2,t173950),(3,t173951),(7,t173952)])
theorem t139844_ok : checkTreeNode 12 85 12 [1,4,0,0,11,3,7,0,9,6,2] [] [] t139844 = true := by
  dsimp only [t139844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173949_ok,t173950_ok,t173951_ok,t173952_ok]
  decide +kernel
def t139843 : CertTree := (.branch false t173945 [(2,t173946),(4,t173947),(7,t173948)])
theorem t139843_ok : checkTreeNode 12 85 12 [1,4,0,11,0,3,7,0,9,6,2] [] [] t139843 = true := by
  dsimp only [t139843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173945_ok,t173946_ok,t173947_ok,t173948_ok]
  decide +kernel
def t139842 : CertTree := (.conflictDup 1 3 8 10)
theorem t139842_ok : checkTreeNode 12 85 12 [1,4,11,0,0,3,7,0,9,6,2] [] [] t139842 = true := by
  decide +kernel
def t139841 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t139841_ok : checkTreeNode 12 85 12 [1,4,0,0,0,3,7,0,9,6,2] [11] [] t139841 = true := by
  decide +kernel
def t139840 : CertTree := (.conflictDup 5 8 8 11)
theorem t139840_ok : checkTreeNode 12 85 12 [1,4,0,0,0,3,7,9,11,6,2] [] [] t139840 = true := by
  decide +kernel
def t139839 : CertTree := (.branch false t173941 [(2,t173942),(3,t173943),(8,t173944)])
theorem t139839_ok : checkTreeNode 12 85 12 [1,4,0,0,11,3,7,9,0,6,2] [] [] t139839 = true := by
  dsimp only [t139839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173941_ok,t173942_ok,t173943_ok,t173944_ok]
  decide +kernel
def t139838 : CertTree := (.branch false t173937 [(2,t173938),(4,t173939),(8,t173940)])
theorem t139838_ok : checkTreeNode 12 85 12 [1,4,0,11,0,3,7,9,0,6,2] [] [] t139838 = true := by
  dsimp only [t139838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173937_ok,t173938_ok,t173939_ok,t173940_ok]
  decide +kernel
def t139837 : CertTree := (.conflictDup 0 3 6 8)
theorem t139837_ok : checkTreeNode 12 85 12 [1,4,11,0,0,3,7,9,0,6,2] [] [] t139837 = true := by
  decide +kernel
def t139836 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t139836_ok : checkTreeNode 12 85 12 [1,4,0,0,0,3,7,9,0,6,2] [11] [] t139836 = true := by
  decide +kernel
def t139835 : CertTree := (.branch false t173933 [(2,t173934),(4,t173935),(7,t173936)])
theorem t139835_ok : checkTreeNode 12 85 12 [1,4,0,9,0,3,7,0,11,6,2] [] [] t139835 = true := by
  dsimp only [t139835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173933_ok,t173934_ok,t173935_ok,t173936_ok]
  decide +kernel
def t139834 : CertTree := (.branch false t173929 [(2,t173930),(4,t173931),(8,t173932)])
theorem t139834_ok : checkTreeNode 12 85 12 [1,4,0,9,0,3,7,11,0,6,2] [] [] t139834 = true := by
  dsimp only [t139834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173929_ok,t173930_ok,t173931_ok,t173932_ok]
  decide +kernel
def t139833 : CertTree := (.branch false t173925 [(2,t173926),(7,t173927),(8,t173928)])
theorem t139833_ok : checkTreeNode 12 85 12 [1,4,0,9,11,3,7,0,0,6,2] [] [] t139833 = true := by
  dsimp only [t139833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173925_ok,t173926_ok,t173927_ok,t173928_ok]
  decide +kernel
def t139832 : CertTree := (.branch false t173921 [(4,t173922),(7,t173923),(8,t173924)])
theorem t139832_ok : checkTreeNode 12 85 12 [1,4,11,9,0,3,7,0,0,6,2] [] [] t139832 = true := by
  dsimp only [t139832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173921_ok,t173922_ok,t173923_ok,t173924_ok]
  decide +kernel
def t139831 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t139831_ok : checkTreeNode 12 85 12 [1,4,0,9,0,3,7,0,0,6,2] [11] [] t139831 = true := by
  decide +kernel
def t139830 : CertTree := (.branch false t173917 [(2,t173918),(3,t173919),(6,t173920)])
theorem t139830_ok : checkTreeNode 12 85 12 [1,4,0,0,7,3,0,11,9,6,2] [] [] t139830 = true := by
  dsimp only [t139830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173917_ok,t173918_ok,t173919_ok,t173920_ok]
  decide +kernel
def t139829 : CertTree := (.branch false t173913 [(2,t173914),(3,t173915),(7,t173916)])
theorem t139829_ok : checkTreeNode 12 85 12 [1,4,0,0,7,3,11,0,9,6,2] [] [] t139829 = true := by
  dsimp only [t139829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173913_ok,t173914_ok,t173915_ok,t173916_ok]
  decide +kernel
def t139828 : CertTree := (.branch false t173909 [(2,t173910),(6,t173911),(7,t173912)])
theorem t139828_ok : checkTreeNode 12 85 12 [1,4,0,11,7,3,0,0,9,6,2] [] [] t139828 = true := by
  dsimp only [t139828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173909_ok,t173910_ok,t173911_ok,t173912_ok]
  decide +kernel
def t139827 : CertTree := (.conflictDup 1 3 8 10)
theorem t139827_ok : checkTreeNode 12 85 12 [1,4,11,0,7,3,0,0,9,6,2] [] [] t139827 = true := by
  decide +kernel
def t139826 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t139826_ok : checkTreeNode 12 85 12 [1,4,0,0,7,3,0,0,9,6,2] [11] [] t139826 = true := by
  decide +kernel
def t139825 : CertTree := (.branch false t173905 [(2,t173906),(3,t173907),(6,t173908)])
theorem t139825_ok : checkTreeNode 12 85 12 [1,4,0,0,7,3,0,9,11,6,2] [] [] t139825 = true := by
  dsimp only [t139825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173905_ok,t173906_ok,t173907_ok,t173908_ok]
  decide +kernel
def t139824 : CertTree := (.branch false t173901 [(2,t173902),(3,t173903),(8,t173904)])
theorem t139824_ok : checkTreeNode 12 85 12 [1,4,0,0,7,3,11,9,0,6,2] [] [] t139824 = true := by
  dsimp only [t139824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173901_ok,t173902_ok,t173903_ok,t173904_ok]
  decide +kernel
def t139823 : CertTree := (.branch false t173897 [(2,t173898),(6,t173899),(8,t173900)])
theorem t139823_ok : checkTreeNode 12 85 12 [1,4,0,11,7,3,0,9,0,6,2] [] [] t139823 = true := by
  dsimp only [t139823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173897_ok,t173898_ok,t173899_ok,t173900_ok]
  decide +kernel
def t139822 : CertTree := (.branch false t173893 [(3,t173894),(6,t173895),(8,t173896)])
theorem t139822_ok : checkTreeNode 12 85 12 [1,4,11,0,7,3,0,9,0,6,2] [] [] t139822 = true := by
  dsimp only [t139822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173893_ok,t173894_ok,t173895_ok,t173896_ok]
  decide +kernel
def t139821 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t139821_ok : checkTreeNode 12 85 12 [1,4,0,0,7,3,0,9,0,6,2] [11] [] t139821 = true := by
  decide +kernel
def t139820 : CertTree := (.conflictDup 3 6 8 11)
theorem t139820_ok : checkTreeNode 12 85 12 [1,4,0,9,7,3,0,0,11,6,2] [] [] t139820 = true := by
  decide +kernel
def t139819 : CertTree := (.branch false t173889 [(2,t173890),(6,t173891),(8,t173892)])
theorem t139819_ok : checkTreeNode 12 85 12 [1,4,0,9,7,3,0,11,0,6,2] [] [] t139819 = true := by
  dsimp only [t139819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173889_ok,t173890_ok,t173891_ok,t173892_ok]
  decide +kernel
def t139818 : CertTree := (.branch false t173885 [(2,t173886),(7,t173887),(8,t173888)])
theorem t139818_ok : checkTreeNode 12 85 12 [1,4,0,9,7,3,11,0,0,6,2] [] [] t139818 = true := by
  dsimp only [t139818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173885_ok,t173886_ok,t173887_ok,t173888_ok]
  decide +kernel
def t139817 : CertTree := (.conflictDup 0 3 3 5)
theorem t139817_ok : checkTreeNode 12 85 12 [1,4,11,9,7,3,0,0,0,6,2] [] [] t139817 = true := by
  decide +kernel
def t139816 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t139816_ok : checkTreeNode 12 85 12 [1,4,0,9,7,3,0,0,0,6,2] [11] [] t139816 = true := by
  decide +kernel
def t101049 : CertTree := (.conflictDup 6 8 8 11)
theorem t101049_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,10,7,9,6,2] [] [] t101049 = true := by
  decide +kernel
def t101048 : CertTree := (.branch false t139902 [(2,t139903),(3,t139904),(6,t139905)])
theorem t101048_ok : checkTreeNode 12 85 11 [1,4,0,0,10,3,0,7,9,6,2] [] [] t101048 = true := by
  dsimp only [t101048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139902_ok,t139903_ok,t139904_ok,t139905_ok]
  decide +kernel
def t101047 : CertTree := (.branch false t139898 [(2,t139899),(4,t139900),(6,t139901)])
theorem t101047_ok : checkTreeNode 12 85 11 [1,4,0,10,0,3,0,7,9,6,2] [] [] t101047 = true := by
  dsimp only [t101047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139898_ok,t139899_ok,t139900_ok,t139901_ok]
  decide +kernel
def t101046 : CertTree := (.conflictDup 0 3 8 10)
theorem t101046_ok : checkTreeNode 12 85 11 [1,4,10,0,0,3,0,7,9,6,2] [] [] t101046 = true := by
  decide +kernel
def t101045 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t101045_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,0,7,9,6,2] [10] [] t101045 = true := by
  decide +kernel
def t101044 : CertTree := (.conflictDup 6 8 8 10)
theorem t101044_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,9,7,10,6,2] [] [] t101044 = true := by
  decide +kernel
def t101043 : CertTree := (.branch false t139894 [(2,t139895),(3,t139896),(8,t139897)])
theorem t101043_ok : checkTreeNode 12 85 11 [1,4,0,0,10,3,9,7,0,6,2] [] [] t101043 = true := by
  dsimp only [t101043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139894_ok,t139895_ok,t139896_ok,t139897_ok]
  decide +kernel
def t101042 : CertTree := (.branch false t139890 [(2,t139891),(4,t139892),(8,t139893)])
theorem t101042_ok : checkTreeNode 12 85 11 [1,4,0,10,0,3,9,7,0,6,2] [] [] t101042 = true := by
  dsimp only [t101042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139890_ok,t139891_ok,t139892_ok,t139893_ok]
  decide +kernel
def t101041 : CertTree := (.branch false t139886 [(3,t139887),(4,t139888),(8,t139889)])
theorem t101041_ok : checkTreeNode 12 85 11 [1,4,10,0,0,3,9,7,0,6,2] [] [] t101041 = true := by
  dsimp only [t101041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139886_ok,t139887_ok,t139888_ok,t139889_ok]
  decide +kernel
def t101040 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t101040_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,9,7,0,6,2] [10] [] t101040 = true := by
  decide +kernel
def t101039 : CertTree := (.branch false t139882 [(2,t139883),(3,t139884),(6,t139885)])
theorem t101039_ok : checkTreeNode 12 85 11 [1,4,0,0,9,3,0,7,10,6,2] [] [] t101039 = true := by
  dsimp only [t101039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139882_ok,t139883_ok,t139884_ok,t139885_ok]
  decide +kernel
def t101038 : CertTree := (.branch false t139878 [(2,t139879),(3,t139880),(8,t139881)])
theorem t101038_ok : checkTreeNode 12 85 11 [1,4,0,0,9,3,10,7,0,6,2] [] [] t101038 = true := by
  dsimp only [t101038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139878_ok,t139879_ok,t139880_ok,t139881_ok]
  decide +kernel
def t101037 : CertTree := (.branch false t139874 [(2,t139875),(6,t139876),(8,t139877)])
theorem t101037_ok : checkTreeNode 12 85 11 [1,4,0,10,9,3,0,7,0,6,2] [] [] t101037 = true := by
  dsimp only [t101037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139874_ok,t139875_ok,t139876_ok,t139877_ok]
  decide +kernel
def t101036 : CertTree := (.branch false t139870 [(3,t139871),(6,t139872),(8,t139873)])
theorem t101036_ok : checkTreeNode 12 85 11 [1,4,10,0,9,3,0,7,0,6,2] [] [] t101036 = true := by
  dsimp only [t101036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139870_ok,t139871_ok,t139872_ok,t139873_ok]
  decide +kernel
def t101035 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t101035_ok : checkTreeNode 12 85 11 [1,4,0,0,9,3,0,7,0,6,2] [10] [] t101035 = true := by
  decide +kernel
def t101034 : CertTree := (.branch false t139866 [(2,t139867),(4,t139868),(6,t139869)])
theorem t101034_ok : checkTreeNode 12 85 11 [1,4,0,9,0,3,0,7,10,6,2] [] [] t101034 = true := by
  dsimp only [t101034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139866_ok,t139867_ok,t139868_ok,t139869_ok]
  decide +kernel
def t101033 : CertTree := (.branch false t139862 [(2,t139863),(4,t139864),(8,t139865)])
theorem t101033_ok : checkTreeNode 12 85 11 [1,4,0,9,0,3,10,7,0,6,2] [] [] t101033 = true := by
  dsimp only [t101033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139862_ok,t139863_ok,t139864_ok,t139865_ok]
  decide +kernel
def t101032 : CertTree := (.branch false t139858 [(2,t139859),(6,t139860),(8,t139861)])
theorem t101032_ok : checkTreeNode 12 85 11 [1,4,0,9,10,3,0,7,0,6,2] [] [] t101032 = true := by
  dsimp only [t101032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139858_ok,t139859_ok,t139860_ok,t139861_ok]
  decide +kernel
def t101031 : CertTree := (.branch false t139854 [(4,t139855),(6,t139856),(8,t139857)])
theorem t101031_ok : checkTreeNode 12 85 11 [1,4,10,9,0,3,0,7,0,6,2] [] [] t101031 = true := by
  dsimp only [t101031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139854_ok,t139855_ok,t139856_ok,t139857_ok]
  decide +kernel
def t101030 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101030_ok : checkTreeNode 12 85 11 [1,4,0,9,0,3,0,7,0,6,2] [10] [] t101030 = true := by
  decide +kernel
def t101029 : CertTree := (.branch false t139850 [(3,t139851),(4,t139852),(6,t139853)])
theorem t101029_ok : checkTreeNode 12 85 11 [1,4,9,0,0,3,0,7,10,6,2] [] [] t101029 = true := by
  dsimp only [t101029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139850_ok,t139851_ok,t139852_ok,t139853_ok]
  decide +kernel
def t101028 : CertTree := (.conflictDup 1 3 5 7)
theorem t101028_ok : checkTreeNode 12 85 11 [1,4,9,0,0,3,10,7,0,6,2] [] [] t101028 = true := by
  decide +kernel
def t101027 : CertTree := (.conflictDup 1 3 4 6)
theorem t101027_ok : checkTreeNode 12 85 11 [1,4,9,0,10,3,0,7,0,6,2] [] [] t101027 = true := by
  decide +kernel
def t101026 : CertTree := (.branch false t139846 [(4,t139847),(6,t139848),(8,t139849)])
theorem t101026_ok : checkTreeNode 12 85 11 [1,4,9,10,0,3,0,7,0,6,2] [] [] t101026 = true := by
  dsimp only [t101026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139846_ok,t139847_ok,t139848_ok,t139849_ok]
  decide +kernel
def t101025 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t101025_ok : checkTreeNode 12 85 11 [1,4,9,0,0,3,0,7,0,6,2] [10] [] t101025 = true := by
  decide +kernel
def t101024 : CertTree := (.branch false t139841 [(2,t139842),(3,t139843),(4,t139844),(7,t139845)])
theorem t101024_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,7,0,9,6,2] [] [] t101024 = true := by
  dsimp only [t101024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139841_ok,t139842_ok,t139843_ok,t139844_ok,t139845_ok]
  decide +kernel
def t101023 : CertTree := (.branch false t139836 [(2,t139837),(3,t139838),(4,t139839),(8,t139840)])
theorem t101023_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,7,9,0,6,2] [] [] t101023 = true := by
  dsimp only [t101023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139836_ok,t139837_ok,t139838_ok,t139839_ok,t139840_ok]
  decide +kernel
def t101022 : CertTree := (.branch false t139831 [(2,t139832),(4,t139833),(7,t139834),(8,t139835)])
theorem t101022_ok : checkTreeNode 12 85 11 [1,4,0,9,0,3,7,0,0,6,2] [] [] t101022 = true := by
  dsimp only [t101022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139831_ok,t139832_ok,t139833_ok,t139834_ok,t139835_ok]
  decide +kernel
def t101021 : CertTree := (.branch false t139826 [(2,t139827),(3,t139828),(6,t139829),(7,t139830)])
theorem t101021_ok : checkTreeNode 12 85 11 [1,4,0,0,7,3,0,0,9,6,2] [] [] t101021 = true := by
  dsimp only [t101021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139826_ok,t139827_ok,t139828_ok,t139829_ok,t139830_ok]
  decide +kernel
def t101020 : CertTree := (.branch false t139821 [(2,t139822),(3,t139823),(6,t139824),(8,t139825)])
theorem t101020_ok : checkTreeNode 12 85 11 [1,4,0,0,7,3,0,9,0,6,2] [] [] t101020 = true := by
  dsimp only [t101020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139821_ok,t139822_ok,t139823_ok,t139824_ok,t139825_ok]
  decide +kernel
def t101019 : CertTree := (.branch false t139816 [(2,t139817),(6,t139818),(7,t139819),(8,t139820)])
theorem t101019_ok : checkTreeNode 12 85 11 [1,4,0,9,7,3,0,0,0,6,2] [] [] t101019 = true := by
  dsimp only [t101019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139816_ok,t139817_ok,t139818_ok,t139819_ok,t139820_ok]
  decide +kernel
def t63103 : CertTree := (.branch false t101045 [(2,t101046),(3,t101047),(4,t101048),(6,t101049)])
theorem t63103_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,0,7,9,6,2] [] [] t63103 = true := by
  dsimp only [t63103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101045_ok,t101046_ok,t101047_ok,t101048_ok,t101049_ok]
  decide +kernel
def t63102 : CertTree := (.branch false t101040 [(2,t101041),(3,t101042),(4,t101043),(8,t101044)])
theorem t63102_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,9,7,0,6,2] [] [] t63102 = true := by
  dsimp only [t63102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101040_ok,t101041_ok,t101042_ok,t101043_ok,t101044_ok]
  decide +kernel
def t63101 : CertTree := (.branch false t101035 [(2,t101036),(3,t101037),(6,t101038),(8,t101039)])
theorem t63101_ok : checkTreeNode 12 85 10 [1,4,0,0,9,3,0,7,0,6,2] [] [] t63101 = true := by
  dsimp only [t63101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101035_ok,t101036_ok,t101037_ok,t101038_ok,t101039_ok]
  decide +kernel
def t63100 : CertTree := (.branch false t101030 [(2,t101031),(4,t101032),(6,t101033),(8,t101034)])
theorem t63100_ok : checkTreeNode 12 85 10 [1,4,0,9,0,3,0,7,0,6,2] [] [] t63100 = true := by
  dsimp only [t63100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101030_ok,t101031_ok,t101032_ok,t101033_ok,t101034_ok]
  decide +kernel
def t63099 : CertTree := (.branch false t101025 [(3,t101026),(4,t101027),(6,t101028),(8,t101029)])
theorem t63099_ok : checkTreeNode 12 85 10 [1,4,9,0,0,3,0,7,0,6,2] [] [] t63099 = true := by
  dsimp only [t63099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101025_ok,t101026_ok,t101027_ok,t101028_ok,t101029_ok]
  decide +kernel
def t63098 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t63098_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,0,7,0,6,2] [9] [] t63098 = true := by
  decide +kernel
def t63097 : CertTree := (.advance 5 7 t101024)
theorem t63097_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,7,0,9,6,2] [] [] t63097 = true := by
  dsimp only [t63097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101024_ok]
  decide +kernel
def t63096 : CertTree := (.advance 5 7 t101023)
theorem t63096_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,7,9,0,6,2] [] [] t63096 = true := by
  dsimp only [t63096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101023_ok]
  decide +kernel
def t63095 : CertTree := (.dual 1 [(1,p 0x1321081218c6)] [])
theorem t63095_ok : checkTreeNode 12 85 10 [1,4,0,0,9,3,7,0,0,6,2] [] [] t63095 = true := by
  decide +kernel
def t63094 : CertTree := (.advance 5 7 t101022)
theorem t63094_ok : checkTreeNode 12 85 10 [1,4,0,9,0,3,7,0,0,6,2] [] [] t63094 = true := by
  dsimp only [t63094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101022_ok]
  decide +kernel
def t63093 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t63093_ok : checkTreeNode 12 85 10 [1,4,9,0,0,3,7,0,0,6,2] [] [] t63093 = true := by
  decide +kernel
def t63092 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t63092_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,7,0,0,6,2] [9] [] t63092 = true := by
  decide +kernel
def t63091 : CertTree := (.advance 4 6 t101021)
theorem t63091_ok : checkTreeNode 12 85 10 [1,4,0,0,7,3,0,0,9,6,2] [] [] t63091 = true := by
  dsimp only [t63091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101021_ok]
  decide +kernel
def t63090 : CertTree := (.advance 4 6 t101020)
theorem t63090_ok : checkTreeNode 12 85 10 [1,4,0,0,7,3,0,9,0,6,2] [] [] t63090 = true := by
  dsimp only [t63090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101020_ok]
  decide +kernel
def t63089 : CertTree := (.dual 1 [(1,p 0x1321081218c6)] [])
theorem t63089_ok : checkTreeNode 12 85 10 [1,4,0,0,7,3,9,0,0,6,2] [] [] t63089 = true := by
  decide +kernel
def t63088 : CertTree := (.advance 4 6 t101019)
theorem t63088_ok : checkTreeNode 12 85 10 [1,4,0,9,7,3,0,0,0,6,2] [] [] t63088 = true := by
  dsimp only [t63088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101019_ok]
  decide +kernel
def t63087 : CertTree := (.dual 1 [(1,p 0x1344739c2108)] [])
theorem t63087_ok : checkTreeNode 12 85 10 [1,4,9,0,7,3,0,0,0,6,2] [] [] t63087 = true := by
  decide +kernel
def t63086 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t63086_ok : checkTreeNode 12 85 10 [1,4,0,0,7,3,0,0,0,6,2] [9] [] t63086 = true := by
  decide +kernel
def t33663 : CertTree := (.branch false t63098 [(2,t63099),(3,t63100),(4,t63101),(6,t63102),(8,t63103)])
theorem t33663_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,0,7,0,6,2] [] [] t33663 = true := by
  dsimp only [t33663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63098_ok,t63099_ok,t63100_ok,t63101_ok,t63102_ok,t63103_ok]
  decide +kernel
def t33662 : CertTree := (.branch false t63092 [(2,t63093),(3,t63094),(4,t63095),(7,t63096),(8,t63097)])
theorem t33662_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,7,0,0,6,2] [] [] t33662 = true := by
  dsimp only [t33662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63092_ok,t63093_ok,t63094_ok,t63095_ok,t63096_ok,t63097_ok]
  decide +kernel
def t33661 : CertTree := (.branch false t63086 [(2,t63087),(3,t63088),(6,t63089),(7,t63090),(8,t63091)])
theorem t33661_ok : checkTreeNode 12 85 9 [1,4,0,0,7,3,0,0,0,6,2] [] [] t33661 = true := by
  dsimp only [t33661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63086_ok,t63087_ok,t63088_ok,t63089_ok,t63090_ok,t63091_ok]
  decide +kernel
def t16884 : CertTree := (.advance 9 11 t33663)
theorem t16884_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,0,7,0,6,2] [] [] t16884 = true := by
  dsimp only [t16884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33663_ok]
  decide +kernel
def t16883 : CertTree := (.advance 9 11 t33662)
theorem t16883_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,7,0,0,6,2] [] [] t16883 = true := by
  dsimp only [t16883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33662_ok]
  decide +kernel
def t16882 : CertTree := (.advance 9 11 t33661)
theorem t16882_ok : checkTreeNode 12 85 8 [1,4,0,0,7,3,0,0,0,6,2] [] [] t16882 = true := by
  dsimp only [t16882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33661_ok]
  decide +kernel
end Pure12L85
