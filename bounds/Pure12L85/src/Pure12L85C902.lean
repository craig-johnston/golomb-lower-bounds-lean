import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207498 : CertTree := (.conflictDup 6 8 8 10)
theorem t207498_ok : checkTreeNode 12 85 15 [4,1,12,0,3,7,11,9,14,6,2] [] [] t207498 = true := by
  decide +kernel
def t207497 : CertTree := (.conflictDup 1 4 5 8)
theorem t207497_ok : checkTreeNode 12 85 15 [4,1,12,14,3,7,11,9,0,6,2] [] [] t207497 = true := by
  decide +kernel
def t207496 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207496_ok : checkTreeNode 12 85 15 [4,1,12,0,3,7,11,9,0,6,2] [14] [] t207496 = true := by
  decide +kernel
def t207480 : CertTree := (.conflictDup 5 7 7 9)
theorem t207480_ok : checkTreeNode 12 85 15 [4,1,0,3,9,11,10,14,7,6,2] [] [] t207480 = true := by
  decide +kernel
def t207479 : CertTree := (.conflictDup 1 3 8 11)
theorem t207479_ok : checkTreeNode 12 85 15 [4,1,14,3,9,11,10,0,7,6,2] [] [] t207479 = true := by
  decide +kernel
def t207478 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207478_ok : checkTreeNode 12 85 15 [4,1,0,3,9,11,10,0,7,6,2] [14] [] t207478 = true := by
  decide +kernel
def t207477 : CertTree := (.conflictDup 5 7 7 9)
theorem t207477_ok : checkTreeNode 12 85 15 [4,1,0,3,9,10,11,14,7,6,2] [] [] t207477 = true := by
  decide +kernel
def t207476 : CertTree := (.conflictDup 1 3 8 11)
theorem t207476_ok : checkTreeNode 12 85 15 [4,1,14,3,9,10,11,0,7,6,2] [] [] t207476 = true := by
  decide +kernel
def t207475 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207475_ok : checkTreeNode 12 85 15 [4,1,0,3,9,10,11,0,7,6,2] [14] [] t207475 = true := by
  decide +kernel
def t207474 : CertTree := (.conflictDup 0 3 8 11)
theorem t207474_ok : checkTreeNode 12 85 15 [4,1,14,3,10,12,9,7,11,6,2] [] [] t207474 = true := by
  decide +kernel
def t207473 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207473_ok : checkTreeNode 12 85 15 [4,1,0,3,10,12,9,7,11,6,2] [14] [] t207473 = true := by
  decide +kernel
def t200483 : CertTree := (.conflictDup 3 6 6 8)
theorem t200483_ok : checkTreeNode 12 85 14 [4,1,0,13,3,7,12,11,9,6,2] [] [] t200483 = true := by
  decide +kernel
def t200482 : CertTree := (.dual 2 [(1,p 0x2908)] [])
theorem t200482_ok : checkTreeNode 12 85 14 [4,1,13,0,3,7,12,11,9,6,2] [] [] t200482 = true := by
  decide +kernel
def t200481 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t200481_ok : checkTreeNode 12 85 14 [4,1,0,0,3,7,12,11,9,6,2] [13] [] t200481 = true := by
  decide +kernel
def t200480 : CertTree := (.conflictDup 5 7 7 9)
theorem t200480_ok : checkTreeNode 12 85 14 [4,1,0,12,3,7,13,9,11,6,2] [] [] t200480 = true := by
  decide +kernel
def t200479 : CertTree := (.conflictDup 2 5 7 11)
theorem t200479_ok : checkTreeNode 12 85 14 [4,1,13,12,3,7,0,9,11,6,2] [] [] t200479 = true := by
  decide +kernel
def t200478 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t200478_ok : checkTreeNode 12 85 14 [4,1,0,12,3,7,0,9,11,6,2] [13] [] t200478 = true := by
  decide +kernel
def t200477 : CertTree := (.conflictDup 4 7 8 11)
theorem t200477_ok : checkTreeNode 12 85 14 [4,1,0,12,3,7,11,9,13,6,2] [] [] t200477 = true := by
  decide +kernel
def t200476 : CertTree := (.conflictDup 0 3 5 7)
theorem t200476_ok : checkTreeNode 12 85 14 [4,1,13,12,3,7,11,9,0,6,2] [] [] t200476 = true := by
  decide +kernel
def t200475 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200475_ok : checkTreeNode 12 85 14 [4,1,0,12,3,7,11,9,0,6,2] [13] [] t200475 = true := by
  decide +kernel
def t200474 : CertTree := (.branch false t207496 [(3,t207497),(8,t207498)])
theorem t200474_ok : checkTreeNode 12 85 14 [4,1,12,0,3,7,11,9,0,6,2] [] [] t200474 = true := by
  dsimp only [t200474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207496_ok,t207497_ok,t207498_ok]
  decide +kernel
def t200473 : CertTree := (.conflictDup 4 7 8 10)
theorem t200473_ok : checkTreeNode 12 85 14 [4,1,0,12,3,7,9,11,13,6,2] [] [] t200473 = true := by
  decide +kernel
def t200472 : CertTree := (.conflictDup 0 4 4 8)
theorem t200472_ok : checkTreeNode 12 85 14 [4,1,13,12,3,7,9,11,0,6,2] [] [] t200472 = true := by
  decide +kernel
def t200471 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200471_ok : checkTreeNode 12 85 14 [4,1,0,12,3,7,9,11,0,6,2] [13] [] t200471 = true := by
  decide +kernel
def t200447 : CertTree := (.branch false t207478 [(2,t207479),(7,t207480)])
theorem t200447_ok : checkTreeNode 12 85 14 [4,1,0,3,9,11,10,0,7,6,2] [] [] t200447 = true := by
  dsimp only [t200447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207478_ok,t207479_ok,t207480_ok]
  decide +kernel
def t200446 : CertTree := (.branch false t207475 [(2,t207476),(7,t207477)])
theorem t200446_ok : checkTreeNode 12 85 14 [4,1,0,3,9,10,11,0,7,6,2] [] [] t200446 = true := by
  dsimp only [t200446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207475_ok,t207476_ok,t207477_ok]
  decide +kernel
def t200445 : CertTree := (.branch false t207473 [(2,t207474)])
theorem t200445_ok : checkTreeNode 12 85 14 [4,1,0,3,10,12,9,7,11,6,2] [] [] t200445 = true := by
  dsimp only [t200445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207473_ok,t207474_ok]
  decide +kernel
def t200444 : CertTree := (.conflictDup 5 7 8 11)
theorem t200444_ok : checkTreeNode 12 85 14 [4,1,0,3,9,11,10,7,13,6,2] [] [] t200444 = true := by
  decide +kernel
def t200443 : CertTree := (.conflictDup 1 4 6 8)
theorem t200443_ok : checkTreeNode 12 85 14 [4,1,13,3,9,11,10,7,0,6,2] [] [] t200443 = true := by
  decide +kernel
def t200442 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200442_ok : checkTreeNode 12 85 14 [4,1,0,3,9,11,10,7,0,6,2] [13] [] t200442 = true := by
  decide +kernel
def t200441 : CertTree := (.conflictDup 5 7 8 11)
theorem t200441_ok : checkTreeNode 12 85 14 [4,1,0,3,9,10,11,7,13,6,2] [] [] t200441 = true := by
  decide +kernel
def t200440 : CertTree := (.conflictDup 0 3 6 8)
theorem t200440_ok : checkTreeNode 12 85 14 [4,1,13,3,9,10,11,7,0,6,2] [] [] t200440 = true := by
  decide +kernel
def t200439 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200439_ok : checkTreeNode 12 85 14 [4,1,0,3,9,10,11,7,0,6,2] [13] [] t200439 = true := by
  decide +kernel
def t184161 : CertTree := (.branch false t200481 [(2,t200482),(3,t200483)])
theorem t184161_ok : checkTreeNode 12 85 13 [4,1,0,0,3,7,12,11,9,6,2] [] [] t184161 = true := by
  dsimp only [t184161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200481_ok,t200482_ok,t200483_ok]
  decide +kernel
def t184160 : CertTree := (.conflictDup 3 5 8 10)
theorem t184160_ok : checkTreeNode 12 85 13 [4,1,0,12,3,7,0,11,9,6,2] [] [] t184160 = true := by
  decide +kernel
def t184159 : CertTree := (.conflictDup 0 3 8 11)
theorem t184159_ok : checkTreeNode 12 85 13 [4,1,12,0,3,7,0,11,9,6,2] [] [] t184159 = true := by
  decide +kernel
def t184158 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t184158_ok : checkTreeNode 12 85 13 [4,1,0,0,3,7,0,11,9,6,2] [12] [] t184158 = true := by
  decide +kernel
def t184157 : CertTree := (.conflictDup 5 7 8 11)
theorem t184157_ok : checkTreeNode 12 85 13 [4,1,0,0,3,7,12,9,11,6,2] [] [] t184157 = true := by
  decide +kernel
def t184156 : CertTree := (.branch false t200478 [(2,t200479),(6,t200480)])
theorem t184156_ok : checkTreeNode 12 85 13 [4,1,0,12,3,7,0,9,11,6,2] [] [] t184156 = true := by
  dsimp only [t184156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200478_ok,t200479_ok,t200480_ok]
  decide +kernel
def t184155 : CertTree := (.conflictDup 0 3 8 10)
theorem t184155_ok : checkTreeNode 12 85 13 [4,1,12,0,3,7,0,9,11,6,2] [] [] t184155 = true := by
  decide +kernel
def t184154 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t184154_ok : checkTreeNode 12 85 13 [4,1,0,0,3,7,0,9,11,6,2] [12] [] t184154 = true := by
  decide +kernel
def t184153 : CertTree := (.conflictDup 6 8 8 11)
theorem t184153_ok : checkTreeNode 12 85 13 [4,1,0,0,3,7,11,9,12,6,2] [] [] t184153 = true := by
  decide +kernel
def t184152 : CertTree := (.branch false t200475 [(2,t200476),(8,t200477)])
theorem t184152_ok : checkTreeNode 12 85 13 [4,1,0,12,3,7,11,9,0,6,2] [] [] t184152 = true := by
  dsimp only [t184152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200475_ok,t200476_ok,t200477_ok]
  decide +kernel
def t184151 : CertTree := (.advance 1 3 t200474)
theorem t184151_ok : checkTreeNode 12 85 13 [4,1,12,0,3,7,11,9,0,6,2] [] [] t184151 = true := by
  dsimp only [t184151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200474_ok]
  decide +kernel
def t184150 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t184150_ok : checkTreeNode 12 85 13 [4,1,0,0,3,7,11,9,0,6,2] [12] [] t184150 = true := by
  decide +kernel
def t184149 : CertTree := (.conflictDup 3 6 7 9)
theorem t184149_ok : checkTreeNode 12 85 13 [4,1,0,11,3,7,0,9,12,6,2] [] [] t184149 = true := by
  decide +kernel
def t184148 : CertTree := (.conflictDup 3 6 6 8)
theorem t184148_ok : checkTreeNode 12 85 13 [4,1,0,11,3,7,12,9,0,6,2] [] [] t184148 = true := by
  decide +kernel
def t184147 : CertTree := (.dual 10002 [(714,p 0x5cb4a0992730839439c8),(715,p 0x2e5a5044839839ca)] [])
theorem t184147_ok : checkTreeNode 12 85 13 [4,1,12,11,3,7,0,9,0,6,2] [] [] t184147 = true := by
  decide +kernel
def t184146 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t184146_ok : checkTreeNode 12 85 13 [4,1,0,11,3,7,0,9,0,6,2] [12] [] t184146 = true := by
  decide +kernel
def t184145 : CertTree := (.conflictDup 6 8 8 11)
theorem t184145_ok : checkTreeNode 12 85 13 [4,1,0,0,3,7,9,11,12,6,2] [] [] t184145 = true := by
  decide +kernel
def t184144 : CertTree := (.branch false t200471 [(2,t200472),(8,t200473)])
theorem t184144_ok : checkTreeNode 12 85 13 [4,1,0,12,3,7,9,11,0,6,2] [] [] t184144 = true := by
  dsimp only [t184144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200471_ok,t200472_ok,t200473_ok]
  decide +kernel
def t184143 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t184143_ok : checkTreeNode 12 85 13 [4,1,12,0,3,7,9,11,0,6,2] [] [] t184143 = true := by
  decide +kernel
def t184142 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t184142_ok : checkTreeNode 12 85 13 [4,1,0,0,3,7,9,11,0,6,2] [12] [] t184142 = true := by
  decide +kernel
def t184141 : CertTree := (.dual 3 [(1,p 0x22420e1c318818c2)] [])
theorem t184141_ok : checkTreeNode 12 85 13 [4,1,0,11,3,7,9,0,12,6,2] [] [] t184141 = true := by
  decide +kernel
def t184140 : CertTree := (.conflictDup 3 6 6 8)
theorem t184140_ok : checkTreeNode 12 85 13 [4,1,0,11,3,7,9,12,0,6,2] [] [] t184140 = true := by
  decide +kernel
def t184139 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t184139_ok : checkTreeNode 12 85 13 [4,1,12,11,3,7,9,0,0,6,2] [] [] t184139 = true := by
  decide +kernel
def t184138 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t184138_ok : checkTreeNode 12 85 13 [4,1,0,11,3,7,9,0,0,6,2] [12] [] t184138 = true := by
  decide +kernel
def t184077 : CertTree := (.conflictDup 3 5 8 11)
theorem t184077_ok : checkTreeNode 12 85 13 [4,1,0,3,12,11,9,10,7,6,2] [] [] t184077 = true := by
  decide +kernel
def t184076 : CertTree := (.conflictDup 2 4 8 11)
theorem t184076_ok : checkTreeNode 12 85 13 [4,1,12,3,0,11,9,10,7,6,2] [] [] t184076 = true := by
  decide +kernel
def t184075 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184075_ok : checkTreeNode 12 85 13 [4,1,0,3,0,11,9,10,7,6,2] [12] [] t184075 = true := by
  decide +kernel
def t184074 : CertTree := (.conflictDup 4 6 7 10)
theorem t184074_ok : checkTreeNode 12 85 13 [4,1,0,3,11,12,9,10,7,6,2] [] [] t184074 = true := by
  decide +kernel
def t184073 : CertTree := (.conflictDup 2 4 8 11)
theorem t184073_ok : checkTreeNode 12 85 13 [4,1,12,3,11,0,9,10,7,6,2] [] [] t184073 = true := by
  decide +kernel
def t184072 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184072_ok : checkTreeNode 12 85 13 [4,1,0,3,11,0,9,10,7,6,2] [12] [] t184072 = true := by
  decide +kernel
def t184071 : CertTree := (.conflictDup 3 5 8 11)
theorem t184071_ok : checkTreeNode 12 85 13 [4,1,0,3,12,10,9,11,7,6,2] [] [] t184071 = true := by
  decide +kernel
def t184070 : CertTree := (.conflictDup 2 4 8 11)
theorem t184070_ok : checkTreeNode 12 85 13 [4,1,12,3,0,10,9,11,7,6,2] [] [] t184070 = true := by
  decide +kernel
def t184069 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184069_ok : checkTreeNode 12 85 13 [4,1,0,3,0,10,9,11,7,6,2] [12] [] t184069 = true := by
  decide +kernel
def t184068 : CertTree := (.conflictDup 5 7 7 9)
theorem t184068_ok : checkTreeNode 12 85 13 [4,1,0,3,11,10,9,12,7,6,2] [] [] t184068 = true := by
  decide +kernel
def t184067 : CertTree := (.conflictDup 2 4 8 11)
theorem t184067_ok : checkTreeNode 12 85 13 [4,1,12,3,11,10,9,0,7,6,2] [] [] t184067 = true := by
  decide +kernel
def t184066 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t184066_ok : checkTreeNode 12 85 13 [4,1,0,3,11,10,9,0,7,6,2] [12] [] t184066 = true := by
  decide +kernel
def t184065 : CertTree := (.conflictDup 3 5 8 11)
theorem t184065_ok : checkTreeNode 12 85 13 [4,1,0,3,12,9,11,10,7,6,2] [] [] t184065 = true := by
  decide +kernel
def t184064 : CertTree := (.conflictDup 2 4 8 11)
theorem t184064_ok : checkTreeNode 12 85 13 [4,1,12,3,0,9,11,10,7,6,2] [] [] t184064 = true := by
  decide +kernel
def t184063 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184063_ok : checkTreeNode 12 85 13 [4,1,0,3,0,9,11,10,7,6,2] [12] [] t184063 = true := by
  decide +kernel
def t184062 : CertTree := (.conflictDup 3 5 8 11)
theorem t184062_ok : checkTreeNode 12 85 13 [4,1,0,3,12,9,10,11,7,6,2] [] [] t184062 = true := by
  decide +kernel
def t184061 : CertTree := (.conflictDup 2 4 8 11)
theorem t184061_ok : checkTreeNode 12 85 13 [4,1,12,3,0,9,10,11,7,6,2] [] [] t184061 = true := by
  decide +kernel
def t184060 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184060_ok : checkTreeNode 12 85 13 [4,1,0,3,0,9,10,11,7,6,2] [12] [] t184060 = true := by
  decide +kernel
def t184059 : CertTree := (.conflictDup 5 7 7 9)
theorem t184059_ok : checkTreeNode 12 85 13 [4,1,0,3,11,9,10,12,7,6,2] [] [] t184059 = true := by
  decide +kernel
def t184058 : CertTree := (.conflictDup 2 4 8 11)
theorem t184058_ok : checkTreeNode 12 85 13 [4,1,12,3,11,9,10,0,7,6,2] [] [] t184058 = true := by
  decide +kernel
def t184057 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t184057_ok : checkTreeNode 12 85 13 [4,1,0,3,11,9,10,0,7,6,2] [12] [] t184057 = true := by
  decide +kernel
def t184056 : CertTree := (.advance 8 10 t200447)
theorem t184056_ok : checkTreeNode 12 85 13 [4,1,0,3,9,11,10,0,7,6,2] [] [] t184056 = true := by
  dsimp only [t184056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200447_ok]
  decide +kernel
def t184055 : CertTree := (.advance 8 10 t200446)
theorem t184055_ok : checkTreeNode 12 85 13 [4,1,0,3,9,10,11,0,7,6,2] [] [] t184055 = true := by
  dsimp only [t184055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200446_ok]
  decide +kernel
def t184054 : CertTree := (.conflictDup 4 6 7 10)
theorem t184054_ok : checkTreeNode 12 85 13 [4,1,0,3,10,12,11,7,9,6,2] [] [] t184054 = true := by
  decide +kernel
def t184053 : CertTree := (.conflictDup 0 3 8 11)
theorem t184053_ok : checkTreeNode 12 85 13 [4,1,12,3,10,0,11,7,9,6,2] [] [] t184053 = true := by
  decide +kernel
def t184052 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184052_ok : checkTreeNode 12 85 13 [4,1,0,3,10,0,11,7,9,6,2] [12] [] t184052 = true := by
  decide +kernel
def t184051 : CertTree := (.conflictDup 5 7 7 9)
theorem t184051_ok : checkTreeNode 12 85 13 [4,1,0,3,11,10,9,7,12,6,2] [] [] t184051 = true := by
  decide +kernel
def t184050 : CertTree := (.conflictDup 1 4 6 8)
theorem t184050_ok : checkTreeNode 12 85 13 [4,1,12,3,11,10,9,7,0,6,2] [] [] t184050 = true := by
  decide +kernel
def t184049 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184049_ok : checkTreeNode 12 85 13 [4,1,0,3,11,10,9,7,0,6,2] [12] [] t184049 = true := by
  decide +kernel
def t184048 : CertTree := (.advance 3 5 t200445)
theorem t184048_ok : checkTreeNode 12 85 13 [4,1,0,3,10,12,9,7,11,6,2] [] [] t184048 = true := by
  dsimp only [t184048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200445_ok]
  decide +kernel
def t184047 : CertTree := (.conflictDup 0 3 8 10)
theorem t184047_ok : checkTreeNode 12 85 13 [4,1,12,3,10,0,9,7,11,6,2] [] [] t184047 = true := by
  decide +kernel
def t184046 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184046_ok : checkTreeNode 12 85 13 [4,1,0,3,10,0,9,7,11,6,2] [12] [] t184046 = true := by
  decide +kernel
def t184045 : CertTree := (.conflictDup 5 7 8 11)
theorem t184045_ok : checkTreeNode 12 85 13 [4,1,0,3,10,11,9,7,12,6,2] [] [] t184045 = true := by
  decide +kernel
def t184044 : CertTree := (.conflictDup 1 4 6 8)
theorem t184044_ok : checkTreeNode 12 85 13 [4,1,12,3,10,11,9,7,0,6,2] [] [] t184044 = true := by
  decide +kernel
def t184043 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184043_ok : checkTreeNode 12 85 13 [4,1,0,3,10,11,9,7,0,6,2] [12] [] t184043 = true := by
  decide +kernel
def t184042 : CertTree := (.conflictDup 4 6 8 11)
theorem t184042_ok : checkTreeNode 12 85 13 [4,1,0,3,11,9,10,7,12,6,2] [] [] t184042 = true := by
  decide +kernel
def t184041 : CertTree := (.conflictDup 0 3 6 8)
theorem t184041_ok : checkTreeNode 12 85 13 [4,1,12,3,11,9,10,7,0,6,2] [] [] t184041 = true := by
  decide +kernel
def t184040 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184040_ok : checkTreeNode 12 85 13 [4,1,0,3,11,9,10,7,0,6,2] [12] [] t184040 = true := by
  decide +kernel
def t184039 : CertTree := (.conflictDup 5 7 8 11)
theorem t184039_ok : checkTreeNode 12 85 13 [4,1,0,3,10,9,11,7,12,6,2] [] [] t184039 = true := by
  decide +kernel
def t184038 : CertTree := (.conflictDup 0 4 5 7)
theorem t184038_ok : checkTreeNode 12 85 13 [4,1,12,3,10,9,11,7,0,6,2] [] [] t184038 = true := by
  decide +kernel
def t184037 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184037_ok : checkTreeNode 12 85 13 [4,1,0,3,10,9,11,7,0,6,2] [12] [] t184037 = true := by
  decide +kernel
def t184036 : CertTree := (.branch false t200442 [(2,t200443),(8,t200444)])
theorem t184036_ok : checkTreeNode 12 85 13 [4,1,0,3,9,11,10,7,0,6,2] [] [] t184036 = true := by
  dsimp only [t184036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200442_ok,t200443_ok,t200444_ok]
  decide +kernel
def t184035 : CertTree := (.branch false t200439 [(2,t200440),(8,t200441)])
theorem t184035_ok : checkTreeNode 12 85 13 [4,1,0,3,9,10,11,7,0,6,2] [] [] t184035 = true := by
  dsimp only [t184035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200439_ok,t200440_ok,t200441_ok]
  decide +kernel
def t154568 : CertTree := (.branch false t184158 [(2,t184159),(3,t184160),(6,t184161)])
theorem t154568_ok : checkTreeNode 12 85 12 [4,1,0,0,3,7,0,11,9,6,2] [] [] t154568 = true := by
  dsimp only [t154568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184158_ok,t184159_ok,t184160_ok,t184161_ok]
  decide +kernel
def t154567 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t154567_ok : checkTreeNode 12 85 12 [4,1,0,0,3,7,11,0,9,6,2] [] [] t154567 = true := by
  decide +kernel
def t154566 : CertTree := (.dual 2 [(1,p 0x111ce70e18c4),(1,p 0x2239ce)] [])
theorem t154566_ok : checkTreeNode 12 85 12 [4,1,0,11,3,7,0,0,9,6,2] [] [] t154566 = true := by
  decide +kernel
def t154565 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t154565_ok : checkTreeNode 12 85 12 [4,1,11,0,3,7,0,0,9,6,2] [] [] t154565 = true := by
  decide +kernel
def t154564 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t154564_ok : checkTreeNode 12 85 12 [4,1,0,0,3,7,0,0,9,6,2] [11] [] t154564 = true := by
  decide +kernel
def t154563 : CertTree := (.branch false t184154 [(2,t184155),(3,t184156),(6,t184157)])
theorem t154563_ok : checkTreeNode 12 85 12 [4,1,0,0,3,7,0,9,11,6,2] [] [] t154563 = true := by
  dsimp only [t154563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184154_ok,t184155_ok,t184156_ok,t184157_ok]
  decide +kernel
def t154562 : CertTree := (.branch false t184150 [(2,t184151),(3,t184152),(8,t184153)])
theorem t154562_ok : checkTreeNode 12 85 12 [4,1,0,0,3,7,11,9,0,6,2] [] [] t154562 = true := by
  dsimp only [t154562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184150_ok,t184151_ok,t184152_ok,t184153_ok]
  decide +kernel
def t154561 : CertTree := (.branch false t184146 [(2,t184147),(6,t184148),(8,t184149)])
theorem t154561_ok : checkTreeNode 12 85 12 [4,1,0,11,3,7,0,9,0,6,2] [] [] t154561 = true := by
  dsimp only [t154561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184146_ok,t184147_ok,t184148_ok,t184149_ok]
  decide +kernel
def t154560 : CertTree := (.dual 2 [(1,p 0x12948739c2908),(1,p 0x94a439ce)] [])
theorem t154560_ok : checkTreeNode 12 85 12 [4,1,11,0,3,7,0,9,0,6,2] [] [] t154560 = true := by
  decide +kernel
def t154559 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t154559_ok : checkTreeNode 12 85 12 [4,1,0,0,3,7,0,9,0,6,2] [11] [] t154559 = true := by
  decide +kernel
def t154558 : CertTree := (.conflictDup 4 7 8 11)
theorem t154558_ok : checkTreeNode 12 85 12 [4,1,0,0,3,7,9,0,11,6,2] [] [] t154558 = true := by
  decide +kernel
def t154557 : CertTree := (.branch false t184142 [(2,t184143),(3,t184144),(8,t184145)])
theorem t154557_ok : checkTreeNode 12 85 12 [4,1,0,0,3,7,9,11,0,6,2] [] [] t154557 = true := by
  dsimp only [t154557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184142_ok,t184143_ok,t184144_ok,t184145_ok]
  decide +kernel
def t154556 : CertTree := (.branch false t184138 [(2,t184139),(7,t184140),(8,t184141)])
theorem t154556_ok : checkTreeNode 12 85 12 [4,1,0,11,3,7,9,0,0,6,2] [] [] t154556 = true := by
  dsimp only [t154556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184138_ok,t184139_ok,t184140_ok,t184141_ok]
  decide +kernel
def t154555 : CertTree := (.conflictDup 0 3 5 7)
theorem t154555_ok : checkTreeNode 12 85 12 [4,1,11,0,3,7,9,0,0,6,2] [] [] t154555 = true := by
  decide +kernel
def t154554 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t154554_ok : checkTreeNode 12 85 12 [4,1,0,0,3,7,9,0,0,6,2] [11] [] t154554 = true := by
  decide +kernel
def t154437 : CertTree := (.branch false t184075 [(2,t184076),(4,t184077)])
theorem t154437_ok : checkTreeNode 12 85 12 [4,1,0,3,0,11,9,10,7,6,2] [] [] t154437 = true := by
  dsimp only [t154437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184075_ok,t184076_ok,t184077_ok]
  decide +kernel
def t154436 : CertTree := (.branch false t184072 [(2,t184073),(5,t184074)])
theorem t154436_ok : checkTreeNode 12 85 12 [4,1,0,3,11,0,9,10,7,6,2] [] [] t154436 = true := by
  dsimp only [t154436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184072_ok,t184073_ok,t184074_ok]
  decide +kernel
def t154435 : CertTree := (.conflictDup 1 4 8 11)
theorem t154435_ok : checkTreeNode 12 85 12 [4,1,11,3,0,0,9,10,7,6,2] [] [] t154435 = true := by
  decide +kernel
def t154434 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t154434_ok : checkTreeNode 12 85 12 [4,1,0,3,0,0,9,10,7,6,2] [11] [] t154434 = true := by
  decide +kernel
def t154433 : CertTree := (.branch false t184069 [(2,t184070),(4,t184071)])
theorem t154433_ok : checkTreeNode 12 85 12 [4,1,0,3,0,10,9,11,7,6,2] [] [] t154433 = true := by
  dsimp only [t154433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184069_ok,t184070_ok,t184071_ok]
  decide +kernel
def t154432 : CertTree := (.branch false t184066 [(2,t184067),(7,t184068)])
theorem t154432_ok : checkTreeNode 12 85 12 [4,1,0,3,11,10,9,0,7,6,2] [] [] t154432 = true := by
  dsimp only [t154432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184066_ok,t184067_ok,t184068_ok]
  decide +kernel
def t154431 : CertTree := (.conflictDup 1 4 8 11)
theorem t154431_ok : checkTreeNode 12 85 12 [4,1,11,3,0,10,9,0,7,6,2] [] [] t154431 = true := by
  decide +kernel
def t154430 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154430_ok : checkTreeNode 12 85 12 [4,1,0,3,0,10,9,0,7,6,2] [11] [] t154430 = true := by
  decide +kernel
def t154429 : CertTree := (.branch false t184063 [(2,t184064),(4,t184065)])
theorem t154429_ok : checkTreeNode 12 85 12 [4,1,0,3,0,9,11,10,7,6,2] [] [] t154429 = true := by
  dsimp only [t154429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184063_ok,t184064_ok,t184065_ok]
  decide +kernel
def t154428 : CertTree := (.conflictDup 3 6 7 10)
theorem t154428_ok : checkTreeNode 12 85 12 [4,1,0,3,11,9,0,10,7,6,2] [] [] t154428 = true := by
  decide +kernel
def t154427 : CertTree := (.conflictDup 1 4 8 11)
theorem t154427_ok : checkTreeNode 12 85 12 [4,1,11,3,0,9,0,10,7,6,2] [] [] t154427 = true := by
  decide +kernel
def t154426 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154426_ok : checkTreeNode 12 85 12 [4,1,0,3,0,9,0,10,7,6,2] [11] [] t154426 = true := by
  decide +kernel
def t154425 : CertTree := (.branch false t184060 [(2,t184061),(4,t184062)])
theorem t154425_ok : checkTreeNode 12 85 12 [4,1,0,3,0,9,10,11,7,6,2] [] [] t154425 = true := by
  dsimp only [t154425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184060_ok,t184061_ok,t184062_ok]
  decide +kernel
def t154424 : CertTree := (.branch false t184057 [(2,t184058),(7,t184059)])
theorem t154424_ok : checkTreeNode 12 85 12 [4,1,0,3,11,9,10,0,7,6,2] [] [] t154424 = true := by
  dsimp only [t154424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184057_ok,t184058_ok,t184059_ok]
  decide +kernel
def t154423 : CertTree := (.conflictDup 1 4 8 11)
theorem t154423_ok : checkTreeNode 12 85 12 [4,1,11,3,0,9,10,0,7,6,2] [] [] t154423 = true := by
  decide +kernel
def t154422 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154422_ok : checkTreeNode 12 85 12 [4,1,0,3,0,9,10,0,7,6,2] [11] [] t154422 = true := by
  decide +kernel
def t154421 : CertTree := (.dual 8 [(1,p 0x3c631431882c518820c2),(4,p 0x318c)] [])
theorem t154421_ok : checkTreeNode 12 85 12 [4,1,0,3,9,0,10,11,7,6,2] [] [] t154421 = true := by
  decide +kernel
def t154420 : CertTree := (.advance 3 5 t184056)
theorem t154420_ok : checkTreeNode 12 85 12 [4,1,0,3,9,11,10,0,7,6,2] [] [] t154420 = true := by
  dsimp only [t154420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184056_ok]
  decide +kernel
def t154419 : CertTree := (.conflictDup 1 4 8 11)
theorem t154419_ok : checkTreeNode 12 85 12 [4,1,11,3,9,0,10,0,7,6,2] [] [] t154419 = true := by
  decide +kernel
def t154418 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154418_ok : checkTreeNode 12 85 12 [4,1,0,3,9,0,10,0,7,6,2] [11] [] t154418 = true := by
  decide +kernel
def t154417 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t154417_ok : checkTreeNode 12 85 12 [4,1,0,3,9,10,0,11,7,6,2] [] [] t154417 = true := by
  decide +kernel
def t154416 : CertTree := (.advance 3 5 t184055)
theorem t154416_ok : checkTreeNode 12 85 12 [4,1,0,3,9,10,11,0,7,6,2] [] [] t154416 = true := by
  dsimp only [t154416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184055_ok]
  decide +kernel
def t154415 : CertTree := (.conflictDup 1 4 8 11)
theorem t154415_ok : checkTreeNode 12 85 12 [4,1,11,3,9,10,0,0,7,6,2] [] [] t154415 = true := by
  decide +kernel
def t154414 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t154414_ok : checkTreeNode 12 85 12 [4,1,0,3,9,10,0,0,7,6,2] [11] [] t154414 = true := by
  decide +kernel
def t154413 : CertTree := (.branch false t184052 [(2,t184053),(5,t184054)])
theorem t154413_ok : checkTreeNode 12 85 12 [4,1,0,3,10,0,11,7,9,6,2] [] [] t154413 = true := by
  dsimp only [t154413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184052_ok,t184053_ok,t184054_ok]
  decide +kernel
def t154412 : CertTree := (.conflictDup 3 6 7 11)
theorem t154412_ok : checkTreeNode 12 85 12 [4,1,0,3,10,11,0,7,9,6,2] [] [] t154412 = true := by
  decide +kernel
def t154411 : CertTree := (.conflictDup 1 4 8 10)
theorem t154411_ok : checkTreeNode 12 85 12 [4,1,11,3,10,0,0,7,9,6,2] [] [] t154411 = true := by
  decide +kernel
def t154410 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t154410_ok : checkTreeNode 12 85 12 [4,1,0,3,10,0,0,7,9,6,2] [11] [] t154410 = true := by
  decide +kernel
def t154409 : CertTree := (.conflictDup 5 7 8 11)
theorem t154409_ok : checkTreeNode 12 85 12 [4,1,0,3,0,10,9,7,11,6,2] [] [] t154409 = true := by
  decide +kernel
def t154408 : CertTree := (.branch false t184049 [(2,t184050),(8,t184051)])
theorem t154408_ok : checkTreeNode 12 85 12 [4,1,0,3,11,10,9,7,0,6,2] [] [] t154408 = true := by
  dsimp only [t154408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184049_ok,t184050_ok,t184051_ok]
  decide +kernel
def t154407 : CertTree := (.conflictDup 0 3 6 8)
theorem t154407_ok : checkTreeNode 12 85 12 [4,1,11,3,0,10,9,7,0,6,2] [] [] t154407 = true := by
  decide +kernel
def t154406 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154406_ok : checkTreeNode 12 85 12 [4,1,0,3,0,10,9,7,0,6,2] [11] [] t154406 = true := by
  decide +kernel
def t154405 : CertTree := (.branch false t184046 [(2,t184047),(5,t184048)])
theorem t154405_ok : checkTreeNode 12 85 12 [4,1,0,3,10,0,9,7,11,6,2] [] [] t154405 = true := by
  dsimp only [t154405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184046_ok,t184047_ok,t184048_ok]
  decide +kernel
def t154404 : CertTree := (.branch false t184043 [(2,t184044),(8,t184045)])
theorem t154404_ok : checkTreeNode 12 85 12 [4,1,0,3,10,11,9,7,0,6,2] [] [] t154404 = true := by
  dsimp only [t154404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184043_ok,t184044_ok,t184045_ok]
  decide +kernel
def t154403 : CertTree := (.conflictDup 0 3 6 8)
theorem t154403_ok : checkTreeNode 12 85 12 [4,1,11,3,10,0,9,7,0,6,2] [] [] t154403 = true := by
  decide +kernel
def t154402 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t154402_ok : checkTreeNode 12 85 12 [4,1,0,3,10,0,9,7,0,6,2] [11] [] t154402 = true := by
  decide +kernel
def t154401 : CertTree := (.conflictDup 6 8 8 11)
theorem t154401_ok : checkTreeNode 12 85 12 [4,1,0,3,0,9,11,7,10,6,2] [] [] t154401 = true := by
  decide +kernel
def t154400 : CertTree := (.conflictDup 3 6 7 10)
theorem t154400_ok : checkTreeNode 12 85 12 [4,1,0,3,11,9,0,7,10,6,2] [] [] t154400 = true := by
  decide +kernel
def t154399 : CertTree := (.conflictDup 0 3 8 10)
theorem t154399_ok : checkTreeNode 12 85 12 [4,1,11,3,0,9,0,7,10,6,2] [] [] t154399 = true := by
  decide +kernel
def t154398 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154398_ok : checkTreeNode 12 85 12 [4,1,0,3,0,9,0,7,10,6,2] [11] [] t154398 = true := by
  decide +kernel
def t154397 : CertTree := (.conflictDup 5 7 8 11)
theorem t154397_ok : checkTreeNode 12 85 12 [4,1,0,3,0,9,10,7,11,6,2] [] [] t154397 = true := by
  decide +kernel
def t154396 : CertTree := (.branch false t184040 [(2,t184041),(8,t184042)])
theorem t154396_ok : checkTreeNode 12 85 12 [4,1,0,3,11,9,10,7,0,6,2] [] [] t154396 = true := by
  dsimp only [t154396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184040_ok,t184041_ok,t184042_ok]
  decide +kernel
def t154395 : CertTree := (.conflictDup 0 4 5 7)
theorem t154395_ok : checkTreeNode 12 85 12 [4,1,11,3,0,9,10,7,0,6,2] [] [] t154395 = true := by
  decide +kernel
def t154394 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154394_ok : checkTreeNode 12 85 12 [4,1,0,3,0,9,10,7,0,6,2] [11] [] t154394 = true := by
  decide +kernel
def t154393 : CertTree := (.conflictDup 4 6 8 11)
theorem t154393_ok : checkTreeNode 12 85 12 [4,1,0,3,10,9,0,7,11,6,2] [] [] t154393 = true := by
  decide +kernel
def t154392 : CertTree := (.branch false t184037 [(2,t184038),(8,t184039)])
theorem t154392_ok : checkTreeNode 12 85 12 [4,1,0,3,10,9,11,7,0,6,2] [] [] t154392 = true := by
  dsimp only [t154392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184037_ok,t184038_ok,t184039_ok]
  decide +kernel
def t154391 : CertTree := (.conflictDup 0 4 4 6)
theorem t154391_ok : checkTreeNode 12 85 12 [4,1,11,3,10,9,0,7,0,6,2] [] [] t154391 = true := by
  decide +kernel
def t154390 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154390_ok : checkTreeNode 12 85 12 [4,1,0,3,10,9,0,7,0,6,2] [11] [] t154390 = true := by
  decide +kernel
def t154389 : CertTree := (.conflictDup 6 8 8 11)
theorem t154389_ok : checkTreeNode 12 85 12 [4,1,0,3,9,0,11,7,10,6,2] [] [] t154389 = true := by
  decide +kernel
def t154388 : CertTree := (.conflictDup 3 6 7 10)
theorem t154388_ok : checkTreeNode 12 85 12 [4,1,0,3,9,11,0,7,10,6,2] [] [] t154388 = true := by
  decide +kernel
def t154387 : CertTree := (.conflictDup 0 3 8 10)
theorem t154387_ok : checkTreeNode 12 85 12 [4,1,11,3,9,0,0,7,10,6,2] [] [] t154387 = true := by
  decide +kernel
def t154386 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t154386_ok : checkTreeNode 12 85 12 [4,1,0,3,9,0,0,7,10,6,2] [11] [] t154386 = true := by
  decide +kernel
def t154385 : CertTree := (.conflictDup 6 8 8 10)
theorem t154385_ok : checkTreeNode 12 85 12 [4,1,0,3,9,0,10,7,11,6,2] [] [] t154385 = true := by
  decide +kernel
def t154384 : CertTree := (.advance 3 5 t184036)
theorem t154384_ok : checkTreeNode 12 85 12 [4,1,0,3,9,11,10,7,0,6,2] [] [] t154384 = true := by
  dsimp only [t154384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184036_ok]
  decide +kernel
def t154383 : CertTree := (.conflictDup 1 3 3 5)
theorem t154383_ok : checkTreeNode 12 85 12 [4,1,11,3,9,0,10,7,0,6,2] [] [] t154383 = true := by
  decide +kernel
def t154382 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t154382_ok : checkTreeNode 12 85 12 [4,1,0,3,9,0,10,7,0,6,2] [11] [] t154382 = true := by
  decide +kernel
def t154381 : CertTree := (.conflictDup 4 6 8 11)
theorem t154381_ok : checkTreeNode 12 85 12 [4,1,0,3,9,10,0,7,11,6,2] [] [] t154381 = true := by
  decide +kernel
def t154380 : CertTree := (.advance 3 5 t184035)
theorem t154380_ok : checkTreeNode 12 85 12 [4,1,0,3,9,10,11,7,0,6,2] [] [] t154380 = true := by
  dsimp only [t154380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184035_ok]
  decide +kernel
def t154379 : CertTree := (.conflictDup 0 4 4 6)
theorem t154379_ok : checkTreeNode 12 85 12 [4,1,11,3,9,10,0,7,0,6,2] [] [] t154379 = true := by
  decide +kernel
def t154378 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154378_ok : checkTreeNode 12 85 12 [4,1,0,3,9,10,0,7,0,6,2] [11] [] t154378 = true := by
  decide +kernel
def t114637 : CertTree := (.branch false t154564 [(2,t154565),(3,t154566),(6,t154567),(7,t154568)])
theorem t114637_ok : checkTreeNode 12 85 11 [4,1,0,0,3,7,0,0,9,6,2] [] [] t114637 = true := by
  dsimp only [t114637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154564_ok,t154565_ok,t154566_ok,t154567_ok,t154568_ok]
  decide +kernel
def t114636 : CertTree := (.branch false t154559 [(2,t154560),(3,t154561),(6,t154562),(8,t154563)])
theorem t114636_ok : checkTreeNode 12 85 11 [4,1,0,0,3,7,0,9,0,6,2] [] [] t114636 = true := by
  dsimp only [t114636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154559_ok,t154560_ok,t154561_ok,t154562_ok,t154563_ok]
  decide +kernel
def t114635 : CertTree := (.branch false t154554 [(2,t154555),(3,t154556),(7,t154557),(8,t154558)])
theorem t114635_ok : checkTreeNode 12 85 11 [4,1,0,0,3,7,9,0,0,6,2] [] [] t114635 = true := by
  dsimp only [t114635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154554_ok,t154555_ok,t154556_ok,t154557_ok,t154558_ok]
  decide +kernel
def t114535 : CertTree := (.branch false t154434 [(2,t154435),(4,t154436),(5,t154437)])
theorem t114535_ok : checkTreeNode 12 85 11 [4,1,0,3,0,0,9,10,7,6,2] [] [] t114535 = true := by
  dsimp only [t114535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154434_ok,t154435_ok,t154436_ok,t154437_ok]
  decide +kernel
def t114534 : CertTree := (.branch false t154430 [(2,t154431),(4,t154432),(7,t154433)])
theorem t114534_ok : checkTreeNode 12 85 11 [4,1,0,3,0,10,9,0,7,6,2] [] [] t114534 = true := by
  dsimp only [t114534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154430_ok,t154431_ok,t154432_ok,t154433_ok]
  decide +kernel
def t114533 : CertTree := (.conflictDup 3 5 8 10)
theorem t114533_ok : checkTreeNode 12 85 11 [4,1,0,3,10,0,9,0,7,6,2] [] [] t114533 = true := by
  decide +kernel
def t114532 : CertTree := (.conflictDup 0 3 8 11)
theorem t114532_ok : checkTreeNode 12 85 11 [4,1,10,3,0,0,9,0,7,6,2] [] [] t114532 = true := by
  decide +kernel
def t114531 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t114531_ok : checkTreeNode 12 85 11 [4,1,0,3,0,0,9,0,7,6,2] [10] [] t114531 = true := by
  decide +kernel
def t114530 : CertTree := (.branch false t154426 [(2,t154427),(4,t154428),(6,t154429)])
theorem t114530_ok : checkTreeNode 12 85 11 [4,1,0,3,0,9,0,10,7,6,2] [] [] t114530 = true := by
  dsimp only [t114530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154426_ok,t154427_ok,t154428_ok,t154429_ok]
  decide +kernel
def t114529 : CertTree := (.branch false t154422 [(2,t154423),(4,t154424),(7,t154425)])
theorem t114529_ok : checkTreeNode 12 85 11 [4,1,0,3,0,9,10,0,7,6,2] [] [] t114529 = true := by
  dsimp only [t114529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154422_ok,t154423_ok,t154424_ok,t154425_ok]
  decide +kernel
def t114528 : CertTree := (.conflictDup 3 5 8 10)
theorem t114528_ok : checkTreeNode 12 85 11 [4,1,0,3,10,9,0,0,7,6,2] [] [] t114528 = true := by
  decide +kernel
def t114527 : CertTree := (.conflictDup 0 3 8 11)
theorem t114527_ok : checkTreeNode 12 85 11 [4,1,10,3,0,9,0,0,7,6,2] [] [] t114527 = true := by
  decide +kernel
def t114526 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t114526_ok : checkTreeNode 12 85 11 [4,1,0,3,0,9,0,0,7,6,2] [10] [] t114526 = true := by
  decide +kernel
def t114525 : CertTree := (.dual 8 [(1,p 0x133c631431882c518820c2),(4,p 0x1e318c)] [])
theorem t114525_ok : checkTreeNode 12 85 11 [4,1,0,3,9,0,0,10,7,6,2] [] [] t114525 = true := by
  decide +kernel
def t114524 : CertTree := (.branch false t154418 [(2,t154419),(5,t154420),(7,t154421)])
theorem t114524_ok : checkTreeNode 12 85 11 [4,1,0,3,9,0,10,0,7,6,2] [] [] t114524 = true := by
  dsimp only [t114524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154418_ok,t154419_ok,t154420_ok,t154421_ok]
  decide +kernel
def t114523 : CertTree := (.branch false t154414 [(2,t154415),(6,t154416),(7,t154417)])
theorem t114523_ok : checkTreeNode 12 85 11 [4,1,0,3,9,10,0,0,7,6,2] [] [] t114523 = true := by
  dsimp only [t114523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154414_ok,t154415_ok,t154416_ok,t154417_ok]
  decide +kernel
def t114522 : CertTree := (.conflictDup 0 3 8 11)
theorem t114522_ok : checkTreeNode 12 85 11 [4,1,10,3,9,0,0,0,7,6,2] [] [] t114522 = true := by
  decide +kernel
def t114521 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t114521_ok : checkTreeNode 12 85 11 [4,1,0,3,9,0,0,0,7,6,2] [10] [] t114521 = true := by
  decide +kernel
def t114520 : CertTree := (.conflictDup 6 8 8 11)
theorem t114520_ok : checkTreeNode 12 85 11 [4,1,0,3,0,0,10,7,9,6,2] [] [] t114520 = true := by
  decide +kernel
def t114519 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t114519_ok : checkTreeNode 12 85 11 [4,1,0,3,0,10,0,7,9,6,2] [] [] t114519 = true := by
  decide +kernel
def t114518 : CertTree := (.branch false t154410 [(2,t154411),(5,t154412),(6,t154413)])
theorem t114518_ok : checkTreeNode 12 85 11 [4,1,0,3,10,0,0,7,9,6,2] [] [] t114518 = true := by
  dsimp only [t114518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154410_ok,t154411_ok,t154412_ok,t154413_ok]
  decide +kernel
def t114517 : CertTree := (.conflictDup 0 3 8 10)
theorem t114517_ok : checkTreeNode 12 85 11 [4,1,10,3,0,0,0,7,9,6,2] [] [] t114517 = true := by
  decide +kernel
def t114516 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t114516_ok : checkTreeNode 12 85 11 [4,1,0,3,0,0,0,7,9,6,2] [10] [] t114516 = true := by
  decide +kernel
def t114515 : CertTree := (.conflictDup 6 8 8 10)
theorem t114515_ok : checkTreeNode 12 85 11 [4,1,0,3,0,0,9,7,10,6,2] [] [] t114515 = true := by
  decide +kernel
def t114514 : CertTree := (.branch false t154406 [(2,t154407),(4,t154408),(8,t154409)])
theorem t114514_ok : checkTreeNode 12 85 11 [4,1,0,3,0,10,9,7,0,6,2] [] [] t114514 = true := by
  dsimp only [t114514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154406_ok,t154407_ok,t154408_ok,t154409_ok]
  decide +kernel
def t114513 : CertTree := (.branch false t154402 [(2,t154403),(5,t154404),(8,t154405)])
theorem t114513_ok : checkTreeNode 12 85 11 [4,1,0,3,10,0,9,7,0,6,2] [] [] t114513 = true := by
  dsimp only [t114513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154402_ok,t154403_ok,t154404_ok,t154405_ok]
  decide +kernel
def t114512 : CertTree := (.dual 4 [(1,p 0x5c94a07962948),(2,p 0x1a294a)] [])
theorem t114512_ok : checkTreeNode 12 85 11 [4,1,10,3,0,0,9,7,0,6,2] [] [] t114512 = true := by
  decide +kernel
def t114511 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t114511_ok : checkTreeNode 12 85 11 [4,1,0,3,0,0,9,7,0,6,2] [10] [] t114511 = true := by
  decide +kernel
def t114510 : CertTree := (.branch false t154398 [(2,t154399),(4,t154400),(6,t154401)])
theorem t114510_ok : checkTreeNode 12 85 11 [4,1,0,3,0,9,0,7,10,6,2] [] [] t114510 = true := by
  dsimp only [t114510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154398_ok,t154399_ok,t154400_ok,t154401_ok]
  decide +kernel
def t114509 : CertTree := (.branch false t154394 [(2,t154395),(4,t154396),(8,t154397)])
theorem t114509_ok : checkTreeNode 12 85 11 [4,1,0,3,0,9,10,7,0,6,2] [] [] t114509 = true := by
  dsimp only [t114509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154394_ok,t154395_ok,t154396_ok,t154397_ok]
  decide +kernel
def t114508 : CertTree := (.branch false t154390 [(2,t154391),(6,t154392),(8,t154393)])
theorem t114508_ok : checkTreeNode 12 85 11 [4,1,0,3,10,9,0,7,0,6,2] [] [] t114508 = true := by
  dsimp only [t114508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154390_ok,t154391_ok,t154392_ok,t154393_ok]
  decide +kernel
def t114507 : CertTree := (.dual 4 [(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t114507_ok : checkTreeNode 12 85 11 [4,1,10,3,0,9,0,7,0,6,2] [] [] t114507 = true := by
  decide +kernel
def t114506 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114506_ok : checkTreeNode 12 85 11 [4,1,0,3,0,9,0,7,0,6,2] [10] [] t114506 = true := by
  decide +kernel
def t114505 : CertTree := (.branch false t154386 [(2,t154387),(5,t154388),(6,t154389)])
theorem t114505_ok : checkTreeNode 12 85 11 [4,1,0,3,9,0,0,7,10,6,2] [] [] t114505 = true := by
  dsimp only [t114505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154386_ok,t154387_ok,t154388_ok,t154389_ok]
  decide +kernel
def t114504 : CertTree := (.branch false t154382 [(2,t154383),(5,t154384),(8,t154385)])
theorem t114504_ok : checkTreeNode 12 85 11 [4,1,0,3,9,0,10,7,0,6,2] [] [] t114504 = true := by
  dsimp only [t114504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154382_ok,t154383_ok,t154384_ok,t154385_ok]
  decide +kernel
def t114503 : CertTree := (.branch false t154378 [(2,t154379),(6,t154380),(8,t154381)])
theorem t114503_ok : checkTreeNode 12 85 11 [4,1,0,3,9,10,0,7,0,6,2] [] [] t114503 = true := by
  dsimp only [t114503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154378_ok,t154379_ok,t154380_ok,t154381_ok]
  decide +kernel
def t114502 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t114502_ok : checkTreeNode 12 85 11 [4,1,10,3,9,0,0,7,0,6,2] [] [] t114502 = true := by
  decide +kernel
def t114501 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t114501_ok : checkTreeNode 12 85 11 [4,1,0,3,9,0,0,7,0,6,2] [10] [] t114501 = true := by
  decide +kernel
def t75476 : CertTree := (.advance 4 6 t114637)
theorem t75476_ok : checkTreeNode 12 85 10 [4,1,0,0,3,7,0,0,9,6,2] [] [] t75476 = true := by
  dsimp only [t75476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114637_ok]
  decide +kernel
def t75475 : CertTree := (.advance 4 6 t114636)
theorem t75475_ok : checkTreeNode 12 85 10 [4,1,0,0,3,7,0,9,0,6,2] [] [] t75475 = true := by
  dsimp only [t75475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114636_ok]
  decide +kernel
def t75474 : CertTree := (.advance 4 6 t114635)
theorem t75474_ok : checkTreeNode 12 85 10 [4,1,0,0,3,7,9,0,0,6,2] [] [] t75474 = true := by
  dsimp only [t75474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114635_ok]
  decide +kernel
def t75473 : CertTree := (.dual 9999 [(714,p 0xbae990730839439c834618830c2),(715,p 0x5511ce70e18c4),(3571,p 0x9a239ce)] [])
theorem t75473_ok : checkTreeNode 12 85 10 [4,1,0,9,3,7,0,0,0,6,2] [] [] t75473 = true := by
  decide +kernel
def t75472 : CertTree := (.conflictDup 1 3 4 6)
theorem t75472_ok : checkTreeNode 12 85 10 [4,1,9,0,3,7,0,0,0,6,2] [] [] t75472 = true := by
  decide +kernel
def t75471 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t75471_ok : checkTreeNode 12 85 10 [4,1,0,0,3,7,0,0,0,6,2] [9] [] t75471 = true := by
  decide +kernel
def t75366 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t75366_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,0,9,7,6,2] [] [] t75366 = true := by
  decide +kernel
def t75365 : CertTree := (.branch false t114531 [(2,t114532),(4,t114533),(5,t114534),(7,t114535)])
theorem t75365_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,9,0,7,6,2] [] [] t75365 = true := by
  dsimp only [t75365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114531_ok,t114532_ok,t114533_ok,t114534_ok,t114535_ok]
  decide +kernel
def t75364 : CertTree := (.branch false t114526 [(2,t114527),(4,t114528),(6,t114529),(7,t114530)])
theorem t75364_ok : checkTreeNode 12 85 10 [4,1,0,3,0,9,0,0,7,6,2] [] [] t75364 = true := by
  dsimp only [t75364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114526_ok,t114527_ok,t114528_ok,t114529_ok,t114530_ok]
  decide +kernel
def t75363 : CertTree := (.branch false t114521 [(2,t114522),(5,t114523),(6,t114524),(7,t114525)])
theorem t75363_ok : checkTreeNode 12 85 10 [4,1,0,3,9,0,0,0,7,6,2] [] [] t75363 = true := by
  dsimp only [t75363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114521_ok,t114522_ok,t114523_ok,t114524_ok,t114525_ok]
  decide +kernel
def t75362 : CertTree := (.conflictDup 1 4 8 10)
theorem t75362_ok : checkTreeNode 12 85 10 [4,1,9,3,0,0,0,0,7,6,2] [] [] t75362 = true := by
  decide +kernel
def t75361 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t75361_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,0,0,7,6,2] [9] [] t75361 = true := by
  decide +kernel
def t75360 : CertTree := (.branch false t114516 [(2,t114517),(4,t114518),(5,t114519),(6,t114520)])
theorem t75360_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,0,7,9,6,2] [] [] t75360 = true := by
  dsimp only [t75360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114516_ok,t114517_ok,t114518_ok,t114519_ok,t114520_ok]
  decide +kernel
def t75359 : CertTree := (.branch false t114511 [(2,t114512),(4,t114513),(5,t114514),(8,t114515)])
theorem t75359_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,9,7,0,6,2] [] [] t75359 = true := by
  dsimp only [t75359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114511_ok,t114512_ok,t114513_ok,t114514_ok,t114515_ok]
  decide +kernel
def t75358 : CertTree := (.branch false t114506 [(2,t114507),(4,t114508),(6,t114509),(8,t114510)])
theorem t75358_ok : checkTreeNode 12 85 10 [4,1,0,3,0,9,0,7,0,6,2] [] [] t75358 = true := by
  dsimp only [t75358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114506_ok,t114507_ok,t114508_ok,t114509_ok,t114510_ok]
  decide +kernel
def t75357 : CertTree := (.branch false t114501 [(2,t114502),(5,t114503),(6,t114504),(8,t114505)])
theorem t75357_ok : checkTreeNode 12 85 10 [4,1,0,3,9,0,0,7,0,6,2] [] [] t75357 = true := by
  dsimp only [t75357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114501_ok,t114502_ok,t114503_ok,t114504_ok,t114505_ok]
  decide +kernel
def t75356 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t75356_ok : checkTreeNode 12 85 10 [4,1,9,3,0,0,0,7,0,6,2] [] [] t75356 = true := by
  decide +kernel
def t75355 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t75355_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,0,7,0,6,2] [9] [] t75355 = true := by
  decide +kernel
def t40615 : CertTree := (.branch false t75471 [(2,t75472),(3,t75473),(6,t75474),(7,t75475),(8,t75476)])
theorem t40615_ok : checkTreeNode 12 85 9 [4,1,0,0,3,7,0,0,0,6,2] [] [] t40615 = true := by
  dsimp only [t40615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75471_ok,t75472_ok,t75473_ok,t75474_ok,t75475_ok,t75476_ok]
  decide +kernel
def t40505 : CertTree := (.branch false t75361 [(2,t75362),(4,t75363),(5,t75364),(6,t75365),(7,t75366)])
theorem t40505_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,0,0,7,6,2] [] [] t40505 = true := by
  dsimp only [t40505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75361_ok,t75362_ok,t75363_ok,t75364_ok,t75365_ok,t75366_ok]
  decide +kernel
def t40504 : CertTree := (.branch false t75355 [(2,t75356),(4,t75357),(5,t75358),(6,t75359),(8,t75360)])
theorem t40504_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,0,7,0,6,2] [] [] t40504 = true := by
  dsimp only [t40504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75355_ok,t75356_ok,t75357_ok,t75358_ok,t75359_ok,t75360_ok]
  decide +kernel
def t19953 : CertTree := (.advance 9 11 t40615)
theorem t19953_ok : checkTreeNode 12 85 8 [4,1,0,0,3,7,0,0,0,6,2] [] [] t19953 = true := by
  dsimp only [t19953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40615_ok]
  decide +kernel
def t19952 : CertTree := (.dual 9 [(1,p 0x175d344731439882c518828c2),(2,p 0x2689e318c)] [])
theorem t19952_ok : checkTreeNode 12 85 8 [4,1,0,7,3,0,0,0,0,6,2] [] [] t19952 = true := by
  decide +kernel
def t19951 : CertTree := (.conflictDup 1 3 9 11)
theorem t19951_ok : checkTreeNode 12 85 8 [4,1,7,0,3,0,0,0,0,6,2] [] [] t19951 = true := by
  decide +kernel
def t19950 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t19950_ok : checkTreeNode 12 85 8 [4,1,0,0,3,0,0,0,0,6,2] [7] [] t19950 = true := by
  decide +kernel
def t19900 : CertTree := (.advance 9 11 t40505)
theorem t19900_ok : checkTreeNode 12 85 8 [4,1,0,3,0,0,0,0,7,6,2] [] [] t19900 = true := by
  dsimp only [t19900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40505_ok]
  decide +kernel
def t19899 : CertTree := (.advance 9 11 t40504)
theorem t19899_ok : checkTreeNode 12 85 8 [4,1,0,3,0,0,0,7,0,6,2] [] [] t19899 = true := by
  dsimp only [t19899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40504_ok]
  decide +kernel
end Pure12L85
