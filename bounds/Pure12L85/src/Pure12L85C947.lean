import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210492 : CertTree := (.conflictDup 4 6 8 11)
theorem t210492_ok : checkTreeNode 12 85 17 [1,3,10,8,12,11,6,9,16,5,2] [] [] t210492 = true := by
  decide +kernel
def t210491 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210491_ok : checkTreeNode 12 85 17 [1,3,10,8,12,11,6,9,0,5,2] [16] [] t210491 = true := by
  decide +kernel
def t209065 : CertTree := (.branch false t210491 [(8,t210492)])
theorem t209065_ok : checkTreeNode 12 85 16 [1,3,10,8,12,11,6,9,0,5,2] [] [] t209065 = true := by
  dsimp only [t209065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210491_ok,t210492_ok]
  decide +kernel
def t204633 : CertTree := (.advance 6 8 t209065)
theorem t204633_ok : checkTreeNode 12 85 15 [1,3,10,8,12,11,6,9,0,5,2] [] [] t204633 = true := by
  dsimp only [t204633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209065_ok]
  decide +kernel
def t204632 : CertTree := (.conflictDup 1 3 7 9)
theorem t204632_ok : checkTreeNode 12 85 15 [1,3,14,11,12,6,10,9,8,5,2] [] [] t204632 = true := by
  decide +kernel
def t204631 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204631_ok : checkTreeNode 12 85 15 [1,3,0,11,12,6,10,9,8,5,2] [14] [] t204631 = true := by
  decide +kernel
def t204630 : CertTree := (.conflictDup 4 7 7 10)
theorem t204630_ok : checkTreeNode 12 85 15 [1,3,9,0,11,6,10,8,14,5,2] [] [] t204630 = true := by
  decide +kernel
def t204629 : CertTree := (.conflictDup 0 4 4 7)
theorem t204629_ok : checkTreeNode 12 85 15 [1,3,9,14,11,6,10,8,0,5,2] [] [] t204629 = true := by
  decide +kernel
def t204628 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204628_ok : checkTreeNode 12 85 15 [1,3,9,0,11,6,10,8,0,5,2] [14] [] t204628 = true := by
  decide +kernel
def t204627 : CertTree := (.conflictDup 6 8 8 10)
theorem t204627_ok : checkTreeNode 12 85 15 [1,3,9,0,10,6,11,8,14,5,2] [] [] t204627 = true := by
  decide +kernel
def t204626 : CertTree := (.conflictDup 0 4 4 7)
theorem t204626_ok : checkTreeNode 12 85 15 [1,3,9,14,10,6,11,8,0,5,2] [] [] t204626 = true := by
  decide +kernel
def t204625 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204625_ok : checkTreeNode 12 85 15 [1,3,9,0,10,6,11,8,0,5,2] [14] [] t204625 = true := by
  decide +kernel
def t204624 : CertTree := (.conflictDup 3 5 8 11)
theorem t204624_ok : checkTreeNode 12 85 15 [1,3,9,11,10,6,0,8,14,5,2] [] [] t204624 = true := by
  decide +kernel
def t204623 : CertTree := (.conflictDup 2 4 5 7)
theorem t204623_ok : checkTreeNode 12 85 15 [1,3,9,11,10,6,14,8,0,5,2] [] [] t204623 = true := by
  decide +kernel
def t204622 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t204622_ok : checkTreeNode 12 85 15 [1,3,9,11,10,6,0,8,0,5,2] [14] [] t204622 = true := by
  decide +kernel
def t204621 : CertTree := (.conflictDup 3 5 8 11)
theorem t204621_ok : checkTreeNode 12 85 15 [1,3,9,10,11,6,0,8,14,5,2] [] [] t204621 = true := by
  decide +kernel
def t204620 : CertTree := (.conflictDup 1 4 6 8)
theorem t204620_ok : checkTreeNode 12 85 15 [1,3,9,10,11,6,14,8,0,5,2] [] [] t204620 = true := by
  decide +kernel
def t204619 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t204619_ok : checkTreeNode 12 85 15 [1,3,9,10,11,6,0,8,0,5,2] [14] [] t204619 = true := by
  decide +kernel
def t193561 : CertTree := (.advance 0 3 t204633)
theorem t193561_ok : checkTreeNode 12 85 14 [1,3,10,8,12,11,6,9,0,5,2] [] [] t193561 = true := by
  dsimp only [t193561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204633_ok]
  decide +kernel
def t193560 : CertTree := (.branch false t204631 [(2,t204632)])
theorem t193560_ok : checkTreeNode 12 85 14 [1,3,0,11,12,6,10,9,8,5,2] [] [] t193560 = true := by
  dsimp only [t193560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204631_ok,t204632_ok]
  decide +kernel
def t193559 : CertTree := (.branch false t204628 [(3,t204629),(8,t204630)])
theorem t193559_ok : checkTreeNode 12 85 14 [1,3,9,0,11,6,10,8,0,5,2] [] [] t193559 = true := by
  dsimp only [t193559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204628_ok,t204629_ok,t204630_ok]
  decide +kernel
def t193558 : CertTree := (.branch false t204625 [(3,t204626),(8,t204627)])
theorem t193558_ok : checkTreeNode 12 85 14 [1,3,9,0,10,6,11,8,0,5,2] [] [] t193558 = true := by
  dsimp only [t193558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204625_ok,t204626_ok,t204627_ok]
  decide +kernel
def t193557 : CertTree := (.branch false t204622 [(6,t204623),(8,t204624)])
theorem t193557_ok : checkTreeNode 12 85 14 [1,3,9,11,10,6,0,8,0,5,2] [] [] t193557 = true := by
  dsimp only [t193557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204622_ok,t204623_ok,t204624_ok]
  decide +kernel
def t193556 : CertTree := (.branch false t204619 [(6,t204620),(8,t204621)])
theorem t193556_ok : checkTreeNode 12 85 14 [1,3,9,10,11,6,0,8,0,5,2] [] [] t193556 = true := by
  dsimp only [t193556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204619_ok,t204620_ok,t204621_ok]
  decide +kernel
def t171130 : CertTree := (.conflictDup 3 5 5 7)
theorem t171130_ok : checkTreeNode 12 85 13 [1,3,0,8,10,12,6,11,9,5,2] [] [] t171130 = true := by
  decide +kernel
def t171129 : CertTree := (.conflictDup 0 3 8 11)
theorem t171129_ok : checkTreeNode 12 85 13 [1,3,12,8,10,0,6,11,9,5,2] [] [] t171129 = true := by
  decide +kernel
def t171128 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171128_ok : checkTreeNode 12 85 13 [1,3,0,8,10,0,6,11,9,5,2] [12] [] t171128 = true := by
  decide +kernel
def t171127 : CertTree := (.conflictDup 4 6 7 9)
theorem t171127_ok : checkTreeNode 12 85 13 [1,3,0,8,10,11,6,12,9,5,2] [] [] t171127 = true := by
  decide +kernel
def t171126 : CertTree := (.conflictDup 0 3 8 11)
theorem t171126_ok : checkTreeNode 12 85 13 [1,3,12,8,10,11,6,0,9,5,2] [] [] t171126 = true := by
  decide +kernel
def t171125 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t171125_ok : checkTreeNode 12 85 13 [1,3,0,8,10,11,6,0,9,5,2] [12] [] t171125 = true := by
  decide +kernel
def t171124 : CertTree := (.conflictDup 3 5 8 11)
theorem t171124_ok : checkTreeNode 12 85 13 [1,3,0,8,11,10,6,9,12,5,2] [] [] t171124 = true := by
  decide +kernel
def t171123 : CertTree := (.conflictDup 1 3 6 8)
theorem t171123_ok : checkTreeNode 12 85 13 [1,3,12,8,11,10,6,9,0,5,2] [] [] t171123 = true := by
  decide +kernel
def t171122 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171122_ok : checkTreeNode 12 85 13 [1,3,0,8,11,10,6,9,0,5,2] [12] [] t171122 = true := by
  decide +kernel
def t171121 : CertTree := (.conflictDup 5 7 8 10)
theorem t171121_ok : checkTreeNode 12 85 13 [1,3,0,8,10,11,6,9,12,5,2] [] [] t171121 = true := by
  decide +kernel
def t171120 : CertTree := (.conflictDup 1 3 6 8)
theorem t171120_ok : checkTreeNode 12 85 13 [1,3,12,8,10,11,6,9,0,5,2] [] [] t171120 = true := by
  decide +kernel
def t171119 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171119_ok : checkTreeNode 12 85 13 [1,3,0,8,10,11,6,9,0,5,2] [12] [] t171119 = true := by
  decide +kernel
def t171118 : CertTree := (.conflictDup 5 7 8 10)
theorem t171118_ok : checkTreeNode 12 85 13 [1,3,10,8,0,11,6,9,12,5,2] [] [] t171118 = true := by
  decide +kernel
def t171117 : CertTree := (.advance 1 3 t193561)
theorem t171117_ok : checkTreeNode 12 85 13 [1,3,10,8,12,11,6,9,0,5,2] [] [] t171117 = true := by
  dsimp only [t171117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193561_ok]
  decide +kernel
def t171116 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t171116_ok : checkTreeNode 12 85 13 [1,3,10,8,0,11,6,9,0,5,2] [12] [] t171116 = true := by
  decide +kernel
def t171115 : CertTree := (.conflictDup 3 5 8 11)
theorem t171115_ok : checkTreeNode 12 85 13 [1,3,10,8,11,0,6,9,12,5,2] [] [] t171115 = true := by
  decide +kernel
def t171114 : CertTree := (.conflictDup 2 4 5 7)
theorem t171114_ok : checkTreeNode 12 85 13 [1,3,10,8,11,12,6,9,0,5,2] [] [] t171114 = true := by
  decide +kernel
def t171113 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t171113_ok : checkTreeNode 12 85 13 [1,3,10,8,11,0,6,9,0,5,2] [12] [] t171113 = true := by
  decide +kernel
def t171112 : CertTree := (.conflictDup 3 5 8 11)
theorem t171112_ok : checkTreeNode 12 85 13 [1,3,0,8,11,9,6,10,12,5,2] [] [] t171112 = true := by
  decide +kernel
def t171111 : CertTree := (.conflictDup 0 3 6 8)
theorem t171111_ok : checkTreeNode 12 85 13 [1,3,12,8,11,9,6,10,0,5,2] [] [] t171111 = true := by
  decide +kernel
def t171110 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171110_ok : checkTreeNode 12 85 13 [1,3,0,8,11,9,6,10,0,5,2] [12] [] t171110 = true := by
  decide +kernel
def t171109 : CertTree := (.conflictDup 4 6 8 11)
theorem t171109_ok : checkTreeNode 12 85 13 [1,3,0,8,10,9,6,11,12,5,2] [] [] t171109 = true := by
  decide +kernel
def t171108 : CertTree := (.conflictDup 1 3 5 7)
theorem t171108_ok : checkTreeNode 12 85 13 [1,3,12,8,10,9,6,11,0,5,2] [] [] t171108 = true := by
  decide +kernel
def t171107 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171107_ok : checkTreeNode 12 85 13 [1,3,0,8,10,9,6,11,0,5,2] [12] [] t171107 = true := by
  decide +kernel
def t171106 : CertTree := (.conflictDup 6 8 8 10)
theorem t171106_ok : checkTreeNode 12 85 13 [1,3,10,8,0,9,6,11,12,5,2] [] [] t171106 = true := by
  decide +kernel
def t171105 : CertTree := (.conflictDup 1 4 4 6)
theorem t171105_ok : checkTreeNode 12 85 13 [1,3,10,8,12,9,6,11,0,5,2] [] [] t171105 = true := by
  decide +kernel
def t171104 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t171104_ok : checkTreeNode 12 85 13 [1,3,10,8,0,9,6,11,0,5,2] [12] [] t171104 = true := by
  decide +kernel
def t171103 : CertTree := (.conflictDup 3 5 8 11)
theorem t171103_ok : checkTreeNode 12 85 13 [1,3,10,8,11,9,6,0,12,5,2] [] [] t171103 = true := by
  decide +kernel
def t171102 : CertTree := (.conflictDup 2 4 6 8)
theorem t171102_ok : checkTreeNode 12 85 13 [1,3,10,8,11,9,6,12,0,5,2] [] [] t171102 = true := by
  decide +kernel
def t171101 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t171101_ok : checkTreeNode 12 85 13 [1,3,10,8,11,9,6,0,0,5,2] [12] [] t171101 = true := by
  decide +kernel
def t171100 : CertTree := (.conflictDup 2 4 8 11)
theorem t171100_ok : checkTreeNode 12 85 13 [1,3,11,8,9,0,6,10,12,5,2] [] [] t171100 = true := by
  decide +kernel
def t171099 : CertTree := (.conflictDup 2 5 5 8)
theorem t171099_ok : checkTreeNode 12 85 13 [1,3,11,8,9,12,6,10,0,5,2] [] [] t171099 = true := by
  decide +kernel
def t171098 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t171098_ok : checkTreeNode 12 85 13 [1,3,11,8,9,0,6,10,0,5,2] [12] [] t171098 = true := by
  decide +kernel
def t171097 : CertTree := (.advance 8 10 t193560)
theorem t171097_ok : checkTreeNode 12 85 13 [1,3,0,11,12,6,10,9,8,5,2] [] [] t171097 = true := by
  dsimp only [t171097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193560_ok]
  decide +kernel
def t171096 : CertTree := (.conflictDup 1 3 8 11)
theorem t171096_ok : checkTreeNode 12 85 13 [1,3,12,11,0,6,10,9,8,5,2] [] [] t171096 = true := by
  decide +kernel
def t171095 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171095_ok : checkTreeNode 12 85 13 [1,3,0,11,0,6,10,9,8,5,2] [12] [] t171095 = true := by
  decide +kernel
def t171094 : CertTree := (.conflictDup 3 5 6 8)
theorem t171094_ok : checkTreeNode 12 85 13 [1,3,0,11,10,6,12,9,8,5,2] [] [] t171094 = true := by
  decide +kernel
def t171093 : CertTree := (.conflictDup 1 3 8 11)
theorem t171093_ok : checkTreeNode 12 85 13 [1,3,12,11,10,6,0,9,8,5,2] [] [] t171093 = true := by
  decide +kernel
def t171092 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171092_ok : checkTreeNode 12 85 13 [1,3,0,11,10,6,0,9,8,5,2] [12] [] t171092 = true := by
  decide +kernel
def t171091 : CertTree := (.conflictDup 4 6 7 9)
theorem t171091_ok : checkTreeNode 12 85 13 [1,3,0,9,12,6,11,10,8,5,2] [] [] t171091 = true := by
  decide +kernel
def t171090 : CertTree := (.conflictDup 1 3 8 11)
theorem t171090_ok : checkTreeNode 12 85 13 [1,3,12,9,0,6,11,10,8,5,2] [] [] t171090 = true := by
  decide +kernel
def t171089 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171089_ok : checkTreeNode 12 85 13 [1,3,0,9,0,6,11,10,8,5,2] [12] [] t171089 = true := by
  decide +kernel
def t171088 : CertTree := (.conflictDup 5 7 7 9)
theorem t171088_ok : checkTreeNode 12 85 13 [1,3,0,9,11,6,12,10,8,5,2] [] [] t171088 = true := by
  decide +kernel
def t171087 : CertTree := (.conflictDup 1 3 8 11)
theorem t171087_ok : checkTreeNode 12 85 13 [1,3,12,9,11,6,0,10,8,5,2] [] [] t171087 = true := by
  decide +kernel
def t171086 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171086_ok : checkTreeNode 12 85 13 [1,3,0,9,11,6,0,10,8,5,2] [12] [] t171086 = true := by
  decide +kernel
def t171085 : CertTree := (.conflictDup 3 5 6 8)
theorem t171085_ok : checkTreeNode 12 85 13 [1,3,0,9,12,6,10,11,8,5,2] [] [] t171085 = true := by
  decide +kernel
def t171084 : CertTree := (.conflictDup 1 3 8 11)
theorem t171084_ok : checkTreeNode 12 85 13 [1,3,12,9,0,6,10,11,8,5,2] [] [] t171084 = true := by
  decide +kernel
def t171083 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171083_ok : checkTreeNode 12 85 13 [1,3,0,9,0,6,10,11,8,5,2] [12] [] t171083 = true := by
  decide +kernel
def t171082 : CertTree := (.conflictDup 4 7 7 11)
theorem t171082_ok : checkTreeNode 12 85 13 [1,3,0,9,11,6,10,12,8,5,2] [] [] t171082 = true := by
  decide +kernel
def t171081 : CertTree := (.conflictDup 1 3 8 11)
theorem t171081_ok : checkTreeNode 12 85 13 [1,3,12,9,11,6,10,0,8,5,2] [] [] t171081 = true := by
  decide +kernel
def t171080 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t171080_ok : checkTreeNode 12 85 13 [1,3,0,9,11,6,10,0,8,5,2] [12] [] t171080 = true := by
  decide +kernel
def t171079 : CertTree := (.conflictDup 4 7 7 11)
theorem t171079_ok : checkTreeNode 12 85 13 [1,3,0,9,10,6,11,12,8,5,2] [] [] t171079 = true := by
  decide +kernel
def t171078 : CertTree := (.conflictDup 1 3 8 11)
theorem t171078_ok : checkTreeNode 12 85 13 [1,3,12,9,10,6,11,0,8,5,2] [] [] t171078 = true := by
  decide +kernel
def t171077 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t171077_ok : checkTreeNode 12 85 13 [1,3,0,9,10,6,11,0,8,5,2] [12] [] t171077 = true := by
  decide +kernel
def t171076 : CertTree := (.conflictDup 6 8 8 10)
theorem t171076_ok : checkTreeNode 12 85 13 [1,3,0,11,10,6,9,8,12,5,2] [] [] t171076 = true := by
  decide +kernel
def t171075 : CertTree := (.conflictDup 2 4 5 8)
theorem t171075_ok : checkTreeNode 12 85 13 [1,3,12,11,10,6,9,8,0,5,2] [] [] t171075 = true := by
  decide +kernel
def t171074 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171074_ok : checkTreeNode 12 85 13 [1,3,0,11,10,6,9,8,0,5,2] [12] [] t171074 = true := by
  decide +kernel
def t171073 : CertTree := (.conflictDup 4 6 8 11)
theorem t171073_ok : checkTreeNode 12 85 13 [1,3,0,10,12,6,9,8,11,5,2] [] [] t171073 = true := by
  decide +kernel
def t171072 : CertTree := (.conflictDup 0 3 8 10)
theorem t171072_ok : checkTreeNode 12 85 13 [1,3,12,10,0,6,9,8,11,5,2] [] [] t171072 = true := by
  decide +kernel
def t171071 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171071_ok : checkTreeNode 12 85 13 [1,3,0,10,0,6,9,8,11,5,2] [12] [] t171071 = true := by
  decide +kernel
def t171070 : CertTree := (.conflictDup 6 8 8 10)
theorem t171070_ok : checkTreeNode 12 85 13 [1,3,10,11,0,6,9,8,12,5,2] [] [] t171070 = true := by
  decide +kernel
def t171069 : CertTree := (.conflictDup 3 5 5 8)
theorem t171069_ok : checkTreeNode 12 85 13 [1,3,10,11,12,6,9,8,0,5,2] [] [] t171069 = true := by
  decide +kernel
def t171068 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t171068_ok : checkTreeNode 12 85 13 [1,3,10,11,0,6,9,8,0,5,2] [12] [] t171068 = true := by
  decide +kernel
def t171067 : CertTree := (.conflictDup 4 7 7 10)
theorem t171067_ok : checkTreeNode 12 85 13 [1,3,0,11,9,6,10,8,12,5,2] [] [] t171067 = true := by
  decide +kernel
def t171066 : CertTree := (.conflictDup 0 3 5 7)
theorem t171066_ok : checkTreeNode 12 85 13 [1,3,12,11,9,6,10,8,0,5,2] [] [] t171066 = true := by
  decide +kernel
def t171065 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171065_ok : checkTreeNode 12 85 13 [1,3,0,11,9,6,10,8,0,5,2] [12] [] t171065 = true := by
  decide +kernel
def t171064 : CertTree := (.conflictDup 5 7 8 11)
theorem t171064_ok : checkTreeNode 12 85 13 [1,3,10,0,9,6,12,8,11,5,2] [] [] t171064 = true := by
  decide +kernel
def t171063 : CertTree := (.conflictDup 0 4 7 11)
theorem t171063_ok : checkTreeNode 12 85 13 [1,3,10,12,9,6,0,8,11,5,2] [] [] t171063 = true := by
  decide +kernel
def t171062 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t171062_ok : checkTreeNode 12 85 13 [1,3,10,0,9,6,0,8,11,5,2] [12] [] t171062 = true := by
  decide +kernel
def t171061 : CertTree := (.conflictDup 6 8 8 11)
theorem t171061_ok : checkTreeNode 12 85 13 [1,3,10,0,9,6,11,8,12,5,2] [] [] t171061 = true := by
  decide +kernel
def t171060 : CertTree := (.conflictDup 1 4 5 8)
theorem t171060_ok : checkTreeNode 12 85 13 [1,3,10,12,9,6,11,8,0,5,2] [] [] t171060 = true := by
  decide +kernel
def t171059 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t171059_ok : checkTreeNode 12 85 13 [1,3,10,0,9,6,11,8,0,5,2] [12] [] t171059 = true := by
  decide +kernel
def t171058 : CertTree := (.conflictDup 0 4 7 10)
theorem t171058_ok : checkTreeNode 12 85 13 [1,3,10,11,9,6,0,8,12,5,2] [] [] t171058 = true := by
  decide +kernel
def t171057 : CertTree := (.conflictDup 3 5 6 8)
theorem t171057_ok : checkTreeNode 12 85 13 [1,3,10,11,9,6,12,8,0,5,2] [] [] t171057 = true := by
  decide +kernel
def t171056 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t171056_ok : checkTreeNode 12 85 13 [1,3,10,11,9,6,0,8,0,5,2] [12] [] t171056 = true := by
  decide +kernel
def t171055 : CertTree := (.conflictDup 4 6 8 10)
theorem t171055_ok : checkTreeNode 12 85 13 [1,3,0,9,11,6,10,8,12,5,2] [] [] t171055 = true := by
  decide +kernel
def t171054 : CertTree := (.conflictDup 1 4 5 8)
theorem t171054_ok : checkTreeNode 12 85 13 [1,3,12,9,11,6,10,8,0,5,2] [] [] t171054 = true := by
  decide +kernel
def t171053 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171053_ok : checkTreeNode 12 85 13 [1,3,0,9,11,6,10,8,0,5,2] [12] [] t171053 = true := by
  decide +kernel
def t171052 : CertTree := (.conflictDup 3 5 8 11)
theorem t171052_ok : checkTreeNode 12 85 13 [1,3,11,9,10,6,0,8,12,5,2] [] [] t171052 = true := by
  decide +kernel
def t171051 : CertTree := (.conflictDup 2 4 6 8)
theorem t171051_ok : checkTreeNode 12 85 13 [1,3,11,9,10,6,12,8,0,5,2] [] [] t171051 = true := by
  decide +kernel
def t171050 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t171050_ok : checkTreeNode 12 85 13 [1,3,11,9,10,6,0,8,0,5,2] [12] [] t171050 = true := by
  decide +kernel
def t171049 : CertTree := (.conflictDup 2 4 8 11)
theorem t171049_ok : checkTreeNode 12 85 13 [1,3,10,9,11,6,0,8,12,5,2] [] [] t171049 = true := by
  decide +kernel
def t171048 : CertTree := (.conflictDup 3 5 6 8)
theorem t171048_ok : checkTreeNode 12 85 13 [1,3,10,9,11,6,12,8,0,5,2] [] [] t171048 = true := by
  decide +kernel
def t171047 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t171047_ok : checkTreeNode 12 85 13 [1,3,10,9,11,6,0,8,0,5,2] [12] [] t171047 = true := by
  decide +kernel
def t171046 : CertTree := (.advance 0 3 t193559)
theorem t171046_ok : checkTreeNode 12 85 13 [1,3,9,0,11,6,10,8,0,5,2] [] [] t171046 = true := by
  dsimp only [t171046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193559_ok]
  decide +kernel
def t171045 : CertTree := (.advance 0 3 t193558)
theorem t171045_ok : checkTreeNode 12 85 13 [1,3,9,0,10,6,11,8,0,5,2] [] [] t171045 = true := by
  dsimp only [t171045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193558_ok]
  decide +kernel
def t171044 : CertTree := (.advance 0 3 t193557)
theorem t171044_ok : checkTreeNode 12 85 13 [1,3,9,11,10,6,0,8,0,5,2] [] [] t171044 = true := by
  dsimp only [t171044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193557_ok]
  decide +kernel
def t171043 : CertTree := (.advance 0 3 t193556)
theorem t171043_ok : checkTreeNode 12 85 13 [1,3,9,10,11,6,0,8,0,5,2] [] [] t171043 = true := by
  dsimp only [t171043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193556_ok]
  decide +kernel
def t136200 : CertTree := (.branch false t171128 [(2,t171129),(5,t171130)])
theorem t136200_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,6,11,9,5,2] [] [] t136200 = true := by
  dsimp only [t136200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171128_ok,t171129_ok,t171130_ok]
  decide +kernel
def t136199 : CertTree := (.branch false t171125 [(2,t171126),(7,t171127)])
theorem t136199_ok : checkTreeNode 12 85 12 [1,3,0,8,10,11,6,0,9,5,2] [] [] t136199 = true := by
  dsimp only [t136199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171125_ok,t171126_ok,t171127_ok]
  decide +kernel
def t136198 : CertTree := (.conflictDup 1 3 8 10)
theorem t136198_ok : checkTreeNode 12 85 12 [1,3,11,8,10,0,6,0,9,5,2] [] [] t136198 = true := by
  decide +kernel
def t136197 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t136197_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,6,0,9,5,2] [11] [] t136197 = true := by
  decide +kernel
def t136196 : CertTree := (.conflictDup 5 7 8 10)
theorem t136196_ok : checkTreeNode 12 85 12 [1,3,0,8,0,10,6,9,11,5,2] [] [] t136196 = true := by
  decide +kernel
def t136195 : CertTree := (.branch false t171122 [(2,t171123),(8,t171124)])
theorem t136195_ok : checkTreeNode 12 85 12 [1,3,0,8,11,10,6,9,0,5,2] [] [] t136195 = true := by
  dsimp only [t136195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171122_ok,t171123_ok,t171124_ok]
  decide +kernel
def t136194 : CertTree := (.conflictDup 0 3 6 8)
theorem t136194_ok : checkTreeNode 12 85 12 [1,3,11,8,0,10,6,9,0,5,2] [] [] t136194 = true := by
  decide +kernel
def t136193 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t136193_ok : checkTreeNode 12 85 12 [1,3,0,8,0,10,6,9,0,5,2] [11] [] t136193 = true := by
  decide +kernel
def t136192 : CertTree := (.conflictDup 3 5 8 11)
theorem t136192_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,6,9,11,5,2] [] [] t136192 = true := by
  decide +kernel
def t136191 : CertTree := (.branch false t171119 [(2,t171120),(8,t171121)])
theorem t136191_ok : checkTreeNode 12 85 12 [1,3,0,8,10,11,6,9,0,5,2] [] [] t136191 = true := by
  dsimp only [t136191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171119_ok,t171120_ok,t171121_ok]
  decide +kernel
def t136190 : CertTree := (.conflictDup 0 3 6 8)
theorem t136190_ok : checkTreeNode 12 85 12 [1,3,11,8,10,0,6,9,0,5,2] [] [] t136190 = true := by
  decide +kernel
def t136189 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t136189_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,6,9,0,5,2] [11] [] t136189 = true := by
  decide +kernel
def t136188 : CertTree := (.conflictDup 2 4 8 11)
theorem t136188_ok : checkTreeNode 12 85 12 [1,3,10,8,0,0,6,9,11,5,2] [] [] t136188 = true := by
  decide +kernel
def t136187 : CertTree := (.branch false t171116 [(4,t171117),(8,t171118)])
theorem t136187_ok : checkTreeNode 12 85 12 [1,3,10,8,0,11,6,9,0,5,2] [] [] t136187 = true := by
  dsimp only [t136187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171116_ok,t171117_ok,t171118_ok]
  decide +kernel
def t136186 : CertTree := (.branch false t171113 [(5,t171114),(8,t171115)])
theorem t136186_ok : checkTreeNode 12 85 12 [1,3,10,8,11,0,6,9,0,5,2] [] [] t136186 = true := by
  dsimp only [t136186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171113_ok,t171114_ok,t171115_ok]
  decide +kernel
def t136185 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t136185_ok : checkTreeNode 12 85 12 [1,3,10,8,0,0,6,9,0,5,2] [11] [] t136185 = true := by
  decide +kernel
def t136184 : CertTree := (.conflictDup 6 8 8 10)
theorem t136184_ok : checkTreeNode 12 85 12 [1,3,0,8,0,9,6,10,11,5,2] [] [] t136184 = true := by
  decide +kernel
def t136183 : CertTree := (.branch false t171110 [(2,t171111),(8,t171112)])
theorem t136183_ok : checkTreeNode 12 85 12 [1,3,0,8,11,9,6,10,0,5,2] [] [] t136183 = true := by
  dsimp only [t136183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171110_ok,t171111_ok,t171112_ok]
  decide +kernel
def t136182 : CertTree := (.conflictDup 0 3 5 7)
theorem t136182_ok : checkTreeNode 12 85 12 [1,3,11,8,0,9,6,10,0,5,2] [] [] t136182 = true := by
  decide +kernel
def t136181 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t136181_ok : checkTreeNode 12 85 12 [1,3,0,8,0,9,6,10,0,5,2] [11] [] t136181 = true := by
  decide +kernel
def t136180 : CertTree := (.conflictDup 3 5 8 11)
theorem t136180_ok : checkTreeNode 12 85 12 [1,3,0,8,10,9,6,0,11,5,2] [] [] t136180 = true := by
  decide +kernel
def t136179 : CertTree := (.branch false t171107 [(2,t171108),(8,t171109)])
theorem t136179_ok : checkTreeNode 12 85 12 [1,3,0,8,10,9,6,11,0,5,2] [] [] t136179 = true := by
  dsimp only [t136179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171107_ok,t171108_ok,t171109_ok]
  decide +kernel
def t136178 : CertTree := (.conflictDup 0 3 5 7)
theorem t136178_ok : checkTreeNode 12 85 12 [1,3,11,8,10,9,6,0,0,5,2] [] [] t136178 = true := by
  decide +kernel
def t136177 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t136177_ok : checkTreeNode 12 85 12 [1,3,0,8,10,9,6,0,0,5,2] [11] [] t136177 = true := by
  decide +kernel
def t136176 : CertTree := (.conflictDup 2 4 8 11)
theorem t136176_ok : checkTreeNode 12 85 12 [1,3,10,8,0,9,6,0,11,5,2] [] [] t136176 = true := by
  decide +kernel
def t136175 : CertTree := (.branch false t171104 [(4,t171105),(8,t171106)])
theorem t136175_ok : checkTreeNode 12 85 12 [1,3,10,8,0,9,6,11,0,5,2] [] [] t136175 = true := by
  dsimp only [t136175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171104_ok,t171105_ok,t171106_ok]
  decide +kernel
def t136174 : CertTree := (.branch false t171101 [(7,t171102),(8,t171103)])
theorem t136174_ok : checkTreeNode 12 85 12 [1,3,10,8,11,9,6,0,0,5,2] [] [] t136174 = true := by
  dsimp only [t136174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171101_ok,t171102_ok,t171103_ok]
  decide +kernel
def t136173 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t136173_ok : checkTreeNode 12 85 12 [1,3,10,8,0,9,6,0,0,5,2] [11] [] t136173 = true := by
  decide +kernel
def t136172 : CertTree := (.conflictDup 6 8 8 10)
theorem t136172_ok : checkTreeNode 12 85 12 [1,3,0,8,9,0,6,10,11,5,2] [] [] t136172 = true := by
  decide +kernel
def t136171 : CertTree := (.conflictDup 3 5 5 7)
theorem t136171_ok : checkTreeNode 12 85 12 [1,3,0,8,9,11,6,10,0,5,2] [] [] t136171 = true := by
  decide +kernel
def t136170 : CertTree := (.branch false t171098 [(5,t171099),(8,t171100)])
theorem t136170_ok : checkTreeNode 12 85 12 [1,3,11,8,9,0,6,10,0,5,2] [] [] t136170 = true := by
  dsimp only [t136170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171098_ok,t171099_ok,t171100_ok]
  decide +kernel
def t136169 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t136169_ok : checkTreeNode 12 85 12 [1,3,0,8,9,0,6,10,0,5,2] [11] [] t136169 = true := by
  decide +kernel
def t136168 : CertTree := (.conflictDup 5 7 8 10)
theorem t136168_ok : checkTreeNode 12 85 12 [1,3,0,8,9,10,6,0,11,5,2] [] [] t136168 = true := by
  decide +kernel
def t136167 : CertTree := (.conflictDup 3 5 6 8)
theorem t136167_ok : checkTreeNode 12 85 12 [1,3,0,8,9,10,6,11,0,5,2] [] [] t136167 = true := by
  decide +kernel
def t136166 : CertTree := (.conflictDup 2 4 4 6)
theorem t136166_ok : checkTreeNode 12 85 12 [1,3,11,8,9,10,6,0,0,5,2] [] [] t136166 = true := by
  decide +kernel
def t136165 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t136165_ok : checkTreeNode 12 85 12 [1,3,0,8,9,10,6,0,0,5,2] [11] [] t136165 = true := by
  decide +kernel
def t136164 : CertTree := (.conflictDup 2 4 8 11)
theorem t136164_ok : checkTreeNode 12 85 12 [1,3,10,8,9,0,6,0,11,5,2] [] [] t136164 = true := by
  decide +kernel
def t136163 : CertTree := (.conflictDup 3 5 6 8)
theorem t136163_ok : checkTreeNode 12 85 12 [1,3,10,8,9,0,6,11,0,5,2] [] [] t136163 = true := by
  decide +kernel
def t136162 : CertTree := (.conflictDup 3 5 5 7)
theorem t136162_ok : checkTreeNode 12 85 12 [1,3,10,8,9,11,6,0,0,5,2] [] [] t136162 = true := by
  decide +kernel
def t136161 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t136161_ok : checkTreeNode 12 85 12 [1,3,10,8,9,0,6,0,0,5,2] [11] [] t136161 = true := by
  decide +kernel
def t136160 : CertTree := (.conflictDup 4 6 7 9)
theorem t136160_ok : checkTreeNode 12 85 12 [1,3,0,0,11,6,10,9,8,5,2] [] [] t136160 = true := by
  decide +kernel
def t136159 : CertTree := (.branch false t171095 [(2,t171096),(4,t171097)])
theorem t136159_ok : checkTreeNode 12 85 12 [1,3,0,11,0,6,10,9,8,5,2] [] [] t136159 = true := by
  dsimp only [t136159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171095_ok,t171096_ok,t171097_ok]
  decide +kernel
def t136158 : CertTree := (.conflictDup 0 3 8 11)
theorem t136158_ok : checkTreeNode 12 85 12 [1,3,11,0,0,6,10,9,8,5,2] [] [] t136158 = true := by
  decide +kernel
def t136157 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t136157_ok : checkTreeNode 12 85 12 [1,3,0,0,0,6,10,9,8,5,2] [11] [] t136157 = true := by
  decide +kernel
def t136156 : CertTree := (.conflictDup 5 7 7 9)
theorem t136156_ok : checkTreeNode 12 85 12 [1,3,0,0,10,6,11,9,8,5,2] [] [] t136156 = true := by
  decide +kernel
def t136155 : CertTree := (.branch false t171092 [(2,t171093),(6,t171094)])
theorem t136155_ok : checkTreeNode 12 85 12 [1,3,0,11,10,6,0,9,8,5,2] [] [] t136155 = true := by
  dsimp only [t136155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171092_ok,t171093_ok,t171094_ok]
  decide +kernel
def t136154 : CertTree := (.conflictDup 0 3 8 11)
theorem t136154_ok : checkTreeNode 12 85 12 [1,3,11,0,10,6,0,9,8,5,2] [] [] t136154 = true := by
  decide +kernel
def t136153 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136153_ok : checkTreeNode 12 85 12 [1,3,0,0,10,6,0,9,8,5,2] [11] [] t136153 = true := by
  decide +kernel
def t136152 : CertTree := (.conflictDup 5 7 7 9)
theorem t136152_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,11,9,8,5,2] [] [] t136152 = true := by
  decide +kernel
def t136151 : CertTree := (.conflictDup 4 6 7 9)
theorem t136151_ok : checkTreeNode 12 85 12 [1,3,0,10,11,6,0,9,8,5,2] [] [] t136151 = true := by
  decide +kernel
def t136150 : CertTree := (.conflictDup 0 3 8 11)
theorem t136150_ok : checkTreeNode 12 85 12 [1,3,11,10,0,6,0,9,8,5,2] [] [] t136150 = true := by
  decide +kernel
def t136149 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t136149_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,0,9,8,5,2] [11] [] t136149 = true := by
  decide +kernel
def t136148 : CertTree := (.branch false t171089 [(2,t171090),(4,t171091)])
theorem t136148_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,11,10,8,5,2] [] [] t136148 = true := by
  dsimp only [t136148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171089_ok,t171090_ok,t171091_ok]
  decide +kernel
def t136147 : CertTree := (.branch false t171086 [(2,t171087),(6,t171088)])
theorem t136147_ok : checkTreeNode 12 85 12 [1,3,0,9,11,6,0,10,8,5,2] [] [] t136147 = true := by
  dsimp only [t136147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171086_ok,t171087_ok,t171088_ok]
  decide +kernel
def t136146 : CertTree := (.conflictDup 0 3 8 11)
theorem t136146_ok : checkTreeNode 12 85 12 [1,3,11,9,0,6,0,10,8,5,2] [] [] t136146 = true := by
  decide +kernel
def t136145 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t136145_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,0,10,8,5,2] [11] [] t136145 = true := by
  decide +kernel
def t136144 : CertTree := (.branch false t171083 [(2,t171084),(4,t171085)])
theorem t136144_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,10,11,8,5,2] [] [] t136144 = true := by
  dsimp only [t136144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171083_ok,t171084_ok,t171085_ok]
  decide +kernel
def t136143 : CertTree := (.branch false t171080 [(2,t171081),(7,t171082)])
theorem t136143_ok : checkTreeNode 12 85 12 [1,3,0,9,11,6,10,0,8,5,2] [] [] t136143 = true := by
  dsimp only [t136143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171080_ok,t171081_ok,t171082_ok]
  decide +kernel
def t136142 : CertTree := (.conflictDup 0 3 8 11)
theorem t136142_ok : checkTreeNode 12 85 12 [1,3,11,9,0,6,10,0,8,5,2] [] [] t136142 = true := by
  decide +kernel
def t136141 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t136141_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,10,0,8,5,2] [11] [] t136141 = true := by
  decide +kernel
def t136140 : CertTree := (.conflictDup 3 5 7 9)
theorem t136140_ok : checkTreeNode 12 85 12 [1,3,0,9,10,6,0,11,8,5,2] [] [] t136140 = true := by
  decide +kernel
def t136139 : CertTree := (.branch false t171077 [(2,t171078),(7,t171079)])
theorem t136139_ok : checkTreeNode 12 85 12 [1,3,0,9,10,6,11,0,8,5,2] [] [] t136139 = true := by
  dsimp only [t136139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171077_ok,t171078_ok,t171079_ok]
  decide +kernel
def t136138 : CertTree := (.conflictDup 0 3 8 11)
theorem t136138_ok : checkTreeNode 12 85 12 [1,3,11,9,10,6,0,0,8,5,2] [] [] t136138 = true := by
  decide +kernel
def t136137 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t136137_ok : checkTreeNode 12 85 12 [1,3,0,9,10,6,0,0,8,5,2] [11] [] t136137 = true := by
  decide +kernel
def t136136 : CertTree := (.conflictDup 5 7 7 9)
theorem t136136_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,11,8,9,5,2] [] [] t136136 = true := by
  decide +kernel
def t136135 : CertTree := (.conflictDup 4 6 7 9)
theorem t136135_ok : checkTreeNode 12 85 12 [1,3,0,10,11,6,0,8,9,5,2] [] [] t136135 = true := by
  decide +kernel
def t136134 : CertTree := (.conflictDup 1 3 8 10)
theorem t136134_ok : checkTreeNode 12 85 12 [1,3,11,10,0,6,0,8,9,5,2] [] [] t136134 = true := by
  decide +kernel
def t136133 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t136133_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,0,8,9,5,2] [11] [] t136133 = true := by
  decide +kernel
def t136132 : CertTree := (.conflictDup 4 6 8 10)
theorem t136132_ok : checkTreeNode 12 85 12 [1,3,0,0,10,6,9,8,11,5,2] [] [] t136132 = true := by
  decide +kernel
def t136131 : CertTree := (.branch false t171074 [(2,t171075),(8,t171076)])
theorem t136131_ok : checkTreeNode 12 85 12 [1,3,0,11,10,6,9,8,0,5,2] [] [] t136131 = true := by
  dsimp only [t136131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171074_ok,t171075_ok,t171076_ok]
  decide +kernel
def t136130 : CertTree := (.conflictDup 0 3 5 7)
theorem t136130_ok : checkTreeNode 12 85 12 [1,3,11,0,10,6,9,8,0,5,2] [] [] t136130 = true := by
  decide +kernel
def t136129 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t136129_ok : checkTreeNode 12 85 12 [1,3,0,0,10,6,9,8,0,5,2] [11] [] t136129 = true := by
  decide +kernel
def t136128 : CertTree := (.branch false t171071 [(2,t171072),(4,t171073)])
theorem t136128_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,9,8,11,5,2] [] [] t136128 = true := by
  dsimp only [t136128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171071_ok,t171072_ok,t171073_ok]
  decide +kernel
def t136127 : CertTree := (.conflictDup 4 6 6 8)
theorem t136127_ok : checkTreeNode 12 85 12 [1,3,0,10,11,6,9,8,0,5,2] [] [] t136127 = true := by
  decide +kernel
def t136126 : CertTree := (.conflictDup 0 3 5 7)
theorem t136126_ok : checkTreeNode 12 85 12 [1,3,11,10,0,6,9,8,0,5,2] [] [] t136126 = true := by
  decide +kernel
def t136125 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t136125_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,9,8,0,5,2] [11] [] t136125 = true := by
  decide +kernel
def t136124 : CertTree := (.dual 2 [(1,p 0x6922106)] [])
theorem t136124_ok : checkTreeNode 12 85 12 [1,3,10,0,0,6,9,8,11,5,2] [] [] t136124 = true := by
  decide +kernel
def t136123 : CertTree := (.conflictDup 4 6 6 8)
theorem t136123_ok : checkTreeNode 12 85 12 [1,3,10,0,11,6,9,8,0,5,2] [] [] t136123 = true := by
  decide +kernel
def t136122 : CertTree := (.branch false t171068 [(4,t171069),(8,t171070)])
theorem t136122_ok : checkTreeNode 12 85 12 [1,3,10,11,0,6,9,8,0,5,2] [] [] t136122 = true := by
  dsimp only [t136122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171068_ok,t171069_ok,t171070_ok]
  decide +kernel
def t136121 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t136121_ok : checkTreeNode 12 85 12 [1,3,10,0,0,6,9,8,0,5,2] [11] [] t136121 = true := by
  decide +kernel
def t136120 : CertTree := (.conflictDup 6 8 8 11)
theorem t136120_ok : checkTreeNode 12 85 12 [1,3,0,0,9,6,10,8,11,5,2] [] [] t136120 = true := by
  decide +kernel
def t136119 : CertTree := (.branch false t171065 [(2,t171066),(8,t171067)])
theorem t136119_ok : checkTreeNode 12 85 12 [1,3,0,11,9,6,10,8,0,5,2] [] [] t136119 = true := by
  dsimp only [t136119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171065_ok,t171066_ok,t171067_ok]
  decide +kernel
def t136118 : CertTree := (.conflictDup 0 3 4 6)
theorem t136118_ok : checkTreeNode 12 85 12 [1,3,11,0,9,6,10,8,0,5,2] [] [] t136118 = true := by
  decide +kernel
def t136117 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t136117_ok : checkTreeNode 12 85 12 [1,3,0,0,9,6,10,8,0,5,2] [11] [] t136117 = true := by
  decide +kernel
def t136116 : CertTree := (.conflictDup 3 5 7 9)
theorem t136116_ok : checkTreeNode 12 85 12 [1,3,0,10,9,6,0,8,11,5,2] [] [] t136116 = true := by
  decide +kernel
def t136115 : CertTree := (.conflictDup 3 5 6 8)
theorem t136115_ok : checkTreeNode 12 85 12 [1,3,0,10,9,6,11,8,0,5,2] [] [] t136115 = true := by
  decide +kernel
def t136114 : CertTree := (.conflictDup 0 3 4 6)
theorem t136114_ok : checkTreeNode 12 85 12 [1,3,11,10,9,6,0,8,0,5,2] [] [] t136114 = true := by
  decide +kernel
def t136113 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t136113_ok : checkTreeNode 12 85 12 [1,3,0,10,9,6,0,8,0,5,2] [11] [] t136113 = true := by
  decide +kernel
def t136112 : CertTree := (.branch false t171062 [(3,t171063),(6,t171064)])
theorem t136112_ok : checkTreeNode 12 85 12 [1,3,10,0,9,6,0,8,11,5,2] [] [] t136112 = true := by
  dsimp only [t136112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171062_ok,t171063_ok,t171064_ok]
  decide +kernel
def t136111 : CertTree := (.branch false t171059 [(3,t171060),(8,t171061)])
theorem t136111_ok : checkTreeNode 12 85 12 [1,3,10,0,9,6,11,8,0,5,2] [] [] t136111 = true := by
  dsimp only [t136111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171059_ok,t171060_ok,t171061_ok]
  decide +kernel
def t136110 : CertTree := (.branch false t171056 [(6,t171057),(8,t171058)])
theorem t136110_ok : checkTreeNode 12 85 12 [1,3,10,11,9,6,0,8,0,5,2] [] [] t136110 = true := by
  dsimp only [t136110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171056_ok,t171057_ok,t171058_ok]
  decide +kernel
def t136109 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t136109_ok : checkTreeNode 12 85 12 [1,3,10,0,9,6,0,8,0,5,2] [11] [] t136109 = true := by
  decide +kernel
def t136108 : CertTree := (.conflictDup 5 7 8 11)
theorem t136108_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,11,8,10,5,2] [] [] t136108 = true := by
  decide +kernel
def t136107 : CertTree := (.conflictDup 4 6 8 11)
theorem t136107_ok : checkTreeNode 12 85 12 [1,3,0,9,11,6,0,8,10,5,2] [] [] t136107 = true := by
  decide +kernel
def t136106 : CertTree := (.conflictDup 0 3 8 10)
theorem t136106_ok : checkTreeNode 12 85 12 [1,3,11,9,0,6,0,8,10,5,2] [] [] t136106 = true := by
  decide +kernel
def t136105 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t136105_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,0,8,10,5,2] [11] [] t136105 = true := by
  decide +kernel
def t136104 : CertTree := (.conflictDup 6 8 8 11)
theorem t136104_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,10,8,11,5,2] [] [] t136104 = true := by
  decide +kernel
def t136103 : CertTree := (.branch false t171053 [(2,t171054),(8,t171055)])
theorem t136103_ok : checkTreeNode 12 85 12 [1,3,0,9,11,6,10,8,0,5,2] [] [] t136103 = true := by
  dsimp only [t136103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171053_ok,t171054_ok,t171055_ok]
  decide +kernel
def t136102 : CertTree := (.conflictDup 0 4 5 8)
theorem t136102_ok : checkTreeNode 12 85 12 [1,3,11,9,0,6,10,8,0,5,2] [] [] t136102 = true := by
  decide +kernel
def t136101 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t136101_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,10,8,0,5,2] [11] [] t136101 = true := by
  decide +kernel
def t136100 : CertTree := (.conflictDup 4 6 8 10)
theorem t136100_ok : checkTreeNode 12 85 12 [1,3,0,9,10,6,0,8,11,5,2] [] [] t136100 = true := by
  decide +kernel
def t136099 : CertTree := (.conflictDup 3 5 6 8)
theorem t136099_ok : checkTreeNode 12 85 12 [1,3,0,9,10,6,11,8,0,5,2] [] [] t136099 = true := by
  decide +kernel
def t136098 : CertTree := (.branch false t171050 [(6,t171051),(8,t171052)])
theorem t136098_ok : checkTreeNode 12 85 12 [1,3,11,9,10,6,0,8,0,5,2] [] [] t136098 = true := by
  dsimp only [t136098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171050_ok,t171051_ok,t171052_ok]
  decide +kernel
def t136097 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t136097_ok : checkTreeNode 12 85 12 [1,3,0,9,10,6,0,8,0,5,2] [11] [] t136097 = true := by
  decide +kernel
def t136096 : CertTree := (.conflictDup 2 4 7 9)
theorem t136096_ok : checkTreeNode 12 85 12 [1,3,10,9,0,6,0,8,11,5,2] [] [] t136096 = true := by
  decide +kernel
def t136095 : CertTree := (.conflictDup 2 4 6 8)
theorem t136095_ok : checkTreeNode 12 85 12 [1,3,10,9,0,6,11,8,0,5,2] [] [] t136095 = true := by
  decide +kernel
def t136094 : CertTree := (.branch false t171047 [(6,t171048),(8,t171049)])
theorem t136094_ok : checkTreeNode 12 85 12 [1,3,10,9,11,6,0,8,0,5,2] [] [] t136094 = true := by
  dsimp only [t136094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171047_ok,t171048_ok,t171049_ok]
  decide +kernel
def t136093 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t136093_ok : checkTreeNode 12 85 12 [1,3,10,9,0,6,0,8,0,5,2] [11] [] t136093 = true := by
  decide +kernel
def t136092 : CertTree := (.conflictDup 6 8 8 11)
theorem t136092_ok : checkTreeNode 12 85 12 [1,3,9,0,0,6,10,8,11,5,2] [] [] t136092 = true := by
  decide +kernel
def t136091 : CertTree := (.advance 1 3 t171046)
theorem t136091_ok : checkTreeNode 12 85 12 [1,3,9,0,11,6,10,8,0,5,2] [] [] t136091 = true := by
  dsimp only [t136091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171046_ok]
  decide +kernel
def t136090 : CertTree := (.conflictDup 0 4 5 8)
theorem t136090_ok : checkTreeNode 12 85 12 [1,3,9,11,0,6,10,8,0,5,2] [] [] t136090 = true := by
  decide +kernel
def t136089 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t136089_ok : checkTreeNode 12 85 12 [1,3,9,0,0,6,10,8,0,5,2] [11] [] t136089 = true := by
  decide +kernel
def t136088 : CertTree := (.conflictDup 4 6 8 10)
theorem t136088_ok : checkTreeNode 12 85 12 [1,3,9,0,10,6,0,8,11,5,2] [] [] t136088 = true := by
  decide +kernel
def t136087 : CertTree := (.advance 1 3 t171045)
theorem t136087_ok : checkTreeNode 12 85 12 [1,3,9,0,10,6,11,8,0,5,2] [] [] t136087 = true := by
  dsimp only [t136087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171045_ok]
  decide +kernel
def t136086 : CertTree := (.advance 1 3 t171044)
theorem t136086_ok : checkTreeNode 12 85 12 [1,3,9,11,10,6,0,8,0,5,2] [] [] t136086 = true := by
  dsimp only [t136086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171044_ok]
  decide +kernel
def t136085 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t136085_ok : checkTreeNode 12 85 12 [1,3,9,0,10,6,0,8,0,5,2] [11] [] t136085 = true := by
  decide +kernel
def t136084 : CertTree := (.conflictDup 2 4 7 9)
theorem t136084_ok : checkTreeNode 12 85 12 [1,3,9,10,0,6,0,8,11,5,2] [] [] t136084 = true := by
  decide +kernel
def t136083 : CertTree := (.conflictDup 2 4 6 8)
theorem t136083_ok : checkTreeNode 12 85 12 [1,3,9,10,0,6,11,8,0,5,2] [] [] t136083 = true := by
  decide +kernel
def t136082 : CertTree := (.advance 1 3 t171043)
theorem t136082_ok : checkTreeNode 12 85 12 [1,3,9,10,11,6,0,8,0,5,2] [] [] t136082 = true := by
  dsimp only [t136082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171043_ok]
  decide +kernel
def t136081 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t136081_ok : checkTreeNode 12 85 12 [1,3,9,10,0,6,0,8,0,5,2] [11] [] t136081 = true := by
  decide +kernel
def t97803 : CertTree := (.conflictDup 6 8 8 11)
theorem t97803_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,6,10,9,5,2] [] [] t97803 = true := by
  decide +kernel
def t97802 : CertTree := (.conflictDup 5 7 8 11)
theorem t97802_ok : checkTreeNode 12 85 11 [1,3,0,8,0,10,6,0,9,5,2] [] [] t97802 = true := by
  decide +kernel
def t97801 : CertTree := (.branch false t136197 [(2,t136198),(5,t136199),(7,t136200)])
theorem t97801_ok : checkTreeNode 12 85 11 [1,3,0,8,10,0,6,0,9,5,2] [] [] t97801 = true := by
  dsimp only [t97801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136197_ok,t136198_ok,t136199_ok,t136200_ok]
  decide +kernel
def t97800 : CertTree := (.conflictDup 0 3 8 10)
theorem t97800_ok : checkTreeNode 12 85 11 [1,3,10,8,0,0,6,0,9,5,2] [] [] t97800 = true := by
  decide +kernel
def t97799 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t97799_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,6,0,9,5,2] [10] [] t97799 = true := by
  decide +kernel
def t97798 : CertTree := (.conflictDup 6 8 8 10)
theorem t97798_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,6,9,10,5,2] [] [] t97798 = true := by
  decide +kernel
def t97797 : CertTree := (.branch false t136193 [(2,t136194),(4,t136195),(8,t136196)])
theorem t97797_ok : checkTreeNode 12 85 11 [1,3,0,8,0,10,6,9,0,5,2] [] [] t97797 = true := by
  dsimp only [t97797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136193_ok,t136194_ok,t136195_ok,t136196_ok]
  decide +kernel
def t97796 : CertTree := (.branch false t136189 [(2,t136190),(5,t136191),(8,t136192)])
theorem t97796_ok : checkTreeNode 12 85 11 [1,3,0,8,10,0,6,9,0,5,2] [] [] t97796 = true := by
  dsimp only [t97796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136189_ok,t136190_ok,t136191_ok,t136192_ok]
  decide +kernel
def t97795 : CertTree := (.branch false t136185 [(4,t136186),(5,t136187),(8,t136188)])
theorem t97795_ok : checkTreeNode 12 85 11 [1,3,10,8,0,0,6,9,0,5,2] [] [] t97795 = true := by
  dsimp only [t97795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136185_ok,t136186_ok,t136187_ok,t136188_ok]
  decide +kernel
def t97794 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97794_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,6,9,0,5,2] [10] [] t97794 = true := by
  decide +kernel
def t97793 : CertTree := (.conflictDup 5 7 8 10)
theorem t97793_ok : checkTreeNode 12 85 11 [1,3,0,8,0,9,6,0,10,5,2] [] [] t97793 = true := by
  decide +kernel
def t97792 : CertTree := (.branch false t136181 [(2,t136182),(4,t136183),(8,t136184)])
theorem t97792_ok : checkTreeNode 12 85 11 [1,3,0,8,0,9,6,10,0,5,2] [] [] t97792 = true := by
  dsimp only [t97792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136181_ok,t136182_ok,t136183_ok,t136184_ok]
  decide +kernel
def t97791 : CertTree := (.branch false t136177 [(2,t136178),(7,t136179),(8,t136180)])
theorem t97791_ok : checkTreeNode 12 85 11 [1,3,0,8,10,9,6,0,0,5,2] [] [] t97791 = true := by
  dsimp only [t97791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136177_ok,t136178_ok,t136179_ok,t136180_ok]
  decide +kernel
def t97790 : CertTree := (.branch false t136173 [(4,t136174),(7,t136175),(8,t136176)])
theorem t97790_ok : checkTreeNode 12 85 11 [1,3,10,8,0,9,6,0,0,5,2] [] [] t97790 = true := by
  dsimp only [t97790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136173_ok,t136174_ok,t136175_ok,t136176_ok]
  decide +kernel
def t97789 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t97789_ok : checkTreeNode 12 85 11 [1,3,0,8,0,9,6,0,0,5,2] [10] [] t97789 = true := by
  decide +kernel
def t97788 : CertTree := (.conflictDup 3 5 8 11)
theorem t97788_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,6,0,10,5,2] [] [] t97788 = true := by
  decide +kernel
def t97787 : CertTree := (.branch false t136169 [(2,t136170),(5,t136171),(8,t136172)])
theorem t97787_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,6,10,0,5,2] [] [] t97787 = true := by
  dsimp only [t97787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136169_ok,t136170_ok,t136171_ok,t136172_ok]
  decide +kernel
def t97786 : CertTree := (.branch false t136165 [(2,t136166),(7,t136167),(8,t136168)])
theorem t97786_ok : checkTreeNode 12 85 11 [1,3,0,8,9,10,6,0,0,5,2] [] [] t97786 = true := by
  dsimp only [t97786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136165_ok,t136166_ok,t136167_ok,t136168_ok]
  decide +kernel
def t97785 : CertTree := (.branch false t136161 [(5,t136162),(7,t136163),(8,t136164)])
theorem t97785_ok : checkTreeNode 12 85 11 [1,3,10,8,9,0,6,0,0,5,2] [] [] t97785 = true := by
  dsimp only [t97785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136161_ok,t136162_ok,t136163_ok,t136164_ok]
  decide +kernel
def t97784 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t97784_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,6,0,0,5,2] [10] [] t97784 = true := by
  decide +kernel
def t97783 : CertTree := (.branch false t136157 [(2,t136158),(3,t136159),(4,t136160)])
theorem t97783_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,10,9,8,5,2] [] [] t97783 = true := by
  dsimp only [t97783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136157_ok,t136158_ok,t136159_ok,t136160_ok]
  decide +kernel
def t97782 : CertTree := (.branch false t136153 [(2,t136154),(3,t136155),(6,t136156)])
theorem t97782_ok : checkTreeNode 12 85 11 [1,3,0,0,10,6,0,9,8,5,2] [] [] t97782 = true := by
  dsimp only [t97782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136153_ok,t136154_ok,t136155_ok,t136156_ok]
  decide +kernel
def t97781 : CertTree := (.branch false t136149 [(2,t136150),(4,t136151),(6,t136152)])
theorem t97781_ok : checkTreeNode 12 85 11 [1,3,0,10,0,6,0,9,8,5,2] [] [] t97781 = true := by
  dsimp only [t97781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136149_ok,t136150_ok,t136151_ok,t136152_ok]
  decide +kernel
def t97780 : CertTree := (.conflictDup 1 3 8 10)
theorem t97780_ok : checkTreeNode 12 85 11 [1,3,10,0,0,6,0,9,8,5,2] [] [] t97780 = true := by
  decide +kernel
def t97779 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t97779_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,0,9,8,5,2] [10] [] t97779 = true := by
  decide +kernel
def t97778 : CertTree := (.branch false t136145 [(2,t136146),(4,t136147),(6,t136148)])
theorem t97778_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,0,10,8,5,2] [] [] t97778 = true := by
  dsimp only [t97778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136145_ok,t136146_ok,t136147_ok,t136148_ok]
  decide +kernel
def t97777 : CertTree := (.branch false t136141 [(2,t136142),(4,t136143),(7,t136144)])
theorem t97777_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,10,0,8,5,2] [] [] t97777 = true := by
  dsimp only [t97777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136141_ok,t136142_ok,t136143_ok,t136144_ok]
  decide +kernel
def t97776 : CertTree := (.branch false t136137 [(2,t136138),(6,t136139),(7,t136140)])
theorem t97776_ok : checkTreeNode 12 85 11 [1,3,0,9,10,6,0,0,8,5,2] [] [] t97776 = true := by
  dsimp only [t97776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136137_ok,t136138_ok,t136139_ok,t136140_ok]
  decide +kernel
def t97775 : CertTree := (.conflictDup 1 3 8 10)
theorem t97775_ok : checkTreeNode 12 85 11 [1,3,10,9,0,6,0,0,8,5,2] [] [] t97775 = true := by
  decide +kernel
def t97774 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t97774_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,0,0,8,5,2] [10] [] t97774 = true := by
  decide +kernel
def t97773 : CertTree := (.conflictDup 5 7 8 11)
theorem t97773_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,10,8,9,5,2] [] [] t97773 = true := by
  decide +kernel
def t97772 : CertTree := (.conflictDup 4 6 8 11)
theorem t97772_ok : checkTreeNode 12 85 11 [1,3,0,0,10,6,0,8,9,5,2] [] [] t97772 = true := by
  decide +kernel
def t97771 : CertTree := (.branch false t136133 [(2,t136134),(4,t136135),(6,t136136)])
theorem t97771_ok : checkTreeNode 12 85 11 [1,3,0,10,0,6,0,8,9,5,2] [] [] t97771 = true := by
  dsimp only [t97771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136133_ok,t136134_ok,t136135_ok,t136136_ok]
  decide +kernel
def t97770 : CertTree := (.conflictDup 0 3 8 10)
theorem t97770_ok : checkTreeNode 12 85 11 [1,3,10,0,0,6,0,8,9,5,2] [] [] t97770 = true := by
  decide +kernel
def t97769 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t97769_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,0,8,9,5,2] [10] [] t97769 = true := by
  decide +kernel
def t97768 : CertTree := (.conflictDup 6 8 8 11)
theorem t97768_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,9,8,10,5,2] [] [] t97768 = true := by
  decide +kernel
def t97767 : CertTree := (.branch false t136129 [(2,t136130),(3,t136131),(8,t136132)])
theorem t97767_ok : checkTreeNode 12 85 11 [1,3,0,0,10,6,9,8,0,5,2] [] [] t97767 = true := by
  dsimp only [t97767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136129_ok,t136130_ok,t136131_ok,t136132_ok]
  decide +kernel
def t97766 : CertTree := (.branch false t136125 [(2,t136126),(4,t136127),(8,t136128)])
theorem t97766_ok : checkTreeNode 12 85 11 [1,3,0,10,0,6,9,8,0,5,2] [] [] t97766 = true := by
  dsimp only [t97766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136125_ok,t136126_ok,t136127_ok,t136128_ok]
  decide +kernel
def t97765 : CertTree := (.branch false t136121 [(3,t136122),(4,t136123),(8,t136124)])
theorem t97765_ok : checkTreeNode 12 85 11 [1,3,10,0,0,6,9,8,0,5,2] [] [] t97765 = true := by
  dsimp only [t97765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136121_ok,t136122_ok,t136123_ok,t136124_ok]
  decide +kernel
def t97764 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t97764_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,9,8,0,5,2] [10] [] t97764 = true := by
  decide +kernel
def t97763 : CertTree := (.conflictDup 4 6 8 10)
theorem t97763_ok : checkTreeNode 12 85 11 [1,3,0,0,9,6,0,8,10,5,2] [] [] t97763 = true := by
  decide +kernel
def t97762 : CertTree := (.branch false t136117 [(2,t136118),(3,t136119),(8,t136120)])
theorem t97762_ok : checkTreeNode 12 85 11 [1,3,0,0,9,6,10,8,0,5,2] [] [] t97762 = true := by
  dsimp only [t97762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136117_ok,t136118_ok,t136119_ok,t136120_ok]
  decide +kernel
def t97761 : CertTree := (.branch false t136113 [(2,t136114),(6,t136115),(8,t136116)])
theorem t97761_ok : checkTreeNode 12 85 11 [1,3,0,10,9,6,0,8,0,5,2] [] [] t97761 = true := by
  dsimp only [t97761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136113_ok,t136114_ok,t136115_ok,t136116_ok]
  decide +kernel
def t97760 : CertTree := (.branch false t136109 [(3,t136110),(6,t136111),(8,t136112)])
theorem t97760_ok : checkTreeNode 12 85 11 [1,3,10,0,9,6,0,8,0,5,2] [] [] t97760 = true := by
  dsimp only [t97760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136109_ok,t136110_ok,t136111_ok,t136112_ok]
  decide +kernel
def t97759 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97759_ok : checkTreeNode 12 85 11 [1,3,0,0,9,6,0,8,0,5,2] [10] [] t97759 = true := by
  decide +kernel
def t97758 : CertTree := (.branch false t136105 [(2,t136106),(4,t136107),(6,t136108)])
theorem t97758_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,0,8,10,5,2] [] [] t97758 = true := by
  dsimp only [t97758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136105_ok,t136106_ok,t136107_ok,t136108_ok]
  decide +kernel
def t97757 : CertTree := (.branch false t136101 [(2,t136102),(4,t136103),(8,t136104)])
theorem t97757_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,10,8,0,5,2] [] [] t97757 = true := by
  dsimp only [t97757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136101_ok,t136102_ok,t136103_ok,t136104_ok]
  decide +kernel
def t97756 : CertTree := (.branch false t136097 [(2,t136098),(6,t136099),(8,t136100)])
theorem t97756_ok : checkTreeNode 12 85 11 [1,3,0,9,10,6,0,8,0,5,2] [] [] t97756 = true := by
  dsimp only [t97756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136097_ok,t136098_ok,t136099_ok,t136100_ok]
  decide +kernel
def t97755 : CertTree := (.branch false t136093 [(4,t136094),(6,t136095),(8,t136096)])
theorem t97755_ok : checkTreeNode 12 85 11 [1,3,10,9,0,6,0,8,0,5,2] [] [] t97755 = true := by
  dsimp only [t97755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136093_ok,t136094_ok,t136095_ok,t136096_ok]
  decide +kernel
def t97754 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97754_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,0,8,0,5,2] [10] [] t97754 = true := by
  decide +kernel
def t97753 : CertTree := (.dual 10002 [(1429,p 0x1120e61a58841842082102),(714,p 0x111ce61a2108),(2143,p 0x1ce71a2108)] [])
theorem t97753_ok : checkTreeNode 12 85 11 [1,3,9,0,0,6,0,8,10,5,2] [] [] t97753 = true := by
  decide +kernel
def t97752 : CertTree := (.branch false t136089 [(3,t136090),(4,t136091),(8,t136092)])
theorem t97752_ok : checkTreeNode 12 85 11 [1,3,9,0,0,6,10,8,0,5,2] [] [] t97752 = true := by
  dsimp only [t97752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136089_ok,t136090_ok,t136091_ok,t136092_ok]
  decide +kernel
def t97751 : CertTree := (.branch false t136085 [(3,t136086),(6,t136087),(8,t136088)])
theorem t97751_ok : checkTreeNode 12 85 11 [1,3,9,0,10,6,0,8,0,5,2] [] [] t97751 = true := by
  dsimp only [t97751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136085_ok,t136086_ok,t136087_ok,t136088_ok]
  decide +kernel
def t97750 : CertTree := (.branch false t136081 [(4,t136082),(6,t136083),(8,t136084)])
theorem t97750_ok : checkTreeNode 12 85 11 [1,3,9,10,0,6,0,8,0,5,2] [] [] t97750 = true := by
  dsimp only [t97750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136081_ok,t136082_ok,t136083_ok,t136084_ok]
  decide +kernel
def t97749 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t97749_ok : checkTreeNode 12 85 11 [1,3,9,0,0,6,0,8,0,5,2] [10] [] t97749 = true := by
  decide +kernel
def t59983 : CertTree := (.branch false t97799 [(2,t97800),(4,t97801),(5,t97802),(7,t97803)])
theorem t59983_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,6,0,9,5,2] [] [] t59983 = true := by
  dsimp only [t59983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97799_ok,t97800_ok,t97801_ok,t97802_ok,t97803_ok]
  decide +kernel
def t59982 : CertTree := (.branch false t97794 [(2,t97795),(4,t97796),(5,t97797),(8,t97798)])
theorem t59982_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,6,9,0,5,2] [] [] t59982 = true := by
  dsimp only [t59982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97794_ok,t97795_ok,t97796_ok,t97797_ok,t97798_ok]
  decide +kernel
def t59981 : CertTree := (.branch false t97789 [(2,t97790),(4,t97791),(7,t97792),(8,t97793)])
theorem t59981_ok : checkTreeNode 12 85 10 [1,3,0,8,0,9,6,0,0,5,2] [] [] t59981 = true := by
  dsimp only [t59981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97789_ok,t97790_ok,t97791_ok,t97792_ok,t97793_ok]
  decide +kernel
def t59980 : CertTree := (.branch false t97784 [(2,t97785),(5,t97786),(7,t97787),(8,t97788)])
theorem t59980_ok : checkTreeNode 12 85 10 [1,3,0,8,9,0,6,0,0,5,2] [] [] t59980 = true := by
  dsimp only [t59980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97784_ok,t97785_ok,t97786_ok,t97787_ok,t97788_ok]
  decide +kernel
def t59979 : CertTree := (.dual 10000 [(3333,p 0x1744841c7962948),(3334,p 0x21081a294a)] [])
theorem t59979_ok : checkTreeNode 12 85 10 [1,3,9,8,0,0,6,0,0,5,2] [] [] t59979 = true := by
  decide +kernel
def t59978 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t59978_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,6,0,0,5,2] [9] [] t59978 = true := by
  decide +kernel
def t59977 : CertTree := (.branch false t97779 [(2,t97780),(3,t97781),(4,t97782),(6,t97783)])
theorem t59977_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,0,9,8,5,2] [] [] t59977 = true := by
  dsimp only [t59977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97779_ok,t97780_ok,t97781_ok,t97782_ok,t97783_ok]
  decide +kernel
def t59976 : CertTree := (.conflictDup 5 7 8 11)
theorem t59976_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,9,0,8,5,2] [] [] t59976 = true := by
  decide +kernel
def t59975 : CertTree := (.conflictDup 4 6 8 11)
theorem t59975_ok : checkTreeNode 12 85 10 [1,3,0,0,9,6,0,0,8,5,2] [] [] t59975 = true := by
  decide +kernel
def t59974 : CertTree := (.branch false t97774 [(2,t97775),(4,t97776),(6,t97777),(7,t97778)])
theorem t59974_ok : checkTreeNode 12 85 10 [1,3,0,9,0,6,0,0,8,5,2] [] [] t59974 = true := by
  dsimp only [t59974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97774_ok,t97775_ok,t97776_ok,t97777_ok,t97778_ok]
  decide +kernel
def t59973 : CertTree := (.conflictDup 0 3 8 10)
theorem t59973_ok : checkTreeNode 12 85 10 [1,3,9,0,0,6,0,0,8,5,2] [] [] t59973 = true := by
  decide +kernel
def t59972 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t59972_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,0,0,8,5,2] [9] [] t59972 = true := by
  decide +kernel
def t59971 : CertTree := (.branch false t97769 [(2,t97770),(3,t97771),(4,t97772),(6,t97773)])
theorem t59971_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,0,8,9,5,2] [] [] t59971 = true := by
  dsimp only [t59971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97769_ok,t97770_ok,t97771_ok,t97772_ok,t97773_ok]
  decide +kernel
def t59970 : CertTree := (.branch false t97764 [(2,t97765),(3,t97766),(4,t97767),(8,t97768)])
theorem t59970_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,9,8,0,5,2] [] [] t59970 = true := by
  dsimp only [t59970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97764_ok,t97765_ok,t97766_ok,t97767_ok,t97768_ok]
  decide +kernel
def t59969 : CertTree := (.branch false t97759 [(2,t97760),(3,t97761),(6,t97762),(8,t97763)])
theorem t59969_ok : checkTreeNode 12 85 10 [1,3,0,0,9,6,0,8,0,5,2] [] [] t59969 = true := by
  dsimp only [t59969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97759_ok,t97760_ok,t97761_ok,t97762_ok,t97763_ok]
  decide +kernel
def t59968 : CertTree := (.branch false t97754 [(2,t97755),(4,t97756),(6,t97757),(8,t97758)])
theorem t59968_ok : checkTreeNode 12 85 10 [1,3,0,9,0,6,0,8,0,5,2] [] [] t59968 = true := by
  dsimp only [t59968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97754_ok,t97755_ok,t97756_ok,t97757_ok,t97758_ok]
  decide +kernel
def t59967 : CertTree := (.branch false t97749 [(3,t97750),(4,t97751),(6,t97752),(8,t97753)])
theorem t59967_ok : checkTreeNode 12 85 10 [1,3,9,0,0,6,0,8,0,5,2] [] [] t59967 = true := by
  dsimp only [t59967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97749_ok,t97750_ok,t97751_ok,t97752_ok,t97753_ok]
  decide +kernel
def t59966 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t59966_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,0,8,0,5,2] [9] [] t59966 = true := by
  decide +kernel
def t31694 : CertTree := (.branch false t59978 [(2,t59979),(4,t59980),(5,t59981),(7,t59982),(8,t59983)])
theorem t31694_ok : checkTreeNode 12 85 9 [1,3,0,8,0,0,6,0,0,5,2] [] [] t31694 = true := by
  dsimp only [t31694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59978_ok,t59979_ok,t59980_ok,t59981_ok,t59982_ok,t59983_ok]
  decide +kernel
def t31693 : CertTree := (.dual 1 [(1,p 0x4c84206962108)] [])
theorem t31693_ok : checkTreeNode 12 85 9 [1,3,8,0,0,0,6,0,0,5,2] [] [] t31693 = true := by
  decide +kernel
def t31692 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t31692_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,6,0,0,5,2] [8] [] t31692 = true := by
  decide +kernel
def t31691 : CertTree := (.branch false t59972 [(2,t59973),(3,t59974),(4,t59975),(6,t59976),(7,t59977)])
theorem t31691_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,0,8,5,2] [] [] t31691 = true := by
  dsimp only [t31691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59972_ok,t59973_ok,t59974_ok,t59975_ok,t59976_ok,t59977_ok]
  decide +kernel
def t31690 : CertTree := (.branch false t59966 [(2,t59967),(3,t59968),(4,t59969),(6,t59970),(8,t59971)])
theorem t31690_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,8,0,5,2] [] [] t31690 = true := by
  dsimp only [t31690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59966_ok,t59967_ok,t59968_ok,t59969_ok,t59970_ok,t59971_ok]
  decide +kernel
end Pure12L85
