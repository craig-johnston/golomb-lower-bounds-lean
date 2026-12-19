import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211185 : CertTree := (.conflictDup 2 6 6 10)
theorem t211185_ok : checkTreeNode 12 85 19 [1,4,11,14,7,6,18,3,9,8,2] [] [] t211185 = true := by
  decide +kernel
def t211184 : CertTree := (.dual 48 [(2,p 0xb92730839439c8),(1,p 0x4c839839ca),(2,p 0x44839839ca),(3,p 0x2239cc),(1,p 0x39ce)] [])
theorem t211184_ok : checkTreeNode 12 85 19 [1,4,11,14,7,6,0,3,9,8,2] [18] [] t211184 = true := by
  decide +kernel
def t211053 : CertTree := (.branch false t211184 [(6,t211185)])
theorem t211053_ok : checkTreeNode 12 85 18 [1,4,11,14,7,6,0,3,9,8,2] [] [] t211053 = true := by
  dsimp only [t211053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211184_ok,t211185_ok]
  decide +kernel
def t211052 : CertTree := (.conflictDup 1 4 8 10)
theorem t211052_ok : checkTreeNode 12 85 18 [1,4,7,14,9,6,13,3,17,8,2] [] [] t211052 = true := by
  decide +kernel
def t211051 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211051_ok : checkTreeNode 12 85 18 [1,4,7,14,9,6,13,3,0,8,2] [17] [] t211051 = true := by
  decide +kernel
def t210681 : CertTree := (.advance 8 10 t211053)
theorem t210681_ok : checkTreeNode 12 85 17 [1,4,11,14,7,6,0,3,9,8,2] [] [] t210681 = true := by
  dsimp only [t210681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211053_ok]
  decide +kernel
def t210680 : CertTree := (.branch false t211051 [(8,t211052)])
theorem t210680_ok : checkTreeNode 12 85 17 [1,4,7,14,9,6,13,3,0,8,2] [] [] t210680 = true := by
  dsimp only [t210680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211051_ok,t211052_ok]
  decide +kernel
def t209605 : CertTree := (.conflictDup 3 6 8 11)
theorem t209605_ok : checkTreeNode 12 85 16 [1,4,0,12,8,6,7,3,15,9,2] [] [] t209605 = true := by
  decide +kernel
def t209604 : CertTree := (.conflictDup 0 3 3 5)
theorem t209604_ok : checkTreeNode 12 85 16 [1,4,15,12,8,6,7,3,0,9,2] [] [] t209604 = true := by
  decide +kernel
def t209603 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209603_ok : checkTreeNode 12 85 16 [1,4,0,12,8,6,7,3,0,9,2] [15] [] t209603 = true := by
  decide +kernel
def t209602 : CertTree := (.advance 0 3 t210681)
theorem t209602_ok : checkTreeNode 12 85 16 [1,4,11,14,7,6,0,3,9,8,2] [] [] t209602 = true := by
  dsimp only [t209602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210681_ok]
  decide +kernel
def t209601 : CertTree := (.advance 6 8 t210680)
theorem t209601_ok : checkTreeNode 12 85 16 [1,4,7,14,9,6,13,3,0,8,2] [] [] t209601 = true := by
  dsimp only [t209601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210680_ok]
  decide +kernel
def t205957 : CertTree := (.branch false t209603 [(2,t209604),(8,t209605)])
theorem t205957_ok : checkTreeNode 12 85 15 [1,4,0,12,8,6,7,3,0,9,2] [] [] t205957 = true := by
  dsimp only [t205957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209603_ok,t209604_ok,t209605_ok]
  decide +kernel
def t205956 : CertTree := (.conflictDup 4 7 8 11)
theorem t205956_ok : checkTreeNode 12 85 15 [1,4,0,8,12,6,7,3,14,9,2] [] [] t205956 = true := by
  decide +kernel
def t205955 : CertTree := (.conflictDup 1 3 4 6)
theorem t205955_ok : checkTreeNode 12 85 15 [1,4,14,8,12,6,7,3,0,9,2] [] [] t205955 = true := by
  decide +kernel
def t205954 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205954_ok : checkTreeNode 12 85 15 [1,4,0,8,12,6,7,3,0,9,2] [14] [] t205954 = true := by
  decide +kernel
def t205953 : CertTree := (.conflictDup 6 8 8 10)
theorem t205953_ok : checkTreeNode 12 85 15 [1,4,0,11,7,6,14,3,9,8,2] [] [] t205953 = true := by
  decide +kernel
def t205952 : CertTree := (.conflictDup 0 3 8 11)
theorem t205952_ok : checkTreeNode 12 85 15 [1,4,14,11,7,6,0,3,9,8,2] [] [] t205952 = true := by
  decide +kernel
def t205951 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205951_ok : checkTreeNode 12 85 15 [1,4,0,11,7,6,0,3,9,8,2] [14] [] t205951 = true := by
  decide +kernel
def t205950 : CertTree := (.conflictDup 6 8 8 10)
theorem t205950_ok : checkTreeNode 12 85 15 [1,4,11,0,7,6,14,3,9,8,2] [] [] t205950 = true := by
  decide +kernel
def t205949 : CertTree := (.advance 1 3 t209602)
theorem t205949_ok : checkTreeNode 12 85 15 [1,4,11,14,7,6,0,3,9,8,2] [] [] t205949 = true := by
  dsimp only [t205949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209602_ok]
  decide +kernel
def t205948 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t205948_ok : checkTreeNode 12 85 15 [1,4,11,0,7,6,0,3,9,8,2] [14] [] t205948 = true := by
  decide +kernel
def t205947 : CertTree := (.conflictDup 5 7 8 11)
theorem t205947_ok : checkTreeNode 12 85 15 [1,4,0,9,7,6,14,3,8,10,2] [] [] t205947 = true := by
  decide +kernel
def t205946 : CertTree := (.conflictDup 1 3 8 10)
theorem t205946_ok : checkTreeNode 12 85 15 [1,4,14,9,7,6,0,3,8,10,2] [] [] t205946 = true := by
  decide +kernel
def t205945 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205945_ok : checkTreeNode 12 85 15 [1,4,0,9,7,6,0,3,8,10,2] [14] [] t205945 = true := by
  decide +kernel
def t205944 : CertTree := (.conflictDup 5 8 8 11)
theorem t205944_ok : checkTreeNode 12 85 15 [1,4,7,0,9,6,14,3,13,8,2] [] [] t205944 = true := by
  decide +kernel
def t205943 : CertTree := (.conflictDup 3 5 8 11)
theorem t205943_ok : checkTreeNode 12 85 15 [1,4,7,14,9,6,0,3,13,8,2] [] [] t205943 = true := by
  decide +kernel
def t205942 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t205942_ok : checkTreeNode 12 85 15 [1,4,7,0,9,6,0,3,13,8,2] [14] [] t205942 = true := by
  decide +kernel
def t205941 : CertTree := (.conflictDup 5 8 8 10)
theorem t205941_ok : checkTreeNode 12 85 15 [1,4,7,0,9,6,13,3,14,8,2] [] [] t205941 = true := by
  decide +kernel
def t205940 : CertTree := (.advance 4 6 t209601)
theorem t205940_ok : checkTreeNode 12 85 15 [1,4,7,14,9,6,13,3,0,8,2] [] [] t205940 = true := by
  dsimp only [t205940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209601_ok]
  decide +kernel
def t205939 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t205939_ok : checkTreeNode 12 85 15 [1,4,7,0,9,6,13,3,0,8,2] [14] [] t205939 = true := by
  decide +kernel
def t205938 : CertTree := (.conflictDup 1 4 8 11)
theorem t205938_ok : checkTreeNode 12 85 15 [1,4,7,13,9,6,0,3,14,8,2] [] [] t205938 = true := by
  decide +kernel
def t205937 : CertTree := (.conflictDup 2 4 5 7)
theorem t205937_ok : checkTreeNode 12 85 15 [1,4,7,13,9,6,14,3,0,8,2] [] [] t205937 = true := by
  decide +kernel
def t205936 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t205936_ok : checkTreeNode 12 85 15 [1,4,7,13,9,6,0,3,0,8,2] [14] [] t205936 = true := by
  decide +kernel
def t205935 : CertTree := (.conflictDup 3 5 8 10)
theorem t205935_ok : checkTreeNode 12 85 15 [1,4,7,9,13,6,0,3,14,8,2] [] [] t205935 = true := by
  decide +kernel
def t205934 : CertTree := (.conflictDup 1 4 5 7)
theorem t205934_ok : checkTreeNode 12 85 15 [1,4,7,9,13,6,14,3,0,8,2] [] [] t205934 = true := by
  decide +kernel
def t205933 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t205933_ok : checkTreeNode 12 85 15 [1,4,7,9,13,6,0,3,0,8,2] [14] [] t205933 = true := by
  decide +kernel
def t196140 : CertTree := (.conflictDup 6 8 8 10)
theorem t196140_ok : checkTreeNode 12 85 14 [1,4,0,12,8,6,13,3,7,9,2] [] [] t196140 = true := by
  decide +kernel
def t196139 : CertTree := (.conflictDup 0 3 8 11)
theorem t196139_ok : checkTreeNode 12 85 14 [1,4,13,12,8,6,0,3,7,9,2] [] [] t196139 = true := by
  decide +kernel
def t196138 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t196138_ok : checkTreeNode 12 85 14 [1,4,0,12,8,6,0,3,7,9,2] [13] [] t196138 = true := by
  decide +kernel
def t196137 : CertTree := (.advance 4 6 t205957)
theorem t196137_ok : checkTreeNode 12 85 14 [1,4,0,12,8,6,7,3,0,9,2] [] [] t196137 = true := by
  dsimp only [t196137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205957_ok]
  decide +kernel
def t196136 : CertTree := (.branch false t205954 [(2,t205955),(8,t205956)])
theorem t196136_ok : checkTreeNode 12 85 14 [1,4,0,8,12,6,7,3,0,9,2] [] [] t196136 = true := by
  dsimp only [t196136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205954_ok,t205955_ok,t205956_ok]
  decide +kernel
def t196135 : CertTree := (.branch false t205951 [(2,t205952),(6,t205953)])
theorem t196135_ok : checkTreeNode 12 85 14 [1,4,0,11,7,6,0,3,9,8,2] [] [] t196135 = true := by
  dsimp only [t196135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205951_ok,t205952_ok,t205953_ok]
  decide +kernel
def t196134 : CertTree := (.branch false t205948 [(3,t205949),(6,t205950)])
theorem t196134_ok : checkTreeNode 12 85 14 [1,4,11,0,7,6,0,3,9,8,2] [] [] t196134 = true := by
  dsimp only [t196134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205948_ok,t205949_ok,t205950_ok]
  decide +kernel
def t196133 : CertTree := (.branch false t205945 [(2,t205946),(6,t205947)])
theorem t196133_ok : checkTreeNode 12 85 14 [1,4,0,9,7,6,0,3,8,10,2] [] [] t196133 = true := by
  dsimp only [t196133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205945_ok,t205946_ok,t205947_ok]
  decide +kernel
def t196132 : CertTree := (.conflictDup 3 5 6 8)
theorem t196132_ok : checkTreeNode 12 85 14 [1,4,0,7,9,6,13,3,8,10,2] [] [] t196132 = true := by
  decide +kernel
def t196131 : CertTree := (.conflictDup 2 4 8 11)
theorem t196131_ok : checkTreeNode 12 85 14 [1,4,13,7,9,6,0,3,8,10,2] [] [] t196131 = true := by
  decide +kernel
def t196130 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t196130_ok : checkTreeNode 12 85 14 [1,4,0,7,9,6,0,3,8,10,2] [13] [] t196130 = true := by
  decide +kernel
def t196129 : CertTree := (.branch false t205942 [(3,t205943),(6,t205944)])
theorem t196129_ok : checkTreeNode 12 85 14 [1,4,7,0,9,6,0,3,13,8,2] [] [] t196129 = true := by
  dsimp only [t196129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205942_ok,t205943_ok,t205944_ok]
  decide +kernel
def t196128 : CertTree := (.branch false t205939 [(3,t205940),(8,t205941)])
theorem t196128_ok : checkTreeNode 12 85 14 [1,4,7,0,9,6,13,3,0,8,2] [] [] t196128 = true := by
  dsimp only [t196128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205939_ok,t205940_ok,t205941_ok]
  decide +kernel
def t196127 : CertTree := (.branch false t205936 [(6,t205937),(8,t205938)])
theorem t196127_ok : checkTreeNode 12 85 14 [1,4,7,13,9,6,0,3,0,8,2] [] [] t196127 = true := by
  dsimp only [t196127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205936_ok,t205937_ok,t205938_ok]
  decide +kernel
def t196126 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t196126_ok : checkTreeNode 12 85 14 [1,4,7,0,9,6,0,3,0,8,2] [13] [] t196126 = true := by
  decide +kernel
def t196125 : CertTree := (.conflictDup 0 4 8 10)
theorem t196125_ok : checkTreeNode 12 85 14 [1,4,7,9,0,6,0,3,13,8,2] [] [] t196125 = true := by
  decide +kernel
def t196124 : CertTree := (.conflictDup 2 4 6 8)
theorem t196124_ok : checkTreeNode 12 85 14 [1,4,7,9,0,6,13,3,0,8,2] [] [] t196124 = true := by
  decide +kernel
def t196123 : CertTree := (.branch false t205933 [(6,t205934),(8,t205935)])
theorem t196123_ok : checkTreeNode 12 85 14 [1,4,7,9,13,6,0,3,0,8,2] [] [] t196123 = true := by
  dsimp only [t196123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205933_ok,t205934_ok,t205935_ok]
  decide +kernel
def t196122 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t196122_ok : checkTreeNode 12 85 14 [1,4,7,9,0,6,0,3,0,8,2] [13] [] t196122 = true := by
  decide +kernel
def t175856 : CertTree := (.conflictDup 5 7 8 11)
theorem t175856_ok : checkTreeNode 12 85 13 [1,4,0,0,8,6,12,3,7,9,2] [] [] t175856 = true := by
  decide +kernel
def t175855 : CertTree := (.branch false t196138 [(2,t196139),(6,t196140)])
theorem t175855_ok : checkTreeNode 12 85 13 [1,4,0,12,8,6,0,3,7,9,2] [] [] t175855 = true := by
  dsimp only [t175855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196138_ok,t196139_ok,t196140_ok]
  decide +kernel
def t175854 : CertTree := (.conflictDup 1 3 8 10)
theorem t175854_ok : checkTreeNode 12 85 13 [1,4,12,0,8,6,0,3,7,9,2] [] [] t175854 = true := by
  decide +kernel
def t175853 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t175853_ok : checkTreeNode 12 85 13 [1,4,0,0,8,6,0,3,7,9,2] [12] [] t175853 = true := by
  decide +kernel
def t175852 : CertTree := (.conflictDup 4 7 8 10)
theorem t175852_ok : checkTreeNode 12 85 13 [1,4,0,0,8,6,7,3,12,9,2] [] [] t175852 = true := by
  decide +kernel
def t175851 : CertTree := (.advance 5 7 t196137)
theorem t175851_ok : checkTreeNode 12 85 13 [1,4,0,12,8,6,7,3,0,9,2] [] [] t175851 = true := by
  dsimp only [t175851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196137_ok]
  decide +kernel
def t175850 : CertTree := (.conflictDup 1 3 5 8)
theorem t175850_ok : checkTreeNode 12 85 13 [1,4,12,0,8,6,7,3,0,9,2] [] [] t175850 = true := by
  decide +kernel
def t175849 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t175849_ok : checkTreeNode 12 85 13 [1,4,0,0,8,6,7,3,0,9,2] [12] [] t175849 = true := by
  decide +kernel
def t175848 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t175848_ok : checkTreeNode 12 85 13 [1,4,0,8,0,6,7,3,12,9,2] [] [] t175848 = true := by
  decide +kernel
def t175847 : CertTree := (.advance 5 7 t196136)
theorem t175847_ok : checkTreeNode 12 85 13 [1,4,0,8,12,6,7,3,0,9,2] [] [] t175847 = true := by
  dsimp only [t175847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196136_ok]
  decide +kernel
def t175846 : CertTree := (.conflictDup 1 3 5 8)
theorem t175846_ok : checkTreeNode 12 85 13 [1,4,12,8,0,6,7,3,0,9,2] [] [] t175846 = true := by
  decide +kernel
def t175845 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t175845_ok : checkTreeNode 12 85 13 [1,4,0,8,0,6,7,3,0,9,2] [12] [] t175845 = true := by
  decide +kernel
def t175844 : CertTree := (.advance 4 6 t196135)
theorem t175844_ok : checkTreeNode 12 85 13 [1,4,0,11,7,6,0,3,9,8,2] [] [] t175844 = true := by
  dsimp only [t175844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196135_ok]
  decide +kernel
def t175843 : CertTree := (.advance 4 6 t196134)
theorem t175843_ok : checkTreeNode 12 85 13 [1,4,11,0,7,6,0,3,9,8,2] [] [] t175843 = true := by
  dsimp only [t175843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196134_ok]
  decide +kernel
def t175842 : CertTree := (.conflictDup 3 6 8 11)
theorem t175842_ok : checkTreeNode 12 85 13 [1,4,0,9,7,6,11,3,12,8,2] [] [] t175842 = true := by
  decide +kernel
def t175841 : CertTree := (.conflictDup 0 3 5 7)
theorem t175841_ok : checkTreeNode 12 85 13 [1,4,12,9,7,6,11,3,0,8,2] [] [] t175841 = true := by
  decide +kernel
def t175840 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175840_ok : checkTreeNode 12 85 13 [1,4,0,9,7,6,11,3,0,8,2] [12] [] t175840 = true := by
  decide +kernel
def t175839 : CertTree := (.advance 4 6 t196133)
theorem t175839_ok : checkTreeNode 12 85 13 [1,4,0,9,7,6,0,3,8,10,2] [] [] t175839 = true := by
  dsimp only [t175839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196133_ok]
  decide +kernel
def t175838 : CertTree := (.conflictDup 3 6 8 11)
theorem t175838_ok : checkTreeNode 12 85 13 [1,4,0,7,9,6,11,3,12,8,2] [] [] t175838 = true := by
  decide +kernel
def t175837 : CertTree := (.conflictDup 0 3 5 7)
theorem t175837_ok : checkTreeNode 12 85 13 [1,4,12,7,9,6,11,3,0,8,2] [] [] t175837 = true := by
  decide +kernel
def t175836 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175836_ok : checkTreeNode 12 85 13 [1,4,0,7,9,6,11,3,0,8,2] [12] [] t175836 = true := by
  decide +kernel
def t175835 : CertTree := (.conflictDup 1 4 8 10)
theorem t175835_ok : checkTreeNode 12 85 13 [1,4,9,7,11,6,0,3,12,8,2] [] [] t175835 = true := by
  decide +kernel
def t175834 : CertTree := (.conflictDup 0 4 5 8)
theorem t175834_ok : checkTreeNode 12 85 13 [1,4,9,7,11,6,12,3,0,8,2] [] [] t175834 = true := by
  decide +kernel
def t175833 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t175833_ok : checkTreeNode 12 85 13 [1,4,9,7,11,6,0,3,0,8,2] [12] [] t175833 = true := by
  decide +kernel
def t175832 : CertTree := (.branch false t196130 [(2,t196131),(6,t196132)])
theorem t175832_ok : checkTreeNode 12 85 13 [1,4,0,7,9,6,0,3,8,10,2] [] [] t175832 = true := by
  dsimp only [t175832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196130_ok,t196131_ok,t196132_ok]
  decide +kernel
def t175831 : CertTree := (.conflictDup 3 6 8 10)
theorem t175831_ok : checkTreeNode 12 85 13 [1,4,0,7,8,6,10,3,12,9,2] [] [] t175831 = true := by
  decide +kernel
def t175830 : CertTree := (.conflictDup 2 4 5 8)
theorem t175830_ok : checkTreeNode 12 85 13 [1,4,12,7,8,6,10,3,0,9,2] [] [] t175830 = true := by
  decide +kernel
def t175829 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175829_ok : checkTreeNode 12 85 13 [1,4,0,7,8,6,10,3,0,9,2] [12] [] t175829 = true := by
  decide +kernel
def t175828 : CertTree := (.branch false t196126 [(3,t196127),(6,t196128),(8,t196129)])
theorem t175828_ok : checkTreeNode 12 85 13 [1,4,7,0,9,6,0,3,0,8,2] [] [] t175828 = true := by
  dsimp only [t175828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196126_ok,t196127_ok,t196128_ok,t196129_ok]
  decide +kernel
def t175827 : CertTree := (.branch false t196122 [(4,t196123),(6,t196124),(8,t196125)])
theorem t175827_ok : checkTreeNode 12 85 13 [1,4,7,9,0,6,0,3,0,8,2] [] [] t175827 = true := by
  dsimp only [t175827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196122_ok,t196123_ok,t196124_ok,t196125_ok]
  decide +kernel
def t142224 : CertTree := (.branch false t175853 [(2,t175854),(3,t175855),(6,t175856)])
theorem t142224_ok : checkTreeNode 12 85 12 [1,4,0,0,8,6,0,3,7,9,2] [] [] t142224 = true := by
  dsimp only [t142224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175853_ok,t175854_ok,t175855_ok,t175856_ok]
  decide +kernel
def t142223 : CertTree := (.conflictDup 3 6 7 11)
theorem t142223_ok : checkTreeNode 12 85 12 [1,4,0,9,8,6,0,3,7,11,2] [] [] t142223 = true := by
  decide +kernel
def t142222 : CertTree := (.conflictDup 4 6 6 8)
theorem t142222_ok : checkTreeNode 12 85 12 [1,4,0,9,8,6,11,3,7,0,2] [] [] t142222 = true := by
  decide +kernel
def t142221 : CertTree := (.dual 10002 [(357,p 0x5cb5245a905c939841ca),(1072,p 0x5cb5245a904c839839ca),(714,p 0x5294)] [])
theorem t142221_ok : checkTreeNode 12 85 12 [1,4,11,9,8,6,0,3,7,0,2] [] [] t142221 = true := by
  decide +kernel
def t142220 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142220_ok : checkTreeNode 12 85 12 [1,4,0,9,8,6,0,3,7,0,2] [11] [] t142220 = true := by
  decide +kernel
def t142219 : CertTree := (.conflictDup 3 6 7 11)
theorem t142219_ok : checkTreeNode 12 85 12 [1,4,0,8,9,6,0,3,7,11,2] [] [] t142219 = true := by
  decide +kernel
def t142218 : CertTree := (.conflictDup 3 5 5 7)
theorem t142218_ok : checkTreeNode 12 85 12 [1,4,0,8,9,6,11,3,7,0,2] [] [] t142218 = true := by
  decide +kernel
def t142217 : CertTree := (.conflictDup 1 3 4 6)
theorem t142217_ok : checkTreeNode 12 85 12 [1,4,11,8,9,6,0,3,7,0,2] [] [] t142217 = true := by
  decide +kernel
def t142216 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142216_ok : checkTreeNode 12 85 12 [1,4,0,8,9,6,0,3,7,0,2] [11] [] t142216 = true := by
  decide +kernel
def t142215 : CertTree := (.conflictDup 0 3 9 11)
theorem t142215_ok : checkTreeNode 12 85 12 [1,4,8,0,9,6,0,3,7,11,2] [] [] t142215 = true := by
  decide +kernel
def t142214 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t142214_ok : checkTreeNode 12 85 12 [1,4,8,0,9,6,11,3,7,0,2] [] [] t142214 = true := by
  decide +kernel
def t142213 : CertTree := (.dual 10002 [(556,p 0x5cb5245a904c939839ca),(1111,p 0x2e5a922d482641cc)] [])
theorem t142213_ok : checkTreeNode 12 85 12 [1,4,8,11,9,6,0,3,7,0,2] [] [] t142213 = true := by
  decide +kernel
def t142212 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t142212_ok : checkTreeNode 12 85 12 [1,4,8,0,9,6,0,3,7,0,2] [11] [] t142212 = true := by
  decide +kernel
def t142211 : CertTree := (.branch false t175849 [(2,t175850),(3,t175851),(8,t175852)])
theorem t142211_ok : checkTreeNode 12 85 12 [1,4,0,0,8,6,7,3,0,9,2] [] [] t142211 = true := by
  dsimp only [t142211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175849_ok,t175850_ok,t175851_ok,t175852_ok]
  decide +kernel
def t142210 : CertTree := (.branch false t175845 [(2,t175846),(4,t175847),(8,t175848)])
theorem t142210_ok : checkTreeNode 12 85 12 [1,4,0,8,0,6,7,3,0,9,2] [] [] t142210 = true := by
  dsimp only [t142210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175845_ok,t175846_ok,t175847_ok,t175848_ok]
  decide +kernel
def t142209 : CertTree := (.conflictDup 5 7 8 10)
theorem t142209_ok : checkTreeNode 12 85 12 [1,4,0,0,7,6,11,3,9,8,2] [] [] t142209 = true := by
  decide +kernel
def t142208 : CertTree := (.advance 7 9 t175844)
theorem t142208_ok : checkTreeNode 12 85 12 [1,4,0,11,7,6,0,3,9,8,2] [] [] t142208 = true := by
  dsimp only [t142208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175844_ok]
  decide +kernel
def t142207 : CertTree := (.advance 7 9 t175843)
theorem t142207_ok : checkTreeNode 12 85 12 [1,4,11,0,7,6,0,3,9,8,2] [] [] t142207 = true := by
  dsimp only [t142207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175843_ok]
  decide +kernel
def t142206 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t142206_ok : checkTreeNode 12 85 12 [1,4,0,0,7,6,0,3,9,8,2] [11] [] t142206 = true := by
  decide +kernel
def t142205 : CertTree := (.conflictDup 4 7 7 10)
theorem t142205_ok : checkTreeNode 12 85 12 [1,4,0,0,7,6,9,3,11,8,2] [] [] t142205 = true := by
  decide +kernel
def t142204 : CertTree := (.conflictDup 3 5 5 8)
theorem t142204_ok : checkTreeNode 12 85 12 [1,4,0,11,7,6,9,3,0,8,2] [] [] t142204 = true := by
  decide +kernel
def t142203 : CertTree := (.conflictDup 1 3 5 7)
theorem t142203_ok : checkTreeNode 12 85 12 [1,4,11,0,7,6,9,3,0,8,2] [] [] t142203 = true := by
  decide +kernel
def t142202 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t142202_ok : checkTreeNode 12 85 12 [1,4,0,0,7,6,9,3,0,8,2] [11] [] t142202 = true := by
  decide +kernel
def t142201 : CertTree := (.conflictDup 3 6 7 10)
theorem t142201_ok : checkTreeNode 12 85 12 [1,4,0,9,7,6,0,3,11,8,2] [] [] t142201 = true := by
  decide +kernel
def t142200 : CertTree := (.branch false t175840 [(2,t175841),(8,t175842)])
theorem t142200_ok : checkTreeNode 12 85 12 [1,4,0,9,7,6,11,3,0,8,2] [] [] t142200 = true := by
  dsimp only [t142200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175840_ok,t175841_ok,t175842_ok]
  decide +kernel
def t142199 : CertTree := (.conflictDup 0 3 3 5)
theorem t142199_ok : checkTreeNode 12 85 12 [1,4,11,9,7,6,0,3,0,8,2] [] [] t142199 = true := by
  decide +kernel
def t142198 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142198_ok : checkTreeNode 12 85 12 [1,4,0,9,7,6,0,3,0,8,2] [11] [] t142198 = true := by
  decide +kernel
def t142197 : CertTree := (.advance 9 11 t175839)
theorem t142197_ok : checkTreeNode 12 85 12 [1,4,0,9,7,6,0,3,8,10,2] [] [] t142197 = true := by
  dsimp only [t142197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175839_ok]
  decide +kernel
def t142196 : CertTree := (.conflictDup 5 7 8 10)
theorem t142196_ok : checkTreeNode 12 85 12 [1,4,0,7,0,6,11,3,9,8,2] [] [] t142196 = true := by
  decide +kernel
def t142195 : CertTree := (.conflictDup 4 6 8 10)
theorem t142195_ok : checkTreeNode 12 85 12 [1,4,0,7,11,6,0,3,9,8,2] [] [] t142195 = true := by
  decide +kernel
def t142194 : CertTree := (.conflictDup 1 4 7 11)
theorem t142194_ok : checkTreeNode 12 85 12 [1,4,11,7,0,6,0,3,9,8,2] [] [] t142194 = true := by
  decide +kernel
def t142193 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t142193_ok : checkTreeNode 12 85 12 [1,4,0,7,0,6,0,3,9,8,2] [11] [] t142193 = true := by
  decide +kernel
def t142192 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t142192_ok : checkTreeNode 12 85 12 [1,4,0,7,0,6,9,3,11,8,2] [] [] t142192 = true := by
  decide +kernel
def t142191 : CertTree := (.conflictDup 3 5 5 8)
theorem t142191_ok : checkTreeNode 12 85 12 [1,4,0,7,11,6,9,3,0,8,2] [] [] t142191 = true := by
  decide +kernel
def t142190 : CertTree := (.conflictDup 2 4 5 8)
theorem t142190_ok : checkTreeNode 12 85 12 [1,4,11,7,0,6,9,3,0,8,2] [] [] t142190 = true := by
  decide +kernel
def t142189 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t142189_ok : checkTreeNode 12 85 12 [1,4,0,7,0,6,9,3,0,8,2] [11] [] t142189 = true := by
  decide +kernel
def t142188 : CertTree := (.conflictDup 3 6 7 10)
theorem t142188_ok : checkTreeNode 12 85 12 [1,4,0,7,9,6,0,3,11,8,2] [] [] t142188 = true := by
  decide +kernel
def t142187 : CertTree := (.branch false t175836 [(2,t175837),(8,t175838)])
theorem t142187_ok : checkTreeNode 12 85 12 [1,4,0,7,9,6,11,3,0,8,2] [] [] t142187 = true := by
  dsimp only [t142187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175836_ok,t175837_ok,t175838_ok]
  decide +kernel
def t142186 : CertTree := (.conflictDup 1 3 4 6)
theorem t142186_ok : checkTreeNode 12 85 12 [1,4,11,7,9,6,0,3,0,8,2] [] [] t142186 = true := by
  decide +kernel
def t142185 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142185_ok : checkTreeNode 12 85 12 [1,4,0,7,9,6,0,3,0,8,2] [11] [] t142185 = true := by
  decide +kernel
def t142184 : CertTree := (.conflictDup 0 4 8 11)
theorem t142184_ok : checkTreeNode 12 85 12 [1,4,9,7,0,6,0,3,11,8,2] [] [] t142184 = true := by
  decide +kernel
def t142183 : CertTree := (.conflictDup 0 3 6 8)
theorem t142183_ok : checkTreeNode 12 85 12 [1,4,9,7,0,6,11,3,0,8,2] [] [] t142183 = true := by
  decide +kernel
def t142182 : CertTree := (.branch false t175833 [(6,t175834),(8,t175835)])
theorem t142182_ok : checkTreeNode 12 85 12 [1,4,9,7,11,6,0,3,0,8,2] [] [] t142182 = true := by
  dsimp only [t142182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175833_ok,t175834_ok,t175835_ok]
  decide +kernel
def t142181 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142181_ok : checkTreeNode 12 85 12 [1,4,9,7,0,6,0,3,0,8,2] [11] [] t142181 = true := by
  decide +kernel
def t142180 : CertTree := (.advance 9 11 t175832)
theorem t142180_ok : checkTreeNode 12 85 12 [1,4,0,7,9,6,0,3,8,10,2] [] [] t142180 = true := by
  dsimp only [t142180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175832_ok]
  decide +kernel
def t142179 : CertTree := (.branch false t175829 [(2,t175830),(8,t175831)])
theorem t142179_ok : checkTreeNode 12 85 12 [1,4,0,7,8,6,10,3,0,9,2] [] [] t142179 = true := by
  dsimp only [t142179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175829_ok,t175830_ok,t175831_ok]
  decide +kernel
def t142178 : CertTree := (.advance 0 3 t175828)
theorem t142178_ok : checkTreeNode 12 85 12 [1,4,7,0,9,6,0,3,0,8,2] [] [] t142178 = true := by
  dsimp only [t142178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175828_ok]
  decide +kernel
def t142177 : CertTree := (.advance 0 3 t175827)
theorem t142177_ok : checkTreeNode 12 85 12 [1,4,7,9,0,6,0,3,0,8,2] [] [] t142177 = true := by
  dsimp only [t142177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175827_ok]
  decide +kernel
def t103244 : CertTree := (.advance 9 11 t142224)
theorem t103244_ok : checkTreeNode 12 85 11 [1,4,0,0,8,6,0,3,7,9,2] [] [] t103244 = true := by
  dsimp only [t103244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142224_ok]
  decide +kernel
def t103243 : CertTree := (.branch false t142220 [(2,t142221),(6,t142222),(9,t142223)])
theorem t103243_ok : checkTreeNode 12 85 11 [1,4,0,9,8,6,0,3,7,0,2] [] [] t103243 = true := by
  dsimp only [t103243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142220_ok,t142221_ok,t142222_ok,t142223_ok]
  decide +kernel
def t103242 : CertTree := (.branch false t142216 [(2,t142217),(6,t142218),(9,t142219)])
theorem t103242_ok : checkTreeNode 12 85 11 [1,4,0,8,9,6,0,3,7,0,2] [] [] t103242 = true := by
  dsimp only [t103242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142216_ok,t142217_ok,t142218_ok,t142219_ok]
  decide +kernel
def t103241 : CertTree := (.branch false t142212 [(3,t142213),(6,t142214),(9,t142215)])
theorem t103241_ok : checkTreeNode 12 85 11 [1,4,8,0,9,6,0,3,7,0,2] [] [] t103241 = true := by
  dsimp only [t103241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142212_ok,t142213_ok,t142214_ok,t142215_ok]
  decide +kernel
def t103240 : CertTree := (.advance 9 11 t142211)
theorem t103240_ok : checkTreeNode 12 85 11 [1,4,0,0,8,6,7,3,0,9,2] [] [] t103240 = true := by
  dsimp only [t103240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142211_ok]
  decide +kernel
def t103239 : CertTree := (.advance 9 11 t142210)
theorem t103239_ok : checkTreeNode 12 85 11 [1,4,0,8,0,6,7,3,0,9,2] [] [] t103239 = true := by
  dsimp only [t103239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142210_ok]
  decide +kernel
def t103238 : CertTree := (.branch false t142206 [(2,t142207),(3,t142208),(6,t142209)])
theorem t103238_ok : checkTreeNode 12 85 11 [1,4,0,0,7,6,0,3,9,8,2] [] [] t103238 = true := by
  dsimp only [t103238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142206_ok,t142207_ok,t142208_ok,t142209_ok]
  decide +kernel
def t103237 : CertTree := (.branch false t142202 [(2,t142203),(3,t142204),(8,t142205)])
theorem t103237_ok : checkTreeNode 12 85 11 [1,4,0,0,7,6,9,3,0,8,2] [] [] t103237 = true := by
  dsimp only [t103237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142202_ok,t142203_ok,t142204_ok,t142205_ok]
  decide +kernel
def t103236 : CertTree := (.branch false t142198 [(2,t142199),(6,t142200),(8,t142201)])
theorem t103236_ok : checkTreeNode 12 85 11 [1,4,0,9,7,6,0,3,0,8,2] [] [] t103236 = true := by
  dsimp only [t103236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142198_ok,t142199_ok,t142200_ok,t142201_ok]
  decide +kernel
def t103235 : CertTree := (.advance 7 9 t142197)
theorem t103235_ok : checkTreeNode 12 85 11 [1,4,0,9,7,6,0,3,8,10,2] [] [] t103235 = true := by
  dsimp only [t103235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142197_ok]
  decide +kernel
def t103234 : CertTree := (.conflictDup 4 6 6 8)
theorem t103234_ok : checkTreeNode 12 85 11 [1,4,0,9,7,6,10,3,8,0,2] [] [] t103234 = true := by
  decide +kernel
def t103233 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t103233_ok : checkTreeNode 12 85 11 [1,4,10,9,7,6,0,3,8,0,2] [] [] t103233 = true := by
  decide +kernel
def t103232 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t103232_ok : checkTreeNode 12 85 11 [1,4,0,9,7,6,0,3,8,0,2] [10] [] t103232 = true := by
  decide +kernel
def t103231 : CertTree := (.conflictDup 3 6 8 11)
theorem t103231_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,0,3,10,9,2] [] [] t103231 = true := by
  decide +kernel
def t103230 : CertTree := (.conflictDup 4 6 6 8)
theorem t103230_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,10,3,0,9,2] [] [] t103230 = true := by
  decide +kernel
def t103229 : CertTree := (.conflictDup 0 3 3 5)
theorem t103229_ok : checkTreeNode 12 85 11 [1,4,10,8,7,6,0,3,0,9,2] [] [] t103229 = true := by
  decide +kernel
def t103228 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t103228_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,0,3,0,9,2] [10] [] t103228 = true := by
  decide +kernel
def t103227 : CertTree := (.conflictDup 7 9 9 11)
theorem t103227_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,0,3,9,10,2] [] [] t103227 = true := by
  decide +kernel
def t103226 : CertTree := (.conflictDup 4 6 6 8)
theorem t103226_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,10,3,9,0,2] [] [] t103226 = true := by
  decide +kernel
def t103225 : CertTree := (.conflictDup 0 3 3 5)
theorem t103225_ok : checkTreeNode 12 85 11 [1,4,10,8,7,6,0,3,9,0,2] [] [] t103225 = true := by
  decide +kernel
def t103224 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t103224_ok : checkTreeNode 12 85 11 [1,4,0,8,7,6,0,3,9,0,2] [10] [] t103224 = true := by
  decide +kernel
def t103223 : CertTree := (.branch false t142193 [(2,t142194),(4,t142195),(6,t142196)])
theorem t103223_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,0,3,9,8,2] [] [] t103223 = true := by
  dsimp only [t103223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142193_ok,t142194_ok,t142195_ok,t142196_ok]
  decide +kernel
def t103222 : CertTree := (.branch false t142189 [(2,t142190),(4,t142191),(8,t142192)])
theorem t103222_ok : checkTreeNode 12 85 11 [1,4,0,7,0,6,9,3,0,8,2] [] [] t103222 = true := by
  dsimp only [t103222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142189_ok,t142190_ok,t142191_ok,t142192_ok]
  decide +kernel
def t103221 : CertTree := (.branch false t142185 [(2,t142186),(6,t142187),(8,t142188)])
theorem t103221_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,0,3,0,8,2] [] [] t103221 = true := by
  dsimp only [t103221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142185_ok,t142186_ok,t142187_ok,t142188_ok]
  decide +kernel
def t103220 : CertTree := (.branch false t142181 [(4,t142182),(6,t142183),(8,t142184)])
theorem t103220_ok : checkTreeNode 12 85 11 [1,4,9,7,0,6,0,3,0,8,2] [] [] t103220 = true := by
  dsimp only [t103220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142181_ok,t142182_ok,t142183_ok,t142184_ok]
  decide +kernel
def t103219 : CertTree := (.advance 7 9 t142180)
theorem t103219_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,0,3,8,10,2] [] [] t103219 = true := by
  dsimp only [t103219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142180_ok]
  decide +kernel
def t103218 : CertTree := (.conflictDup 3 5 5 7)
theorem t103218_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,10,3,8,0,2] [] [] t103218 = true := by
  decide +kernel
def t103217 : CertTree := (.conflictDup 0 3 4 6)
theorem t103217_ok : checkTreeNode 12 85 11 [1,4,10,7,9,6,0,3,8,0,2] [] [] t103217 = true := by
  decide +kernel
def t103216 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t103216_ok : checkTreeNode 12 85 11 [1,4,0,7,9,6,0,3,8,0,2] [10] [] t103216 = true := by
  decide +kernel
def t103215 : CertTree := (.conflictDup 3 6 8 11)
theorem t103215_ok : checkTreeNode 12 85 11 [1,4,0,7,8,6,0,3,10,9,2] [] [] t103215 = true := by
  decide +kernel
def t103214 : CertTree := (.advance 9 11 t142179)
theorem t103214_ok : checkTreeNode 12 85 11 [1,4,0,7,8,6,10,3,0,9,2] [] [] t103214 = true := by
  dsimp only [t103214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142179_ok]
  decide +kernel
def t103213 : CertTree := (.conflictDup 1 3 4 6)
theorem t103213_ok : checkTreeNode 12 85 11 [1,4,10,7,8,6,0,3,0,9,2] [] [] t103213 = true := by
  decide +kernel
def t103212 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t103212_ok : checkTreeNode 12 85 11 [1,4,0,7,8,6,0,3,0,9,2] [10] [] t103212 = true := by
  decide +kernel
def t103211 : CertTree := (.conflictDup 7 9 9 11)
theorem t103211_ok : checkTreeNode 12 85 11 [1,4,0,7,8,6,0,3,9,10,2] [] [] t103211 = true := by
  decide +kernel
def t103210 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t103210_ok : checkTreeNode 12 85 11 [1,4,0,7,8,6,10,3,9,0,2] [] [] t103210 = true := by
  decide +kernel
def t103209 : CertTree := (.conflictDup 1 3 4 6)
theorem t103209_ok : checkTreeNode 12 85 11 [1,4,10,7,8,6,0,3,9,0,2] [] [] t103209 = true := by
  decide +kernel
def t103208 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t103208_ok : checkTreeNode 12 85 11 [1,4,0,7,8,6,0,3,9,0,2] [10] [] t103208 = true := by
  decide +kernel
def t103207 : CertTree := (.advance 1 3 t142178)
theorem t103207_ok : checkTreeNode 12 85 11 [1,4,7,0,9,6,0,3,0,8,2] [] [] t103207 = true := by
  dsimp only [t103207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142178_ok]
  decide +kernel
def t103206 : CertTree := (.advance 1 3 t142177)
theorem t103206_ok : checkTreeNode 12 85 11 [1,4,7,9,0,6,0,3,0,8,2] [] [] t103206 = true := by
  dsimp only [t103206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142177_ok]
  decide +kernel
def t65344 : CertTree := (.advance 7 9 t103244)
theorem t65344_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,0,3,7,9,2] [] [] t65344 = true := by
  dsimp only [t65344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103244_ok]
  decide +kernel
def t65343 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t65343_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,9,3,7,0,2] [] [] t65343 = true := by
  decide +kernel
def t65342 : CertTree := (.advance 7 9 t103243)
theorem t65342_ok : checkTreeNode 12 85 10 [1,4,0,9,8,6,0,3,7,0,2] [] [] t65342 = true := by
  dsimp only [t65342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103243_ok]
  decide +kernel
def t65341 : CertTree := (.conflictDup 0 3 4 6)
theorem t65341_ok : checkTreeNode 12 85 10 [1,4,9,0,8,6,0,3,7,0,2] [] [] t65341 = true := by
  decide +kernel
def t65340 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t65340_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,0,3,7,0,2] [9] [] t65340 = true := by
  decide +kernel
def t65339 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2),(2,p 0x294a)] [])
theorem t65339_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,0,3,7,9,2] [] [] t65339 = true := by
  decide +kernel
def t65338 : CertTree := (.dual 16 [(1,p 0xb96a48b5205a8e2d4626414834418820c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t65338_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,9,3,7,0,2] [] [] t65338 = true := by
  decide +kernel
def t65337 : CertTree := (.advance 7 9 t103242)
theorem t65337_ok : checkTreeNode 12 85 10 [1,4,0,8,9,6,0,3,7,0,2] [] [] t65337 = true := by
  dsimp only [t65337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103242_ok]
  decide +kernel
def t65336 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t65336_ok : checkTreeNode 12 85 10 [1,4,9,8,0,6,0,3,7,0,2] [] [] t65336 = true := by
  decide +kernel
def t65335 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t65335_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,0,3,7,0,2] [9] [] t65335 = true := by
  decide +kernel
def t65334 : CertTree := (.dual 2 [(1,p 0x3c73986922106)] [])
theorem t65334_ok : checkTreeNode 12 85 10 [1,4,8,0,0,6,0,3,7,9,2] [] [] t65334 = true := by
  decide +kernel
def t65333 : CertTree := (.conflictDup 1 3 6 8)
theorem t65333_ok : checkTreeNode 12 85 10 [1,4,8,0,0,6,9,3,7,0,2] [] [] t65333 = true := by
  decide +kernel
def t65332 : CertTree := (.advance 7 9 t103241)
theorem t65332_ok : checkTreeNode 12 85 10 [1,4,8,0,9,6,0,3,7,0,2] [] [] t65332 = true := by
  dsimp only [t65332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103241_ok]
  decide +kernel
def t65331 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t65331_ok : checkTreeNode 12 85 10 [1,4,8,9,0,6,0,3,7,0,2] [] [] t65331 = true := by
  decide +kernel
def t65330 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t65330_ok : checkTreeNode 12 85 10 [1,4,8,0,0,6,0,3,7,0,2] [9] [] t65330 = true := by
  decide +kernel
def t65329 : CertTree := (.advance 6 8 t103240)
theorem t65329_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,7,3,0,9,2] [] [] t65329 = true := by
  dsimp only [t65329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103240_ok]
  decide +kernel
def t65328 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t65328_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,7,3,9,0,2] [] [] t65328 = true := by
  decide +kernel
def t65327 : CertTree := (.dual 9998 [(714,p 0x2eb96940b49c4a4c2c518828c2),(238,p 0x2eb96940b49c4a4c2c418820c2),(238,p 0xba64a5024318818c2),(953,p 0xb52818c6)] [])
theorem t65327_ok : checkTreeNode 12 85 10 [1,4,0,9,8,6,7,3,0,0,2] [] [] t65327 = true := by
  decide +kernel
def t65326 : CertTree := (.conflictDup 1 3 5 7)
theorem t65326_ok : checkTreeNode 12 85 10 [1,4,9,0,8,6,7,3,0,0,2] [] [] t65326 = true := by
  decide +kernel
def t65325 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t65325_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,7,3,0,0,2] [9] [] t65325 = true := by
  decide +kernel
def t65324 : CertTree := (.advance 6 8 t103239)
theorem t65324_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,7,3,0,9,2] [] [] t65324 = true := by
  dsimp only [t65324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103239_ok]
  decide +kernel
def t65323 : CertTree := (.dual 16 [(1,p 0xb96a48b5205a8e2d4626414834418820c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t65323_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,7,3,9,0,2] [] [] t65323 = true := by
  decide +kernel
def t65322 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t65322_ok : checkTreeNode 12 85 10 [1,4,0,8,9,6,7,3,0,0,2] [] [] t65322 = true := by
  decide +kernel
def t65321 : CertTree := (.conflictDup 1 3 5 7)
theorem t65321_ok : checkTreeNode 12 85 10 [1,4,9,8,0,6,7,3,0,0,2] [] [] t65321 = true := by
  decide +kernel
def t65320 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t65320_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,7,3,0,0,2] [9] [] t65320 = true := by
  decide +kernel
def t65319 : CertTree := (.advance 9 11 t103238)
theorem t65319_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,0,3,9,8,2] [] [] t65319 = true := by
  dsimp only [t65319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103238_ok]
  decide +kernel
def t65318 : CertTree := (.advance 9 11 t103237)
theorem t65318_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,9,3,0,8,2] [] [] t65318 = true := by
  dsimp only [t65318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103237_ok]
  decide +kernel
def t65317 : CertTree := (.advance 9 11 t103236)
theorem t65317_ok : checkTreeNode 12 85 10 [1,4,0,9,7,6,0,3,0,8,2] [] [] t65317 = true := by
  dsimp only [t65317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103236_ok]
  decide +kernel
def t65316 : CertTree := (.conflictDup 1 3 4 6)
theorem t65316_ok : checkTreeNode 12 85 10 [1,4,9,0,7,6,0,3,0,8,2] [] [] t65316 = true := by
  decide +kernel
def t65315 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t65315_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,0,3,0,8,2] [9] [] t65315 = true := by
  decide +kernel
def t65314 : CertTree := (.conflictDup 7 9 9 11)
theorem t65314_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,0,3,8,9,2] [] [] t65314 = true := by
  decide +kernel
def t65313 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t65313_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,9,3,8,0,2] [] [] t65313 = true := by
  decide +kernel
def t65312 : CertTree := (.branch false t103232 [(2,t103233),(6,t103234),(9,t103235)])
theorem t65312_ok : checkTreeNode 12 85 10 [1,4,0,9,7,6,0,3,8,0,2] [] [] t65312 = true := by
  dsimp only [t65312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103232_ok,t103233_ok,t103234_ok,t103235_ok]
  decide +kernel
def t65311 : CertTree := (.conflictDup 1 3 4 6)
theorem t65311_ok : checkTreeNode 12 85 10 [1,4,9,0,7,6,0,3,8,0,2] [] [] t65311 = true := by
  decide +kernel
def t65310 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t65310_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,0,3,8,0,2] [9] [] t65310 = true := by
  decide +kernel
def t65309 : CertTree := (.conflictDup 6 8 9 11)
theorem t65309_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,8,3,0,9,2] [] [] t65309 = true := by
  decide +kernel
def t65308 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t65308_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,8,3,9,0,2] [] [] t65308 = true := by
  decide +kernel
def t65307 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t65307_ok : checkTreeNode 12 85 10 [1,4,0,9,7,6,8,3,0,0,2] [] [] t65307 = true := by
  decide +kernel
def t65306 : CertTree := (.conflictDup 0 3 5 7)
theorem t65306_ok : checkTreeNode 12 85 10 [1,4,9,0,7,6,8,3,0,0,2] [] [] t65306 = true := by
  decide +kernel
def t65305 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t65305_ok : checkTreeNode 12 85 10 [1,4,0,0,7,6,8,3,0,0,2] [9] [] t65305 = true := by
  decide +kernel
def t65304 : CertTree := (.branch false t103228 [(2,t103229),(6,t103230),(8,t103231)])
theorem t65304_ok : checkTreeNode 12 85 10 [1,4,0,8,7,6,0,3,0,9,2] [] [] t65304 = true := by
  dsimp only [t65304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103228_ok,t103229_ok,t103230_ok,t103231_ok]
  decide +kernel
def t65303 : CertTree := (.branch false t103224 [(2,t103225),(6,t103226),(9,t103227)])
theorem t65303_ok : checkTreeNode 12 85 10 [1,4,0,8,7,6,0,3,9,0,2] [] [] t65303 = true := by
  dsimp only [t65303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103224_ok,t103225_ok,t103226_ok,t103227_ok]
  decide +kernel
def t65302 : CertTree := (.conflictDup 3 5 5 7)
theorem t65302_ok : checkTreeNode 12 85 10 [1,4,0,8,7,6,9,3,0,0,2] [] [] t65302 = true := by
  decide +kernel
def t65301 : CertTree := (.conflictDup 1 3 4 6)
theorem t65301_ok : checkTreeNode 12 85 10 [1,4,9,8,7,6,0,3,0,0,2] [] [] t65301 = true := by
  decide +kernel
def t65300 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t65300_ok : checkTreeNode 12 85 10 [1,4,0,8,7,6,0,3,0,0,2] [9] [] t65300 = true := by
  decide +kernel
def t65299 : CertTree := (.advance 9 11 t103223)
theorem t65299_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,0,3,9,8,2] [] [] t65299 = true := by
  dsimp only [t65299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103223_ok]
  decide +kernel
def t65298 : CertTree := (.advance 9 11 t103222)
theorem t65298_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,9,3,0,8,2] [] [] t65298 = true := by
  dsimp only [t65298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103222_ok]
  decide +kernel
def t65297 : CertTree := (.advance 9 11 t103221)
theorem t65297_ok : checkTreeNode 12 85 10 [1,4,0,7,9,6,0,3,0,8,2] [] [] t65297 = true := by
  dsimp only [t65297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103221_ok]
  decide +kernel
def t65296 : CertTree := (.advance 9 11 t103220)
theorem t65296_ok : checkTreeNode 12 85 10 [1,4,9,7,0,6,0,3,0,8,2] [] [] t65296 = true := by
  dsimp only [t65296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103220_ok]
  decide +kernel
def t65295 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t65295_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,0,3,0,8,2] [9] [] t65295 = true := by
  decide +kernel
def t65294 : CertTree := (.conflictDup 7 9 9 11)
theorem t65294_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,0,3,8,9,2] [] [] t65294 = true := by
  decide +kernel
def t65293 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t65293_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,9,3,8,0,2] [] [] t65293 = true := by
  decide +kernel
def t65292 : CertTree := (.branch false t103216 [(2,t103217),(6,t103218),(9,t103219)])
theorem t65292_ok : checkTreeNode 12 85 10 [1,4,0,7,9,6,0,3,8,0,2] [] [] t65292 = true := by
  dsimp only [t65292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103216_ok,t103217_ok,t103218_ok,t103219_ok]
  decide +kernel
def t65291 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t65291_ok : checkTreeNode 12 85 10 [1,4,9,7,0,6,0,3,8,0,2] [] [] t65291 = true := by
  decide +kernel
def t65290 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t65290_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,0,3,8,0,2] [9] [] t65290 = true := by
  decide +kernel
def t65289 : CertTree := (.conflictDup 6 8 9 11)
theorem t65289_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,8,3,0,9,2] [] [] t65289 = true := by
  decide +kernel
def t65288 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t65288_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,8,3,9,0,2] [] [] t65288 = true := by
  decide +kernel
def t65287 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t65287_ok : checkTreeNode 12 85 10 [1,4,0,7,9,6,8,3,0,0,2] [] [] t65287 = true := by
  decide +kernel
def t65286 : CertTree := (.conflictDup 0 3 5 7)
theorem t65286_ok : checkTreeNode 12 85 10 [1,4,9,7,0,6,8,3,0,0,2] [] [] t65286 = true := by
  decide +kernel
def t65285 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t65285_ok : checkTreeNode 12 85 10 [1,4,0,7,0,6,8,3,0,0,2] [9] [] t65285 = true := by
  decide +kernel
def t65284 : CertTree := (.branch false t103212 [(2,t103213),(6,t103214),(8,t103215)])
theorem t65284_ok : checkTreeNode 12 85 10 [1,4,0,7,8,6,0,3,0,9,2] [] [] t65284 = true := by
  dsimp only [t65284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103212_ok,t103213_ok,t103214_ok,t103215_ok]
  decide +kernel
def t65283 : CertTree := (.branch false t103208 [(2,t103209),(6,t103210),(9,t103211)])
theorem t65283_ok : checkTreeNode 12 85 10 [1,4,0,7,8,6,0,3,9,0,2] [] [] t65283 = true := by
  dsimp only [t65283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103208_ok,t103209_ok,t103210_ok,t103211_ok]
  decide +kernel
def t65282 : CertTree := (.conflictDup 3 5 5 7)
theorem t65282_ok : checkTreeNode 12 85 10 [1,4,0,7,8,6,9,3,0,0,2] [] [] t65282 = true := by
  decide +kernel
def t65281 : CertTree := (.conflictDup 0 3 4 6)
theorem t65281_ok : checkTreeNode 12 85 10 [1,4,9,7,8,6,0,3,0,0,2] [] [] t65281 = true := by
  decide +kernel
def t65280 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t65280_ok : checkTreeNode 12 85 10 [1,4,0,7,8,6,0,3,0,0,2] [9] [] t65280 = true := by
  decide +kernel
def t65279 : CertTree := (.conflictDup 0 3 7 9)
theorem t65279_ok : checkTreeNode 12 85 10 [1,4,7,0,0,6,0,3,9,8,2] [] [] t65279 = true := by
  decide +kernel
def t65278 : CertTree := (.conflictDup 0 3 6 8)
theorem t65278_ok : checkTreeNode 12 85 10 [1,4,7,0,0,6,9,3,0,8,2] [] [] t65278 = true := by
  decide +kernel
def t65277 : CertTree := (.advance 9 11 t103207)
theorem t65277_ok : checkTreeNode 12 85 10 [1,4,7,0,9,6,0,3,0,8,2] [] [] t65277 = true := by
  dsimp only [t65277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103207_ok]
  decide +kernel
def t65276 : CertTree := (.advance 9 11 t103206)
theorem t65276_ok : checkTreeNode 12 85 10 [1,4,7,9,0,6,0,3,0,8,2] [] [] t65276 = true := by
  dsimp only [t65276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103206_ok]
  decide +kernel
def t65275 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t65275_ok : checkTreeNode 12 85 10 [1,4,7,0,0,6,0,3,0,8,2] [9] [] t65275 = true := by
  decide +kernel
def t65274 : CertTree := (.conflictDup 1 3 9 11)
theorem t65274_ok : checkTreeNode 12 85 10 [1,4,7,0,8,6,0,3,0,9,2] [] [] t65274 = true := by
  decide +kernel
def t65273 : CertTree := (.conflictDup 0 3 7 9)
theorem t65273_ok : checkTreeNode 12 85 10 [1,4,7,0,8,6,0,3,9,0,2] [] [] t65273 = true := by
  decide +kernel
def t65272 : CertTree := (.conflictDup 0 3 6 8)
theorem t65272_ok : checkTreeNode 12 85 10 [1,4,7,0,8,6,9,3,0,0,2] [] [] t65272 = true := by
  decide +kernel
def t65271 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t65271_ok : checkTreeNode 12 85 10 [1,4,7,9,8,6,0,3,0,0,2] [] [] t65271 = true := by
  decide +kernel
def t65270 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t65270_ok : checkTreeNode 12 85 10 [1,4,7,0,8,6,0,3,0,0,2] [9] [] t65270 = true := by
  decide +kernel
def t34997 : CertTree := (.conflictDup 7 9 9 11)
theorem t34997_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,0,3,7,8,2] [] [] t34997 = true := by
  decide +kernel
def t34996 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t34996_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,8,3,7,0,2] [] [] t34996 = true := by
  decide +kernel
def t34995 : CertTree := (.branch false t65340 [(2,t65341),(3,t65342),(6,t65343),(9,t65344)])
theorem t34995_ok : checkTreeNode 12 85 9 [1,4,0,0,8,6,0,3,7,0,2] [] [] t34995 = true := by
  dsimp only [t34995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65340_ok,t65341_ok,t65342_ok,t65343_ok,t65344_ok]
  decide +kernel
def t34994 : CertTree := (.branch false t65335 [(2,t65336),(4,t65337),(6,t65338),(9,t65339)])
theorem t34994_ok : checkTreeNode 12 85 9 [1,4,0,8,0,6,0,3,7,0,2] [] [] t34994 = true := by
  dsimp only [t34994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65335_ok,t65336_ok,t65337_ok,t65338_ok,t65339_ok]
  decide +kernel
def t34993 : CertTree := (.branch false t65330 [(3,t65331),(4,t65332),(6,t65333),(9,t65334)])
theorem t34993_ok : checkTreeNode 12 85 9 [1,4,8,0,0,6,0,3,7,0,2] [] [] t34993 = true := by
  dsimp only [t34993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65330_ok,t65331_ok,t65332_ok,t65333_ok,t65334_ok]
  decide +kernel
def t34992 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t34992_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,0,3,7,0,2] [8] [] t34992 = true := by
  decide +kernel
def t34991 : CertTree := (.conflictDup 6 8 9 11)
theorem t34991_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,7,3,0,8,2] [] [] t34991 = true := by
  decide +kernel
def t34990 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t34990_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,7,3,8,0,2] [] [] t34990 = true := by
  decide +kernel
def t34989 : CertTree := (.branch false t65325 [(2,t65326),(3,t65327),(8,t65328),(9,t65329)])
theorem t34989_ok : checkTreeNode 12 85 9 [1,4,0,0,8,6,7,3,0,0,2] [] [] t34989 = true := by
  dsimp only [t34989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65325_ok,t65326_ok,t65327_ok,t65328_ok,t65329_ok]
  decide +kernel
def t34988 : CertTree := (.branch false t65320 [(2,t65321),(4,t65322),(8,t65323),(9,t65324)])
theorem t34988_ok : checkTreeNode 12 85 9 [1,4,0,8,0,6,7,3,0,0,2] [] [] t34988 = true := by
  dsimp only [t34988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65320_ok,t65321_ok,t65322_ok,t65323_ok,t65324_ok]
  decide +kernel
def t34987 : CertTree := (.conflictDup 0 3 5 7)
theorem t34987_ok : checkTreeNode 12 85 9 [1,4,8,0,0,6,7,3,0,0,2] [] [] t34987 = true := by
  decide +kernel
def t34986 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t34986_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,7,3,0,0,2] [8] [] t34986 = true := by
  decide +kernel
def t34985 : CertTree := (.branch false t65315 [(2,t65316),(3,t65317),(6,t65318),(8,t65319)])
theorem t34985_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,0,3,0,8,2] [] [] t34985 = true := by
  dsimp only [t34985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65315_ok,t65316_ok,t65317_ok,t65318_ok,t65319_ok]
  decide +kernel
def t34984 : CertTree := (.branch false t65310 [(2,t65311),(3,t65312),(6,t65313),(9,t65314)])
theorem t34984_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,0,3,8,0,2] [] [] t34984 = true := by
  dsimp only [t34984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65310_ok,t65311_ok,t65312_ok,t65313_ok,t65314_ok]
  decide +kernel
def t34983 : CertTree := (.branch false t65305 [(2,t65306),(3,t65307),(8,t65308),(9,t65309)])
theorem t34983_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,8,3,0,0,2] [] [] t34983 = true := by
  dsimp only [t34983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65305_ok,t65306_ok,t65307_ok,t65308_ok,t65309_ok]
  decide +kernel
def t34982 : CertTree := (.branch false t65300 [(2,t65301),(6,t65302),(8,t65303),(9,t65304)])
theorem t34982_ok : checkTreeNode 12 85 9 [1,4,0,8,7,6,0,3,0,0,2] [] [] t34982 = true := by
  dsimp only [t34982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65300_ok,t65301_ok,t65302_ok,t65303_ok,t65304_ok]
  decide +kernel
def t34981 : CertTree := (.conflictDup 0 3 4 6)
theorem t34981_ok : checkTreeNode 12 85 9 [1,4,8,0,7,6,0,3,0,0,2] [] [] t34981 = true := by
  decide +kernel
def t34980 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t34980_ok : checkTreeNode 12 85 9 [1,4,0,0,7,6,0,3,0,0,2] [8] [] t34980 = true := by
  decide +kernel
def t34979 : CertTree := (.branch false t65295 [(2,t65296),(4,t65297),(6,t65298),(8,t65299)])
theorem t34979_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,0,3,0,8,2] [] [] t34979 = true := by
  dsimp only [t34979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65295_ok,t65296_ok,t65297_ok,t65298_ok,t65299_ok]
  decide +kernel
def t34978 : CertTree := (.branch false t65290 [(2,t65291),(4,t65292),(6,t65293),(9,t65294)])
theorem t34978_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,0,3,8,0,2] [] [] t34978 = true := by
  dsimp only [t34978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65290_ok,t65291_ok,t65292_ok,t65293_ok,t65294_ok]
  decide +kernel
def t34977 : CertTree := (.branch false t65285 [(2,t65286),(4,t65287),(8,t65288),(9,t65289)])
theorem t34977_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,8,3,0,0,2] [] [] t34977 = true := by
  dsimp only [t34977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65285_ok,t65286_ok,t65287_ok,t65288_ok,t65289_ok]
  decide +kernel
def t34976 : CertTree := (.branch false t65280 [(2,t65281),(6,t65282),(8,t65283),(9,t65284)])
theorem t34976_ok : checkTreeNode 12 85 9 [1,4,0,7,8,6,0,3,0,0,2] [] [] t34976 = true := by
  dsimp only [t34976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65280_ok,t65281_ok,t65282_ok,t65283_ok,t65284_ok]
  decide +kernel
def t34975 : CertTree := (.dual 8 [(1,p 0x5d72d282241cc3462902946),(1,p 0x2e992941120e61a2948)] [])
theorem t34975_ok : checkTreeNode 12 85 9 [1,4,8,7,0,6,0,3,0,0,2] [] [] t34975 = true := by
  decide +kernel
def t34974 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t34974_ok : checkTreeNode 12 85 9 [1,4,0,7,0,6,0,3,0,0,2] [8] [] t34974 = true := by
  decide +kernel
def t34973 : CertTree := (.branch false t65275 [(3,t65276),(4,t65277),(6,t65278),(8,t65279)])
theorem t34973_ok : checkTreeNode 12 85 9 [1,4,7,0,0,6,0,3,0,8,2] [] [] t34973 = true := by
  dsimp only [t34973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65275_ok,t65276_ok,t65277_ok,t65278_ok,t65279_ok]
  decide +kernel
def t34972 : CertTree := (.conflictDup 1 3 7 9)
theorem t34972_ok : checkTreeNode 12 85 9 [1,4,7,0,0,6,0,3,8,0,2] [] [] t34972 = true := by
  decide +kernel
def t34971 : CertTree := (.conflictDup 1 3 6 8)
theorem t34971_ok : checkTreeNode 12 85 9 [1,4,7,0,0,6,8,3,0,0,2] [] [] t34971 = true := by
  decide +kernel
def t34970 : CertTree := (.branch false t65270 [(3,t65271),(6,t65272),(8,t65273),(9,t65274)])
theorem t34970_ok : checkTreeNode 12 85 9 [1,4,7,0,8,6,0,3,0,0,2] [] [] t34970 = true := by
  dsimp only [t34970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65270_ok,t65271_ok,t65272_ok,t65273_ok,t65274_ok]
  decide +kernel
def t34969 : CertTree := (.dual 8 [(1,p 0x5d72d282241cc3462902946),(1,p 0x2e992941120e61a2948)] [])
theorem t34969_ok : checkTreeNode 12 85 9 [1,4,7,8,0,6,0,3,0,0,2] [] [] t34969 = true := by
  decide +kernel
def t34968 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t34968_ok : checkTreeNode 12 85 9 [1,4,7,0,0,6,0,3,0,0,2] [8] [] t34968 = true := by
  decide +kernel
def t17682 : CertTree := (.branch false t34992 [(2,t34993),(3,t34994),(4,t34995),(6,t34996),(9,t34997)])
theorem t17682_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,0,3,7,0,2] [] [] t17682 = true := by
  dsimp only [t17682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34992_ok,t34993_ok,t34994_ok,t34995_ok,t34996_ok,t34997_ok]
  decide +kernel
def t17681 : CertTree := (.branch false t34986 [(2,t34987),(3,t34988),(4,t34989),(8,t34990),(9,t34991)])
theorem t17681_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,7,3,0,0,2] [] [] t17681 = true := by
  dsimp only [t17681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34986_ok,t34987_ok,t34988_ok,t34989_ok,t34990_ok,t34991_ok]
  decide +kernel
def t17680 : CertTree := (.branch false t34980 [(2,t34981),(3,t34982),(6,t34983),(8,t34984),(9,t34985)])
theorem t17680_ok : checkTreeNode 12 85 8 [1,4,0,0,7,6,0,3,0,0,2] [] [] t17680 = true := by
  dsimp only [t17680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34980_ok,t34981_ok,t34982_ok,t34983_ok,t34984_ok,t34985_ok]
  decide +kernel
def t17679 : CertTree := (.branch false t34974 [(2,t34975),(4,t34976),(6,t34977),(8,t34978),(9,t34979)])
theorem t17679_ok : checkTreeNode 12 85 8 [1,4,0,7,0,6,0,3,0,0,2] [] [] t17679 = true := by
  dsimp only [t17679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34974_ok,t34975_ok,t34976_ok,t34977_ok,t34978_ok,t34979_ok]
  decide +kernel
def t17678 : CertTree := (.branch false t34968 [(3,t34969),(4,t34970),(6,t34971),(8,t34972),(9,t34973)])
theorem t17678_ok : checkTreeNode 12 85 8 [1,4,7,0,0,6,0,3,0,0,2] [] [] t17678 = true := by
  dsimp only [t17678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34968_ok,t34969_ok,t34970_ok,t34971_ok,t34972_ok,t34973_ok]
  decide +kernel
end Pure12L85
