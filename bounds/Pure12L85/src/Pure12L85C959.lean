import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t198344 : CertTree := (.conflictDup 5 7 8 11)
theorem t198344_ok : checkTreeNode 12 85 14 [1,6,9,12,11,8,10,4,13,3,2] [] [] t198344 = true := by
  decide +kernel
def t198343 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t198343_ok : checkTreeNode 12 85 14 [1,6,9,12,11,8,10,4,0,3,2] [13] [] t198343 = true := by
  decide +kernel
def t179174 : CertTree := (.conflictDup 4 6 8 11)
theorem t179174_ok : checkTreeNode 12 85 13 [1,6,0,11,9,8,10,4,12,3,2] [] [] t179174 = true := by
  decide +kernel
def t179173 : CertTree := (.conflictDup 1 3 5 7)
theorem t179173_ok : checkTreeNode 12 85 13 [1,6,12,11,9,8,10,4,0,3,2] [] [] t179173 = true := by
  decide +kernel
def t179172 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179172_ok : checkTreeNode 12 85 13 [1,6,0,11,9,8,10,4,0,3,2] [12] [] t179172 = true := by
  decide +kernel
def t179171 : CertTree := (.conflictDup 6 8 8 11)
theorem t179171_ok : checkTreeNode 12 85 13 [1,6,0,10,9,8,12,4,11,3,2] [] [] t179171 = true := by
  decide +kernel
def t179170 : CertTree := (.conflictDup 1 3 7 10)
theorem t179170_ok : checkTreeNode 12 85 13 [1,6,12,10,9,8,0,4,11,3,2] [] [] t179170 = true := by
  decide +kernel
def t179169 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t179169_ok : checkTreeNode 12 85 13 [1,6,0,10,9,8,0,4,11,3,2] [12] [] t179169 = true := by
  decide +kernel
def t179168 : CertTree := (.conflictDup 4 6 7 10)
theorem t179168_ok : checkTreeNode 12 85 13 [1,6,0,9,11,8,10,4,12,3,2] [] [] t179168 = true := by
  decide +kernel
def t179167 : CertTree := (.conflictDup 1 3 5 7)
theorem t179167_ok : checkTreeNode 12 85 13 [1,6,12,9,11,8,10,4,0,3,2] [] [] t179167 = true := by
  decide +kernel
def t179166 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179166_ok : checkTreeNode 12 85 13 [1,6,0,9,11,8,10,4,0,3,2] [12] [] t179166 = true := by
  decide +kernel
def t179165 : CertTree := (.conflictDup 1 3 8 10)
theorem t179165_ok : checkTreeNode 12 85 13 [1,6,9,0,11,8,10,4,12,3,2] [] [] t179165 = true := by
  decide +kernel
def t179164 : CertTree := (.branch false t198343 [(8,t198344)])
theorem t179164_ok : checkTreeNode 12 85 13 [1,6,9,12,11,8,10,4,0,3,2] [] [] t179164 = true := by
  dsimp only [t179164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198343_ok,t198344_ok]
  decide +kernel
def t179163 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t179163_ok : checkTreeNode 12 85 13 [1,6,9,0,11,8,10,4,0,3,2] [12] [] t179163 = true := by
  decide +kernel
def t179162 : CertTree := (.conflictDup 1 3 8 10)
theorem t179162_ok : checkTreeNode 12 85 13 [1,6,9,11,0,8,10,4,12,3,2] [] [] t179162 = true := by
  decide +kernel
def t179161 : CertTree := (.conflictDup 2 4 4 6)
theorem t179161_ok : checkTreeNode 12 85 13 [1,6,9,11,12,8,10,4,0,3,2] [] [] t179161 = true := by
  decide +kernel
def t179160 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t179160_ok : checkTreeNode 12 85 13 [1,6,9,11,0,8,10,4,0,3,2] [12] [] t179160 = true := by
  decide +kernel
def t179159 : CertTree := (.conflictDup 1 3 8 10)
theorem t179159_ok : checkTreeNode 12 85 13 [1,6,9,11,10,8,0,4,12,3,2] [] [] t179159 = true := by
  decide +kernel
def t179158 : CertTree := (.conflictDup 0 3 6 8)
theorem t179158_ok : checkTreeNode 12 85 13 [1,6,9,11,10,8,12,4,0,3,2] [] [] t179158 = true := by
  decide +kernel
def t179157 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179157_ok : checkTreeNode 12 85 13 [1,6,9,11,10,8,0,4,0,3,2] [12] [] t179157 = true := by
  decide +kernel
def t179156 : CertTree := (.conflictDup 4 6 7 10)
theorem t179156_ok : checkTreeNode 12 85 13 [1,6,0,10,8,11,9,4,12,3,2] [] [] t179156 = true := by
  decide +kernel
def t179155 : CertTree := (.conflictDup 1 4 4 7)
theorem t179155_ok : checkTreeNode 12 85 13 [1,6,12,10,8,11,9,4,0,3,2] [] [] t179155 = true := by
  decide +kernel
def t179154 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179154_ok : checkTreeNode 12 85 13 [1,6,0,10,8,11,9,4,0,3,2] [12] [] t179154 = true := by
  decide +kernel
def t179153 : CertTree := (.conflictDup 0 3 8 11)
theorem t179153_ok : checkTreeNode 12 85 13 [1,6,10,0,8,11,9,4,12,3,2] [] [] t179153 = true := by
  decide +kernel
def t179152 : CertTree := (.conflictDup 3 5 5 7)
theorem t179152_ok : checkTreeNode 12 85 13 [1,6,10,12,8,11,9,4,0,3,2] [] [] t179152 = true := by
  decide +kernel
def t179151 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t179151_ok : checkTreeNode 12 85 13 [1,6,10,0,8,11,9,4,0,3,2] [12] [] t179151 = true := by
  decide +kernel
def t179150 : CertTree := (.conflictDup 0 3 8 11)
theorem t179150_ok : checkTreeNode 12 85 13 [1,6,10,11,8,0,9,4,12,3,2] [] [] t179150 = true := by
  decide +kernel
def t179149 : CertTree := (.conflictDup 2 4 5 7)
theorem t179149_ok : checkTreeNode 12 85 13 [1,6,10,11,8,12,9,4,0,3,2] [] [] t179149 = true := by
  decide +kernel
def t179148 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179148_ok : checkTreeNode 12 85 13 [1,6,10,11,8,0,9,4,0,3,2] [12] [] t179148 = true := by
  decide +kernel
def t179147 : CertTree := (.conflictDup 4 6 8 11)
theorem t179147_ok : checkTreeNode 12 85 13 [1,6,0,10,8,9,11,4,12,3,2] [] [] t179147 = true := by
  decide +kernel
def t179146 : CertTree := (.conflictDup 1 4 4 7)
theorem t179146_ok : checkTreeNode 12 85 13 [1,6,12,10,8,9,11,4,0,3,2] [] [] t179146 = true := by
  decide +kernel
def t179145 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179145_ok : checkTreeNode 12 85 13 [1,6,0,10,8,9,11,4,0,3,2] [12] [] t179145 = true := by
  decide +kernel
def t179144 : CertTree := (.conflictDup 3 5 8 11)
theorem t179144_ok : checkTreeNode 12 85 13 [1,6,0,9,8,11,10,4,12,3,2] [] [] t179144 = true := by
  decide +kernel
def t179143 : CertTree := (.conflictDup 2 4 5 7)
theorem t179143_ok : checkTreeNode 12 85 13 [1,6,12,9,8,11,10,4,0,3,2] [] [] t179143 = true := by
  decide +kernel
def t179142 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179142_ok : checkTreeNode 12 85 13 [1,6,0,9,8,11,10,4,0,3,2] [12] [] t179142 = true := by
  decide +kernel
def t179141 : CertTree := (.conflictDup 3 5 8 11)
theorem t179141_ok : checkTreeNode 12 85 13 [1,6,0,9,8,10,11,4,12,3,2] [] [] t179141 = true := by
  decide +kernel
def t179140 : CertTree := (.conflictDup 2 4 5 7)
theorem t179140_ok : checkTreeNode 12 85 13 [1,6,12,9,8,10,11,4,0,3,2] [] [] t179140 = true := by
  decide +kernel
def t179139 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179139_ok : checkTreeNode 12 85 13 [1,6,0,9,8,10,11,4,0,3,2] [12] [] t179139 = true := by
  decide +kernel
def t179138 : CertTree := (.conflictDup 1 3 8 10)
theorem t179138_ok : checkTreeNode 12 85 13 [1,6,9,0,8,11,10,4,12,3,2] [] [] t179138 = true := by
  decide +kernel
def t179137 : CertTree := (.conflictDup 2 4 5 7)
theorem t179137_ok : checkTreeNode 12 85 13 [1,6,9,12,8,11,10,4,0,3,2] [] [] t179137 = true := by
  decide +kernel
def t179136 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t179136_ok : checkTreeNode 12 85 13 [1,6,9,0,8,11,10,4,0,3,2] [12] [] t179136 = true := by
  decide +kernel
def t179135 : CertTree := (.conflictDup 1 3 8 10)
theorem t179135_ok : checkTreeNode 12 85 13 [1,6,9,11,8,0,10,4,12,3,2] [] [] t179135 = true := by
  decide +kernel
def t179134 : CertTree := (.conflictDup 1 4 5 8)
theorem t179134_ok : checkTreeNode 12 85 13 [1,6,9,11,8,12,10,4,0,3,2] [] [] t179134 = true := by
  decide +kernel
def t179133 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179133_ok : checkTreeNode 12 85 13 [1,6,9,11,8,0,10,4,0,3,2] [12] [] t179133 = true := by
  decide +kernel
def t179132 : CertTree := (.conflictDup 1 3 8 10)
theorem t179132_ok : checkTreeNode 12 85 13 [1,6,9,11,8,10,0,4,12,3,2] [] [] t179132 = true := by
  decide +kernel
def t179131 : CertTree := (.conflictDup 0 3 6 8)
theorem t179131_ok : checkTreeNode 12 85 13 [1,6,9,11,8,10,12,4,0,3,2] [] [] t179131 = true := by
  decide +kernel
def t179130 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179130_ok : checkTreeNode 12 85 13 [1,6,9,11,8,10,0,4,0,3,2] [12] [] t179130 = true := by
  decide +kernel
def t179129 : CertTree := (.conflictDup 4 6 7 11)
theorem t179129_ok : checkTreeNode 12 85 13 [1,6,0,8,10,11,9,4,12,3,2] [] [] t179129 = true := by
  decide +kernel
def t179128 : CertTree := (.conflictDup 2 4 5 7)
theorem t179128_ok : checkTreeNode 12 85 13 [1,6,12,8,10,11,9,4,0,3,2] [] [] t179128 = true := by
  decide +kernel
def t179127 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179127_ok : checkTreeNode 12 85 13 [1,6,0,8,10,11,9,4,0,3,2] [12] [] t179127 = true := by
  decide +kernel
def t179126 : CertTree := (.conflictDup 0 3 8 11)
theorem t179126_ok : checkTreeNode 12 85 13 [1,6,10,8,11,0,9,4,12,3,2] [] [] t179126 = true := by
  decide +kernel
def t179125 : CertTree := (.conflictDup 0 4 5 8)
theorem t179125_ok : checkTreeNode 12 85 13 [1,6,10,8,11,12,9,4,0,3,2] [] [] t179125 = true := by
  decide +kernel
def t179124 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179124_ok : checkTreeNode 12 85 13 [1,6,10,8,11,0,9,4,0,3,2] [12] [] t179124 = true := by
  decide +kernel
def t179123 : CertTree := (.conflictDup 6 8 8 10)
theorem t179123_ok : checkTreeNode 12 85 13 [1,6,0,8,10,9,11,4,12,3,2] [] [] t179123 = true := by
  decide +kernel
def t179122 : CertTree := (.conflictDup 2 4 5 7)
theorem t179122_ok : checkTreeNode 12 85 13 [1,6,12,8,10,9,11,4,0,3,2] [] [] t179122 = true := by
  decide +kernel
def t179121 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179121_ok : checkTreeNode 12 85 13 [1,6,0,8,10,9,11,4,0,3,2] [12] [] t179121 = true := by
  decide +kernel
def t179120 : CertTree := (.conflictDup 0 3 8 11)
theorem t179120_ok : checkTreeNode 12 85 13 [1,6,10,8,11,9,0,4,12,3,2] [] [] t179120 = true := by
  decide +kernel
def t179119 : CertTree := (.conflictDup 1 3 6 8)
theorem t179119_ok : checkTreeNode 12 85 13 [1,6,10,8,11,9,12,4,0,3,2] [] [] t179119 = true := by
  decide +kernel
def t179118 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179118_ok : checkTreeNode 12 85 13 [1,6,10,8,11,9,0,4,0,3,2] [12] [] t179118 = true := by
  decide +kernel
def t179117 : CertTree := (.conflictDup 3 5 8 11)
theorem t179117_ok : checkTreeNode 12 85 13 [1,6,0,8,9,11,10,4,12,3,2] [] [] t179117 = true := by
  decide +kernel
def t179116 : CertTree := (.conflictDup 2 4 4 6)
theorem t179116_ok : checkTreeNode 12 85 13 [1,6,12,8,9,11,10,4,0,3,2] [] [] t179116 = true := by
  decide +kernel
def t179115 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179115_ok : checkTreeNode 12 85 13 [1,6,0,8,9,11,10,4,0,3,2] [12] [] t179115 = true := by
  decide +kernel
def t179114 : CertTree := (.conflictDup 6 8 8 11)
theorem t179114_ok : checkTreeNode 12 85 13 [1,6,0,8,9,10,12,4,11,3,2] [] [] t179114 = true := by
  decide +kernel
def t179113 : CertTree := (.conflictDup 2 4 7 11)
theorem t179113_ok : checkTreeNode 12 85 13 [1,6,12,8,9,10,0,4,11,3,2] [] [] t179113 = true := by
  decide +kernel
def t179112 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t179112_ok : checkTreeNode 12 85 13 [1,6,0,8,9,10,0,4,11,3,2] [12] [] t179112 = true := by
  decide +kernel
def t179111 : CertTree := (.conflictDup 3 5 8 11)
theorem t179111_ok : checkTreeNode 12 85 13 [1,6,0,8,9,10,11,4,12,3,2] [] [] t179111 = true := by
  decide +kernel
def t179110 : CertTree := (.conflictDup 0 3 4 6)
theorem t179110_ok : checkTreeNode 12 85 13 [1,6,12,8,9,10,11,4,0,3,2] [] [] t179110 = true := by
  decide +kernel
def t179109 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179109_ok : checkTreeNode 12 85 13 [1,6,0,8,9,10,11,4,0,3,2] [12] [] t179109 = true := by
  decide +kernel
def t179108 : CertTree := (.conflictDup 2 4 8 11)
theorem t179108_ok : checkTreeNode 12 85 13 [1,6,9,8,0,11,10,4,12,3,2] [] [] t179108 = true := by
  decide +kernel
def t179107 : CertTree := (.conflictDup 1 4 4 6)
theorem t179107_ok : checkTreeNode 12 85 13 [1,6,9,8,12,11,10,4,0,3,2] [] [] t179107 = true := by
  decide +kernel
def t179106 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t179106_ok : checkTreeNode 12 85 13 [1,6,9,8,0,11,10,4,0,3,2] [12] [] t179106 = true := by
  decide +kernel
def t179105 : CertTree := (.conflictDup 2 4 8 11)
theorem t179105_ok : checkTreeNode 12 85 13 [1,6,9,8,11,0,10,4,12,3,2] [] [] t179105 = true := by
  decide +kernel
def t179104 : CertTree := (.conflictDup 1 4 4 6)
theorem t179104_ok : checkTreeNode 12 85 13 [1,6,9,8,11,12,10,4,0,3,2] [] [] t179104 = true := by
  decide +kernel
def t179103 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179103_ok : checkTreeNode 12 85 13 [1,6,9,8,11,0,10,4,0,3,2] [12] [] t179103 = true := by
  decide +kernel
def t179102 : CertTree := (.conflictDup 2 4 8 11)
theorem t179102_ok : checkTreeNode 12 85 13 [1,6,9,8,11,10,0,4,12,3,2] [] [] t179102 = true := by
  decide +kernel
def t179101 : CertTree := (.conflictDup 0 3 6 8)
theorem t179101_ok : checkTreeNode 12 85 13 [1,6,9,8,11,10,12,4,0,3,2] [] [] t179101 = true := by
  decide +kernel
def t179100 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179100_ok : checkTreeNode 12 85 13 [1,6,9,8,11,10,0,4,0,3,2] [12] [] t179100 = true := by
  decide +kernel
def t179099 : CertTree := (.conflictDup 2 4 8 11)
theorem t179099_ok : checkTreeNode 12 85 13 [1,6,9,8,10,11,0,4,12,3,2] [] [] t179099 = true := by
  decide +kernel
def t179098 : CertTree := (.conflictDup 0 3 6 8)
theorem t179098_ok : checkTreeNode 12 85 13 [1,6,9,8,10,11,12,4,0,3,2] [] [] t179098 = true := by
  decide +kernel
def t179097 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179097_ok : checkTreeNode 12 85 13 [1,6,9,8,10,11,0,4,0,3,2] [12] [] t179097 = true := by
  decide +kernel
def t146625 : CertTree := (.conflictDup 4 6 7 10)
theorem t146625_ok : checkTreeNode 12 85 12 [1,6,0,0,10,8,9,4,11,3,2] [] [] t146625 = true := by
  decide +kernel
def t146624 : CertTree := (.conflictDup 3 5 5 8)
theorem t146624_ok : checkTreeNode 12 85 12 [1,6,0,11,10,8,9,4,0,3,2] [] [] t146624 = true := by
  decide +kernel
def t146623 : CertTree := (.conflictDup 1 3 5 7)
theorem t146623_ok : checkTreeNode 12 85 12 [1,6,11,0,10,8,9,4,0,3,2] [] [] t146623 = true := by
  decide +kernel
def t146622 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t146622_ok : checkTreeNode 12 85 12 [1,6,0,0,10,8,9,4,0,3,2] [11] [] t146622 = true := by
  decide +kernel
def t146621 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t146621_ok : checkTreeNode 12 85 12 [1,6,0,10,0,8,9,4,11,3,2] [] [] t146621 = true := by
  decide +kernel
def t146620 : CertTree := (.conflictDup 3 5 5 8)
theorem t146620_ok : checkTreeNode 12 85 12 [1,6,0,10,11,8,9,4,0,3,2] [] [] t146620 = true := by
  decide +kernel
def t146619 : CertTree := (.conflictDup 2 4 5 8)
theorem t146619_ok : checkTreeNode 12 85 12 [1,6,11,10,0,8,9,4,0,3,2] [] [] t146619 = true := by
  decide +kernel
def t146618 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t146618_ok : checkTreeNode 12 85 12 [1,6,0,10,0,8,9,4,0,3,2] [11] [] t146618 = true := by
  decide +kernel
def t146617 : CertTree := (.conflictDup 6 8 8 10)
theorem t146617_ok : checkTreeNode 12 85 12 [1,6,0,0,9,8,10,4,11,3,2] [] [] t146617 = true := by
  decide +kernel
def t146616 : CertTree := (.branch false t179172 [(2,t179173),(8,t179174)])
theorem t146616_ok : checkTreeNode 12 85 12 [1,6,0,11,9,8,10,4,0,3,2] [] [] t146616 = true := by
  dsimp only [t146616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179172_ok,t179173_ok,t179174_ok]
  decide +kernel
def t146615 : CertTree := (.conflictDup 0 3 5 7)
theorem t146615_ok : checkTreeNode 12 85 12 [1,6,11,0,9,8,10,4,0,3,2] [] [] t146615 = true := by
  decide +kernel
def t146614 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t146614_ok : checkTreeNode 12 85 12 [1,6,0,0,9,8,10,4,0,3,2] [11] [] t146614 = true := by
  decide +kernel
def t146613 : CertTree := (.branch false t179169 [(2,t179170),(6,t179171)])
theorem t146613_ok : checkTreeNode 12 85 12 [1,6,0,10,9,8,0,4,11,3,2] [] [] t146613 = true := by
  dsimp only [t146613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179169_ok,t179170_ok,t179171_ok]
  decide +kernel
def t146612 : CertTree := (.conflictDup 3 5 5 7)
theorem t146612_ok : checkTreeNode 12 85 12 [1,6,0,10,9,8,11,4,0,3,2] [] [] t146612 = true := by
  decide +kernel
def t146611 : CertTree := (.conflictDup 1 3 4 6)
theorem t146611_ok : checkTreeNode 12 85 12 [1,6,11,10,9,8,0,4,0,3,2] [] [] t146611 = true := by
  decide +kernel
def t146610 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146610_ok : checkTreeNode 12 85 12 [1,6,0,10,9,8,0,4,0,3,2] [11] [] t146610 = true := by
  decide +kernel
def t146609 : CertTree := (.conflictDup 6 8 8 10)
theorem t146609_ok : checkTreeNode 12 85 12 [1,6,0,9,0,8,10,4,11,3,2] [] [] t146609 = true := by
  decide +kernel
def t146608 : CertTree := (.branch false t179166 [(2,t179167),(8,t179168)])
theorem t146608_ok : checkTreeNode 12 85 12 [1,6,0,9,11,8,10,4,0,3,2] [] [] t146608 = true := by
  dsimp only [t146608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179166_ok,t179167_ok,t179168_ok]
  decide +kernel
def t146607 : CertTree := (.conflictDup 0 3 5 7)
theorem t146607_ok : checkTreeNode 12 85 12 [1,6,11,9,0,8,10,4,0,3,2] [] [] t146607 = true := by
  decide +kernel
def t146606 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t146606_ok : checkTreeNode 12 85 12 [1,6,0,9,0,8,10,4,0,3,2] [11] [] t146606 = true := by
  decide +kernel
def t146605 : CertTree := (.conflictDup 4 6 7 10)
theorem t146605_ok : checkTreeNode 12 85 12 [1,6,0,9,10,8,0,4,11,3,2] [] [] t146605 = true := by
  decide +kernel
def t146604 : CertTree := (.conflictDup 3 5 5 7)
theorem t146604_ok : checkTreeNode 12 85 12 [1,6,0,9,10,8,11,4,0,3,2] [] [] t146604 = true := by
  decide +kernel
def t146603 : CertTree := (.conflictDup 0 3 4 6)
theorem t146603_ok : checkTreeNode 12 85 12 [1,6,11,9,10,8,0,4,0,3,2] [] [] t146603 = true := by
  decide +kernel
def t146602 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146602_ok : checkTreeNode 12 85 12 [1,6,0,9,10,8,0,4,0,3,2] [11] [] t146602 = true := by
  decide +kernel
def t146601 : CertTree := (.conflictDup 1 3 8 11)
theorem t146601_ok : checkTreeNode 12 85 12 [1,6,10,9,0,8,0,4,11,3,2] [] [] t146601 = true := by
  decide +kernel
def t146600 : CertTree := (.conflictDup 2 4 5 7)
theorem t146600_ok : checkTreeNode 12 85 12 [1,6,10,9,0,8,11,4,0,3,2] [] [] t146600 = true := by
  decide +kernel
def t146599 : CertTree := (.conflictDup 2 4 4 6)
theorem t146599_ok : checkTreeNode 12 85 12 [1,6,10,9,11,8,0,4,0,3,2] [] [] t146599 = true := by
  decide +kernel
def t146598 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146598_ok : checkTreeNode 12 85 12 [1,6,10,9,0,8,0,4,0,3,2] [11] [] t146598 = true := by
  decide +kernel
def t146597 : CertTree := (.conflictDup 0 3 8 11)
theorem t146597_ok : checkTreeNode 12 85 12 [1,6,9,0,0,8,10,4,11,3,2] [] [] t146597 = true := by
  decide +kernel
def t146596 : CertTree := (.branch false t179163 [(3,t179164),(8,t179165)])
theorem t146596_ok : checkTreeNode 12 85 12 [1,6,9,0,11,8,10,4,0,3,2] [] [] t146596 = true := by
  dsimp only [t146596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179163_ok,t179164_ok,t179165_ok]
  decide +kernel
def t146595 : CertTree := (.branch false t179160 [(4,t179161),(8,t179162)])
theorem t146595_ok : checkTreeNode 12 85 12 [1,6,9,11,0,8,10,4,0,3,2] [] [] t146595 = true := by
  dsimp only [t146595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179160_ok,t179161_ok,t179162_ok]
  decide +kernel
def t146594 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t146594_ok : checkTreeNode 12 85 12 [1,6,9,0,0,8,10,4,0,3,2] [11] [] t146594 = true := by
  decide +kernel
def t146593 : CertTree := (.conflictDup 0 3 8 11)
theorem t146593_ok : checkTreeNode 12 85 12 [1,6,9,0,10,8,0,4,11,3,2] [] [] t146593 = true := by
  decide +kernel
def t146592 : CertTree := (.conflictDup 1 3 6 8)
theorem t146592_ok : checkTreeNode 12 85 12 [1,6,9,0,10,8,11,4,0,3,2] [] [] t146592 = true := by
  decide +kernel
def t146591 : CertTree := (.branch false t179157 [(6,t179158),(8,t179159)])
theorem t146591_ok : checkTreeNode 12 85 12 [1,6,9,11,10,8,0,4,0,3,2] [] [] t146591 = true := by
  dsimp only [t146591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179157_ok,t179158_ok,t179159_ok]
  decide +kernel
def t146590 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t146590_ok : checkTreeNode 12 85 12 [1,6,9,0,10,8,0,4,0,3,2] [11] [] t146590 = true := by
  decide +kernel
def t146589 : CertTree := (.conflictDup 0 3 8 11)
theorem t146589_ok : checkTreeNode 12 85 12 [1,6,9,10,0,8,0,4,11,3,2] [] [] t146589 = true := by
  decide +kernel
def t146588 : CertTree := (.conflictDup 1 3 6 8)
theorem t146588_ok : checkTreeNode 12 85 12 [1,6,9,10,0,8,11,4,0,3,2] [] [] t146588 = true := by
  decide +kernel
def t146587 : CertTree := (.conflictDup 2 4 4 6)
theorem t146587_ok : checkTreeNode 12 85 12 [1,6,9,10,11,8,0,4,0,3,2] [] [] t146587 = true := by
  decide +kernel
def t146586 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146586_ok : checkTreeNode 12 85 12 [1,6,9,10,0,8,0,4,0,3,2] [11] [] t146586 = true := by
  decide +kernel
def t146585 : CertTree := (.conflictDup 4 6 7 10)
theorem t146585_ok : checkTreeNode 12 85 12 [1,6,0,0,8,10,9,4,11,3,2] [] [] t146585 = true := by
  decide +kernel
def t146584 : CertTree := (.conflictDup 3 5 5 7)
theorem t146584_ok : checkTreeNode 12 85 12 [1,6,0,11,8,10,9,4,0,3,2] [] [] t146584 = true := by
  decide +kernel
def t146583 : CertTree := (.conflictDup 0 3 4 6)
theorem t146583_ok : checkTreeNode 12 85 12 [1,6,11,0,8,10,9,4,0,3,2] [] [] t146583 = true := by
  decide +kernel
def t146582 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t146582_ok : checkTreeNode 12 85 12 [1,6,0,0,8,10,9,4,0,3,2] [11] [] t146582 = true := by
  decide +kernel
def t146581 : CertTree := (.conflictDup 3 5 7 10)
theorem t146581_ok : checkTreeNode 12 85 12 [1,6,0,10,8,0,9,4,11,3,2] [] [] t146581 = true := by
  decide +kernel
def t146580 : CertTree := (.branch false t179154 [(2,t179155),(8,t179156)])
theorem t146580_ok : checkTreeNode 12 85 12 [1,6,0,10,8,11,9,4,0,3,2] [] [] t146580 = true := by
  dsimp only [t146580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179154_ok,t179155_ok,t179156_ok]
  decide +kernel
def t146579 : CertTree := (.conflictDup 0 3 3 5)
theorem t146579_ok : checkTreeNode 12 85 12 [1,6,11,10,8,0,9,4,0,3,2] [] [] t146579 = true := by
  decide +kernel
def t146578 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146578_ok : checkTreeNode 12 85 12 [1,6,0,10,8,0,9,4,0,3,2] [11] [] t146578 = true := by
  decide +kernel
def t146577 : CertTree := (.conflictDup 1 3 8 11)
theorem t146577_ok : checkTreeNode 12 85 12 [1,6,10,0,8,0,9,4,11,3,2] [] [] t146577 = true := by
  decide +kernel
def t146576 : CertTree := (.branch false t179151 [(3,t179152),(8,t179153)])
theorem t146576_ok : checkTreeNode 12 85 12 [1,6,10,0,8,11,9,4,0,3,2] [] [] t146576 = true := by
  dsimp only [t146576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179151_ok,t179152_ok,t179153_ok]
  decide +kernel
def t146575 : CertTree := (.branch false t179148 [(5,t179149),(8,t179150)])
theorem t146575_ok : checkTreeNode 12 85 12 [1,6,10,11,8,0,9,4,0,3,2] [] [] t146575 = true := by
  dsimp only [t146575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179148_ok,t179149_ok,t179150_ok]
  decide +kernel
def t146574 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t146574_ok : checkTreeNode 12 85 12 [1,6,10,0,8,0,9,4,0,3,2] [11] [] t146574 = true := by
  decide +kernel
def t146573 : CertTree := (.conflictDup 6 8 8 10)
theorem t146573_ok : checkTreeNode 12 85 12 [1,6,0,0,8,9,10,4,11,3,2] [] [] t146573 = true := by
  decide +kernel
def t146572 : CertTree := (.conflictDup 3 5 5 7)
theorem t146572_ok : checkTreeNode 12 85 12 [1,6,0,11,8,9,10,4,0,3,2] [] [] t146572 = true := by
  decide +kernel
def t146571 : CertTree := (.conflictDup 1 3 4 6)
theorem t146571_ok : checkTreeNode 12 85 12 [1,6,11,0,8,9,10,4,0,3,2] [] [] t146571 = true := by
  decide +kernel
def t146570 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t146570_ok : checkTreeNode 12 85 12 [1,6,0,0,8,9,10,4,0,3,2] [11] [] t146570 = true := by
  decide +kernel
def t146569 : CertTree := (.conflictDup 3 5 7 10)
theorem t146569_ok : checkTreeNode 12 85 12 [1,6,0,10,8,9,0,4,11,3,2] [] [] t146569 = true := by
  decide +kernel
def t146568 : CertTree := (.branch false t179145 [(2,t179146),(8,t179147)])
theorem t146568_ok : checkTreeNode 12 85 12 [1,6,0,10,8,9,11,4,0,3,2] [] [] t146568 = true := by
  dsimp only [t146568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179145_ok,t179146_ok,t179147_ok]
  decide +kernel
def t146567 : CertTree := (.conflictDup 1 3 4 6)
theorem t146567_ok : checkTreeNode 12 85 12 [1,6,11,10,8,9,0,4,0,3,2] [] [] t146567 = true := by
  decide +kernel
def t146566 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146566_ok : checkTreeNode 12 85 12 [1,6,0,10,8,9,0,4,0,3,2] [11] [] t146566 = true := by
  decide +kernel
def t146565 : CertTree := (.conflictDup 6 8 8 10)
theorem t146565_ok : checkTreeNode 12 85 12 [1,6,0,9,8,0,10,4,11,3,2] [] [] t146565 = true := by
  decide +kernel
def t146564 : CertTree := (.branch false t179142 [(2,t179143),(8,t179144)])
theorem t146564_ok : checkTreeNode 12 85 12 [1,6,0,9,8,11,10,4,0,3,2] [] [] t146564 = true := by
  dsimp only [t146564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179142_ok,t179143_ok,t179144_ok]
  decide +kernel
def t146563 : CertTree := (.conflictDup 1 3 3 5)
theorem t146563_ok : checkTreeNode 12 85 12 [1,6,11,9,8,0,10,4,0,3,2] [] [] t146563 = true := by
  decide +kernel
def t146562 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146562_ok : checkTreeNode 12 85 12 [1,6,0,9,8,0,10,4,0,3,2] [11] [] t146562 = true := by
  decide +kernel
def t146561 : CertTree := (.conflictDup 4 6 7 10)
theorem t146561_ok : checkTreeNode 12 85 12 [1,6,0,9,8,10,0,4,11,3,2] [] [] t146561 = true := by
  decide +kernel
def t146560 : CertTree := (.branch false t179139 [(2,t179140),(8,t179141)])
theorem t146560_ok : checkTreeNode 12 85 12 [1,6,0,9,8,10,11,4,0,3,2] [] [] t146560 = true := by
  dsimp only [t146560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179139_ok,t179140_ok,t179141_ok]
  decide +kernel
def t146559 : CertTree := (.conflictDup 0 3 4 6)
theorem t146559_ok : checkTreeNode 12 85 12 [1,6,11,9,8,10,0,4,0,3,2] [] [] t146559 = true := by
  decide +kernel
def t146558 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146558_ok : checkTreeNode 12 85 12 [1,6,0,9,8,10,0,4,0,3,2] [11] [] t146558 = true := by
  decide +kernel
def t146557 : CertTree := (.conflictDup 0 3 8 11)
theorem t146557_ok : checkTreeNode 12 85 12 [1,6,9,0,8,0,10,4,11,3,2] [] [] t146557 = true := by
  decide +kernel
def t146556 : CertTree := (.branch false t179136 [(3,t179137),(8,t179138)])
theorem t146556_ok : checkTreeNode 12 85 12 [1,6,9,0,8,11,10,4,0,3,2] [] [] t146556 = true := by
  dsimp only [t146556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179136_ok,t179137_ok,t179138_ok]
  decide +kernel
def t146555 : CertTree := (.branch false t179133 [(5,t179134),(8,t179135)])
theorem t146555_ok : checkTreeNode 12 85 12 [1,6,9,11,8,0,10,4,0,3,2] [] [] t146555 = true := by
  dsimp only [t146555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179133_ok,t179134_ok,t179135_ok]
  decide +kernel
def t146554 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t146554_ok : checkTreeNode 12 85 12 [1,6,9,0,8,0,10,4,0,3,2] [11] [] t146554 = true := by
  decide +kernel
def t146553 : CertTree := (.conflictDup 0 3 8 11)
theorem t146553_ok : checkTreeNode 12 85 12 [1,6,9,0,8,10,0,4,11,3,2] [] [] t146553 = true := by
  decide +kernel
def t146552 : CertTree := (.conflictDup 1 3 6 8)
theorem t146552_ok : checkTreeNode 12 85 12 [1,6,9,0,8,10,11,4,0,3,2] [] [] t146552 = true := by
  decide +kernel
def t146551 : CertTree := (.branch false t179130 [(6,t179131),(8,t179132)])
theorem t146551_ok : checkTreeNode 12 85 12 [1,6,9,11,8,10,0,4,0,3,2] [] [] t146551 = true := by
  dsimp only [t146551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179130_ok,t179131_ok,t179132_ok]
  decide +kernel
def t146550 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t146550_ok : checkTreeNode 12 85 12 [1,6,9,0,8,10,0,4,0,3,2] [11] [] t146550 = true := by
  decide +kernel
def t146549 : CertTree := (.conflictDup 0 3 8 11)
theorem t146549_ok : checkTreeNode 12 85 12 [1,6,9,10,8,0,0,4,11,3,2] [] [] t146549 = true := by
  decide +kernel
def t146548 : CertTree := (.conflictDup 1 3 6 8)
theorem t146548_ok : checkTreeNode 12 85 12 [1,6,9,10,8,0,11,4,0,3,2] [] [] t146548 = true := by
  decide +kernel
def t146547 : CertTree := (.conflictDup 2 4 4 6)
theorem t146547_ok : checkTreeNode 12 85 12 [1,6,9,10,8,11,0,4,0,3,2] [] [] t146547 = true := by
  decide +kernel
def t146546 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t146546_ok : checkTreeNode 12 85 12 [1,6,9,10,8,0,0,4,0,3,2] [11] [] t146546 = true := by
  decide +kernel
def t146545 : CertTree := (.dual 10000 [(526,p 0x2239482c418820c2),(1053,p 0x1e294824418820c2)] [])
theorem t146545_ok : checkTreeNode 12 85 12 [1,6,0,8,0,10,9,4,11,3,2] [] [] t146545 = true := by
  decide +kernel
def t146544 : CertTree := (.conflictDup 3 5 5 7)
theorem t146544_ok : checkTreeNode 12 85 12 [1,6,0,8,11,10,9,4,0,3,2] [] [] t146544 = true := by
  decide +kernel
def t146543 : CertTree := (.conflictDup 2 4 5 7)
theorem t146543_ok : checkTreeNode 12 85 12 [1,6,11,8,0,10,9,4,0,3,2] [] [] t146543 = true := by
  decide +kernel
def t146542 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t146542_ok : checkTreeNode 12 85 12 [1,6,0,8,0,10,9,4,0,3,2] [11] [] t146542 = true := by
  decide +kernel
def t146541 : CertTree := (.conflictDup 3 5 7 10)
theorem t146541_ok : checkTreeNode 12 85 12 [1,6,0,8,10,0,9,4,11,3,2] [] [] t146541 = true := by
  decide +kernel
def t146540 : CertTree := (.branch false t179127 [(2,t179128),(8,t179129)])
theorem t146540_ok : checkTreeNode 12 85 12 [1,6,0,8,10,11,9,4,0,3,2] [] [] t146540 = true := by
  dsimp only [t146540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179127_ok,t179128_ok,t179129_ok]
  decide +kernel
def t146539 : CertTree := (.conflictDup 0 3 3 5)
theorem t146539_ok : checkTreeNode 12 85 12 [1,6,11,8,10,0,9,4,0,3,2] [] [] t146539 = true := by
  decide +kernel
def t146538 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146538_ok : checkTreeNode 12 85 12 [1,6,0,8,10,0,9,4,0,3,2] [11] [] t146538 = true := by
  decide +kernel
def t146537 : CertTree := (.conflictDup 1 3 8 11)
theorem t146537_ok : checkTreeNode 12 85 12 [1,6,10,8,0,0,9,4,11,3,2] [] [] t146537 = true := by
  decide +kernel
def t146536 : CertTree := (.conflictDup 1 4 5 8)
theorem t146536_ok : checkTreeNode 12 85 12 [1,6,10,8,0,11,9,4,0,3,2] [] [] t146536 = true := by
  decide +kernel
def t146535 : CertTree := (.branch false t179124 [(5,t179125),(8,t179126)])
theorem t146535_ok : checkTreeNode 12 85 12 [1,6,10,8,11,0,9,4,0,3,2] [] [] t146535 = true := by
  dsimp only [t146535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179124_ok,t179125_ok,t179126_ok]
  decide +kernel
def t146534 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t146534_ok : checkTreeNode 12 85 12 [1,6,10,8,0,0,9,4,0,3,2] [11] [] t146534 = true := by
  decide +kernel
def t146533 : CertTree := (.conflictDup 6 8 8 10)
theorem t146533_ok : checkTreeNode 12 85 12 [1,6,0,8,0,9,10,4,11,3,2] [] [] t146533 = true := by
  decide +kernel
def t146532 : CertTree := (.conflictDup 3 5 5 7)
theorem t146532_ok : checkTreeNode 12 85 12 [1,6,0,8,11,9,10,4,0,3,2] [] [] t146532 = true := by
  decide +kernel
def t146531 : CertTree := (.conflictDup 2 4 5 7)
theorem t146531_ok : checkTreeNode 12 85 12 [1,6,11,8,0,9,10,4,0,3,2] [] [] t146531 = true := by
  decide +kernel
def t146530 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t146530_ok : checkTreeNode 12 85 12 [1,6,0,8,0,9,10,4,0,3,2] [11] [] t146530 = true := by
  decide +kernel
def t146529 : CertTree := (.conflictDup 3 5 7 10)
theorem t146529_ok : checkTreeNode 12 85 12 [1,6,0,8,10,9,0,4,11,3,2] [] [] t146529 = true := by
  decide +kernel
def t146528 : CertTree := (.branch false t179121 [(2,t179122),(8,t179123)])
theorem t146528_ok : checkTreeNode 12 85 12 [1,6,0,8,10,9,11,4,0,3,2] [] [] t146528 = true := by
  dsimp only [t146528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179121_ok,t179122_ok,t179123_ok]
  decide +kernel
def t146527 : CertTree := (.conflictDup 2 4 4 6)
theorem t146527_ok : checkTreeNode 12 85 12 [1,6,11,8,10,9,0,4,0,3,2] [] [] t146527 = true := by
  decide +kernel
def t146526 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146526_ok : checkTreeNode 12 85 12 [1,6,0,8,10,9,0,4,0,3,2] [11] [] t146526 = true := by
  decide +kernel
def t146525 : CertTree := (.conflictDup 1 3 8 11)
theorem t146525_ok : checkTreeNode 12 85 12 [1,6,10,8,0,9,0,4,11,3,2] [] [] t146525 = true := by
  decide +kernel
def t146524 : CertTree := (.conflictDup 1 4 5 8)
theorem t146524_ok : checkTreeNode 12 85 12 [1,6,10,8,0,9,11,4,0,3,2] [] [] t146524 = true := by
  decide +kernel
def t146523 : CertTree := (.branch false t179118 [(6,t179119),(8,t179120)])
theorem t146523_ok : checkTreeNode 12 85 12 [1,6,10,8,11,9,0,4,0,3,2] [] [] t146523 = true := by
  dsimp only [t146523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179118_ok,t179119_ok,t179120_ok]
  decide +kernel
def t146522 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146522_ok : checkTreeNode 12 85 12 [1,6,10,8,0,9,0,4,0,3,2] [11] [] t146522 = true := by
  decide +kernel
def t146521 : CertTree := (.conflictDup 6 8 8 10)
theorem t146521_ok : checkTreeNode 12 85 12 [1,6,0,8,9,0,10,4,11,3,2] [] [] t146521 = true := by
  decide +kernel
def t146520 : CertTree := (.branch false t179115 [(2,t179116),(8,t179117)])
theorem t146520_ok : checkTreeNode 12 85 12 [1,6,0,8,9,11,10,4,0,3,2] [] [] t146520 = true := by
  dsimp only [t146520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179115_ok,t179116_ok,t179117_ok]
  decide +kernel
def t146519 : CertTree := (.conflictDup 1 3 3 5)
theorem t146519_ok : checkTreeNode 12 85 12 [1,6,11,8,9,0,10,4,0,3,2] [] [] t146519 = true := by
  decide +kernel
def t146518 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146518_ok : checkTreeNode 12 85 12 [1,6,0,8,9,0,10,4,0,3,2] [11] [] t146518 = true := by
  decide +kernel
def t146517 : CertTree := (.branch false t179112 [(2,t179113),(6,t179114)])
theorem t146517_ok : checkTreeNode 12 85 12 [1,6,0,8,9,10,0,4,11,3,2] [] [] t146517 = true := by
  dsimp only [t146517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179112_ok,t179113_ok,t179114_ok]
  decide +kernel
def t146516 : CertTree := (.branch false t179109 [(2,t179110),(8,t179111)])
theorem t146516_ok : checkTreeNode 12 85 12 [1,6,0,8,9,10,11,4,0,3,2] [] [] t146516 = true := by
  dsimp only [t146516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179109_ok,t179110_ok,t179111_ok]
  decide +kernel
def t146515 : CertTree := (.conflictDup 2 4 4 6)
theorem t146515_ok : checkTreeNode 12 85 12 [1,6,11,8,9,10,0,4,0,3,2] [] [] t146515 = true := by
  decide +kernel
def t146514 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146514_ok : checkTreeNode 12 85 12 [1,6,0,8,9,10,0,4,0,3,2] [11] [] t146514 = true := by
  decide +kernel
def t146513 : CertTree := (.conflictDup 0 3 8 11)
theorem t146513_ok : checkTreeNode 12 85 12 [1,6,9,8,0,0,10,4,11,3,2] [] [] t146513 = true := by
  decide +kernel
def t146512 : CertTree := (.branch false t179106 [(4,t179107),(8,t179108)])
theorem t146512_ok : checkTreeNode 12 85 12 [1,6,9,8,0,11,10,4,0,3,2] [] [] t146512 = true := by
  dsimp only [t146512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179106_ok,t179107_ok,t179108_ok]
  decide +kernel
def t146511 : CertTree := (.branch false t179103 [(5,t179104),(8,t179105)])
theorem t146511_ok : checkTreeNode 12 85 12 [1,6,9,8,11,0,10,4,0,3,2] [] [] t146511 = true := by
  dsimp only [t146511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179103_ok,t179104_ok,t179105_ok]
  decide +kernel
def t146510 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t146510_ok : checkTreeNode 12 85 12 [1,6,9,8,0,0,10,4,0,3,2] [11] [] t146510 = true := by
  decide +kernel
def t146509 : CertTree := (.conflictDup 0 3 8 11)
theorem t146509_ok : checkTreeNode 12 85 12 [1,6,9,8,0,10,0,4,11,3,2] [] [] t146509 = true := by
  decide +kernel
def t146508 : CertTree := (.conflictDup 1 3 6 8)
theorem t146508_ok : checkTreeNode 12 85 12 [1,6,9,8,0,10,11,4,0,3,2] [] [] t146508 = true := by
  decide +kernel
def t146507 : CertTree := (.branch false t179100 [(6,t179101),(8,t179102)])
theorem t146507_ok : checkTreeNode 12 85 12 [1,6,9,8,11,10,0,4,0,3,2] [] [] t146507 = true := by
  dsimp only [t146507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179100_ok,t179101_ok,t179102_ok]
  decide +kernel
def t146506 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146506_ok : checkTreeNode 12 85 12 [1,6,9,8,0,10,0,4,0,3,2] [11] [] t146506 = true := by
  decide +kernel
def t146505 : CertTree := (.conflictDup 0 3 8 11)
theorem t146505_ok : checkTreeNode 12 85 12 [1,6,9,8,10,0,0,4,11,3,2] [] [] t146505 = true := by
  decide +kernel
def t146504 : CertTree := (.conflictDup 1 3 6 8)
theorem t146504_ok : checkTreeNode 12 85 12 [1,6,9,8,10,0,11,4,0,3,2] [] [] t146504 = true := by
  decide +kernel
def t146503 : CertTree := (.branch false t179097 [(6,t179098),(8,t179099)])
theorem t146503_ok : checkTreeNode 12 85 12 [1,6,9,8,10,11,0,4,0,3,2] [] [] t146503 = true := by
  dsimp only [t146503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179097_ok,t179098_ok,t179099_ok]
  decide +kernel
def t146502 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t146502_ok : checkTreeNode 12 85 12 [1,6,9,8,10,0,0,4,0,3,2] [11] [] t146502 = true := by
  decide +kernel
def t106788 : CertTree := (.conflictDup 6 8 8 10)
theorem t106788_ok : checkTreeNode 12 85 11 [1,6,0,0,0,8,9,4,10,3,2] [] [] t106788 = true := by
  decide +kernel
def t106787 : CertTree := (.branch false t146622 [(2,t146623),(3,t146624),(8,t146625)])
theorem t106787_ok : checkTreeNode 12 85 11 [1,6,0,0,10,8,9,4,0,3,2] [] [] t106787 = true := by
  dsimp only [t106787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146622_ok,t146623_ok,t146624_ok,t146625_ok]
  decide +kernel
def t106786 : CertTree := (.branch false t146618 [(2,t146619),(4,t146620),(8,t146621)])
theorem t106786_ok : checkTreeNode 12 85 11 [1,6,0,10,0,8,9,4,0,3,2] [] [] t106786 = true := by
  dsimp only [t106786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146618_ok,t146619_ok,t146620_ok,t146621_ok]
  decide +kernel
def t106785 : CertTree := (.conflictDup 0 3 5 7)
theorem t106785_ok : checkTreeNode 12 85 11 [1,6,10,0,0,8,9,4,0,3,2] [] [] t106785 = true := by
  decide +kernel
def t106784 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t106784_ok : checkTreeNode 12 85 11 [1,6,0,0,0,8,9,4,0,3,2] [10] [] t106784 = true := by
  decide +kernel
def t106783 : CertTree := (.conflictDup 4 6 7 10)
theorem t106783_ok : checkTreeNode 12 85 11 [1,6,0,0,9,8,0,4,10,3,2] [] [] t106783 = true := by
  decide +kernel
def t106782 : CertTree := (.branch false t146614 [(2,t146615),(3,t146616),(8,t146617)])
theorem t106782_ok : checkTreeNode 12 85 11 [1,6,0,0,9,8,10,4,0,3,2] [] [] t106782 = true := by
  dsimp only [t106782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146614_ok,t146615_ok,t146616_ok,t146617_ok]
  decide +kernel
def t106781 : CertTree := (.branch false t146610 [(2,t146611),(6,t146612),(8,t146613)])
theorem t106781_ok : checkTreeNode 12 85 11 [1,6,0,10,9,8,0,4,0,3,2] [] [] t106781 = true := by
  dsimp only [t106781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146610_ok,t146611_ok,t146612_ok,t146613_ok]
  decide +kernel
def t106780 : CertTree := (.conflictDup 0 3 4 6)
theorem t106780_ok : checkTreeNode 12 85 11 [1,6,10,0,9,8,0,4,0,3,2] [] [] t106780 = true := by
  decide +kernel
def t106779 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t106779_ok : checkTreeNode 12 85 11 [1,6,0,0,9,8,0,4,0,3,2] [10] [] t106779 = true := by
  decide +kernel
def t106778 : CertTree := (.dual 3 [(1,p 0x111ce61a29481c318818c2)] [])
theorem t106778_ok : checkTreeNode 12 85 11 [1,6,0,9,0,8,0,4,10,3,2] [] [] t106778 = true := by
  decide +kernel
def t106777 : CertTree := (.branch false t146606 [(2,t146607),(4,t146608),(8,t146609)])
theorem t106777_ok : checkTreeNode 12 85 11 [1,6,0,9,0,8,10,4,0,3,2] [] [] t106777 = true := by
  dsimp only [t106777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146606_ok,t146607_ok,t146608_ok,t146609_ok]
  decide +kernel
def t106776 : CertTree := (.branch false t146602 [(2,t146603),(6,t146604),(8,t146605)])
theorem t106776_ok : checkTreeNode 12 85 11 [1,6,0,9,10,8,0,4,0,3,2] [] [] t106776 = true := by
  dsimp only [t106776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146602_ok,t146603_ok,t146604_ok,t146605_ok]
  decide +kernel
def t106775 : CertTree := (.branch false t146598 [(4,t146599),(6,t146600),(8,t146601)])
theorem t106775_ok : checkTreeNode 12 85 11 [1,6,10,9,0,8,0,4,0,3,2] [] [] t106775 = true := by
  dsimp only [t106775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146598_ok,t146599_ok,t146600_ok,t146601_ok]
  decide +kernel
def t106774 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106774_ok : checkTreeNode 12 85 11 [1,6,0,9,0,8,0,4,0,3,2] [10] [] t106774 = true := by
  decide +kernel
def t106773 : CertTree := (.conflictDup 1 3 8 11)
theorem t106773_ok : checkTreeNode 12 85 11 [1,6,9,0,0,8,0,4,10,3,2] [] [] t106773 = true := by
  decide +kernel
def t106772 : CertTree := (.branch false t146594 [(3,t146595),(4,t146596),(8,t146597)])
theorem t106772_ok : checkTreeNode 12 85 11 [1,6,9,0,0,8,10,4,0,3,2] [] [] t106772 = true := by
  dsimp only [t106772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146594_ok,t146595_ok,t146596_ok,t146597_ok]
  decide +kernel
def t106771 : CertTree := (.branch false t146590 [(3,t146591),(6,t146592),(8,t146593)])
theorem t106771_ok : checkTreeNode 12 85 11 [1,6,9,0,10,8,0,4,0,3,2] [] [] t106771 = true := by
  dsimp only [t106771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146590_ok,t146591_ok,t146592_ok,t146593_ok]
  decide +kernel
def t106770 : CertTree := (.branch false t146586 [(4,t146587),(6,t146588),(8,t146589)])
theorem t106770_ok : checkTreeNode 12 85 11 [1,6,9,10,0,8,0,4,0,3,2] [] [] t106770 = true := by
  dsimp only [t106770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146586_ok,t146587_ok,t146588_ok,t146589_ok]
  decide +kernel
def t106769 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t106769_ok : checkTreeNode 12 85 11 [1,6,9,0,0,8,0,4,0,3,2] [10] [] t106769 = true := by
  decide +kernel
def t106768 : CertTree := (.conflictDup 6 8 8 10)
theorem t106768_ok : checkTreeNode 12 85 11 [1,6,0,0,8,0,9,4,10,3,2] [] [] t106768 = true := by
  decide +kernel
def t106767 : CertTree := (.branch false t146582 [(2,t146583),(3,t146584),(8,t146585)])
theorem t106767_ok : checkTreeNode 12 85 11 [1,6,0,0,8,10,9,4,0,3,2] [] [] t106767 = true := by
  dsimp only [t106767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146582_ok,t146583_ok,t146584_ok,t146585_ok]
  decide +kernel
def t106766 : CertTree := (.branch false t146578 [(2,t146579),(5,t146580),(8,t146581)])
theorem t106766_ok : checkTreeNode 12 85 11 [1,6,0,10,8,0,9,4,0,3,2] [] [] t106766 = true := by
  dsimp only [t106766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146578_ok,t146579_ok,t146580_ok,t146581_ok]
  decide +kernel
def t106765 : CertTree := (.branch false t146574 [(3,t146575),(5,t146576),(8,t146577)])
theorem t106765_ok : checkTreeNode 12 85 11 [1,6,10,0,8,0,9,4,0,3,2] [] [] t106765 = true := by
  dsimp only [t106765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146574_ok,t146575_ok,t146576_ok,t146577_ok]
  decide +kernel
def t106764 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t106764_ok : checkTreeNode 12 85 11 [1,6,0,0,8,0,9,4,0,3,2] [10] [] t106764 = true := by
  decide +kernel
def t106763 : CertTree := (.conflictDup 4 6 7 10)
theorem t106763_ok : checkTreeNode 12 85 11 [1,6,0,0,8,9,0,4,10,3,2] [] [] t106763 = true := by
  decide +kernel
def t106762 : CertTree := (.branch false t146570 [(2,t146571),(3,t146572),(8,t146573)])
theorem t106762_ok : checkTreeNode 12 85 11 [1,6,0,0,8,9,10,4,0,3,2] [] [] t106762 = true := by
  dsimp only [t106762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146570_ok,t146571_ok,t146572_ok,t146573_ok]
  decide +kernel
def t106761 : CertTree := (.branch false t146566 [(2,t146567),(6,t146568),(8,t146569)])
theorem t106761_ok : checkTreeNode 12 85 11 [1,6,0,10,8,9,0,4,0,3,2] [] [] t106761 = true := by
  dsimp only [t106761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146566_ok,t146567_ok,t146568_ok,t146569_ok]
  decide +kernel
def t106760 : CertTree := (.conflictDup 0 3 4 6)
theorem t106760_ok : checkTreeNode 12 85 11 [1,6,10,0,8,9,0,4,0,3,2] [] [] t106760 = true := by
  decide +kernel
def t106759 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t106759_ok : checkTreeNode 12 85 11 [1,6,0,0,8,9,0,4,0,3,2] [10] [] t106759 = true := by
  decide +kernel
def t106758 : CertTree := (.conflictDup 3 5 7 10)
theorem t106758_ok : checkTreeNode 12 85 11 [1,6,0,9,8,0,0,4,10,3,2] [] [] t106758 = true := by
  decide +kernel
def t106757 : CertTree := (.branch false t146562 [(2,t146563),(5,t146564),(8,t146565)])
theorem t106757_ok : checkTreeNode 12 85 11 [1,6,0,9,8,0,10,4,0,3,2] [] [] t106757 = true := by
  dsimp only [t106757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146562_ok,t146563_ok,t146564_ok,t146565_ok]
  decide +kernel
def t106756 : CertTree := (.branch false t146558 [(2,t146559),(6,t146560),(8,t146561)])
theorem t106756_ok : checkTreeNode 12 85 11 [1,6,0,9,8,10,0,4,0,3,2] [] [] t106756 = true := by
  dsimp only [t106756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146558_ok,t146559_ok,t146560_ok,t146561_ok]
  decide +kernel
def t106755 : CertTree := (.conflictDup 0 3 3 5)
theorem t106755_ok : checkTreeNode 12 85 11 [1,6,10,9,8,0,0,4,0,3,2] [] [] t106755 = true := by
  decide +kernel
def t106754 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t106754_ok : checkTreeNode 12 85 11 [1,6,0,9,8,0,0,4,0,3,2] [10] [] t106754 = true := by
  decide +kernel
def t106753 : CertTree := (.conflictDup 1 3 8 11)
theorem t106753_ok : checkTreeNode 12 85 11 [1,6,9,0,8,0,0,4,10,3,2] [] [] t106753 = true := by
  decide +kernel
def t106752 : CertTree := (.branch false t146554 [(3,t146555),(5,t146556),(8,t146557)])
theorem t106752_ok : checkTreeNode 12 85 11 [1,6,9,0,8,0,10,4,0,3,2] [] [] t106752 = true := by
  dsimp only [t106752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146554_ok,t146555_ok,t146556_ok,t146557_ok]
  decide +kernel
def t106751 : CertTree := (.branch false t146550 [(3,t146551),(6,t146552),(8,t146553)])
theorem t106751_ok : checkTreeNode 12 85 11 [1,6,9,0,8,10,0,4,0,3,2] [] [] t106751 = true := by
  dsimp only [t106751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146550_ok,t146551_ok,t146552_ok,t146553_ok]
  decide +kernel
def t106750 : CertTree := (.branch false t146546 [(5,t146547),(6,t146548),(8,t146549)])
theorem t106750_ok : checkTreeNode 12 85 11 [1,6,9,10,8,0,0,4,0,3,2] [] [] t106750 = true := by
  dsimp only [t106750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146546_ok,t146547_ok,t146548_ok,t146549_ok]
  decide +kernel
def t106749 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t106749_ok : checkTreeNode 12 85 11 [1,6,9,0,8,0,0,4,0,3,2] [10] [] t106749 = true := by
  decide +kernel
def t106748 : CertTree := (.conflictDup 6 8 8 10)
theorem t106748_ok : checkTreeNode 12 85 11 [1,6,0,8,0,0,9,4,10,3,2] [] [] t106748 = true := by
  decide +kernel
def t106747 : CertTree := (.branch false t146542 [(2,t146543),(4,t146544),(8,t146545)])
theorem t106747_ok : checkTreeNode 12 85 11 [1,6,0,8,0,10,9,4,0,3,2] [] [] t106747 = true := by
  dsimp only [t106747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146542_ok,t146543_ok,t146544_ok,t146545_ok]
  decide +kernel
def t106746 : CertTree := (.branch false t146538 [(2,t146539),(5,t146540),(8,t146541)])
theorem t106746_ok : checkTreeNode 12 85 11 [1,6,0,8,10,0,9,4,0,3,2] [] [] t106746 = true := by
  dsimp only [t106746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146538_ok,t146539_ok,t146540_ok,t146541_ok]
  decide +kernel
def t106745 : CertTree := (.branch false t146534 [(4,t146535),(5,t146536),(8,t146537)])
theorem t106745_ok : checkTreeNode 12 85 11 [1,6,10,8,0,0,9,4,0,3,2] [] [] t106745 = true := by
  dsimp only [t106745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146534_ok,t146535_ok,t146536_ok,t146537_ok]
  decide +kernel
def t106744 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106744_ok : checkTreeNode 12 85 11 [1,6,0,8,0,0,9,4,0,3,2] [10] [] t106744 = true := by
  decide +kernel
def t106743 : CertTree := (.dual 3 [(1,p 0x111ce61a29481c318818c2)] [])
theorem t106743_ok : checkTreeNode 12 85 11 [1,6,0,8,0,9,0,4,10,3,2] [] [] t106743 = true := by
  decide +kernel
def t106742 : CertTree := (.branch false t146530 [(2,t146531),(4,t146532),(8,t146533)])
theorem t106742_ok : checkTreeNode 12 85 11 [1,6,0,8,0,9,10,4,0,3,2] [] [] t106742 = true := by
  dsimp only [t106742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146530_ok,t146531_ok,t146532_ok,t146533_ok]
  decide +kernel
def t106741 : CertTree := (.branch false t146526 [(2,t146527),(6,t146528),(8,t146529)])
theorem t106741_ok : checkTreeNode 12 85 11 [1,6,0,8,10,9,0,4,0,3,2] [] [] t106741 = true := by
  dsimp only [t106741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146526_ok,t146527_ok,t146528_ok,t146529_ok]
  decide +kernel
def t106740 : CertTree := (.branch false t146522 [(4,t146523),(6,t146524),(8,t146525)])
theorem t106740_ok : checkTreeNode 12 85 11 [1,6,10,8,0,9,0,4,0,3,2] [] [] t106740 = true := by
  dsimp only [t106740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146522_ok,t146523_ok,t146524_ok,t146525_ok]
  decide +kernel
def t106739 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106739_ok : checkTreeNode 12 85 11 [1,6,0,8,0,9,0,4,0,3,2] [10] [] t106739 = true := by
  decide +kernel
def t106738 : CertTree := (.conflictDup 3 5 7 10)
theorem t106738_ok : checkTreeNode 12 85 11 [1,6,0,8,9,0,0,4,10,3,2] [] [] t106738 = true := by
  decide +kernel
def t106737 : CertTree := (.branch false t146518 [(2,t146519),(5,t146520),(8,t146521)])
theorem t106737_ok : checkTreeNode 12 85 11 [1,6,0,8,9,0,10,4,0,3,2] [] [] t106737 = true := by
  dsimp only [t106737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146518_ok,t146519_ok,t146520_ok,t146521_ok]
  decide +kernel
def t106736 : CertTree := (.branch false t146514 [(2,t146515),(6,t146516),(8,t146517)])
theorem t106736_ok : checkTreeNode 12 85 11 [1,6,0,8,9,10,0,4,0,3,2] [] [] t106736 = true := by
  dsimp only [t106736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146514_ok,t146515_ok,t146516_ok,t146517_ok]
  decide +kernel
def t106735 : CertTree := (.conflictDup 0 3 3 5)
theorem t106735_ok : checkTreeNode 12 85 11 [1,6,10,8,9,0,0,4,0,3,2] [] [] t106735 = true := by
  decide +kernel
def t106734 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t106734_ok : checkTreeNode 12 85 11 [1,6,0,8,9,0,0,4,0,3,2] [10] [] t106734 = true := by
  decide +kernel
def t106733 : CertTree := (.conflictDup 1 3 8 11)
theorem t106733_ok : checkTreeNode 12 85 11 [1,6,9,8,0,0,0,4,10,3,2] [] [] t106733 = true := by
  decide +kernel
def t106732 : CertTree := (.branch false t146510 [(4,t146511),(5,t146512),(8,t146513)])
theorem t106732_ok : checkTreeNode 12 85 11 [1,6,9,8,0,0,10,4,0,3,2] [] [] t106732 = true := by
  dsimp only [t106732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146510_ok,t146511_ok,t146512_ok,t146513_ok]
  decide +kernel
def t106731 : CertTree := (.branch false t146506 [(4,t146507),(6,t146508),(8,t146509)])
theorem t106731_ok : checkTreeNode 12 85 11 [1,6,9,8,0,10,0,4,0,3,2] [] [] t106731 = true := by
  dsimp only [t106731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146506_ok,t146507_ok,t146508_ok,t146509_ok]
  decide +kernel
def t106730 : CertTree := (.branch false t146502 [(5,t146503),(6,t146504),(8,t146505)])
theorem t106730_ok : checkTreeNode 12 85 11 [1,6,9,8,10,0,0,4,0,3,2] [] [] t106730 = true := by
  dsimp only [t106730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146502_ok,t146503_ok,t146504_ok,t146505_ok]
  decide +kernel
def t106729 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t106729_ok : checkTreeNode 12 85 11 [1,6,9,8,0,0,0,4,0,3,2] [10] [] t106729 = true := by
  decide +kernel
def t68750 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t68750_ok : checkTreeNode 12 85 10 [1,6,0,0,0,8,0,4,9,3,2] [] [] t68750 = true := by
  decide +kernel
def t68749 : CertTree := (.branch false t106784 [(2,t106785),(3,t106786),(4,t106787),(8,t106788)])
theorem t68749_ok : checkTreeNode 12 85 10 [1,6,0,0,0,8,9,4,0,3,2] [] [] t68749 = true := by
  dsimp only [t68749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106784_ok,t106785_ok,t106786_ok,t106787_ok,t106788_ok]
  decide +kernel
def t68748 : CertTree := (.branch false t106779 [(2,t106780),(3,t106781),(6,t106782),(8,t106783)])
theorem t68748_ok : checkTreeNode 12 85 10 [1,6,0,0,9,8,0,4,0,3,2] [] [] t68748 = true := by
  dsimp only [t68748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106779_ok,t106780_ok,t106781_ok,t106782_ok,t106783_ok]
  decide +kernel
def t68747 : CertTree := (.branch false t106774 [(2,t106775),(4,t106776),(6,t106777),(8,t106778)])
theorem t68747_ok : checkTreeNode 12 85 10 [1,6,0,9,0,8,0,4,0,3,2] [] [] t68747 = true := by
  dsimp only [t68747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106774_ok,t106775_ok,t106776_ok,t106777_ok,t106778_ok]
  decide +kernel
def t68746 : CertTree := (.branch false t106769 [(3,t106770),(4,t106771),(6,t106772),(8,t106773)])
theorem t68746_ok : checkTreeNode 12 85 10 [1,6,9,0,0,8,0,4,0,3,2] [] [] t68746 = true := by
  dsimp only [t68746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106769_ok,t106770_ok,t106771_ok,t106772_ok,t106773_ok]
  decide +kernel
def t68745 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t68745_ok : checkTreeNode 12 85 10 [1,6,0,0,0,8,0,4,0,3,2] [9] [] t68745 = true := by
  decide +kernel
def t68744 : CertTree := (.dual 10 [(1,p 0x2678c628b2c318818c2),(1,p 0x2268c628b1c318818c2),(2,p 0x44d18c51618c6)] [])
theorem t68744_ok : checkTreeNode 12 85 10 [1,6,0,0,8,0,0,4,9,3,2] [] [] t68744 = true := by
  decide +kernel
def t68743 : CertTree := (.branch false t106764 [(2,t106765),(3,t106766),(5,t106767),(8,t106768)])
theorem t68743_ok : checkTreeNode 12 85 10 [1,6,0,0,8,0,9,4,0,3,2] [] [] t68743 = true := by
  dsimp only [t68743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106764_ok,t106765_ok,t106766_ok,t106767_ok,t106768_ok]
  decide +kernel
def t68742 : CertTree := (.branch false t106759 [(2,t106760),(3,t106761),(6,t106762),(8,t106763)])
theorem t68742_ok : checkTreeNode 12 85 10 [1,6,0,0,8,9,0,4,0,3,2] [] [] t68742 = true := by
  dsimp only [t68742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106759_ok,t106760_ok,t106761_ok,t106762_ok,t106763_ok]
  decide +kernel
def t68741 : CertTree := (.branch false t106754 [(2,t106755),(5,t106756),(6,t106757),(8,t106758)])
theorem t68741_ok : checkTreeNode 12 85 10 [1,6,0,9,8,0,0,4,0,3,2] [] [] t68741 = true := by
  dsimp only [t68741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106754_ok,t106755_ok,t106756_ok,t106757_ok,t106758_ok]
  decide +kernel
def t68740 : CertTree := (.branch false t106749 [(3,t106750),(5,t106751),(6,t106752),(8,t106753)])
theorem t68740_ok : checkTreeNode 12 85 10 [1,6,9,0,8,0,0,4,0,3,2] [] [] t68740 = true := by
  dsimp only [t68740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106749_ok,t106750_ok,t106751_ok,t106752_ok,t106753_ok]
  decide +kernel
def t68739 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t68739_ok : checkTreeNode 12 85 10 [1,6,0,0,8,0,0,4,0,3,2] [9] [] t68739 = true := by
  decide +kernel
def t68738 : CertTree := (.dual 9999 [(526,p 0x2e89a31482c418820c2),(1053,p 0x2269a294824318818c2),(2105,p 0x44d2c529018c6)] [])
theorem t68738_ok : checkTreeNode 12 85 10 [1,6,0,8,0,0,0,4,9,3,2] [] [] t68738 = true := by
  decide +kernel
def t68737 : CertTree := (.branch false t106744 [(2,t106745),(4,t106746),(5,t106747),(8,t106748)])
theorem t68737_ok : checkTreeNode 12 85 10 [1,6,0,8,0,0,9,4,0,3,2] [] [] t68737 = true := by
  dsimp only [t68737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106744_ok,t106745_ok,t106746_ok,t106747_ok,t106748_ok]
  decide +kernel
def t68736 : CertTree := (.branch false t106739 [(2,t106740),(4,t106741),(6,t106742),(8,t106743)])
theorem t68736_ok : checkTreeNode 12 85 10 [1,6,0,8,0,9,0,4,0,3,2] [] [] t68736 = true := by
  dsimp only [t68736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106739_ok,t106740_ok,t106741_ok,t106742_ok,t106743_ok]
  decide +kernel
def t68735 : CertTree := (.branch false t106734 [(2,t106735),(5,t106736),(6,t106737),(8,t106738)])
theorem t68735_ok : checkTreeNode 12 85 10 [1,6,0,8,9,0,0,4,0,3,2] [] [] t68735 = true := by
  dsimp only [t68735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106734_ok,t106735_ok,t106736_ok,t106737_ok,t106738_ok]
  decide +kernel
def t68734 : CertTree := (.branch false t106729 [(4,t106730),(5,t106731),(6,t106732),(8,t106733)])
theorem t68734_ok : checkTreeNode 12 85 10 [1,6,9,8,0,0,0,4,0,3,2] [] [] t68734 = true := by
  dsimp only [t68734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106729_ok,t106730_ok,t106731_ok,t106732_ok,t106733_ok]
  decide +kernel
def t68733 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t68733_ok : checkTreeNode 12 85 10 [1,6,0,8,0,0,0,4,0,3,2] [9] [] t68733 = true := by
  decide +kernel
def t36854 : CertTree := (.branch false t68745 [(2,t68746),(3,t68747),(4,t68748),(6,t68749),(8,t68750)])
theorem t36854_ok : checkTreeNode 12 85 9 [1,6,0,0,0,8,0,4,0,3,2] [] [] t36854 = true := by
  dsimp only [t36854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68745_ok,t68746_ok,t68747_ok,t68748_ok,t68749_ok,t68750_ok]
  decide +kernel
def t36853 : CertTree := (.branch false t68739 [(2,t68740),(3,t68741),(5,t68742),(6,t68743),(8,t68744)])
theorem t36853_ok : checkTreeNode 12 85 9 [1,6,0,0,8,0,0,4,0,3,2] [] [] t36853 = true := by
  dsimp only [t36853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68739_ok,t68740_ok,t68741_ok,t68742_ok,t68743_ok,t68744_ok]
  decide +kernel
def t36852 : CertTree := (.branch false t68733 [(2,t68734),(4,t68735),(5,t68736),(6,t68737),(8,t68738)])
theorem t36852_ok : checkTreeNode 12 85 9 [1,6,0,8,0,0,0,4,0,3,2] [] [] t36852 = true := by
  dsimp only [t36852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68733_ok,t68734_ok,t68735_ok,t68736_ok,t68737_ok,t68738_ok]
  decide +kernel
end Pure12L85
