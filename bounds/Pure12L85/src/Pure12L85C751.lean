import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211214 : CertTree := (.conflictDup 4 8 8 11)
theorem t211214_ok : checkTreeNode 12 85 20 [1,2,12,11,7,9,8,5,19,6,4] [] [] t211214 = true := by
  decide +kernel
def t211213 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211213_ok : checkTreeNode 12 85 20 [1,2,12,11,7,9,8,5,0,6,4] [19] [] t211213 = true := by
  decide +kernel
def t211128 : CertTree := (.branch false t211213 [(8,t211214)])
theorem t211128_ok : checkTreeNode 12 85 19 [1,2,12,11,7,9,8,5,0,6,4] [] [] t211128 = true := by
  dsimp only [t211128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211213_ok,t211214_ok]
  decide +kernel
def t210931 : CertTree := (.advance 3 5 t211128)
theorem t210931_ok : checkTreeNode 12 85 18 [1,2,12,11,7,9,8,5,0,6,4] [] [] t210931 = true := by
  dsimp only [t210931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211128_ok]
  decide +kernel
def t210225 : CertTree := (.advance 5 7 t210931)
theorem t210225_ok : checkTreeNode 12 85 17 [1,2,12,11,7,9,8,5,0,6,4] [] [] t210225 = true := by
  dsimp only [t210225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210931_ok]
  decide +kernel
def t208205 : CertTree := (.advance 4 6 t210225)
theorem t208205_ok : checkTreeNode 12 85 16 [1,2,12,11,7,9,8,5,0,6,4] [] [] t208205 = true := by
  dsimp only [t208205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210225_ok]
  decide +kernel
def t201811 : CertTree := (.advance 0 3 t208205)
theorem t201811_ok : checkTreeNode 12 85 15 [1,2,12,11,7,9,8,5,0,6,4] [] [] t201811 = true := by
  dsimp only [t201811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208205_ok]
  decide +kernel
def t187108 : CertTree := (.advance 1 3 t201811)
theorem t187108_ok : checkTreeNode 12 85 14 [1,2,12,11,7,9,8,5,0,6,4] [] [] t187108 = true := by
  dsimp only [t187108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201811_ok]
  decide +kernel
def t159201 : CertTree := (.conflictDup 3 6 6 9)
theorem t159201_ok : checkTreeNode 12 85 13 [1,2,0,11,8,7,9,5,12,6,4] [] [] t159201 = true := by
  decide +kernel
def t159200 : CertTree := (.conflictDup 1 3 6 8)
theorem t159200_ok : checkTreeNode 12 85 13 [1,2,12,11,8,7,9,5,0,6,4] [] [] t159200 = true := by
  decide +kernel
def t159199 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159199_ok : checkTreeNode 12 85 13 [1,2,0,11,8,7,9,5,0,6,4] [12] [] t159199 = true := by
  decide +kernel
def t159198 : CertTree := (.conflictDup 5 7 8 10)
theorem t159198_ok : checkTreeNode 12 85 13 [1,2,0,9,8,7,11,5,12,6,4] [] [] t159198 = true := by
  decide +kernel
def t159197 : CertTree := (.conflictDup 1 4 5 8)
theorem t159197_ok : checkTreeNode 12 85 13 [1,2,12,9,8,7,11,5,0,6,4] [] [] t159197 = true := by
  decide +kernel
def t159196 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159196_ok : checkTreeNode 12 85 13 [1,2,0,9,8,7,11,5,0,6,4] [12] [] t159196 = true := by
  decide +kernel
def t159195 : CertTree := (.conflictDup 4 6 8 10)
theorem t159195_ok : checkTreeNode 12 85 13 [1,2,0,8,11,7,9,5,12,6,4] [] [] t159195 = true := by
  decide +kernel
def t159194 : CertTree := (.conflictDup 1 3 6 8)
theorem t159194_ok : checkTreeNode 12 85 13 [1,2,12,8,11,7,9,5,0,6,4] [] [] t159194 = true := by
  decide +kernel
def t159193 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159193_ok : checkTreeNode 12 85 13 [1,2,0,8,11,7,9,5,0,6,4] [12] [] t159193 = true := by
  decide +kernel
def t159192 : CertTree := (.conflictDup 5 8 8 11)
theorem t159192_ok : checkTreeNode 12 85 13 [1,2,0,11,7,9,8,5,12,6,4] [] [] t159192 = true := by
  decide +kernel
def t159191 : CertTree := (.advance 6 8 t187108)
theorem t159191_ok : checkTreeNode 12 85 13 [1,2,12,11,7,9,8,5,0,6,4] [] [] t159191 = true := by
  dsimp only [t159191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187108_ok]
  decide +kernel
def t159190 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159190_ok : checkTreeNode 12 85 13 [1,2,0,11,7,9,8,5,0,6,4] [12] [] t159190 = true := by
  decide +kernel
def t159189 : CertTree := (.conflictDup 4 6 8 10)
theorem t159189_ok : checkTreeNode 12 85 13 [1,2,0,9,7,11,8,5,12,6,4] [] [] t159189 = true := by
  decide +kernel
def t159188 : CertTree := (.conflictDup 0 4 5 8)
theorem t159188_ok : checkTreeNode 12 85 13 [1,2,12,9,7,11,8,5,0,6,4] [] [] t159188 = true := by
  decide +kernel
def t159187 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159187_ok : checkTreeNode 12 85 13 [1,2,0,9,7,11,8,5,0,6,4] [12] [] t159187 = true := by
  decide +kernel
def t159186 : CertTree := (.conflictDup 5 8 8 11)
theorem t159186_ok : checkTreeNode 12 85 13 [1,2,0,11,7,8,9,5,12,6,4] [] [] t159186 = true := by
  decide +kernel
def t159185 : CertTree := (.conflictDup 1 3 6 8)
theorem t159185_ok : checkTreeNode 12 85 13 [1,2,12,11,7,8,9,5,0,6,4] [] [] t159185 = true := by
  decide +kernel
def t159184 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159184_ok : checkTreeNode 12 85 13 [1,2,0,11,7,8,9,5,0,6,4] [12] [] t159184 = true := by
  decide +kernel
def t159183 : CertTree := (.conflictDup 5 7 8 11)
theorem t159183_ok : checkTreeNode 12 85 13 [1,2,0,8,7,12,9,5,11,6,4] [] [] t159183 = true := by
  decide +kernel
def t159182 : CertTree := (.conflictDup 1 4 7 10)
theorem t159182_ok : checkTreeNode 12 85 13 [1,2,12,8,7,0,9,5,11,6,4] [] [] t159182 = true := by
  decide +kernel
def t159181 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159181_ok : checkTreeNode 12 85 13 [1,2,0,8,7,0,9,5,11,6,4] [12] [] t159181 = true := by
  decide +kernel
def t159180 : CertTree := (.conflictDup 4 6 8 10)
theorem t159180_ok : checkTreeNode 12 85 13 [1,2,0,8,7,11,9,5,12,6,4] [] [] t159180 = true := by
  decide +kernel
def t159179 : CertTree := (.conflictDup 1 3 6 8)
theorem t159179_ok : checkTreeNode 12 85 13 [1,2,12,8,7,11,9,5,0,6,4] [] [] t159179 = true := by
  decide +kernel
def t159178 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159178_ok : checkTreeNode 12 85 13 [1,2,0,8,7,11,9,5,0,6,4] [12] [] t159178 = true := by
  decide +kernel
def t159177 : CertTree := (.conflictDup 5 7 7 11)
theorem t159177_ok : checkTreeNode 12 85 13 [1,2,0,7,9,11,12,5,8,6,4] [] [] t159177 = true := by
  decide +kernel
def t159176 : CertTree := (.conflictDup 1 3 8 10)
theorem t159176_ok : checkTreeNode 12 85 13 [1,2,12,7,9,11,0,5,8,6,4] [] [] t159176 = true := by
  decide +kernel
def t159175 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t159175_ok : checkTreeNode 12 85 13 [1,2,0,7,9,11,0,5,8,6,4] [12] [] t159175 = true := by
  decide +kernel
def t159174 : CertTree := (.conflictDup 5 8 8 11)
theorem t159174_ok : checkTreeNode 12 85 13 [1,2,0,7,11,9,8,5,12,6,4] [] [] t159174 = true := by
  decide +kernel
def t159173 : CertTree := (.conflictDup 0 4 5 8)
theorem t159173_ok : checkTreeNode 12 85 13 [1,2,12,7,11,9,8,5,0,6,4] [] [] t159173 = true := by
  decide +kernel
def t159172 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159172_ok : checkTreeNode 12 85 13 [1,2,0,7,11,9,8,5,0,6,4] [12] [] t159172 = true := by
  decide +kernel
def t159171 : CertTree := (.conflictDup 3 6 7 11)
theorem t159171_ok : checkTreeNode 12 85 13 [1,2,0,7,9,11,8,5,12,6,4] [] [] t159171 = true := by
  decide +kernel
def t159170 : CertTree := (.conflictDup 2 4 5 7)
theorem t159170_ok : checkTreeNode 12 85 13 [1,2,12,7,9,11,8,5,0,6,4] [] [] t159170 = true := by
  decide +kernel
def t159169 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159169_ok : checkTreeNode 12 85 13 [1,2,0,7,9,11,8,5,0,6,4] [12] [] t159169 = true := by
  decide +kernel
def t159168 : CertTree := (.conflictDup 5 8 8 11)
theorem t159168_ok : checkTreeNode 12 85 13 [1,2,0,7,11,8,9,5,12,6,4] [] [] t159168 = true := by
  decide +kernel
def t159167 : CertTree := (.conflictDup 1 3 6 8)
theorem t159167_ok : checkTreeNode 12 85 13 [1,2,12,7,11,8,9,5,0,6,4] [] [] t159167 = true := by
  decide +kernel
def t159166 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159166_ok : checkTreeNode 12 85 13 [1,2,0,7,11,8,9,5,0,6,4] [12] [] t159166 = true := by
  decide +kernel
def t159165 : CertTree := (.conflictDup 5 7 8 11)
theorem t159165_ok : checkTreeNode 12 85 13 [1,2,0,7,8,12,9,5,11,6,4] [] [] t159165 = true := by
  decide +kernel
def t159164 : CertTree := (.conflictDup 1 4 8 11)
theorem t159164_ok : checkTreeNode 12 85 13 [1,2,12,7,8,0,9,5,11,6,4] [] [] t159164 = true := by
  decide +kernel
def t159163 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159163_ok : checkTreeNode 12 85 13 [1,2,0,7,8,0,9,5,11,6,4] [12] [] t159163 = true := by
  decide +kernel
def t159162 : CertTree := (.conflictDup 3 6 6 9)
theorem t159162_ok : checkTreeNode 12 85 13 [1,2,0,7,8,11,9,5,12,6,4] [] [] t159162 = true := by
  decide +kernel
def t159161 : CertTree := (.conflictDup 1 3 6 8)
theorem t159161_ok : checkTreeNode 12 85 13 [1,2,12,7,8,11,9,5,0,6,4] [] [] t159161 = true := by
  decide +kernel
def t159160 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159160_ok : checkTreeNode 12 85 13 [1,2,0,7,8,11,9,5,0,6,4] [12] [] t159160 = true := by
  decide +kernel
def t159159 : CertTree := (.conflictDup 4 6 7 9)
theorem t159159_ok : checkTreeNode 12 85 13 [1,2,0,7,8,9,11,5,12,6,4] [] [] t159159 = true := by
  decide +kernel
def t159158 : CertTree := (.conflictDup 0 3 3 5)
theorem t159158_ok : checkTreeNode 12 85 13 [1,2,12,7,8,9,11,5,0,6,4] [] [] t159158 = true := by
  decide +kernel
def t159157 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159157_ok : checkTreeNode 12 85 13 [1,2,0,7,8,9,11,5,0,6,4] [12] [] t159157 = true := by
  decide +kernel
def t159122 : CertTree := (.conflictDup 6 8 8 11)
theorem t159122_ok : checkTreeNode 12 85 13 [1,2,0,8,11,9,5,12,7,6,4] [] [] t159122 = true := by
  decide +kernel
def t159121 : CertTree := (.conflictDup 1 3 5 7)
theorem t159121_ok : checkTreeNode 12 85 13 [1,2,12,8,11,9,5,0,7,6,4] [] [] t159121 = true := by
  decide +kernel
def t159120 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159120_ok : checkTreeNode 12 85 13 [1,2,0,8,11,9,5,0,7,6,4] [12] [] t159120 = true := by
  decide +kernel
def t120250 : CertTree := (.conflictDup 5 7 8 11)
theorem t120250_ok : checkTreeNode 12 85 12 [1,2,0,9,0,7,11,5,8,6,4] [] [] t120250 = true := by
  decide +kernel
def t120249 : CertTree := (.conflictDup 4 6 8 11)
theorem t120249_ok : checkTreeNode 12 85 12 [1,2,0,9,11,7,0,5,8,6,4] [] [] t120249 = true := by
  decide +kernel
def t120248 : CertTree := (.conflictDup 0 3 8 10)
theorem t120248_ok : checkTreeNode 12 85 12 [1,2,11,9,0,7,0,5,8,6,4] [] [] t120248 = true := by
  decide +kernel
def t120247 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t120247_ok : checkTreeNode 12 85 12 [1,2,0,9,0,7,0,5,8,6,4] [11] [] t120247 = true := by
  decide +kernel
def t120246 : CertTree := (.conflictDup 4 6 7 9)
theorem t120246_ok : checkTreeNode 12 85 12 [1,2,0,0,9,7,8,5,11,6,4] [] [] t120246 = true := by
  decide +kernel
def t120245 : CertTree := (.conflictDup 3 5 5 8)
theorem t120245_ok : checkTreeNode 12 85 12 [1,2,0,11,9,7,8,5,0,6,4] [] [] t120245 = true := by
  decide +kernel
def t120244 : CertTree := (.conflictDup 1 3 6 8)
theorem t120244_ok : checkTreeNode 12 85 12 [1,2,11,0,9,7,8,5,0,6,4] [] [] t120244 = true := by
  decide +kernel
def t120243 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120243_ok : checkTreeNode 12 85 12 [1,2,0,0,9,7,8,5,0,6,4] [11] [] t120243 = true := by
  decide +kernel
def t120242 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t120242_ok : checkTreeNode 12 85 12 [1,2,0,9,0,7,8,5,11,6,4] [] [] t120242 = true := by
  decide +kernel
def t120241 : CertTree := (.conflictDup 3 5 5 8)
theorem t120241_ok : checkTreeNode 12 85 12 [1,2,0,9,11,7,8,5,0,6,4] [] [] t120241 = true := by
  decide +kernel
def t120240 : CertTree := (.conflictDup 1 3 6 8)
theorem t120240_ok : checkTreeNode 12 85 12 [1,2,11,9,0,7,8,5,0,6,4] [] [] t120240 = true := by
  decide +kernel
def t120239 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120239_ok : checkTreeNode 12 85 12 [1,2,0,9,0,7,8,5,0,6,4] [11] [] t120239 = true := by
  decide +kernel
def t120238 : CertTree := (.conflictDup 5 8 8 11)
theorem t120238_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,9,5,11,6,4] [] [] t120238 = true := by
  decide +kernel
def t120237 : CertTree := (.branch false t159199 [(2,t159200),(8,t159201)])
theorem t120237_ok : checkTreeNode 12 85 12 [1,2,0,11,8,7,9,5,0,6,4] [] [] t120237 = true := by
  dsimp only [t120237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159199_ok,t159200_ok,t159201_ok]
  decide +kernel
def t120236 : CertTree := (.conflictDup 0 3 6 8)
theorem t120236_ok : checkTreeNode 12 85 12 [1,2,11,0,8,7,9,5,0,6,4] [] [] t120236 = true := by
  decide +kernel
def t120235 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120235_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,9,5,0,6,4] [11] [] t120235 = true := by
  decide +kernel
def t120234 : CertTree := (.conflictDup 3 5 8 10)
theorem t120234_ok : checkTreeNode 12 85 12 [1,2,0,9,8,7,0,5,11,6,4] [] [] t120234 = true := by
  decide +kernel
def t120233 : CertTree := (.branch false t159196 [(2,t159197),(8,t159198)])
theorem t120233_ok : checkTreeNode 12 85 12 [1,2,0,9,8,7,11,5,0,6,4] [] [] t120233 = true := by
  dsimp only [t120233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159196_ok,t159197_ok,t159198_ok]
  decide +kernel
def t120232 : CertTree := (.dual 13 [(1,p 0x5cb4a0990730839439c8),(1,p 0x2e5a5044839839ca)] [])
theorem t120232_ok : checkTreeNode 12 85 12 [1,2,11,9,8,7,0,5,0,6,4] [] [] t120232 = true := by
  decide +kernel
def t120231 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120231_ok : checkTreeNode 12 85 12 [1,2,0,9,8,7,0,5,0,6,4] [11] [] t120231 = true := by
  decide +kernel
def t120230 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t120230_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,11,5,9,6,4] [] [] t120230 = true := by
  decide +kernel
def t120229 : CertTree := (.conflictDup 3 5 8 11)
theorem t120229_ok : checkTreeNode 12 85 12 [1,2,0,8,11,7,0,5,9,6,4] [] [] t120229 = true := by
  decide +kernel
def t120228 : CertTree := (.conflictDup 2 4 8 11)
theorem t120228_ok : checkTreeNode 12 85 12 [1,2,11,8,0,7,0,5,9,6,4] [] [] t120228 = true := by
  decide +kernel
def t120227 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t120227_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,0,5,9,6,4] [11] [] t120227 = true := by
  decide +kernel
def t120226 : CertTree := (.conflictDup 5 8 8 11)
theorem t120226_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,9,5,11,6,4] [] [] t120226 = true := by
  decide +kernel
def t120225 : CertTree := (.branch false t159193 [(2,t159194),(8,t159195)])
theorem t120225_ok : checkTreeNode 12 85 12 [1,2,0,8,11,7,9,5,0,6,4] [] [] t120225 = true := by
  dsimp only [t120225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159193_ok,t159194_ok,t159195_ok]
  decide +kernel
def t120224 : CertTree := (.conflictDup 0 3 6 8)
theorem t120224_ok : checkTreeNode 12 85 12 [1,2,11,8,0,7,9,5,0,6,4] [] [] t120224 = true := by
  decide +kernel
def t120223 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120223_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,9,5,0,6,4] [11] [] t120223 = true := by
  decide +kernel
def t120222 : CertTree := (.conflictDup 3 5 8 10)
theorem t120222_ok : checkTreeNode 12 85 12 [1,2,0,8,9,7,0,5,11,6,4] [] [] t120222 = true := by
  decide +kernel
def t120221 : CertTree := (.conflictDup 4 6 6 8)
theorem t120221_ok : checkTreeNode 12 85 12 [1,2,0,8,9,7,11,5,0,6,4] [] [] t120221 = true := by
  decide +kernel
def t120220 : CertTree := (.dual 13 [(1,p 0x5cb4a0990730839439c8),(1,p 0x2e5a5044839839ca)] [])
theorem t120220_ok : checkTreeNode 12 85 12 [1,2,11,8,9,7,0,5,0,6,4] [] [] t120220 = true := by
  decide +kernel
def t120219 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120219_ok : checkTreeNode 12 85 12 [1,2,0,8,9,7,0,5,0,6,4] [11] [] t120219 = true := by
  decide +kernel
def t120218 : CertTree := (.conflictDup 3 5 6 8)
theorem t120218_ok : checkTreeNode 12 85 12 [1,2,0,9,7,0,11,5,8,6,4] [] [] t120218 = true := by
  decide +kernel
def t120217 : CertTree := (.conflictDup 4 6 8 11)
theorem t120217_ok : checkTreeNode 12 85 12 [1,2,0,9,7,11,0,5,8,6,4] [] [] t120217 = true := by
  decide +kernel
def t120216 : CertTree := (.conflictDup 0 3 8 10)
theorem t120216_ok : checkTreeNode 12 85 12 [1,2,11,9,7,0,0,5,8,6,4] [] [] t120216 = true := by
  decide +kernel
def t120215 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t120215_ok : checkTreeNode 12 85 12 [1,2,0,9,7,0,0,5,8,6,4] [11] [] t120215 = true := by
  decide +kernel
def t120214 : CertTree := (.conflictDup 5 7 8 10)
theorem t120214_ok : checkTreeNode 12 85 12 [1,2,0,0,7,9,8,5,11,6,4] [] [] t120214 = true := by
  decide +kernel
def t120213 : CertTree := (.branch false t159190 [(2,t159191),(8,t159192)])
theorem t120213_ok : checkTreeNode 12 85 12 [1,2,0,11,7,9,8,5,0,6,4] [] [] t120213 = true := by
  dsimp only [t120213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159190_ok,t159191_ok,t159192_ok]
  decide +kernel
def t120212 : CertTree := (.conflictDup 1 3 6 8)
theorem t120212_ok : checkTreeNode 12 85 12 [1,2,11,0,7,9,8,5,0,6,4] [] [] t120212 = true := by
  decide +kernel
def t120211 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120211_ok : checkTreeNode 12 85 12 [1,2,0,0,7,9,8,5,0,6,4] [11] [] t120211 = true := by
  decide +kernel
def t120210 : CertTree := (.conflictDup 3 5 7 9)
theorem t120210_ok : checkTreeNode 12 85 12 [1,2,0,9,7,0,8,5,11,6,4] [] [] t120210 = true := by
  decide +kernel
def t120209 : CertTree := (.branch false t159187 [(2,t159188),(8,t159189)])
theorem t120209_ok : checkTreeNode 12 85 12 [1,2,0,9,7,11,8,5,0,6,4] [] [] t120209 = true := by
  dsimp only [t120209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159187_ok,t159188_ok,t159189_ok]
  decide +kernel
def t120208 : CertTree := (.conflictDup 1 3 6 8)
theorem t120208_ok : checkTreeNode 12 85 12 [1,2,11,9,7,0,8,5,0,6,4] [] [] t120208 = true := by
  decide +kernel
def t120207 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120207_ok : checkTreeNode 12 85 12 [1,2,0,9,7,0,8,5,0,6,4] [11] [] t120207 = true := by
  decide +kernel
def t120206 : CertTree := (.conflictDup 5 7 8 10)
theorem t120206_ok : checkTreeNode 12 85 12 [1,2,0,0,7,8,9,5,11,6,4] [] [] t120206 = true := by
  decide +kernel
def t120205 : CertTree := (.branch false t159184 [(2,t159185),(8,t159186)])
theorem t120205_ok : checkTreeNode 12 85 12 [1,2,0,11,7,8,9,5,0,6,4] [] [] t120205 = true := by
  dsimp only [t120205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159184_ok,t159185_ok,t159186_ok]
  decide +kernel
def t120204 : CertTree := (.conflictDup 0 3 6 8)
theorem t120204_ok : checkTreeNode 12 85 12 [1,2,11,0,7,8,9,5,0,6,4] [] [] t120204 = true := by
  decide +kernel
def t120203 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120203_ok : checkTreeNode 12 85 12 [1,2,0,0,7,8,9,5,0,6,4] [11] [] t120203 = true := by
  decide +kernel
def t120202 : CertTree := (.conflictDup 3 5 7 9)
theorem t120202_ok : checkTreeNode 12 85 12 [1,2,0,9,7,8,0,5,11,6,4] [] [] t120202 = true := by
  decide +kernel
def t120201 : CertTree := (.conflictDup 3 5 6 8)
theorem t120201_ok : checkTreeNode 12 85 12 [1,2,0,9,7,8,11,5,0,6,4] [] [] t120201 = true := by
  decide +kernel
def t120200 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t120200_ok : checkTreeNode 12 85 12 [1,2,11,9,7,8,0,5,0,6,4] [] [] t120200 = true := by
  decide +kernel
def t120199 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120199_ok : checkTreeNode 12 85 12 [1,2,0,9,7,8,0,5,0,6,4] [11] [] t120199 = true := by
  decide +kernel
def t120198 : CertTree := (.branch false t159181 [(2,t159182),(5,t159183)])
theorem t120198_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,9,5,11,6,4] [] [] t120198 = true := by
  dsimp only [t120198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159181_ok,t159182_ok,t159183_ok]
  decide +kernel
def t120197 : CertTree := (.branch false t159178 [(2,t159179),(8,t159180)])
theorem t120197_ok : checkTreeNode 12 85 12 [1,2,0,8,7,11,9,5,0,6,4] [] [] t120197 = true := by
  dsimp only [t120197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159178_ok,t159179_ok,t159180_ok]
  decide +kernel
def t120196 : CertTree := (.conflictDup 0 3 6 8)
theorem t120196_ok : checkTreeNode 12 85 12 [1,2,11,8,7,0,9,5,0,6,4] [] [] t120196 = true := by
  decide +kernel
def t120195 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120195_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,9,5,0,6,4] [11] [] t120195 = true := by
  decide +kernel
def t120194 : CertTree := (.conflictDup 4 6 7 9)
theorem t120194_ok : checkTreeNode 12 85 12 [1,2,0,8,7,9,0,5,11,6,4] [] [] t120194 = true := by
  decide +kernel
def t120193 : CertTree := (.conflictDup 4 6 6 8)
theorem t120193_ok : checkTreeNode 12 85 12 [1,2,0,8,7,9,11,5,0,6,4] [] [] t120193 = true := by
  decide +kernel
def t120192 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t120192_ok : checkTreeNode 12 85 12 [1,2,11,8,7,9,0,5,0,6,4] [] [] t120192 = true := by
  decide +kernel
def t120191 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120191_ok : checkTreeNode 12 85 12 [1,2,0,8,7,9,0,5,0,6,4] [11] [] t120191 = true := by
  decide +kernel
def t120190 : CertTree := (.conflictDup 3 5 6 8)
theorem t120190_ok : checkTreeNode 12 85 12 [1,2,0,7,9,0,11,5,8,6,4] [] [] t120190 = true := by
  decide +kernel
def t120189 : CertTree := (.branch false t159175 [(2,t159176),(6,t159177)])
theorem t120189_ok : checkTreeNode 12 85 12 [1,2,0,7,9,11,0,5,8,6,4] [] [] t120189 = true := by
  dsimp only [t120189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159175_ok,t159176_ok,t159177_ok]
  decide +kernel
def t120188 : CertTree := (.conflictDup 2 4 8 11)
theorem t120188_ok : checkTreeNode 12 85 12 [1,2,11,7,9,0,0,5,8,6,4] [] [] t120188 = true := by
  decide +kernel
def t120187 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t120187_ok : checkTreeNode 12 85 12 [1,2,0,7,9,0,0,5,8,6,4] [11] [] t120187 = true := by
  decide +kernel
def t120186 : CertTree := (.conflictDup 5 7 8 10)
theorem t120186_ok : checkTreeNode 12 85 12 [1,2,0,7,0,9,8,5,11,6,4] [] [] t120186 = true := by
  decide +kernel
def t120185 : CertTree := (.branch false t159172 [(2,t159173),(8,t159174)])
theorem t120185_ok : checkTreeNode 12 85 12 [1,2,0,7,11,9,8,5,0,6,4] [] [] t120185 = true := by
  dsimp only [t120185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159172_ok,t159173_ok,t159174_ok]
  decide +kernel
def t120184 : CertTree := (.conflictDup 1 3 6 8)
theorem t120184_ok : checkTreeNode 12 85 12 [1,2,11,7,0,9,8,5,0,6,4] [] [] t120184 = true := by
  decide +kernel
def t120183 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120183_ok : checkTreeNode 12 85 12 [1,2,0,7,0,9,8,5,0,6,4] [11] [] t120183 = true := by
  decide +kernel
def t120182 : CertTree := (.conflictDup 3 5 7 9)
theorem t120182_ok : checkTreeNode 12 85 12 [1,2,0,7,9,0,8,5,11,6,4] [] [] t120182 = true := by
  decide +kernel
def t120181 : CertTree := (.branch false t159169 [(2,t159170),(8,t159171)])
theorem t120181_ok : checkTreeNode 12 85 12 [1,2,0,7,9,11,8,5,0,6,4] [] [] t120181 = true := by
  dsimp only [t120181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159169_ok,t159170_ok,t159171_ok]
  decide +kernel
def t120180 : CertTree := (.conflictDup 1 3 6 8)
theorem t120180_ok : checkTreeNode 12 85 12 [1,2,11,7,9,0,8,5,0,6,4] [] [] t120180 = true := by
  decide +kernel
def t120179 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120179_ok : checkTreeNode 12 85 12 [1,2,0,7,9,0,8,5,0,6,4] [11] [] t120179 = true := by
  decide +kernel
def t120178 : CertTree := (.conflictDup 5 7 8 11)
theorem t120178_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,11,5,9,6,4] [] [] t120178 = true := by
  decide +kernel
def t120177 : CertTree := (.conflictDup 4 6 8 11)
theorem t120177_ok : checkTreeNode 12 85 12 [1,2,0,7,11,8,0,5,9,6,4] [] [] t120177 = true := by
  decide +kernel
def t120176 : CertTree := (.conflictDup 1 4 7 10)
theorem t120176_ok : checkTreeNode 12 85 12 [1,2,11,7,0,8,0,5,9,6,4] [] [] t120176 = true := by
  decide +kernel
def t120175 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t120175_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,0,5,9,6,4] [11] [] t120175 = true := by
  decide +kernel
def t120174 : CertTree := (.conflictDup 5 7 8 10)
theorem t120174_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,9,5,11,6,4] [] [] t120174 = true := by
  decide +kernel
def t120173 : CertTree := (.branch false t159166 [(2,t159167),(8,t159168)])
theorem t120173_ok : checkTreeNode 12 85 12 [1,2,0,7,11,8,9,5,0,6,4] [] [] t120173 = true := by
  dsimp only [t120173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159166_ok,t159167_ok,t159168_ok]
  decide +kernel
def t120172 : CertTree := (.conflictDup 0 3 6 8)
theorem t120172_ok : checkTreeNode 12 85 12 [1,2,11,7,0,8,9,5,0,6,4] [] [] t120172 = true := by
  decide +kernel
def t120171 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120171_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,9,5,0,6,4] [11] [] t120171 = true := by
  decide +kernel
def t120170 : CertTree := (.conflictDup 4 6 8 10)
theorem t120170_ok : checkTreeNode 12 85 12 [1,2,0,7,9,8,0,5,11,6,4] [] [] t120170 = true := by
  decide +kernel
def t120169 : CertTree := (.conflictDup 3 5 6 8)
theorem t120169_ok : checkTreeNode 12 85 12 [1,2,0,7,9,8,11,5,0,6,4] [] [] t120169 = true := by
  decide +kernel
def t120168 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t120168_ok : checkTreeNode 12 85 12 [1,2,11,7,9,8,0,5,0,6,4] [] [] t120168 = true := by
  decide +kernel
def t120167 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120167_ok : checkTreeNode 12 85 12 [1,2,0,7,9,8,0,5,0,6,4] [11] [] t120167 = true := by
  decide +kernel
def t120166 : CertTree := (.branch false t159163 [(2,t159164),(5,t159165)])
theorem t120166_ok : checkTreeNode 12 85 12 [1,2,0,7,8,0,9,5,11,6,4] [] [] t120166 = true := by
  dsimp only [t120166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159163_ok,t159164_ok,t159165_ok]
  decide +kernel
def t120165 : CertTree := (.branch false t159160 [(2,t159161),(8,t159162)])
theorem t120165_ok : checkTreeNode 12 85 12 [1,2,0,7,8,11,9,5,0,6,4] [] [] t120165 = true := by
  dsimp only [t120165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159160_ok,t159161_ok,t159162_ok]
  decide +kernel
def t120164 : CertTree := (.conflictDup 0 3 6 8)
theorem t120164_ok : checkTreeNode 12 85 12 [1,2,11,7,8,0,9,5,0,6,4] [] [] t120164 = true := by
  decide +kernel
def t120163 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120163_ok : checkTreeNode 12 85 12 [1,2,0,7,8,0,9,5,0,6,4] [11] [] t120163 = true := by
  decide +kernel
def t120162 : CertTree := (.conflictDup 4 6 8 10)
theorem t120162_ok : checkTreeNode 12 85 12 [1,2,0,7,8,9,0,5,11,6,4] [] [] t120162 = true := by
  decide +kernel
def t120161 : CertTree := (.branch false t159157 [(2,t159158),(8,t159159)])
theorem t120161_ok : checkTreeNode 12 85 12 [1,2,0,7,8,9,11,5,0,6,4] [] [] t120161 = true := by
  dsimp only [t120161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159157_ok,t159158_ok,t159159_ok]
  decide +kernel
def t120160 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t120160_ok : checkTreeNode 12 85 12 [1,2,11,7,8,9,0,5,0,6,4] [] [] t120160 = true := by
  decide +kernel
def t120159 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120159_ok : checkTreeNode 12 85 12 [1,2,0,7,8,9,0,5,0,6,4] [11] [] t120159 = true := by
  decide +kernel
def t120129 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t120129_ok : checkTreeNode 12 85 12 [1,2,0,8,0,9,5,11,7,6,4] [] [] t120129 = true := by
  decide +kernel
def t120128 : CertTree := (.branch false t159120 [(2,t159121),(7,t159122)])
theorem t120128_ok : checkTreeNode 12 85 12 [1,2,0,8,11,9,5,0,7,6,4] [] [] t120128 = true := by
  dsimp only [t120128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159120_ok,t159121_ok,t159122_ok]
  decide +kernel
def t120127 : CertTree := (.conflictDup 1 3 8 10)
theorem t120127_ok : checkTreeNode 12 85 12 [1,2,11,8,0,9,5,0,7,6,4] [] [] t120127 = true := by
  decide +kernel
def t120126 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t120126_ok : checkTreeNode 12 85 12 [1,2,0,8,0,9,5,0,7,6,4] [11] [] t120126 = true := by
  decide +kernel
def t82967 : CertTree := (.branch false t120247 [(2,t120248),(4,t120249),(6,t120250)])
theorem t82967_ok : checkTreeNode 12 85 11 [1,2,0,9,0,7,0,5,8,6,4] [] [] t82967 = true := by
  dsimp only [t82967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120247_ok,t120248_ok,t120249_ok,t120250_ok]
  decide +kernel
def t82966 : CertTree := (.branch false t120243 [(2,t120244),(3,t120245),(8,t120246)])
theorem t82966_ok : checkTreeNode 12 85 11 [1,2,0,0,9,7,8,5,0,6,4] [] [] t82966 = true := by
  dsimp only [t82966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120243_ok,t120244_ok,t120245_ok,t120246_ok]
  decide +kernel
def t82965 : CertTree := (.branch false t120239 [(2,t120240),(4,t120241),(8,t120242)])
theorem t82965_ok : checkTreeNode 12 85 11 [1,2,0,9,0,7,8,5,0,6,4] [] [] t82965 = true := by
  dsimp only [t82965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120239_ok,t120240_ok,t120241_ok,t120242_ok]
  decide +kernel
def t82964 : CertTree := (.branch false t120235 [(2,t120236),(3,t120237),(8,t120238)])
theorem t82964_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,9,5,0,6,4] [] [] t82964 = true := by
  dsimp only [t82964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120235_ok,t120236_ok,t120237_ok,t120238_ok]
  decide +kernel
def t82963 : CertTree := (.branch false t120231 [(2,t120232),(6,t120233),(8,t120234)])
theorem t82963_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,0,5,0,6,4] [] [] t82963 = true := by
  dsimp only [t82963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120231_ok,t120232_ok,t120233_ok,t120234_ok]
  decide +kernel
def t82962 : CertTree := (.branch false t120227 [(2,t120228),(4,t120229),(6,t120230)])
theorem t82962_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,0,5,9,6,4] [] [] t82962 = true := by
  dsimp only [t82962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120227_ok,t120228_ok,t120229_ok,t120230_ok]
  decide +kernel
def t82961 : CertTree := (.branch false t120223 [(2,t120224),(4,t120225),(8,t120226)])
theorem t82961_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,9,5,0,6,4] [] [] t82961 = true := by
  dsimp only [t82961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120223_ok,t120224_ok,t120225_ok,t120226_ok]
  decide +kernel
def t82960 : CertTree := (.branch false t120219 [(2,t120220),(6,t120221),(8,t120222)])
theorem t82960_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,0,5,0,6,4] [] [] t82960 = true := by
  dsimp only [t82960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120219_ok,t120220_ok,t120221_ok,t120222_ok]
  decide +kernel
def t82959 : CertTree := (.branch false t120215 [(2,t120216),(5,t120217),(6,t120218)])
theorem t82959_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,0,5,8,6,4] [] [] t82959 = true := by
  dsimp only [t82959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120215_ok,t120216_ok,t120217_ok,t120218_ok]
  decide +kernel
def t82958 : CertTree := (.branch false t120211 [(2,t120212),(3,t120213),(8,t120214)])
theorem t82958_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,8,5,0,6,4] [] [] t82958 = true := by
  dsimp only [t82958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120211_ok,t120212_ok,t120213_ok,t120214_ok]
  decide +kernel
def t82957 : CertTree := (.branch false t120207 [(2,t120208),(5,t120209),(8,t120210)])
theorem t82957_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,8,5,0,6,4] [] [] t82957 = true := by
  dsimp only [t82957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120207_ok,t120208_ok,t120209_ok,t120210_ok]
  decide +kernel
def t82956 : CertTree := (.branch false t120203 [(2,t120204),(3,t120205),(8,t120206)])
theorem t82956_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,9,5,0,6,4] [] [] t82956 = true := by
  dsimp only [t82956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120203_ok,t120204_ok,t120205_ok,t120206_ok]
  decide +kernel
def t82955 : CertTree := (.branch false t120199 [(2,t120200),(6,t120201),(8,t120202)])
theorem t82955_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,0,5,0,6,4] [] [] t82955 = true := by
  dsimp only [t82955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120199_ok,t120200_ok,t120201_ok,t120202_ok]
  decide +kernel
def t82954 : CertTree := (.branch false t120195 [(2,t120196),(5,t120197),(8,t120198)])
theorem t82954_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,9,5,0,6,4] [] [] t82954 = true := by
  dsimp only [t82954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120195_ok,t120196_ok,t120197_ok,t120198_ok]
  decide +kernel
def t82953 : CertTree := (.branch false t120191 [(2,t120192),(6,t120193),(8,t120194)])
theorem t82953_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,0,5,0,6,4] [] [] t82953 = true := by
  dsimp only [t82953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120191_ok,t120192_ok,t120193_ok,t120194_ok]
  decide +kernel
def t82952 : CertTree := (.branch false t120187 [(2,t120188),(5,t120189),(6,t120190)])
theorem t82952_ok : checkTreeNode 12 85 11 [1,2,0,7,9,0,0,5,8,6,4] [] [] t82952 = true := by
  dsimp only [t82952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120187_ok,t120188_ok,t120189_ok,t120190_ok]
  decide +kernel
def t82951 : CertTree := (.branch false t120183 [(2,t120184),(4,t120185),(8,t120186)])
theorem t82951_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,8,5,0,6,4] [] [] t82951 = true := by
  dsimp only [t82951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120183_ok,t120184_ok,t120185_ok,t120186_ok]
  decide +kernel
def t82950 : CertTree := (.branch false t120179 [(2,t120180),(5,t120181),(8,t120182)])
theorem t82950_ok : checkTreeNode 12 85 11 [1,2,0,7,9,0,8,5,0,6,4] [] [] t82950 = true := by
  dsimp only [t82950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120179_ok,t120180_ok,t120181_ok,t120182_ok]
  decide +kernel
def t82949 : CertTree := (.branch false t120175 [(2,t120176),(4,t120177),(6,t120178)])
theorem t82949_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,0,5,9,6,4] [] [] t82949 = true := by
  dsimp only [t82949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120175_ok,t120176_ok,t120177_ok,t120178_ok]
  decide +kernel
def t82948 : CertTree := (.branch false t120171 [(2,t120172),(4,t120173),(8,t120174)])
theorem t82948_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,9,5,0,6,4] [] [] t82948 = true := by
  dsimp only [t82948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120171_ok,t120172_ok,t120173_ok,t120174_ok]
  decide +kernel
def t82947 : CertTree := (.branch false t120167 [(2,t120168),(6,t120169),(8,t120170)])
theorem t82947_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,0,5,0,6,4] [] [] t82947 = true := by
  dsimp only [t82947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120167_ok,t120168_ok,t120169_ok,t120170_ok]
  decide +kernel
def t82946 : CertTree := (.branch false t120163 [(2,t120164),(5,t120165),(8,t120166)])
theorem t82946_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,9,5,0,6,4] [] [] t82946 = true := by
  dsimp only [t82946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120163_ok,t120164_ok,t120165_ok,t120166_ok]
  decide +kernel
def t82945 : CertTree := (.branch false t120159 [(2,t120160),(6,t120161),(8,t120162)])
theorem t82945_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,0,5,0,6,4] [] [] t82945 = true := by
  dsimp only [t82945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120159_ok,t120160_ok,t120161_ok,t120162_ok]
  decide +kernel
def t82664 : CertTree := (.branch false t120126 [(2,t120127),(4,t120128),(7,t120129)])
theorem t82664_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,5,0,7,6,4] [] [] t82664 = true := by
  dsimp only [t82664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120126_ok,t120127_ok,t120128_ok,t120129_ok]
  decide +kernel
def t47286 : CertTree := (.conflictDup 6 8 8 10)
theorem t47286_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,9,5,8,6,4] [] [] t47286 = true := by
  decide +kernel
def t47285 : CertTree := (.dual 10000 [(3333,p 0x88e730b1c318818c2),(3334,p 0x2108)] [])
theorem t47285_ok : checkTreeNode 12 85 10 [1,2,0,0,9,7,0,5,8,6,4] [] [] t47285 = true := by
  decide +kernel
def t47284 : CertTree := (.advance 9 11 t82967)
theorem t47284_ok : checkTreeNode 12 85 10 [1,2,0,9,0,7,0,5,8,6,4] [] [] t47284 = true := by
  dsimp only [t47284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82967_ok]
  decide +kernel
def t47283 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t47283_ok : checkTreeNode 12 85 10 [1,2,9,0,0,7,0,5,8,6,4] [] [] t47283 = true := by
  decide +kernel
def t47282 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t47282_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,0,5,8,6,4] [9] [] t47282 = true := by
  decide +kernel
def t47281 : CertTree := (.conflictDup 5 7 8 10)
theorem t47281_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,8,5,9,6,4] [] [] t47281 = true := by
  decide +kernel
def t47280 : CertTree := (.advance 9 11 t82966)
theorem t47280_ok : checkTreeNode 12 85 10 [1,2,0,0,9,7,8,5,0,6,4] [] [] t47280 = true := by
  dsimp only [t47280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82966_ok]
  decide +kernel
def t47279 : CertTree := (.advance 9 11 t82965)
theorem t47279_ok : checkTreeNode 12 85 10 [1,2,0,9,0,7,8,5,0,6,4] [] [] t47279 = true := by
  dsimp only [t47279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82965_ok]
  decide +kernel
def t47278 : CertTree := (.dual 10 [(1,p 0x2e5a5025271e48841842082102),(1,p 0x1525281a2108),(5,p 0x162108)] [])
theorem t47278_ok : checkTreeNode 12 85 10 [1,2,9,0,0,7,8,5,0,6,4] [] [] t47278 = true := by
  decide +kernel
def t47277 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t47277_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,8,5,0,6,4] [9] [] t47277 = true := by
  decide +kernel
def t47276 : CertTree := (.conflictDup 4 6 8 10)
theorem t47276_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,0,5,9,6,4] [] [] t47276 = true := by
  decide +kernel
def t47275 : CertTree := (.advance 9 11 t82964)
theorem t47275_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,9,5,0,6,4] [] [] t47275 = true := by
  dsimp only [t47275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82964_ok]
  decide +kernel
def t47274 : CertTree := (.advance 9 11 t82963)
theorem t47274_ok : checkTreeNode 12 85 10 [1,2,0,9,8,7,0,5,0,6,4] [] [] t47274 = true := by
  dsimp only [t47274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82963_ok]
  decide +kernel
def t47273 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t47273_ok : checkTreeNode 12 85 10 [1,2,9,0,8,7,0,5,0,6,4] [] [] t47273 = true := by
  decide +kernel
def t47272 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t47272_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,0,5,0,6,4] [9] [] t47272 = true := by
  decide +kernel
def t47271 : CertTree := (.advance 9 11 t82962)
theorem t47271_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,5,9,6,4] [] [] t47271 = true := by
  dsimp only [t47271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82962_ok]
  decide +kernel
def t47270 : CertTree := (.advance 9 11 t82961)
theorem t47270_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,9,5,0,6,4] [] [] t47270 = true := by
  dsimp only [t47270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82961_ok]
  decide +kernel
def t47269 : CertTree := (.advance 9 11 t82960)
theorem t47269_ok : checkTreeNode 12 85 10 [1,2,0,8,9,7,0,5,0,6,4] [] [] t47269 = true := by
  dsimp only [t47269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82960_ok]
  decide +kernel
def t47268 : CertTree := (.dual 8 [(1,p 0xb92941120e61a3148),(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t47268_ok : checkTreeNode 12 85 10 [1,2,9,8,0,7,0,5,0,6,4] [] [] t47268 = true := by
  decide +kernel
def t47267 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t47267_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,5,0,6,4] [9] [] t47267 = true := by
  decide +kernel
def t47266 : CertTree := (.conflictDup 6 8 8 10)
theorem t47266_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,9,5,8,6,4] [] [] t47266 = true := by
  decide +kernel
def t47265 : CertTree := (.dual 10000 [(3333,p 0x88e730b1c318818c2),(3334,p 0x2108)] [])
theorem t47265_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,0,5,8,6,4] [] [] t47265 = true := by
  decide +kernel
def t47264 : CertTree := (.advance 9 11 t82959)
theorem t47264_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,0,5,8,6,4] [] [] t47264 = true := by
  dsimp only [t47264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82959_ok]
  decide +kernel
def t47263 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t47263_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,0,5,8,6,4] [] [] t47263 = true := by
  decide +kernel
def t47262 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t47262_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,0,5,8,6,4] [9] [] t47262 = true := by
  decide +kernel
def t47261 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t47261_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,8,5,9,6,4] [] [] t47261 = true := by
  decide +kernel
def t47260 : CertTree := (.advance 9 11 t82958)
theorem t47260_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,8,5,0,6,4] [] [] t47260 = true := by
  dsimp only [t47260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82958_ok]
  decide +kernel
def t47259 : CertTree := (.advance 9 11 t82957)
theorem t47259_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,8,5,0,6,4] [] [] t47259 = true := by
  dsimp only [t47259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82957_ok]
  decide +kernel
def t47258 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t47258_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,8,5,0,6,4] [] [] t47258 = true := by
  decide +kernel
def t47257 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t47257_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,8,5,0,6,4] [9] [] t47257 = true := by
  decide +kernel
def t47256 : CertTree := (.conflictDup 4 6 8 10)
theorem t47256_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,0,5,9,6,4] [] [] t47256 = true := by
  decide +kernel
def t47255 : CertTree := (.advance 9 11 t82956)
theorem t47255_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,9,5,0,6,4] [] [] t47255 = true := by
  dsimp only [t47255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82956_ok]
  decide +kernel
def t47254 : CertTree := (.advance 9 11 t82955)
theorem t47254_ok : checkTreeNode 12 85 10 [1,2,0,9,7,8,0,5,0,6,4] [] [] t47254 = true := by
  dsimp only [t47254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82955_ok]
  decide +kernel
def t47253 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t47253_ok : checkTreeNode 12 85 10 [1,2,9,0,7,8,0,5,0,6,4] [] [] t47253 = true := by
  decide +kernel
def t47252 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t47252_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,0,5,0,6,4] [9] [] t47252 = true := by
  decide +kernel
def t47251 : CertTree := (.conflictDup 3 5 8 10)
theorem t47251_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,0,5,9,6,4] [] [] t47251 = true := by
  decide +kernel
def t47250 : CertTree := (.advance 9 11 t82954)
theorem t47250_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,9,5,0,6,4] [] [] t47250 = true := by
  dsimp only [t47250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82954_ok]
  decide +kernel
def t47249 : CertTree := (.advance 9 11 t82953)
theorem t47249_ok : checkTreeNode 12 85 10 [1,2,0,8,7,9,0,5,0,6,4] [] [] t47249 = true := by
  dsimp only [t47249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82953_ok]
  decide +kernel
def t47248 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t47248_ok : checkTreeNode 12 85 10 [1,2,9,8,7,0,0,5,0,6,4] [] [] t47248 = true := by
  decide +kernel
def t47247 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t47247_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,0,5,0,6,4] [9] [] t47247 = true := by
  decide +kernel
def t47246 : CertTree := (.conflictDup 6 8 8 10)
theorem t47246_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,9,5,8,6,4] [] [] t47246 = true := by
  decide +kernel
def t47245 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a),(1667,p 0x294a)] [])
theorem t47245_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,0,5,8,6,4] [] [] t47245 = true := by
  decide +kernel
def t47244 : CertTree := (.advance 9 11 t82952)
theorem t47244_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,0,5,8,6,4] [] [] t47244 = true := by
  dsimp only [t47244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82952_ok]
  decide +kernel
def t47243 : CertTree := (.conflictDup 1 4 8 11)
theorem t47243_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,0,5,8,6,4] [] [] t47243 = true := by
  decide +kernel
def t47242 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t47242_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,0,5,8,6,4] [9] [] t47242 = true := by
  decide +kernel
def t47241 : CertTree := (.dual 10002 [(1667,p 0x89e314824418820c2),(1666,p 0x294a)] [])
theorem t47241_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,8,5,9,6,4] [] [] t47241 = true := by
  decide +kernel
def t47240 : CertTree := (.advance 9 11 t82951)
theorem t47240_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,8,5,0,6,4] [] [] t47240 = true := by
  dsimp only [t47240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82951_ok]
  decide +kernel
def t47239 : CertTree := (.advance 9 11 t82950)
theorem t47239_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,8,5,0,6,4] [] [] t47239 = true := by
  dsimp only [t47239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82950_ok]
  decide +kernel
def t47238 : CertTree := (.dual 10000 [(3333,p 0x5494a06962948),(3334,p 0x1a294a)] [])
theorem t47238_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,8,5,0,6,4] [] [] t47238 = true := by
  decide +kernel
def t47237 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t47237_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,8,5,0,6,4] [9] [] t47237 = true := by
  decide +kernel
def t47236 : CertTree := (.advance 9 11 t82949)
theorem t47236_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,5,9,6,4] [] [] t47236 = true := by
  dsimp only [t47236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82949_ok]
  decide +kernel
def t47235 : CertTree := (.advance 9 11 t82948)
theorem t47235_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,9,5,0,6,4] [] [] t47235 = true := by
  dsimp only [t47235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82948_ok]
  decide +kernel
def t47234 : CertTree := (.advance 9 11 t82947)
theorem t47234_ok : checkTreeNode 12 85 10 [1,2,0,7,9,8,0,5,0,6,4] [] [] t47234 = true := by
  dsimp only [t47234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82947_ok]
  decide +kernel
def t47233 : CertTree := (.dual 8 [(1,p 0xb92941120e61a3148),(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t47233_ok : checkTreeNode 12 85 10 [1,2,9,7,0,8,0,5,0,6,4] [] [] t47233 = true := by
  decide +kernel
def t47232 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t47232_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,5,0,6,4] [9] [] t47232 = true := by
  decide +kernel
def t47231 : CertTree := (.conflictDup 3 5 8 10)
theorem t47231_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,0,5,9,6,4] [] [] t47231 = true := by
  decide +kernel
def t47230 : CertTree := (.advance 9 11 t82946)
theorem t47230_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,9,5,0,6,4] [] [] t47230 = true := by
  dsimp only [t47230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82946_ok]
  decide +kernel
def t47229 : CertTree := (.advance 9 11 t82945)
theorem t47229_ok : checkTreeNode 12 85 10 [1,2,0,7,8,9,0,5,0,6,4] [] [] t47229 = true := by
  dsimp only [t47229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82945_ok]
  decide +kernel
def t47228 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t47228_ok : checkTreeNode 12 85 10 [1,2,9,7,8,0,0,5,0,6,4] [] [] t47228 = true := by
  decide +kernel
def t47227 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t47227_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,0,5,0,6,4] [9] [] t47227 = true := by
  decide +kernel
def t46971 : CertTree := (.dual 6 [(1,p 0x88e628d24418820c2)] [])
theorem t46971_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,5,9,7,6,4] [] [] t46971 = true := by
  decide +kernel
def t46970 : CertTree := (.conflictDup 4 6 8 11)
theorem t46970_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,5,0,7,6,4] [] [] t46970 = true := by
  decide +kernel
def t46969 : CertTree := (.conflictDup 3 5 8 11)
theorem t46969_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,5,0,7,6,4] [] [] t46969 = true := by
  decide +kernel
def t46968 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t46968_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,5,0,7,6,4] [] [] t46968 = true := by
  decide +kernel
def t46967 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t46967_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,5,0,7,6,4] [9] [] t46967 = true := by
  decide +kernel
def t46966 : CertTree := (.dual 10002 [(1667,p 0x89e314824418820c2),(1666,p 0x294a)] [])
theorem t46966_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,5,9,7,6,4] [] [] t46966 = true := by
  decide +kernel
def t46965 : CertTree := (.advance 9 11 t82664)
theorem t46965_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,5,0,7,6,4] [] [] t46965 = true := by
  dsimp only [t46965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82664_ok]
  decide +kernel
def t46964 : CertTree := (.conflictDup 3 5 8 11)
theorem t46964_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,5,0,7,6,4] [] [] t46964 = true := by
  decide +kernel
def t46963 : CertTree := (.conflictDup 2 4 8 11)
theorem t46963_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,5,0,7,6,4] [] [] t46963 = true := by
  decide +kernel
def t46962 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t46962_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,5,0,7,6,4] [9] [] t46962 = true := by
  decide +kernel
def t24002 : CertTree := (.branch false t47282 [(2,t47283),(3,t47284),(4,t47285),(6,t47286)])
theorem t24002_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,5,8,6,4] [] [] t24002 = true := by
  dsimp only [t24002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47282_ok,t47283_ok,t47284_ok,t47285_ok,t47286_ok]
  decide +kernel
def t24001 : CertTree := (.branch false t47277 [(2,t47278),(3,t47279),(4,t47280),(8,t47281)])
theorem t24001_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,8,5,0,6,4] [] [] t24001 = true := by
  dsimp only [t24001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47277_ok,t47278_ok,t47279_ok,t47280_ok,t47281_ok]
  decide +kernel
def t24000 : CertTree := (.branch false t47272 [(2,t47273),(3,t47274),(6,t47275),(8,t47276)])
theorem t24000_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,0,5,0,6,4] [] [] t24000 = true := by
  dsimp only [t24000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47272_ok,t47273_ok,t47274_ok,t47275_ok,t47276_ok]
  decide +kernel
def t23999 : CertTree := (.branch false t47267 [(2,t47268),(4,t47269),(6,t47270),(8,t47271)])
theorem t23999_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,0,5,0,6,4] [] [] t23999 = true := by
  dsimp only [t23999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47267_ok,t47268_ok,t47269_ok,t47270_ok,t47271_ok]
  decide +kernel
def t23998 : CertTree := (.conflictDup 1 3 9 11)
theorem t23998_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,0,5,0,6,4] [] [] t23998 = true := by
  decide +kernel
def t23997 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t23997_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,5,0,6,4] [8] [] t23997 = true := by
  decide +kernel
def t23996 : CertTree := (.branch false t47262 [(2,t47263),(3,t47264),(5,t47265),(6,t47266)])
theorem t23996_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,5,8,6,4] [] [] t23996 = true := by
  dsimp only [t23996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47262_ok,t47263_ok,t47264_ok,t47265_ok,t47266_ok]
  decide +kernel
def t23995 : CertTree := (.branch false t47257 [(2,t47258),(3,t47259),(5,t47260),(8,t47261)])
theorem t23995_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,8,5,0,6,4] [] [] t23995 = true := by
  dsimp only [t23995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47257_ok,t47258_ok,t47259_ok,t47260_ok,t47261_ok]
  decide +kernel
def t23994 : CertTree := (.branch false t47252 [(2,t47253),(3,t47254),(6,t47255),(8,t47256)])
theorem t23994_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,0,5,0,6,4] [] [] t23994 = true := by
  dsimp only [t23994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47252_ok,t47253_ok,t47254_ok,t47255_ok,t47256_ok]
  decide +kernel
def t23993 : CertTree := (.branch false t47247 [(2,t47248),(5,t47249),(6,t47250),(8,t47251)])
theorem t23993_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,0,5,0,6,4] [] [] t23993 = true := by
  dsimp only [t23993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47247_ok,t47248_ok,t47249_ok,t47250_ok,t47251_ok]
  decide +kernel
def t23992 : CertTree := (.conflictDup 1 3 9 11)
theorem t23992_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,0,5,0,6,4] [] [] t23992 = true := by
  decide +kernel
def t23991 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t23991_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,5,0,6,4] [8] [] t23991 = true := by
  decide +kernel
def t23990 : CertTree := (.branch false t47242 [(2,t47243),(4,t47244),(5,t47245),(6,t47246)])
theorem t23990_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,5,8,6,4] [] [] t23990 = true := by
  dsimp only [t23990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47242_ok,t47243_ok,t47244_ok,t47245_ok,t47246_ok]
  decide +kernel
def t23989 : CertTree := (.branch false t47237 [(2,t47238),(4,t47239),(5,t47240),(8,t47241)])
theorem t23989_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,8,5,0,6,4] [] [] t23989 = true := by
  dsimp only [t23989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47237_ok,t47238_ok,t47239_ok,t47240_ok,t47241_ok]
  decide +kernel
def t23988 : CertTree := (.branch false t47232 [(2,t47233),(4,t47234),(6,t47235),(8,t47236)])
theorem t23988_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,0,5,0,6,4] [] [] t23988 = true := by
  dsimp only [t23988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47232_ok,t47233_ok,t47234_ok,t47235_ok,t47236_ok]
  decide +kernel
def t23987 : CertTree := (.branch false t47227 [(2,t47228),(5,t47229),(6,t47230),(8,t47231)])
theorem t23987_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,0,5,0,6,4] [] [] t23987 = true := by
  dsimp only [t23987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47227_ok,t47228_ok,t47229_ok,t47230_ok,t47231_ok]
  decide +kernel
def t23986 : CertTree := (.conflictDup 1 3 9 11)
theorem t23986_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,0,5,0,6,4] [] [] t23986 = true := by
  decide +kernel
def t23985 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t23985_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,5,0,6,4] [8] [] t23985 = true := by
  decide +kernel
def t23852 : CertTree := (.conflictDup 6 8 8 10)
theorem t23852_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,5,8,7,6,4] [] [] t23852 = true := by
  decide +kernel
def t23851 : CertTree := (.conflictDup 5 7 8 10)
theorem t23851_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,5,0,7,6,4] [] [] t23851 = true := by
  decide +kernel
def t23850 : CertTree := (.branch false t46967 [(2,t46968),(3,t46969),(5,t46970),(7,t46971)])
theorem t23850_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,5,0,7,6,4] [] [] t23850 = true := by
  dsimp only [t23850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46967_ok,t46968_ok,t46969_ok,t46970_ok,t46971_ok]
  decide +kernel
def t23849 : CertTree := (.branch false t46962 [(2,t46963),(4,t46964),(5,t46965),(7,t46966)])
theorem t23849_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,5,0,7,6,4] [] [] t23849 = true := by
  dsimp only [t23849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46962_ok,t46963_ok,t46964_ok,t46965_ok,t46966_ok]
  decide +kernel
def t23848 : CertTree := (.conflictDup 1 3 9 11)
theorem t23848_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,5,0,7,6,4] [] [] t23848 = true := by
  decide +kernel
def t23847 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t23847_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,5,0,7,6,4] [8] [] t23847 = true := by
  decide +kernel
def t11418 : CertTree := (.branch false t23997 [(2,t23998),(3,t23999),(4,t24000),(6,t24001),(8,t24002)])
theorem t11418_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,0,5,0,6,4] [] [] t11418 = true := by
  dsimp only [t11418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23997_ok,t23998_ok,t23999_ok,t24000_ok,t24001_ok,t24002_ok]
  decide +kernel
def t11417 : CertTree := (.branch false t23991 [(2,t23992),(3,t23993),(5,t23994),(6,t23995),(8,t23996)])
theorem t11417_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,0,5,0,6,4] [] [] t11417 = true := by
  dsimp only [t11417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23991_ok,t23992_ok,t23993_ok,t23994_ok,t23995_ok,t23996_ok]
  decide +kernel
def t11416 : CertTree := (.branch false t23985 [(2,t23986),(4,t23987),(5,t23988),(6,t23989),(8,t23990)])
theorem t11416_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,0,5,0,6,4] [] [] t11416 = true := by
  dsimp only [t11416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23985_ok,t23986_ok,t23987_ok,t23988_ok,t23989_ok,t23990_ok]
  decide +kernel
def t11415 : CertTree := (.conflictDup 0 3 9 11)
theorem t11415_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,0,5,0,6,4] [] [] t11415 = true := by
  decide +kernel
def t11414 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t11414_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,5,0,6,4] [7] [] t11414 = true := by
  decide +kernel
def t11378 : CertTree := (.branch false t23847 [(2,t23848),(3,t23849),(4,t23850),(5,t23851),(7,t23852)])
theorem t11378_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,0,7,6,4] [] [] t11378 = true := by
  dsimp only [t11378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23847_ok,t23848_ok,t23849_ok,t23850_ok,t23851_ok,t23852_ok]
  decide +kernel
end Pure12L85
