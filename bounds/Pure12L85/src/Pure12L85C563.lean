import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203995 : CertTree := (.conflictDup 1 3 8 11)
theorem t203995_ok : checkTreeNode 12 85 15 [1,11,8,0,9,7,6,4,14,2,3] [] [] t203995 = true := by
  decide +kernel
def t203994 : CertTree := (.conflictDup 2 4 4 7)
theorem t203994_ok : checkTreeNode 12 85 15 [1,11,8,14,9,7,6,4,0,2,3] [] [] t203994 = true := by
  decide +kernel
def t203993 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203993_ok : checkTreeNode 12 85 15 [1,11,8,0,9,7,6,4,0,2,3] [14] [] t203993 = true := by
  decide +kernel
def t203992 : CertTree := (.conflictDup 2 4 8 11)
theorem t203992_ok : checkTreeNode 12 85 15 [1,8,7,12,13,11,6,4,14,2,3] [] [] t203992 = true := by
  decide +kernel
def t203991 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t203991_ok : checkTreeNode 12 85 15 [1,8,7,12,13,11,6,4,0,2,3] [14] [] t203991 = true := by
  decide +kernel
def t192148 : CertTree := (.branch false t203993 [(3,t203994),(8,t203995)])
theorem t192148_ok : checkTreeNode 12 85 14 [1,11,8,0,9,7,6,4,0,2,3] [] [] t192148 = true := by
  dsimp only [t192148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203993_ok,t203994_ok,t203995_ok]
  decide +kernel
def t192147 : CertTree := (.conflictDup 4 6 8 11)
theorem t192147_ok : checkTreeNode 12 85 14 [1,8,0,12,7,11,6,4,13,2,3] [] [] t192147 = true := by
  decide +kernel
def t192146 : CertTree := (.conflictDup 1 3 5 8)
theorem t192146_ok : checkTreeNode 12 85 14 [1,8,13,12,7,11,6,4,0,2,3] [] [] t192146 = true := by
  decide +kernel
def t192145 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192145_ok : checkTreeNode 12 85 14 [1,8,0,12,7,11,6,4,0,2,3] [13] [] t192145 = true := by
  decide +kernel
def t192144 : CertTree := (.conflictDup 3 5 8 11)
theorem t192144_ok : checkTreeNode 12 85 14 [1,8,12,11,7,0,6,4,13,2,3] [] [] t192144 = true := by
  decide +kernel
def t192143 : CertTree := (.conflictDup 2 4 5 8)
theorem t192143_ok : checkTreeNode 12 85 14 [1,8,12,11,7,13,6,4,0,2,3] [] [] t192143 = true := by
  decide +kernel
def t192142 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t192142_ok : checkTreeNode 12 85 14 [1,8,12,11,7,0,6,4,0,2,3] [13] [] t192142 = true := by
  decide +kernel
def t192141 : CertTree := (.conflictDup 3 5 7 10)
theorem t192141_ok : checkTreeNode 12 85 14 [1,8,0,7,12,11,6,4,13,2,3] [] [] t192141 = true := by
  decide +kernel
def t192140 : CertTree := (.conflictDup 1 3 5 8)
theorem t192140_ok : checkTreeNode 12 85 14 [1,8,13,7,12,11,6,4,0,2,3] [] [] t192140 = true := by
  decide +kernel
def t192139 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192139_ok : checkTreeNode 12 85 14 [1,8,0,7,12,11,6,4,0,2,3] [13] [] t192139 = true := by
  decide +kernel
def t192138 : CertTree := (.conflictDup 3 5 8 11)
theorem t192138_ok : checkTreeNode 12 85 14 [1,8,12,7,11,0,6,4,13,2,3] [] [] t192138 = true := by
  decide +kernel
def t192137 : CertTree := (.conflictDup 2 4 5 7)
theorem t192137_ok : checkTreeNode 12 85 14 [1,8,12,7,11,13,6,4,0,2,3] [] [] t192137 = true := by
  decide +kernel
def t192136 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t192136_ok : checkTreeNode 12 85 14 [1,8,12,7,11,0,6,4,0,2,3] [13] [] t192136 = true := by
  decide +kernel
def t192135 : CertTree := (.conflictDup 1 3 8 10)
theorem t192135_ok : checkTreeNode 12 85 14 [1,8,7,0,12,11,6,4,13,2,3] [] [] t192135 = true := by
  decide +kernel
def t192134 : CertTree := (.conflictDup 0 4 4 7)
theorem t192134_ok : checkTreeNode 12 85 14 [1,8,7,13,12,11,6,4,0,2,3] [] [] t192134 = true := by
  decide +kernel
def t192133 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t192133_ok : checkTreeNode 12 85 14 [1,8,7,0,12,11,6,4,0,2,3] [13] [] t192133 = true := by
  decide +kernel
def t192132 : CertTree := (.conflictDup 1 3 8 10)
theorem t192132_ok : checkTreeNode 12 85 14 [1,8,7,12,0,11,6,4,13,2,3] [] [] t192132 = true := by
  decide +kernel
def t192131 : CertTree := (.branch false t203991 [(8,t203992)])
theorem t192131_ok : checkTreeNode 12 85 14 [1,8,7,12,13,11,6,4,0,2,3] [] [] t192131 = true := by
  dsimp only [t192131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203991_ok,t203992_ok]
  decide +kernel
def t192130 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t192130_ok : checkTreeNode 12 85 14 [1,8,7,12,0,11,6,4,0,2,3] [13] [] t192130 = true := by
  decide +kernel
def t192129 : CertTree := (.conflictDup 5 7 8 11)
theorem t192129_ok : checkTreeNode 12 85 14 [1,8,7,0,11,12,6,4,13,2,3] [] [] t192129 = true := by
  decide +kernel
def t192128 : CertTree := (.conflictDup 0 4 4 7)
theorem t192128_ok : checkTreeNode 12 85 14 [1,8,7,13,11,12,6,4,0,2,3] [] [] t192128 = true := by
  decide +kernel
def t192127 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t192127_ok : checkTreeNode 12 85 14 [1,8,7,0,11,12,6,4,0,2,3] [13] [] t192127 = true := by
  decide +kernel
def t192126 : CertTree := (.conflictDup 1 3 8 10)
theorem t192126_ok : checkTreeNode 12 85 14 [1,8,7,12,11,0,6,4,13,2,3] [] [] t192126 = true := by
  decide +kernel
def t192125 : CertTree := (.conflictDup 3 5 5 8)
theorem t192125_ok : checkTreeNode 12 85 14 [1,8,7,12,11,13,6,4,0,2,3] [] [] t192125 = true := by
  decide +kernel
def t192124 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t192124_ok : checkTreeNode 12 85 14 [1,8,7,12,11,0,6,4,0,2,3] [13] [] t192124 = true := by
  decide +kernel
def t192123 : CertTree := (.conflictDup 5 7 8 11)
theorem t192123_ok : checkTreeNode 12 85 14 [1,7,0,11,9,12,6,4,13,2,3] [] [] t192123 = true := by
  decide +kernel
def t192122 : CertTree := (.conflictDup 1 4 4 8)
theorem t192122_ok : checkTreeNode 12 85 14 [1,7,13,11,9,12,6,4,0,2,3] [] [] t192122 = true := by
  decide +kernel
def t192121 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192121_ok : checkTreeNode 12 85 14 [1,7,0,11,9,12,6,4,0,2,3] [13] [] t192121 = true := by
  decide +kernel
def t192120 : CertTree := (.conflictDup 1 3 8 11)
theorem t192120_ok : checkTreeNode 12 85 14 [1,7,11,12,9,0,6,4,13,2,3] [] [] t192120 = true := by
  decide +kernel
def t192119 : CertTree := (.conflictDup 2 4 5 8)
theorem t192119_ok : checkTreeNode 12 85 14 [1,7,11,12,9,13,6,4,0,2,3] [] [] t192119 = true := by
  decide +kernel
def t192118 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t192118_ok : checkTreeNode 12 85 14 [1,7,11,12,9,0,6,4,0,2,3] [13] [] t192118 = true := by
  decide +kernel
def t192117 : CertTree := (.conflictDup 5 7 8 11)
theorem t192117_ok : checkTreeNode 12 85 14 [1,7,0,9,11,12,6,4,13,2,3] [] [] t192117 = true := by
  decide +kernel
def t192116 : CertTree := (.conflictDup 2 4 5 8)
theorem t192116_ok : checkTreeNode 12 85 14 [1,7,13,9,11,12,6,4,0,2,3] [] [] t192116 = true := by
  decide +kernel
def t192115 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192115_ok : checkTreeNode 12 85 14 [1,7,0,9,11,12,6,4,0,2,3] [13] [] t192115 = true := by
  decide +kernel
def t192114 : CertTree := (.conflictDup 1 3 8 11)
theorem t192114_ok : checkTreeNode 12 85 14 [1,7,11,9,12,0,6,4,13,2,3] [] [] t192114 = true := by
  decide +kernel
def t192113 : CertTree := (.conflictDup 0 3 5 7)
theorem t192113_ok : checkTreeNode 12 85 14 [1,7,11,9,12,13,6,4,0,2,3] [] [] t192113 = true := by
  decide +kernel
def t192112 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t192112_ok : checkTreeNode 12 85 14 [1,7,11,9,12,0,6,4,0,2,3] [13] [] t192112 = true := by
  decide +kernel
def t168307 : CertTree := (.advance 5 7 t192148)
theorem t168307_ok : checkTreeNode 12 85 13 [1,11,8,0,9,7,6,4,0,2,3] [] [] t168307 = true := by
  dsimp only [t168307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192148_ok]
  decide +kernel
def t168306 : CertTree := (.conflictDup 5 7 8 11)
theorem t168306_ok : checkTreeNode 12 85 13 [1,8,0,0,7,11,6,4,12,2,3] [] [] t168306 = true := by
  decide +kernel
def t168305 : CertTree := (.branch false t192145 [(2,t192146),(8,t192147)])
theorem t168305_ok : checkTreeNode 12 85 13 [1,8,0,12,7,11,6,4,0,2,3] [] [] t168305 = true := by
  dsimp only [t168305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192145_ok,t192146_ok,t192147_ok]
  decide +kernel
def t168304 : CertTree := (.conflictDup 0 3 5 8)
theorem t168304_ok : checkTreeNode 12 85 13 [1,8,12,0,7,11,6,4,0,2,3] [] [] t168304 = true := by
  decide +kernel
def t168303 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t168303_ok : checkTreeNode 12 85 13 [1,8,0,0,7,11,6,4,0,2,3] [12] [] t168303 = true := by
  decide +kernel
def t168302 : CertTree := (.conflictDup 3 5 7 10)
theorem t168302_ok : checkTreeNode 12 85 13 [1,8,0,11,7,0,6,4,12,2,3] [] [] t168302 = true := by
  decide +kernel
def t168301 : CertTree := (.conflictDup 3 5 5 7)
theorem t168301_ok : checkTreeNode 12 85 13 [1,8,0,11,7,12,6,4,0,2,3] [] [] t168301 = true := by
  decide +kernel
def t168300 : CertTree := (.branch false t192142 [(5,t192143),(8,t192144)])
theorem t168300_ok : checkTreeNode 12 85 13 [1,8,12,11,7,0,6,4,0,2,3] [] [] t168300 = true := by
  dsimp only [t168300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192142_ok,t192143_ok,t192144_ok]
  decide +kernel
def t168299 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t168299_ok : checkTreeNode 12 85 13 [1,8,0,11,7,0,6,4,0,2,3] [12] [] t168299 = true := by
  decide +kernel
def t168298 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t168298_ok : checkTreeNode 12 85 13 [1,8,11,0,7,0,6,4,12,2,3] [] [] t168298 = true := by
  decide +kernel
def t168297 : CertTree := (.conflictDup 1 3 4 6)
theorem t168297_ok : checkTreeNode 12 85 13 [1,8,11,0,7,12,6,4,0,2,3] [] [] t168297 = true := by
  decide +kernel
def t168296 : CertTree := (.conflictDup 1 3 3 5)
theorem t168296_ok : checkTreeNode 12 85 13 [1,8,11,12,7,0,6,4,0,2,3] [] [] t168296 = true := by
  decide +kernel
def t168295 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t168295_ok : checkTreeNode 12 85 13 [1,8,11,0,7,0,6,4,0,2,3] [12] [] t168295 = true := by
  decide +kernel
def t168294 : CertTree := (.conflictDup 5 7 8 11)
theorem t168294_ok : checkTreeNode 12 85 13 [1,8,0,7,0,11,6,4,12,2,3] [] [] t168294 = true := by
  decide +kernel
def t168293 : CertTree := (.branch false t192139 [(2,t192140),(8,t192141)])
theorem t168293_ok : checkTreeNode 12 85 13 [1,8,0,7,12,11,6,4,0,2,3] [] [] t168293 = true := by
  dsimp only [t168293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192139_ok,t192140_ok,t192141_ok]
  decide +kernel
def t168292 : CertTree := (.conflictDup 0 3 5 8)
theorem t168292_ok : checkTreeNode 12 85 13 [1,8,12,7,0,11,6,4,0,2,3] [] [] t168292 = true := by
  decide +kernel
def t168291 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t168291_ok : checkTreeNode 12 85 13 [1,8,0,7,0,11,6,4,0,2,3] [12] [] t168291 = true := by
  decide +kernel
def t168290 : CertTree := (.conflictDup 3 5 7 10)
theorem t168290_ok : checkTreeNode 12 85 13 [1,8,0,7,11,0,6,4,12,2,3] [] [] t168290 = true := by
  decide +kernel
def t168289 : CertTree := (.conflictDup 3 5 5 7)
theorem t168289_ok : checkTreeNode 12 85 13 [1,8,0,7,11,12,6,4,0,2,3] [] [] t168289 = true := by
  decide +kernel
def t168288 : CertTree := (.branch false t192136 [(5,t192137),(8,t192138)])
theorem t168288_ok : checkTreeNode 12 85 13 [1,8,12,7,11,0,6,4,0,2,3] [] [] t168288 = true := by
  dsimp only [t168288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192136_ok,t192137_ok,t192138_ok]
  decide +kernel
def t168287 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t168287_ok : checkTreeNode 12 85 13 [1,8,0,7,11,0,6,4,0,2,3] [12] [] t168287 = true := by
  decide +kernel
def t168286 : CertTree := (.conflictDup 2 4 7 10)
theorem t168286_ok : checkTreeNode 12 85 13 [1,8,11,7,0,0,6,4,12,2,3] [] [] t168286 = true := by
  decide +kernel
def t168285 : CertTree := (.conflictDup 2 4 5 7)
theorem t168285_ok : checkTreeNode 12 85 13 [1,8,11,7,0,12,6,4,0,2,3] [] [] t168285 = true := by
  decide +kernel
def t168284 : CertTree := (.conflictDup 1 3 3 5)
theorem t168284_ok : checkTreeNode 12 85 13 [1,8,11,7,12,0,6,4,0,2,3] [] [] t168284 = true := by
  decide +kernel
def t168283 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t168283_ok : checkTreeNode 12 85 13 [1,8,11,7,0,0,6,4,0,2,3] [12] [] t168283 = true := by
  decide +kernel
def t168282 : CertTree := (.conflictDup 5 7 8 11)
theorem t168282_ok : checkTreeNode 12 85 13 [1,8,7,0,0,11,6,4,12,2,3] [] [] t168282 = true := by
  decide +kernel
def t168281 : CertTree := (.branch false t192133 [(3,t192134),(8,t192135)])
theorem t168281_ok : checkTreeNode 12 85 13 [1,8,7,0,12,11,6,4,0,2,3] [] [] t168281 = true := by
  dsimp only [t168281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192133_ok,t192134_ok,t192135_ok]
  decide +kernel
def t168280 : CertTree := (.branch false t192130 [(4,t192131),(8,t192132)])
theorem t168280_ok : checkTreeNode 12 85 13 [1,8,7,12,0,11,6,4,0,2,3] [] [] t168280 = true := by
  dsimp only [t168280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192130_ok,t192131_ok,t192132_ok]
  decide +kernel
def t168279 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t168279_ok : checkTreeNode 12 85 13 [1,8,7,0,0,11,6,4,0,2,3] [12] [] t168279 = true := by
  decide +kernel
def t168278 : CertTree := (.conflictDup 0 3 7 9)
theorem t168278_ok : checkTreeNode 12 85 13 [1,8,7,0,11,0,6,4,12,2,3] [] [] t168278 = true := by
  decide +kernel
def t168277 : CertTree := (.branch false t192127 [(3,t192128),(8,t192129)])
theorem t168277_ok : checkTreeNode 12 85 13 [1,8,7,0,11,12,6,4,0,2,3] [] [] t168277 = true := by
  dsimp only [t168277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192127_ok,t192128_ok,t192129_ok]
  decide +kernel
def t168276 : CertTree := (.branch false t192124 [(5,t192125),(8,t192126)])
theorem t168276_ok : checkTreeNode 12 85 13 [1,8,7,12,11,0,6,4,0,2,3] [] [] t168276 = true := by
  dsimp only [t168276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192124_ok,t192125_ok,t192126_ok]
  decide +kernel
def t168275 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t168275_ok : checkTreeNode 12 85 13 [1,8,7,0,11,0,6,4,0,2,3] [12] [] t168275 = true := by
  decide +kernel
def t168274 : CertTree := (.conflictDup 5 7 8 11)
theorem t168274_ok : checkTreeNode 12 85 13 [1,7,0,0,9,11,6,4,12,2,3] [] [] t168274 = true := by
  decide +kernel
def t168273 : CertTree := (.conflictDup 3 5 5 8)
theorem t168273_ok : checkTreeNode 12 85 13 [1,7,0,12,9,11,6,4,0,2,3] [] [] t168273 = true := by
  decide +kernel
def t168272 : CertTree := (.conflictDup 0 3 4 6)
theorem t168272_ok : checkTreeNode 12 85 13 [1,7,12,0,9,11,6,4,0,2,3] [] [] t168272 = true := by
  decide +kernel
def t168271 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t168271_ok : checkTreeNode 12 85 13 [1,7,0,0,9,11,6,4,0,2,3] [12] [] t168271 = true := by
  decide +kernel
def t168270 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t168270_ok : checkTreeNode 12 85 13 [1,7,0,11,9,0,6,4,12,2,3] [] [] t168270 = true := by
  decide +kernel
def t168269 : CertTree := (.branch false t192121 [(2,t192122),(8,t192123)])
theorem t168269_ok : checkTreeNode 12 85 13 [1,7,0,11,9,12,6,4,0,2,3] [] [] t168269 = true := by
  dsimp only [t168269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192121_ok,t192122_ok,t192123_ok]
  decide +kernel
def t168268 : CertTree := (.conflictDup 0 3 3 5)
theorem t168268_ok : checkTreeNode 12 85 13 [1,7,12,11,9,0,6,4,0,2,3] [] [] t168268 = true := by
  decide +kernel
def t168267 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t168267_ok : checkTreeNode 12 85 13 [1,7,0,11,9,0,6,4,0,2,3] [12] [] t168267 = true := by
  decide +kernel
def t168266 : CertTree := (.conflictDup 1 3 7 10)
theorem t168266_ok : checkTreeNode 12 85 13 [1,7,11,0,9,0,6,4,12,2,3] [] [] t168266 = true := by
  decide +kernel
def t168265 : CertTree := (.conflictDup 1 3 5 7)
theorem t168265_ok : checkTreeNode 12 85 13 [1,7,11,0,9,12,6,4,0,2,3] [] [] t168265 = true := by
  decide +kernel
def t168264 : CertTree := (.branch false t192118 [(5,t192119),(8,t192120)])
theorem t168264_ok : checkTreeNode 12 85 13 [1,7,11,12,9,0,6,4,0,2,3] [] [] t168264 = true := by
  dsimp only [t168264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192118_ok,t192119_ok,t192120_ok]
  decide +kernel
def t168263 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t168263_ok : checkTreeNode 12 85 13 [1,7,11,0,9,0,6,4,0,2,3] [12] [] t168263 = true := by
  decide +kernel
def t168262 : CertTree := (.conflictDup 5 7 8 11)
theorem t168262_ok : checkTreeNode 12 85 13 [1,7,0,9,0,11,6,4,12,2,3] [] [] t168262 = true := by
  decide +kernel
def t168261 : CertTree := (.conflictDup 3 5 5 8)
theorem t168261_ok : checkTreeNode 12 85 13 [1,7,0,9,12,11,6,4,0,2,3] [] [] t168261 = true := by
  decide +kernel
def t168260 : CertTree := (.conflictDup 2 4 5 8)
theorem t168260_ok : checkTreeNode 12 85 13 [1,7,12,9,0,11,6,4,0,2,3] [] [] t168260 = true := by
  decide +kernel
def t168259 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t168259_ok : checkTreeNode 12 85 13 [1,7,0,9,0,11,6,4,0,2,3] [12] [] t168259 = true := by
  decide +kernel
def t168258 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t168258_ok : checkTreeNode 12 85 13 [1,7,0,9,11,0,6,4,12,2,3] [] [] t168258 = true := by
  decide +kernel
def t168257 : CertTree := (.branch false t192115 [(2,t192116),(8,t192117)])
theorem t168257_ok : checkTreeNode 12 85 13 [1,7,0,9,11,12,6,4,0,2,3] [] [] t168257 = true := by
  dsimp only [t168257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192115_ok,t192116_ok,t192117_ok]
  decide +kernel
def t168256 : CertTree := (.conflictDup 0 3 3 5)
theorem t168256_ok : checkTreeNode 12 85 13 [1,7,12,9,11,0,6,4,0,2,3] [] [] t168256 = true := by
  decide +kernel
def t168255 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t168255_ok : checkTreeNode 12 85 13 [1,7,0,9,11,0,6,4,0,2,3] [12] [] t168255 = true := by
  decide +kernel
def t168254 : CertTree := (.conflictDup 1 3 7 10)
theorem t168254_ok : checkTreeNode 12 85 13 [1,7,11,9,0,0,6,4,12,2,3] [] [] t168254 = true := by
  decide +kernel
def t168253 : CertTree := (.conflictDup 1 3 5 7)
theorem t168253_ok : checkTreeNode 12 85 13 [1,7,11,9,0,12,6,4,0,2,3] [] [] t168253 = true := by
  decide +kernel
def t168252 : CertTree := (.branch false t192112 [(5,t192113),(8,t192114)])
theorem t168252_ok : checkTreeNode 12 85 13 [1,7,11,9,12,0,6,4,0,2,3] [] [] t168252 = true := by
  dsimp only [t168252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192112_ok,t192113_ok,t192114_ok]
  decide +kernel
def t168251 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t168251_ok : checkTreeNode 12 85 13 [1,7,11,9,0,0,6,4,0,2,3] [12] [] t168251 = true := by
  decide +kernel
def t132829 : CertTree := (.conflictDup 4 6 8 11)
theorem t132829_ok : checkTreeNode 12 85 12 [1,0,8,0,9,7,6,4,11,2,3] [] [] t132829 = true := by
  decide +kernel
def t132828 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526162882)] [])
theorem t132828_ok : checkTreeNode 12 85 12 [1,0,8,11,9,7,6,4,0,2,3] [] [] t132828 = true := by
  decide +kernel
def t132827 : CertTree := (.advance 0 2 t168307)
theorem t132827_ok : checkTreeNode 12 85 12 [1,11,8,0,9,7,6,4,0,2,3] [] [] t132827 = true := by
  dsimp only [t132827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168307_ok]
  decide +kernel
def t132826 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t132826_ok : checkTreeNode 12 85 12 [1,0,8,0,9,7,6,4,0,2,3] [11] [] t132826 = true := by
  decide +kernel
def t132825 : CertTree := (.conflictDup 4 6 8 11)
theorem t132825_ok : checkTreeNode 12 85 12 [1,0,8,0,7,9,6,4,11,2,3] [] [] t132825 = true := by
  decide +kernel
def t132824 : CertTree := (.conflictDup 2 4 5 8)
theorem t132824_ok : checkTreeNode 12 85 12 [1,0,8,11,7,9,6,4,0,2,3] [] [] t132824 = true := by
  decide +kernel
def t132823 : CertTree := (.conflictDup 1 3 5 8)
theorem t132823_ok : checkTreeNode 12 85 12 [1,11,8,0,7,9,6,4,0,2,3] [] [] t132823 = true := by
  decide +kernel
def t132822 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t132822_ok : checkTreeNode 12 85 12 [1,0,8,0,7,9,6,4,0,2,3] [11] [] t132822 = true := by
  decide +kernel
def t132821 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t132821_ok : checkTreeNode 12 85 12 [1,8,0,0,7,0,6,4,11,2,3] [] [] t132821 = true := by
  decide +kernel
def t132820 : CertTree := (.branch false t168303 [(2,t168304),(3,t168305),(8,t168306)])
theorem t132820_ok : checkTreeNode 12 85 12 [1,8,0,0,7,11,6,4,0,2,3] [] [] t132820 = true := by
  dsimp only [t132820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168303_ok,t168304_ok,t168305_ok,t168306_ok]
  decide +kernel
def t132819 : CertTree := (.branch false t168299 [(2,t168300),(5,t168301),(8,t168302)])
theorem t132819_ok : checkTreeNode 12 85 12 [1,8,0,11,7,0,6,4,0,2,3] [] [] t132819 = true := by
  dsimp only [t132819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168299_ok,t168300_ok,t168301_ok,t168302_ok]
  decide +kernel
def t132818 : CertTree := (.branch false t168295 [(3,t168296),(5,t168297),(8,t168298)])
theorem t132818_ok : checkTreeNode 12 85 12 [1,8,11,0,7,0,6,4,0,2,3] [] [] t132818 = true := by
  dsimp only [t132818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168295_ok,t168296_ok,t168297_ok,t168298_ok]
  decide +kernel
def t132817 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t132817_ok : checkTreeNode 12 85 12 [1,8,0,0,7,0,6,4,0,2,3] [11] [] t132817 = true := by
  decide +kernel
def t132816 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t132816_ok : checkTreeNode 12 85 12 [1,8,0,7,0,0,6,4,11,2,3] [] [] t132816 = true := by
  decide +kernel
def t132815 : CertTree := (.branch false t168291 [(2,t168292),(4,t168293),(8,t168294)])
theorem t132815_ok : checkTreeNode 12 85 12 [1,8,0,7,0,11,6,4,0,2,3] [] [] t132815 = true := by
  dsimp only [t132815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168291_ok,t168292_ok,t168293_ok,t168294_ok]
  decide +kernel
def t132814 : CertTree := (.branch false t168287 [(2,t168288),(5,t168289),(8,t168290)])
theorem t132814_ok : checkTreeNode 12 85 12 [1,8,0,7,11,0,6,4,0,2,3] [] [] t132814 = true := by
  dsimp only [t132814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168287_ok,t168288_ok,t168289_ok,t168290_ok]
  decide +kernel
def t132813 : CertTree := (.branch false t168283 [(4,t168284),(5,t168285),(8,t168286)])
theorem t132813_ok : checkTreeNode 12 85 12 [1,8,11,7,0,0,6,4,0,2,3] [] [] t132813 = true := by
  dsimp only [t132813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168283_ok,t168284_ok,t168285_ok,t168286_ok]
  decide +kernel
def t132812 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t132812_ok : checkTreeNode 12 85 12 [1,8,0,7,0,0,6,4,0,2,3] [11] [] t132812 = true := by
  decide +kernel
def t132811 : CertTree := (.conflictDup 4 6 7 10)
theorem t132811_ok : checkTreeNode 12 85 12 [1,0,7,0,9,8,6,4,11,2,3] [] [] t132811 = true := by
  decide +kernel
def t132810 : CertTree := (.conflictDup 2 4 5 8)
theorem t132810_ok : checkTreeNode 12 85 12 [1,0,7,11,9,8,6,4,0,2,3] [] [] t132810 = true := by
  decide +kernel
def t132809 : CertTree := (.conflictDup 1 3 5 8)
theorem t132809_ok : checkTreeNode 12 85 12 [1,11,7,0,9,8,6,4,0,2,3] [] [] t132809 = true := by
  decide +kernel
def t132808 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t132808_ok : checkTreeNode 12 85 12 [1,0,7,0,9,8,6,4,0,2,3] [11] [] t132808 = true := by
  decide +kernel
def t132807 : CertTree := (.conflictDup 2 4 8 11)
theorem t132807_ok : checkTreeNode 12 85 12 [1,0,7,9,0,8,6,4,11,2,3] [] [] t132807 = true := by
  decide +kernel
def t132806 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526162882)] [])
theorem t132806_ok : checkTreeNode 12 85 12 [1,0,7,9,11,8,6,4,0,2,3] [] [] t132806 = true := by
  decide +kernel
def t132805 : CertTree := (.conflictDup 1 3 5 8)
theorem t132805_ok : checkTreeNode 12 85 12 [1,11,7,9,0,8,6,4,0,2,3] [] [] t132805 = true := by
  decide +kernel
def t132804 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t132804_ok : checkTreeNode 12 85 12 [1,0,7,9,0,8,6,4,0,2,3] [11] [] t132804 = true := by
  decide +kernel
def t132803 : CertTree := (.conflictDup 4 6 7 10)
theorem t132803_ok : checkTreeNode 12 85 12 [1,0,7,0,8,9,6,4,11,2,3] [] [] t132803 = true := by
  decide +kernel
def t132802 : CertTree := (.conflictDup 3 5 5 8)
theorem t132802_ok : checkTreeNode 12 85 12 [1,0,7,11,8,9,6,4,0,2,3] [] [] t132802 = true := by
  decide +kernel
def t132801 : CertTree := (.conflictDup 0 3 5 8)
theorem t132801_ok : checkTreeNode 12 85 12 [1,11,7,0,8,9,6,4,0,2,3] [] [] t132801 = true := by
  decide +kernel
def t132800 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t132800_ok : checkTreeNode 12 85 12 [1,0,7,0,8,9,6,4,0,2,3] [11] [] t132800 = true := by
  decide +kernel
def t132799 : CertTree := (.conflictDup 0 3 8 11)
theorem t132799_ok : checkTreeNode 12 85 12 [1,8,7,0,0,0,6,4,11,2,3] [] [] t132799 = true := by
  decide +kernel
def t132798 : CertTree := (.branch false t168279 [(3,t168280),(4,t168281),(8,t168282)])
theorem t132798_ok : checkTreeNode 12 85 12 [1,8,7,0,0,11,6,4,0,2,3] [] [] t132798 = true := by
  dsimp only [t132798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168279_ok,t168280_ok,t168281_ok,t168282_ok]
  decide +kernel
def t132797 : CertTree := (.branch false t168275 [(3,t168276),(5,t168277),(8,t168278)])
theorem t132797_ok : checkTreeNode 12 85 12 [1,8,7,0,11,0,6,4,0,2,3] [] [] t132797 = true := by
  dsimp only [t132797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168275_ok,t168276_ok,t168277_ok,t168278_ok]
  decide +kernel
def t132796 : CertTree := (.dual 10000 [(1111,p 0x172d281693913c52902946),(4445,p 0x1a294a)] [])
theorem t132796_ok : checkTreeNode 12 85 12 [1,8,7,11,0,0,6,4,0,2,3] [] [] t132796 = true := by
  decide +kernel
def t132795 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t132795_ok : checkTreeNode 12 85 12 [1,8,7,0,0,0,6,4,0,2,3] [11] [] t132795 = true := by
  decide +kernel
def t132794 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t132794_ok : checkTreeNode 12 85 12 [1,7,0,0,9,0,6,4,11,2,3] [] [] t132794 = true := by
  decide +kernel
def t132793 : CertTree := (.branch false t168271 [(2,t168272),(3,t168273),(8,t168274)])
theorem t132793_ok : checkTreeNode 12 85 12 [1,7,0,0,9,11,6,4,0,2,3] [] [] t132793 = true := by
  dsimp only [t132793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168271_ok,t168272_ok,t168273_ok,t168274_ok]
  decide +kernel
def t132792 : CertTree := (.branch false t168267 [(2,t168268),(5,t168269),(8,t168270)])
theorem t132792_ok : checkTreeNode 12 85 12 [1,7,0,11,9,0,6,4,0,2,3] [] [] t132792 = true := by
  dsimp only [t132792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168267_ok,t168268_ok,t168269_ok,t168270_ok]
  decide +kernel
def t132791 : CertTree := (.branch false t168263 [(3,t168264),(5,t168265),(8,t168266)])
theorem t132791_ok : checkTreeNode 12 85 12 [1,7,11,0,9,0,6,4,0,2,3] [] [] t132791 = true := by
  dsimp only [t132791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168263_ok,t168264_ok,t168265_ok,t168266_ok]
  decide +kernel
def t132790 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t132790_ok : checkTreeNode 12 85 12 [1,7,0,0,9,0,6,4,0,2,3] [11] [] t132790 = true := by
  decide +kernel
def t132789 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t132789_ok : checkTreeNode 12 85 12 [1,7,0,9,0,0,6,4,11,2,3] [] [] t132789 = true := by
  decide +kernel
def t132788 : CertTree := (.branch false t168259 [(2,t168260),(4,t168261),(8,t168262)])
theorem t132788_ok : checkTreeNode 12 85 12 [1,7,0,9,0,11,6,4,0,2,3] [] [] t132788 = true := by
  dsimp only [t132788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168259_ok,t168260_ok,t168261_ok,t168262_ok]
  decide +kernel
def t132787 : CertTree := (.branch false t168255 [(2,t168256),(5,t168257),(8,t168258)])
theorem t132787_ok : checkTreeNode 12 85 12 [1,7,0,9,11,0,6,4,0,2,3] [] [] t132787 = true := by
  dsimp only [t132787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168255_ok,t168256_ok,t168257_ok,t168258_ok]
  decide +kernel
def t132786 : CertTree := (.branch false t168251 [(4,t168252),(5,t168253),(8,t168254)])
theorem t132786_ok : checkTreeNode 12 85 12 [1,7,11,9,0,0,6,4,0,2,3] [] [] t132786 = true := by
  dsimp only [t132786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168251_ok,t168252_ok,t168253_ok,t168254_ok]
  decide +kernel
def t132785 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t132785_ok : checkTreeNode 12 85 12 [1,7,0,9,0,0,6,4,0,2,3] [11] [] t132785 = true := by
  decide +kernel
def t94273 : CertTree := (.branch false t132826 [(1,t132827),(3,t132828),(8,t132829)])
theorem t94273_ok : checkTreeNode 12 85 11 [1,0,8,0,9,7,6,4,0,2,3] [] [] t94273 = true := by
  dsimp only [t94273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132826_ok,t132827_ok,t132828_ok,t132829_ok]
  decide +kernel
def t94272 : CertTree := (.branch false t132822 [(1,t132823),(3,t132824),(8,t132825)])
theorem t94272_ok : checkTreeNode 12 85 11 [1,0,8,0,7,9,6,4,0,2,3] [] [] t94272 = true := by
  dsimp only [t94272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132822_ok,t132823_ok,t132824_ok,t132825_ok]
  decide +kernel
def t94271 : CertTree := (.branch false t132817 [(2,t132818),(3,t132819),(5,t132820),(8,t132821)])
theorem t94271_ok : checkTreeNode 12 85 11 [1,8,0,0,7,0,6,4,0,2,3] [] [] t94271 = true := by
  dsimp only [t94271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132817_ok,t132818_ok,t132819_ok,t132820_ok,t132821_ok]
  decide +kernel
def t94270 : CertTree := (.branch false t132812 [(2,t132813),(4,t132814),(5,t132815),(8,t132816)])
theorem t94270_ok : checkTreeNode 12 85 11 [1,8,0,7,0,0,6,4,0,2,3] [] [] t94270 = true := by
  dsimp only [t94270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132812_ok,t132813_ok,t132814_ok,t132815_ok,t132816_ok]
  decide +kernel
def t94269 : CertTree := (.branch false t132808 [(1,t132809),(3,t132810),(8,t132811)])
theorem t94269_ok : checkTreeNode 12 85 11 [1,0,7,0,9,8,6,4,0,2,3] [] [] t94269 = true := by
  dsimp only [t94269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132808_ok,t132809_ok,t132810_ok,t132811_ok]
  decide +kernel
def t94268 : CertTree := (.branch false t132804 [(1,t132805),(4,t132806),(8,t132807)])
theorem t94268_ok : checkTreeNode 12 85 11 [1,0,7,9,0,8,6,4,0,2,3] [] [] t94268 = true := by
  dsimp only [t94268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132804_ok,t132805_ok,t132806_ok,t132807_ok]
  decide +kernel
def t94267 : CertTree := (.branch false t132800 [(1,t132801),(3,t132802),(8,t132803)])
theorem t94267_ok : checkTreeNode 12 85 11 [1,0,7,0,8,9,6,4,0,2,3] [] [] t94267 = true := by
  dsimp only [t94267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132800_ok,t132801_ok,t132802_ok,t132803_ok]
  decide +kernel
def t94266 : CertTree := (.branch false t132795 [(3,t132796),(4,t132797),(5,t132798),(8,t132799)])
theorem t94266_ok : checkTreeNode 12 85 11 [1,8,7,0,0,0,6,4,0,2,3] [] [] t94266 = true := by
  dsimp only [t94266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132795_ok,t132796_ok,t132797_ok,t132798_ok,t132799_ok]
  decide +kernel
def t94265 : CertTree := (.branch false t132790 [(2,t132791),(3,t132792),(5,t132793),(8,t132794)])
theorem t94265_ok : checkTreeNode 12 85 11 [1,7,0,0,9,0,6,4,0,2,3] [] [] t94265 = true := by
  dsimp only [t94265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132790_ok,t132791_ok,t132792_ok,t132793_ok,t132794_ok]
  decide +kernel
def t94264 : CertTree := (.branch false t132785 [(2,t132786),(4,t132787),(5,t132788),(8,t132789)])
theorem t94264_ok : checkTreeNode 12 85 11 [1,7,0,9,0,0,6,4,0,2,3] [] [] t94264 = true := by
  dsimp only [t94264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132785_ok,t132786_ok,t132787_ok,t132788_ok,t132789_ok]
  decide +kernel
def t57441 : CertTree := (.conflictDup 5 7 7 9)
theorem t57441_ok : checkTreeNode 12 85 10 [1,0,8,0,0,7,6,4,9,2,3] [] [] t57441 = true := by
  decide +kernel
def t57440 : CertTree := (.advance 6 8 t94273)
theorem t57440_ok : checkTreeNode 12 85 10 [1,0,8,0,9,7,6,4,0,2,3] [] [] t57440 = true := by
  dsimp only [t57440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94273_ok]
  decide +kernel
def t57439 : CertTree := (.conflictDup 2 4 5 8)
theorem t57439_ok : checkTreeNode 12 85 10 [1,0,8,9,0,7,6,4,0,2,3] [] [] t57439 = true := by
  decide +kernel
def t57438 : CertTree := (.conflictDup 0 2 6 8)
theorem t57438_ok : checkTreeNode 12 85 10 [1,9,8,0,0,7,6,4,0,2,3] [] [] t57438 = true := by
  decide +kernel
def t57437 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t57437_ok : checkTreeNode 12 85 10 [1,0,8,0,0,7,6,4,0,2,3] [9] [] t57437 = true := by
  decide +kernel
def t57436 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t57436_ok : checkTreeNode 12 85 10 [1,0,8,0,7,0,6,4,9,2,3] [] [] t57436 = true := by
  decide +kernel
def t57435 : CertTree := (.advance 6 8 t94272)
theorem t57435_ok : checkTreeNode 12 85 10 [1,0,8,0,7,9,6,4,0,2,3] [] [] t57435 = true := by
  dsimp only [t57435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94272_ok]
  decide +kernel
def t57434 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t57434_ok : checkTreeNode 12 85 10 [1,0,8,9,7,0,6,4,0,2,3] [] [] t57434 = true := by
  decide +kernel
def t57433 : CertTree := (.conflictDup 0 2 6 8)
theorem t57433_ok : checkTreeNode 12 85 10 [1,9,8,0,7,0,6,4,0,2,3] [] [] t57433 = true := by
  decide +kernel
def t57432 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t57432_ok : checkTreeNode 12 85 10 [1,0,8,0,7,0,6,4,0,2,3] [9] [] t57432 = true := by
  decide +kernel
def t57431 : CertTree := (.advance 6 8 t94271)
theorem t57431_ok : checkTreeNode 12 85 10 [1,8,0,0,7,0,6,4,0,2,3] [] [] t57431 = true := by
  dsimp only [t57431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94271_ok]
  decide +kernel
def t57430 : CertTree := (.conflictDup 2 4 7 10)
theorem t57430_ok : checkTreeNode 12 85 10 [1,0,8,7,0,0,6,4,9,2,3] [] [] t57430 = true := by
  decide +kernel
def t57429 : CertTree := (.conflictDup 2 4 5 7)
theorem t57429_ok : checkTreeNode 12 85 10 [1,0,8,7,0,9,6,4,0,2,3] [] [] t57429 = true := by
  decide +kernel
def t57428 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t57428_ok : checkTreeNode 12 85 10 [1,0,8,7,9,0,6,4,0,2,3] [] [] t57428 = true := by
  decide +kernel
def t57427 : CertTree := (.conflictDup 0 2 6 8)
theorem t57427_ok : checkTreeNode 12 85 10 [1,9,8,7,0,0,6,4,0,2,3] [] [] t57427 = true := by
  decide +kernel
def t57426 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t57426_ok : checkTreeNode 12 85 10 [1,0,8,7,0,0,6,4,0,2,3] [9] [] t57426 = true := by
  decide +kernel
def t57425 : CertTree := (.advance 6 8 t94270)
theorem t57425_ok : checkTreeNode 12 85 10 [1,8,0,7,0,0,6,4,0,2,3] [] [] t57425 = true := by
  dsimp only [t57425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94270_ok]
  decide +kernel
def t57424 : CertTree := (.conflictDup 5 7 8 11)
theorem t57424_ok : checkTreeNode 12 85 10 [1,0,7,0,0,8,6,4,9,2,3] [] [] t57424 = true := by
  decide +kernel
def t57423 : CertTree := (.advance 6 8 t94269)
theorem t57423_ok : checkTreeNode 12 85 10 [1,0,7,0,9,8,6,4,0,2,3] [] [] t57423 = true := by
  dsimp only [t57423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94269_ok]
  decide +kernel
def t57422 : CertTree := (.advance 6 8 t94268)
theorem t57422_ok : checkTreeNode 12 85 10 [1,0,7,9,0,8,6,4,0,2,3] [] [] t57422 = true := by
  dsimp only [t57422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94268_ok]
  decide +kernel
def t57421 : CertTree := (.conflictDup 0 2 6 8)
theorem t57421_ok : checkTreeNode 12 85 10 [1,9,7,0,0,8,6,4,0,2,3] [] [] t57421 = true := by
  decide +kernel
def t57420 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t57420_ok : checkTreeNode 12 85 10 [1,0,7,0,0,8,6,4,0,2,3] [9] [] t57420 = true := by
  decide +kernel
def t57419 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t57419_ok : checkTreeNode 12 85 10 [1,0,7,0,8,0,6,4,9,2,3] [] [] t57419 = true := by
  decide +kernel
def t57418 : CertTree := (.advance 6 8 t94267)
theorem t57418_ok : checkTreeNode 12 85 10 [1,0,7,0,8,9,6,4,0,2,3] [] [] t57418 = true := by
  dsimp only [t57418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94267_ok]
  decide +kernel
def t57417 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t57417_ok : checkTreeNode 12 85 10 [1,0,7,9,8,0,6,4,0,2,3] [] [] t57417 = true := by
  decide +kernel
def t57416 : CertTree := (.conflictDup 0 2 6 8)
theorem t57416_ok : checkTreeNode 12 85 10 [1,9,7,0,8,0,6,4,0,2,3] [] [] t57416 = true := by
  decide +kernel
def t57415 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t57415_ok : checkTreeNode 12 85 10 [1,0,7,0,8,0,6,4,0,2,3] [9] [] t57415 = true := by
  decide +kernel
def t57414 : CertTree := (.conflictDup 2 4 7 10)
theorem t57414_ok : checkTreeNode 12 85 10 [1,0,7,8,0,0,6,4,9,2,3] [] [] t57414 = true := by
  decide +kernel
def t57413 : CertTree := (.conflictDup 2 4 5 7)
theorem t57413_ok : checkTreeNode 12 85 10 [1,0,7,8,0,9,6,4,0,2,3] [] [] t57413 = true := by
  decide +kernel
def t57412 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t57412_ok : checkTreeNode 12 85 10 [1,0,7,8,9,0,6,4,0,2,3] [] [] t57412 = true := by
  decide +kernel
def t57411 : CertTree := (.conflictDup 0 2 6 8)
theorem t57411_ok : checkTreeNode 12 85 10 [1,9,7,8,0,0,6,4,0,2,3] [] [] t57411 = true := by
  decide +kernel
def t57410 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t57410_ok : checkTreeNode 12 85 10 [1,0,7,8,0,0,6,4,0,2,3] [9] [] t57410 = true := by
  decide +kernel
def t57409 : CertTree := (.advance 6 8 t94266)
theorem t57409_ok : checkTreeNode 12 85 10 [1,8,7,0,0,0,6,4,0,2,3] [] [] t57409 = true := by
  dsimp only [t57409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94266_ok]
  decide +kernel
def t57408 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t57408_ok : checkTreeNode 12 85 10 [1,7,0,0,0,0,6,4,9,2,3] [] [] t57408 = true := by
  decide +kernel
def t57407 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c44d2c418820c2),(4,p 0x59218c6)] [])
theorem t57407_ok : checkTreeNode 12 85 10 [1,7,0,0,0,9,6,4,0,2,3] [] [] t57407 = true := by
  decide +kernel
def t57406 : CertTree := (.advance 6 8 t94265)
theorem t57406_ok : checkTreeNode 12 85 10 [1,7,0,0,9,0,6,4,0,2,3] [] [] t57406 = true := by
  dsimp only [t57406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94265_ok]
  decide +kernel
def t57405 : CertTree := (.advance 6 8 t94264)
theorem t57405_ok : checkTreeNode 12 85 10 [1,7,0,9,0,0,6,4,0,2,3] [] [] t57405 = true := by
  dsimp only [t57405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94264_ok]
  decide +kernel
def t57404 : CertTree := (.dual 9 [(1,p 0xb96940b49c8a258a41842082102),(3,p 0x6962108)] [])
theorem t57404_ok : checkTreeNode 12 85 10 [1,7,9,0,0,0,6,4,0,2,3] [] [] t57404 = true := by
  decide +kernel
def t57403 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t57403_ok : checkTreeNode 12 85 10 [1,7,0,0,0,0,6,4,0,2,3] [9] [] t57403 = true := by
  decide +kernel
def t30643 : CertTree := (.conflictDup 5 7 8 11)
theorem t30643_ok : checkTreeNode 12 85 9 [1,0,0,0,0,7,6,4,8,2,3] [] [] t30643 = true := by
  decide +kernel
def t30642 : CertTree := (.dual 9998 [(385,p 0xb96940b49c5a4c2525227962882),(384,p 0xb96940b49c5a4c2525226962882),(385,p 0x1238a1082),(1538,p 0x38a1082)] [])
theorem t30642_ok : checkTreeNode 12 85 9 [1,0,0,0,8,7,6,4,0,2,3] [] [] t30642 = true := by
  decide +kernel
def t30641 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906922082),(417,p 0x529438a1082),(1667,p 0x38a1082)] [])
theorem t30641_ok : checkTreeNode 12 85 9 [1,0,0,8,0,7,6,4,0,2,3] [] [] t30641 = true := by
  decide +kernel
def t30640 : CertTree := (.branch false t57437 [(1,t57438),(3,t57439),(4,t57440),(8,t57441)])
theorem t30640_ok : checkTreeNode 12 85 9 [1,0,8,0,0,7,6,4,0,2,3] [] [] t30640 = true := by
  dsimp only [t30640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57437_ok,t57438_ok,t57439_ok,t57440_ok,t57441_ok]
  decide +kernel
def t30639 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c44d2c418820c2),(4,p 0x59218c6)] [])
theorem t30639_ok : checkTreeNode 12 85 9 [1,8,0,0,0,7,6,4,0,2,3] [] [] t30639 = true := by
  decide +kernel
def t30638 : CertTree := (.dual 48 [(2,p 0x172d2816938949889e6962882),(1,p 0xb96940949c79a5922082),(2,p 0x5cb4a079a4922082),(3,p 0xb4a469638e1882),(1,p 0xb10840a1082)] [])
theorem t30638_ok : checkTreeNode 12 85 9 [1,0,0,0,0,7,6,4,0,2,3] [8] [] t30638 = true := by
  decide +kernel
def t30637 : CertTree := (.conflictDup 6 8 8 10)
theorem t30637_ok : checkTreeNode 12 85 9 [1,0,0,0,7,0,6,4,8,2,3] [] [] t30637 = true := by
  decide +kernel
def t30636 : CertTree := (.dual 9998 [(385,p 0xb96940b49c5a4c2525227962882),(384,p 0xb96940b49c5a4c2525226962882),(385,p 0x1238a1082),(1538,p 0x38a1082)] [])
theorem t30636_ok : checkTreeNode 12 85 9 [1,0,0,0,7,8,6,4,0,2,3] [] [] t30636 = true := by
  decide +kernel
def t30635 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30635_ok : checkTreeNode 12 85 9 [1,0,0,8,7,0,6,4,0,2,3] [] [] t30635 = true := by
  decide +kernel
def t30634 : CertTree := (.branch false t57432 [(1,t57433),(3,t57434),(5,t57435),(8,t57436)])
theorem t30634_ok : checkTreeNode 12 85 9 [1,0,8,0,7,0,6,4,0,2,3] [] [] t30634 = true := by
  dsimp only [t30634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57432_ok,t57433_ok,t57434_ok,t57435_ok,t57436_ok]
  decide +kernel
def t30633 : CertTree := (.advance 0 2 t57431)
theorem t30633_ok : checkTreeNode 12 85 9 [1,8,0,0,7,0,6,4,0,2,3] [] [] t30633 = true := by
  dsimp only [t30633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57431_ok]
  decide +kernel
def t30632 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t30632_ok : checkTreeNode 12 85 9 [1,0,0,0,7,0,6,4,0,2,3] [8] [] t30632 = true := by
  decide +kernel
def t30631 : CertTree := (.conflictDup 6 8 8 10)
theorem t30631_ok : checkTreeNode 12 85 9 [1,0,0,7,0,0,6,4,8,2,3] [] [] t30631 = true := by
  decide +kernel
def t30630 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(1667,p 0x38a1082)] [])
theorem t30630_ok : checkTreeNode 12 85 9 [1,0,0,7,0,8,6,4,0,2,3] [] [] t30630 = true := by
  decide +kernel
def t30629 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30629_ok : checkTreeNode 12 85 9 [1,0,0,7,8,0,6,4,0,2,3] [] [] t30629 = true := by
  decide +kernel
def t30628 : CertTree := (.branch false t57426 [(1,t57427),(4,t57428),(5,t57429),(8,t57430)])
theorem t30628_ok : checkTreeNode 12 85 9 [1,0,8,7,0,0,6,4,0,2,3] [] [] t30628 = true := by
  dsimp only [t30628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57426_ok,t57427_ok,t57428_ok,t57429_ok,t57430_ok]
  decide +kernel
def t30627 : CertTree := (.advance 0 2 t57425)
theorem t30627_ok : checkTreeNode 12 85 9 [1,8,0,7,0,0,6,4,0,2,3] [] [] t30627 = true := by
  dsimp only [t30627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57425_ok]
  decide +kernel
def t30626 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t30626_ok : checkTreeNode 12 85 9 [1,0,0,7,0,0,6,4,0,2,3] [8] [] t30626 = true := by
  decide +kernel
def t30625 : CertTree := (.conflictDup 6 8 8 10)
theorem t30625_ok : checkTreeNode 12 85 9 [1,0,7,0,0,0,6,4,8,2,3] [] [] t30625 = true := by
  decide +kernel
def t30624 : CertTree := (.branch false t57420 [(1,t57421),(3,t57422),(4,t57423),(8,t57424)])
theorem t30624_ok : checkTreeNode 12 85 9 [1,0,7,0,0,8,6,4,0,2,3] [] [] t30624 = true := by
  dsimp only [t30624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57420_ok,t57421_ok,t57422_ok,t57423_ok,t57424_ok]
  decide +kernel
def t30623 : CertTree := (.branch false t57415 [(1,t57416),(3,t57417),(5,t57418),(8,t57419)])
theorem t30623_ok : checkTreeNode 12 85 9 [1,0,7,0,8,0,6,4,0,2,3] [] [] t30623 = true := by
  dsimp only [t30623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57415_ok,t57416_ok,t57417_ok,t57418_ok,t57419_ok]
  decide +kernel
def t30622 : CertTree := (.branch false t57410 [(1,t57411),(4,t57412),(5,t57413),(8,t57414)])
theorem t30622_ok : checkTreeNode 12 85 9 [1,0,7,8,0,0,6,4,0,2,3] [] [] t30622 = true := by
  dsimp only [t30622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57410_ok,t57411_ok,t57412_ok,t57413_ok,t57414_ok]
  decide +kernel
def t30621 : CertTree := (.advance 0 2 t57409)
theorem t30621_ok : checkTreeNode 12 85 9 [1,8,7,0,0,0,6,4,0,2,3] [] [] t30621 = true := by
  dsimp only [t30621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57409_ok]
  decide +kernel
def t30620 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t30620_ok : checkTreeNode 12 85 9 [1,0,7,0,0,0,6,4,0,2,3] [8] [] t30620 = true := by
  decide +kernel
def t30619 : CertTree := (.branch false t57403 [(2,t57404),(3,t57405),(4,t57406),(5,t57407),(8,t57408)])
theorem t30619_ok : checkTreeNode 12 85 9 [1,7,0,0,0,0,6,4,0,2,3] [] [] t30619 = true := by
  dsimp only [t30619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57403_ok,t57404_ok,t57405_ok,t57406_ok,t57407_ok,t57408_ok]
  decide +kernel
def t15413 : CertTree := (.dual 48 [(2,p 0x2689e6962882),(1,p 0x2279a5922082),(2,p 0x2279a4922082),(3,p 0x1e69638e1882),(1,p 0x34b10840a1082)] [])
theorem t15413_ok : checkTreeNode 12 85 8 [1,0,0,0,0,0,6,4,7,2,3] [] [] t15413 = true := by
  decide +kernel
def t15412 : CertTree := (.branch false t30638 [(1,t30639),(2,t30640),(3,t30641),(4,t30642),(8,t30643)])
theorem t15412_ok : checkTreeNode 12 85 8 [1,0,0,0,0,7,6,4,0,2,3] [] [] t15412 = true := by
  dsimp only [t15412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30638_ok,t30639_ok,t30640_ok,t30641_ok,t30642_ok,t30643_ok]
  decide +kernel
def t15411 : CertTree := (.branch false t30632 [(1,t30633),(2,t30634),(3,t30635),(5,t30636),(8,t30637)])
theorem t15411_ok : checkTreeNode 12 85 8 [1,0,0,0,7,0,6,4,0,2,3] [] [] t15411 = true := by
  dsimp only [t15411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30632_ok,t30633_ok,t30634_ok,t30635_ok,t30636_ok,t30637_ok]
  decide +kernel
def t15410 : CertTree := (.branch false t30626 [(1,t30627),(2,t30628),(4,t30629),(5,t30630),(8,t30631)])
theorem t15410_ok : checkTreeNode 12 85 8 [1,0,0,7,0,0,6,4,0,2,3] [] [] t15410 = true := by
  dsimp only [t15410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30626_ok,t30627_ok,t30628_ok,t30629_ok,t30630_ok,t30631_ok]
  decide +kernel
def t15409 : CertTree := (.branch false t30620 [(1,t30621),(3,t30622),(4,t30623),(5,t30624),(8,t30625)])
theorem t15409_ok : checkTreeNode 12 85 8 [1,0,7,0,0,0,6,4,0,2,3] [] [] t15409 = true := by
  dsimp only [t15409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30620_ok,t30621_ok,t30622_ok,t30623_ok,t30624_ok,t30625_ok]
  decide +kernel
def t15408 : CertTree := (.advance 0 2 t30619)
theorem t15408_ok : checkTreeNode 12 85 8 [1,7,0,0,0,0,6,4,0,2,3] [] [] t15408 = true := by
  dsimp only [t15408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30619_ok]
  decide +kernel
def t15407 : CertTree := (.dual 48 [(2,p 0x2e5a502d272689e6962882),(1,p 0x2e5a5025272279a5922082),(2,p 0x172d282279a4922082),(3,p 0x2d291e69638e1882),(1,p 0x34b10840a1082)] [])
theorem t15407_ok : checkTreeNode 12 85 8 [1,0,0,0,0,0,6,4,0,2,3] [7] [] t15407 = true := by
  decide +kernel
def t7202 : CertTree := (.dual 10000 [(64,p 0x5d75d344f18a40c51852882942),(1019,p 0x175d74d13c62902946),(63,p 0x175d34d13c62902946),(128,p 0xbae9a289e2948),(382,p 0xbae8a279a2948),(382,p 0x2e9a279a314a),(64,p 0x2a9a279a314a),(382,p 0x294a2279a294a)] [])
theorem t7202_ok : checkTreeNode 12 85 7 [1,3,6,5,0,0,0,0,0,0,2] [] [] t7202 = true := by
  decide +kernel
def t7201 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394834518828c2),(1,p 0xbaeba689e31482c418820c2),(2,p 0xbaeba289e314824418820c2),(3,p 0xbae8a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t7201_ok : checkTreeNode 12 85 7 [1,3,0,5,0,0,0,0,0,0,2] [6] [] t7201 = true := by
  decide +kernel
def t7192 : CertTree := (.dual 48 [(2,p 0xba689e6962882),(1,p 0x9a279a5922082),(2,p 0x8a279a4922082),(3,p 0x89e69638e1882),(1,p 0xf34b10840a1082)] [])
theorem t7192_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,0,4,6,2,3] [] [] t7192 = true := by
  decide +kernel
def t7191 : CertTree := (.branch false t15407 [(1,t15408),(2,t15409),(3,t15410),(4,t15411),(5,t15412),(8,t15413)])
theorem t7191_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,6,4,0,2,3] [] [] t7191 = true := by
  dsimp only [t7191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15407_ok,t15408_ok,t15409_ok,t15410_ok,t15411_ok,t15412_ok,t15413_ok]
  decide +kernel
end Pure12L85
