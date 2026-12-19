import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211207 : CertTree := (.conflictDup 3 6 8 11)
theorem t211207_ok : checkTreeNode 12 85 19 [3,1,13,12,7,9,6,5,18,8,2] [] [] t211207 = true := by
  decide +kernel
def t211206 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211206_ok : checkTreeNode 12 85 19 [3,1,13,12,7,9,6,5,0,8,2] [18] [] t211206 = true := by
  decide +kernel
def t211105 : CertTree := (.branch false t211206 [(8,t211207)])
theorem t211105_ok : checkTreeNode 12 85 18 [3,1,13,12,7,9,6,5,0,8,2] [] [] t211105 = true := by
  dsimp only [t211105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211206_ok,t211207_ok]
  decide +kernel
def t210839 : CertTree := (.advance 0 3 t211105)
theorem t210839_ok : checkTreeNode 12 85 17 [3,1,13,12,7,9,6,5,0,8,2] [] [] t210839 = true := by
  dsimp only [t210839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211105_ok]
  decide +kernel
def t210033 : CertTree := (.advance 4 6 t210839)
theorem t210033_ok : checkTreeNode 12 85 16 [3,1,13,12,7,9,6,5,0,8,2] [] [] t210033 = true := by
  dsimp only [t210033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210839_ok]
  decide +kernel
def t207425 : CertTree := (.conflictDup 1 4 8 11)
theorem t207425_ok : checkTreeNode 12 85 15 [3,1,12,10,8,0,6,5,14,7,2] [] [] t207425 = true := by
  decide +kernel
def t207424 : CertTree := (.conflictDup 2 4 4 6)
theorem t207424_ok : checkTreeNode 12 85 15 [3,1,12,10,8,14,6,5,0,7,2] [] [] t207424 = true := by
  decide +kernel
def t207423 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t207423_ok : checkTreeNode 12 85 15 [3,1,12,10,8,0,6,5,0,7,2] [14] [] t207423 = true := by
  decide +kernel
def t207422 : CertTree := (.conflictDup 1 4 8 10)
theorem t207422_ok : checkTreeNode 12 85 15 [3,1,12,8,10,0,6,5,14,7,2] [] [] t207422 = true := by
  decide +kernel
def t207421 : CertTree := (.conflictDup 2 4 5 7)
theorem t207421_ok : checkTreeNode 12 85 15 [3,1,12,8,10,14,6,5,0,7,2] [] [] t207421 = true := by
  decide +kernel
def t207420 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t207420_ok : checkTreeNode 12 85 15 [3,1,12,8,10,0,6,5,0,7,2] [14] [] t207420 = true := by
  decide +kernel
def t207419 : CertTree := (.conflictDup 4 7 8 10)
theorem t207419_ok : checkTreeNode 12 85 15 [3,1,0,12,9,7,6,5,14,8,2] [] [] t207419 = true := by
  decide +kernel
def t207418 : CertTree := (.conflictDup 0 3 5 8)
theorem t207418_ok : checkTreeNode 12 85 15 [3,1,14,12,9,7,6,5,0,8,2] [] [] t207418 = true := by
  decide +kernel
def t207417 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207417_ok : checkTreeNode 12 85 15 [3,1,0,12,9,7,6,5,0,8,2] [14] [] t207417 = true := by
  decide +kernel
def t207416 : CertTree := (.conflictDup 4 6 7 9)
theorem t207416_ok : checkTreeNode 12 85 15 [3,1,0,9,12,7,6,5,14,8,2] [] [] t207416 = true := by
  decide +kernel
def t207415 : CertTree := (.conflictDup 0 3 5 8)
theorem t207415_ok : checkTreeNode 12 85 15 [3,1,14,9,12,7,6,5,0,8,2] [] [] t207415 = true := by
  decide +kernel
def t207414 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207414_ok : checkTreeNode 12 85 15 [3,1,0,9,12,7,6,5,0,8,2] [14] [] t207414 = true := by
  decide +kernel
def t207413 : CertTree := (.advance 5 7 t210033)
theorem t207413_ok : checkTreeNode 12 85 15 [3,1,13,12,7,9,6,5,0,8,2] [] [] t207413 = true := by
  dsimp only [t207413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210033_ok]
  decide +kernel
def t200148 : CertTree := (.conflictDup 3 5 8 11)
theorem t200148_ok : checkTreeNode 12 85 14 [3,1,0,12,10,8,6,5,13,7,2] [] [] t200148 = true := by
  decide +kernel
def t200147 : CertTree := (.conflictDup 1 3 5 7)
theorem t200147_ok : checkTreeNode 12 85 14 [3,1,13,12,10,8,6,5,0,7,2] [] [] t200147 = true := by
  decide +kernel
def t200146 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200146_ok : checkTreeNode 12 85 14 [3,1,0,12,10,8,6,5,0,7,2] [13] [] t200146 = true := by
  decide +kernel
def t200145 : CertTree := (.conflictDup 3 5 8 11)
theorem t200145_ok : checkTreeNode 12 85 14 [3,1,0,10,12,8,6,5,13,7,2] [] [] t200145 = true := by
  decide +kernel
def t200144 : CertTree := (.conflictDup 1 3 5 7)
theorem t200144_ok : checkTreeNode 12 85 14 [3,1,13,10,12,8,6,5,0,7,2] [] [] t200144 = true := by
  decide +kernel
def t200143 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200143_ok : checkTreeNode 12 85 14 [3,1,0,10,12,8,6,5,0,7,2] [13] [] t200143 = true := by
  decide +kernel
def t200142 : CertTree := (.conflictDup 3 5 8 10)
theorem t200142_ok : checkTreeNode 12 85 14 [3,1,0,12,8,10,6,5,13,7,2] [] [] t200142 = true := by
  decide +kernel
def t200141 : CertTree := (.conflictDup 0 4 4 8)
theorem t200141_ok : checkTreeNode 12 85 14 [3,1,13,12,8,10,6,5,0,7,2] [] [] t200141 = true := by
  decide +kernel
def t200140 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200140_ok : checkTreeNode 12 85 14 [3,1,0,12,8,10,6,5,0,7,2] [13] [] t200140 = true := by
  decide +kernel
def t200139 : CertTree := (.conflictDup 4 6 8 11)
theorem t200139_ok : checkTreeNode 12 85 14 [3,1,0,10,8,13,6,5,12,7,2] [] [] t200139 = true := by
  decide +kernel
def t200138 : CertTree := (.conflictDup 1 4 7 10)
theorem t200138_ok : checkTreeNode 12 85 14 [3,1,13,10,8,0,6,5,12,7,2] [] [] t200138 = true := by
  decide +kernel
def t200137 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200137_ok : checkTreeNode 12 85 14 [3,1,0,10,8,0,6,5,12,7,2] [13] [] t200137 = true := by
  decide +kernel
def t200136 : CertTree := (.branch false t207423 [(5,t207424),(8,t207425)])
theorem t200136_ok : checkTreeNode 12 85 14 [3,1,12,10,8,0,6,5,0,7,2] [] [] t200136 = true := by
  dsimp only [t200136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207423_ok,t207424_ok,t207425_ok]
  decide +kernel
def t200135 : CertTree := (.conflictDup 4 6 8 11)
theorem t200135_ok : checkTreeNode 12 85 14 [3,1,0,8,12,10,6,5,13,7,2] [] [] t200135 = true := by
  decide +kernel
def t200134 : CertTree := (.conflictDup 2 4 5 8)
theorem t200134_ok : checkTreeNode 12 85 14 [3,1,13,8,12,10,6,5,0,7,2] [] [] t200134 = true := by
  decide +kernel
def t200133 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200133_ok : checkTreeNode 12 85 14 [3,1,0,8,12,10,6,5,0,7,2] [13] [] t200133 = true := by
  decide +kernel
def t200132 : CertTree := (.conflictDup 5 7 8 10)
theorem t200132_ok : checkTreeNode 12 85 14 [3,1,0,8,10,13,6,5,12,7,2] [] [] t200132 = true := by
  decide +kernel
def t200131 : CertTree := (.conflictDup 2 4 8 11)
theorem t200131_ok : checkTreeNode 12 85 14 [3,1,13,8,10,0,6,5,12,7,2] [] [] t200131 = true := by
  decide +kernel
def t200130 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200130_ok : checkTreeNode 12 85 14 [3,1,0,8,10,0,6,5,12,7,2] [13] [] t200130 = true := by
  decide +kernel
def t200129 : CertTree := (.branch false t207420 [(5,t207421),(8,t207422)])
theorem t200129_ok : checkTreeNode 12 85 14 [3,1,12,8,10,0,6,5,0,7,2] [] [] t200129 = true := by
  dsimp only [t200129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207420_ok,t207421_ok,t207422_ok]
  decide +kernel
def t200128 : CertTree := (.branch false t207417 [(2,t207418),(8,t207419)])
theorem t200128_ok : checkTreeNode 12 85 14 [3,1,0,12,9,7,6,5,0,8,2] [] [] t200128 = true := by
  dsimp only [t200128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207417_ok,t207418_ok,t207419_ok]
  decide +kernel
def t200127 : CertTree := (.branch false t207414 [(2,t207415),(8,t207416)])
theorem t200127_ok : checkTreeNode 12 85 14 [3,1,0,9,12,7,6,5,0,8,2] [] [] t200127 = true := by
  dsimp only [t200127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207414_ok,t207415_ok,t207416_ok]
  decide +kernel
def t200126 : CertTree := (.conflictDup 3 6 7 11)
theorem t200126_ok : checkTreeNode 12 85 14 [3,1,0,12,7,9,6,5,13,8,2] [] [] t200126 = true := by
  decide +kernel
def t200125 : CertTree := (.advance 1 3 t207413)
theorem t200125_ok : checkTreeNode 12 85 14 [3,1,13,12,7,9,6,5,0,8,2] [] [] t200125 = true := by
  dsimp only [t200125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207413_ok]
  decide +kernel
def t200124 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200124_ok : checkTreeNode 12 85 14 [3,1,0,12,7,9,6,5,0,8,2] [13] [] t200124 = true := by
  decide +kernel
def t200123 : CertTree := (.conflictDup 5 8 8 11)
theorem t200123_ok : checkTreeNode 12 85 14 [3,1,0,9,7,12,6,5,13,8,2] [] [] t200123 = true := by
  decide +kernel
def t200122 : CertTree := (.conflictDup 1 4 5 8)
theorem t200122_ok : checkTreeNode 12 85 14 [3,1,13,9,7,12,6,5,0,8,2] [] [] t200122 = true := by
  decide +kernel
def t200121 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200121_ok : checkTreeNode 12 85 14 [3,1,0,9,7,12,6,5,0,8,2] [13] [] t200121 = true := by
  decide +kernel
def t200120 : CertTree := (.conflictDup 4 6 8 10)
theorem t200120_ok : checkTreeNode 12 85 14 [3,1,0,7,12,9,6,5,13,8,2] [] [] t200120 = true := by
  decide +kernel
def t200119 : CertTree := (.conflictDup 2 4 5 8)
theorem t200119_ok : checkTreeNode 12 85 14 [3,1,13,7,12,9,6,5,0,8,2] [] [] t200119 = true := by
  decide +kernel
def t200118 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200118_ok : checkTreeNode 12 85 14 [3,1,0,7,12,9,6,5,0,8,2] [13] [] t200118 = true := by
  decide +kernel
def t200117 : CertTree := (.conflictDup 5 8 8 11)
theorem t200117_ok : checkTreeNode 12 85 14 [3,1,0,7,9,12,6,5,13,8,2] [] [] t200117 = true := by
  decide +kernel
def t200116 : CertTree := (.conflictDup 1 4 4 6)
theorem t200116_ok : checkTreeNode 12 85 14 [3,1,13,7,9,12,6,5,0,8,2] [] [] t200116 = true := by
  decide +kernel
def t200115 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200115_ok : checkTreeNode 12 85 14 [3,1,0,7,9,12,6,5,0,8,2] [13] [] t200115 = true := by
  decide +kernel
def t183221 : CertTree := (.conflictDup 5 8 8 10)
theorem t183221_ok : checkTreeNode 12 85 13 [3,1,0,0,10,8,6,5,12,7,2] [] [] t183221 = true := by
  decide +kernel
def t183220 : CertTree := (.branch false t200146 [(2,t200147),(8,t200148)])
theorem t183220_ok : checkTreeNode 12 85 13 [3,1,0,12,10,8,6,5,0,7,2] [] [] t183220 = true := by
  dsimp only [t183220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200146_ok,t200147_ok,t200148_ok]
  decide +kernel
def t183219 : CertTree := (.dual 10000 [(3333,p 0x5494a02108),(6667,p 0x2108)] [])
theorem t183219_ok : checkTreeNode 12 85 13 [3,1,12,0,10,8,6,5,0,7,2] [] [] t183219 = true := by
  decide +kernel
def t183218 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t183218_ok : checkTreeNode 12 85 13 [3,1,0,0,10,8,6,5,0,7,2] [12] [] t183218 = true := by
  decide +kernel
def t183217 : CertTree := (.conflictDup 5 8 8 10)
theorem t183217_ok : checkTreeNode 12 85 13 [3,1,0,10,0,8,6,5,12,7,2] [] [] t183217 = true := by
  decide +kernel
def t183216 : CertTree := (.branch false t200143 [(2,t200144),(8,t200145)])
theorem t183216_ok : checkTreeNode 12 85 13 [3,1,0,10,12,8,6,5,0,7,2] [] [] t183216 = true := by
  dsimp only [t183216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200143_ok,t200144_ok,t200145_ok]
  decide +kernel
def t183215 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t183215_ok : checkTreeNode 12 85 13 [3,1,12,10,0,8,6,5,0,7,2] [] [] t183215 = true := by
  decide +kernel
def t183214 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t183214_ok : checkTreeNode 12 85 13 [3,1,0,10,0,8,6,5,0,7,2] [12] [] t183214 = true := by
  decide +kernel
def t183213 : CertTree := (.conflictDup 5 8 8 11)
theorem t183213_ok : checkTreeNode 12 85 13 [3,1,0,0,8,10,6,5,12,7,2] [] [] t183213 = true := by
  decide +kernel
def t183212 : CertTree := (.branch false t200140 [(2,t200141),(8,t200142)])
theorem t183212_ok : checkTreeNode 12 85 13 [3,1,0,12,8,10,6,5,0,7,2] [] [] t183212 = true := by
  dsimp only [t183212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200140_ok,t200141_ok,t200142_ok]
  decide +kernel
def t183211 : CertTree := (.conflictDup 0 3 5 7)
theorem t183211_ok : checkTreeNode 12 85 13 [3,1,12,0,8,10,6,5,0,7,2] [] [] t183211 = true := by
  decide +kernel
def t183210 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t183210_ok : checkTreeNode 12 85 13 [3,1,0,0,8,10,6,5,0,7,2] [12] [] t183210 = true := by
  decide +kernel
def t183209 : CertTree := (.branch false t200137 [(2,t200138),(5,t200139)])
theorem t183209_ok : checkTreeNode 12 85 13 [3,1,0,10,8,0,6,5,12,7,2] [] [] t183209 = true := by
  dsimp only [t183209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200137_ok,t200138_ok,t200139_ok]
  decide +kernel
def t183208 : CertTree := (.conflictDup 3 5 5 7)
theorem t183208_ok : checkTreeNode 12 85 13 [3,1,0,10,8,12,6,5,0,7,2] [] [] t183208 = true := by
  decide +kernel
def t183207 : CertTree := (.advance 1 3 t200136)
theorem t183207_ok : checkTreeNode 12 85 13 [3,1,12,10,8,0,6,5,0,7,2] [] [] t183207 = true := by
  dsimp only [t183207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200136_ok]
  decide +kernel
def t183206 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t183206_ok : checkTreeNode 12 85 13 [3,1,0,10,8,0,6,5,0,7,2] [12] [] t183206 = true := by
  decide +kernel
def t183205 : CertTree := (.conflictDup 5 8 8 11)
theorem t183205_ok : checkTreeNode 12 85 13 [3,1,0,8,0,10,6,5,12,7,2] [] [] t183205 = true := by
  decide +kernel
def t183204 : CertTree := (.branch false t200133 [(2,t200134),(8,t200135)])
theorem t183204_ok : checkTreeNode 12 85 13 [3,1,0,8,12,10,6,5,0,7,2] [] [] t183204 = true := by
  dsimp only [t183204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200133_ok,t200134_ok,t200135_ok]
  decide +kernel
def t183203 : CertTree := (.conflictDup 1 4 5 8)
theorem t183203_ok : checkTreeNode 12 85 13 [3,1,12,8,0,10,6,5,0,7,2] [] [] t183203 = true := by
  decide +kernel
def t183202 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t183202_ok : checkTreeNode 12 85 13 [3,1,0,8,0,10,6,5,0,7,2] [12] [] t183202 = true := by
  decide +kernel
def t183201 : CertTree := (.branch false t200130 [(2,t200131),(5,t200132)])
theorem t183201_ok : checkTreeNode 12 85 13 [3,1,0,8,10,0,6,5,12,7,2] [] [] t183201 = true := by
  dsimp only [t183201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200130_ok,t200131_ok,t200132_ok]
  decide +kernel
def t183200 : CertTree := (.conflictDup 3 5 5 7)
theorem t183200_ok : checkTreeNode 12 85 13 [3,1,0,8,10,12,6,5,0,7,2] [] [] t183200 = true := by
  decide +kernel
def t183199 : CertTree := (.advance 1 3 t200129)
theorem t183199_ok : checkTreeNode 12 85 13 [3,1,12,8,10,0,6,5,0,7,2] [] [] t183199 = true := by
  dsimp only [t183199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200129_ok]
  decide +kernel
def t183198 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t183198_ok : checkTreeNode 12 85 13 [3,1,0,8,10,0,6,5,0,7,2] [12] [] t183198 = true := by
  decide +kernel
def t183197 : CertTree := (.conflictDup 4 7 8 11)
theorem t183197_ok : checkTreeNode 12 85 13 [3,1,0,0,9,7,6,5,12,8,2] [] [] t183197 = true := by
  decide +kernel
def t183196 : CertTree := (.advance 5 7 t200128)
theorem t183196_ok : checkTreeNode 12 85 13 [3,1,0,12,9,7,6,5,0,8,2] [] [] t183196 = true := by
  dsimp only [t183196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200128_ok]
  decide +kernel
def t183195 : CertTree := (.conflictDup 1 3 5 7)
theorem t183195_ok : checkTreeNode 12 85 13 [3,1,12,0,9,7,6,5,0,8,2] [] [] t183195 = true := by
  decide +kernel
def t183194 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t183194_ok : checkTreeNode 12 85 13 [3,1,0,0,9,7,6,5,0,8,2] [12] [] t183194 = true := by
  decide +kernel
def t183193 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t183193_ok : checkTreeNode 12 85 13 [3,1,0,9,0,7,6,5,12,8,2] [] [] t183193 = true := by
  decide +kernel
def t183192 : CertTree := (.advance 5 7 t200127)
theorem t183192_ok : checkTreeNode 12 85 13 [3,1,0,9,12,7,6,5,0,8,2] [] [] t183192 = true := by
  dsimp only [t183192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200127_ok]
  decide +kernel
def t183191 : CertTree := (.conflictDup 1 3 5 7)
theorem t183191_ok : checkTreeNode 12 85 13 [3,1,12,9,0,7,6,5,0,8,2] [] [] t183191 = true := by
  decide +kernel
def t183190 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t183190_ok : checkTreeNode 12 85 13 [3,1,0,9,0,7,6,5,0,8,2] [12] [] t183190 = true := by
  decide +kernel
def t183189 : CertTree := (.conflictDup 4 7 8 11)
theorem t183189_ok : checkTreeNode 12 85 13 [3,1,0,0,7,9,6,5,12,8,2] [] [] t183189 = true := by
  decide +kernel
def t183188 : CertTree := (.branch false t200124 [(2,t200125),(8,t200126)])
theorem t183188_ok : checkTreeNode 12 85 13 [3,1,0,12,7,9,6,5,0,8,2] [] [] t183188 = true := by
  dsimp only [t183188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200124_ok,t200125_ok,t200126_ok]
  decide +kernel
def t183187 : CertTree := (.conflictDup 0 3 4 6)
theorem t183187_ok : checkTreeNode 12 85 13 [3,1,12,0,7,9,6,5,0,8,2] [] [] t183187 = true := by
  decide +kernel
def t183186 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t183186_ok : checkTreeNode 12 85 13 [3,1,0,0,7,9,6,5,0,8,2] [12] [] t183186 = true := by
  decide +kernel
def t183185 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t183185_ok : checkTreeNode 12 85 13 [3,1,0,9,7,0,6,5,12,8,2] [] [] t183185 = true := by
  decide +kernel
def t183184 : CertTree := (.branch false t200121 [(2,t200122),(8,t200123)])
theorem t183184_ok : checkTreeNode 12 85 13 [3,1,0,9,7,12,6,5,0,8,2] [] [] t183184 = true := by
  dsimp only [t183184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200121_ok,t200122_ok,t200123_ok]
  decide +kernel
def t183183 : CertTree := (.conflictDup 0 3 3 5)
theorem t183183_ok : checkTreeNode 12 85 13 [3,1,12,9,7,0,6,5,0,8,2] [] [] t183183 = true := by
  decide +kernel
def t183182 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t183182_ok : checkTreeNode 12 85 13 [3,1,0,9,7,0,6,5,0,8,2] [12] [] t183182 = true := by
  decide +kernel
def t183181 : CertTree := (.conflictDup 5 8 8 10)
theorem t183181_ok : checkTreeNode 12 85 13 [3,1,0,7,0,9,6,5,12,8,2] [] [] t183181 = true := by
  decide +kernel
def t183180 : CertTree := (.branch false t200118 [(2,t200119),(8,t200120)])
theorem t183180_ok : checkTreeNode 12 85 13 [3,1,0,7,12,9,6,5,0,8,2] [] [] t183180 = true := by
  dsimp only [t183180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200118_ok,t200119_ok,t200120_ok]
  decide +kernel
def t183179 : CertTree := (.conflictDup 1 4 5 8)
theorem t183179_ok : checkTreeNode 12 85 13 [3,1,12,7,0,9,6,5,0,8,2] [] [] t183179 = true := by
  decide +kernel
def t183178 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t183178_ok : checkTreeNode 12 85 13 [3,1,0,7,0,9,6,5,0,8,2] [12] [] t183178 = true := by
  decide +kernel
def t183177 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t183177_ok : checkTreeNode 12 85 13 [3,1,0,7,9,0,6,5,12,8,2] [] [] t183177 = true := by
  decide +kernel
def t183176 : CertTree := (.branch false t200115 [(2,t200116),(8,t200117)])
theorem t183176_ok : checkTreeNode 12 85 13 [3,1,0,7,9,12,6,5,0,8,2] [] [] t183176 = true := by
  dsimp only [t183176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200115_ok,t200116_ok,t200117_ok]
  decide +kernel
def t183175 : CertTree := (.conflictDup 0 3 3 5)
theorem t183175_ok : checkTreeNode 12 85 13 [3,1,12,7,9,0,6,5,0,8,2] [] [] t183175 = true := by
  decide +kernel
def t183174 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t183174_ok : checkTreeNode 12 85 13 [3,1,0,7,9,0,6,5,0,8,2] [12] [] t183174 = true := by
  decide +kernel
def t153179 : CertTree := (.branch false t183218 [(2,t183219),(3,t183220),(8,t183221)])
theorem t153179_ok : checkTreeNode 12 85 12 [3,1,0,0,10,8,6,5,0,7,2] [] [] t153179 = true := by
  dsimp only [t153179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183218_ok,t183219_ok,t183220_ok,t183221_ok]
  decide +kernel
def t153178 : CertTree := (.branch false t183214 [(2,t183215),(4,t183216),(8,t183217)])
theorem t153178_ok : checkTreeNode 12 85 12 [3,1,0,10,0,8,6,5,0,7,2] [] [] t153178 = true := by
  dsimp only [t153178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183214_ok,t183215_ok,t183216_ok,t183217_ok]
  decide +kernel
def t153177 : CertTree := (.branch false t183210 [(2,t183211),(3,t183212),(8,t183213)])
theorem t153177_ok : checkTreeNode 12 85 12 [3,1,0,0,8,10,6,5,0,7,2] [] [] t153177 = true := by
  dsimp only [t153177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183210_ok,t183211_ok,t183212_ok,t183213_ok]
  decide +kernel
def t153176 : CertTree := (.branch false t183206 [(2,t183207),(5,t183208),(8,t183209)])
theorem t153176_ok : checkTreeNode 12 85 12 [3,1,0,10,8,0,6,5,0,7,2] [] [] t153176 = true := by
  dsimp only [t153176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183206_ok,t183207_ok,t183208_ok,t183209_ok]
  decide +kernel
def t153175 : CertTree := (.branch false t183202 [(2,t183203),(4,t183204),(8,t183205)])
theorem t153175_ok : checkTreeNode 12 85 12 [3,1,0,8,0,10,6,5,0,7,2] [] [] t153175 = true := by
  dsimp only [t153175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183202_ok,t183203_ok,t183204_ok,t183205_ok]
  decide +kernel
def t153174 : CertTree := (.branch false t183198 [(2,t183199),(5,t183200),(8,t183201)])
theorem t153174_ok : checkTreeNode 12 85 12 [3,1,0,8,10,0,6,5,0,7,2] [] [] t153174 = true := by
  dsimp only [t153174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183198_ok,t183199_ok,t183200_ok,t183201_ok]
  decide +kernel
def t153173 : CertTree := (.branch false t183194 [(2,t183195),(3,t183196),(8,t183197)])
theorem t153173_ok : checkTreeNode 12 85 12 [3,1,0,0,9,7,6,5,0,8,2] [] [] t153173 = true := by
  dsimp only [t153173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183194_ok,t183195_ok,t183196_ok,t183197_ok]
  decide +kernel
def t153172 : CertTree := (.branch false t183190 [(2,t183191),(4,t183192),(8,t183193)])
theorem t153172_ok : checkTreeNode 12 85 12 [3,1,0,9,0,7,6,5,0,8,2] [] [] t153172 = true := by
  dsimp only [t153172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183190_ok,t183191_ok,t183192_ok,t183193_ok]
  decide +kernel
def t153171 : CertTree := (.branch false t183186 [(2,t183187),(3,t183188),(8,t183189)])
theorem t153171_ok : checkTreeNode 12 85 12 [3,1,0,0,7,9,6,5,0,8,2] [] [] t153171 = true := by
  dsimp only [t153171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183186_ok,t183187_ok,t183188_ok,t183189_ok]
  decide +kernel
def t153170 : CertTree := (.branch false t183182 [(2,t183183),(5,t183184),(8,t183185)])
theorem t153170_ok : checkTreeNode 12 85 12 [3,1,0,9,7,0,6,5,0,8,2] [] [] t153170 = true := by
  dsimp only [t153170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183182_ok,t183183_ok,t183184_ok,t183185_ok]
  decide +kernel
def t153169 : CertTree := (.branch false t183178 [(2,t183179),(4,t183180),(8,t183181)])
theorem t153169_ok : checkTreeNode 12 85 12 [3,1,0,7,0,9,6,5,0,8,2] [] [] t153169 = true := by
  dsimp only [t153169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183178_ok,t183179_ok,t183180_ok,t183181_ok]
  decide +kernel
def t153168 : CertTree := (.branch false t183174 [(2,t183175),(5,t183176),(8,t183177)])
theorem t153168_ok : checkTreeNode 12 85 12 [3,1,0,7,9,0,6,5,0,8,2] [] [] t153168 = true := by
  dsimp only [t153168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183174_ok,t183175_ok,t183176_ok,t183177_ok]
  decide +kernel
def t113518 : CertTree := (.conflictDup 5 8 8 11)
theorem t113518_ok : checkTreeNode 12 85 11 [3,1,0,0,0,8,6,5,10,7,2] [] [] t113518 = true := by
  decide +kernel
def t113517 : CertTree := (.advance 6 8 t153179)
theorem t113517_ok : checkTreeNode 12 85 11 [3,1,0,0,10,8,6,5,0,7,2] [] [] t113517 = true := by
  dsimp only [t113517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153179_ok]
  decide +kernel
def t113516 : CertTree := (.advance 6 8 t153178)
theorem t113516_ok : checkTreeNode 12 85 11 [3,1,0,10,0,8,6,5,0,7,2] [] [] t113516 = true := by
  dsimp only [t113516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153178_ok]
  decide +kernel
def t113515 : CertTree := (.conflictDup 1 3 6 8)
theorem t113515_ok : checkTreeNode 12 85 11 [3,1,10,0,0,8,6,5,0,7,2] [] [] t113515 = true := by
  decide +kernel
def t113514 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t113514_ok : checkTreeNode 12 85 11 [3,1,0,0,0,8,6,5,0,7,2] [10] [] t113514 = true := by
  decide +kernel
def t113513 : CertTree := (.dual 10002 [(909,p 0x890628d2c518820c2),(455,p 0x890628d24418820c2),(454,p 0x318c)] [])
theorem t113513_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,6,5,10,7,2] [] [] t113513 = true := by
  decide +kernel
def t113512 : CertTree := (.advance 6 8 t153177)
theorem t113512_ok : checkTreeNode 12 85 11 [3,1,0,0,8,10,6,5,0,7,2] [] [] t113512 = true := by
  dsimp only [t113512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153177_ok]
  decide +kernel
def t113511 : CertTree := (.advance 6 8 t153176)
theorem t113511_ok : checkTreeNode 12 85 11 [3,1,0,10,8,0,6,5,0,7,2] [] [] t113511 = true := by
  dsimp only [t113511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153176_ok]
  decide +kernel
def t113510 : CertTree := (.conflictDup 1 3 6 8)
theorem t113510_ok : checkTreeNode 12 85 11 [3,1,10,0,8,0,6,5,0,7,2] [] [] t113510 = true := by
  decide +kernel
def t113509 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t113509_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,6,5,0,7,2] [10] [] t113509 = true := by
  decide +kernel
def t113508 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t113508_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,6,5,10,7,2] [] [] t113508 = true := by
  decide +kernel
def t113507 : CertTree := (.advance 6 8 t153175)
theorem t113507_ok : checkTreeNode 12 85 11 [3,1,0,8,0,10,6,5,0,7,2] [] [] t113507 = true := by
  dsimp only [t113507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153175_ok]
  decide +kernel
def t113506 : CertTree := (.advance 6 8 t153174)
theorem t113506_ok : checkTreeNode 12 85 11 [3,1,0,8,10,0,6,5,0,7,2] [] [] t113506 = true := by
  dsimp only [t113506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153174_ok]
  decide +kernel
def t113505 : CertTree := (.conflictDup 1 3 6 8)
theorem t113505_ok : checkTreeNode 12 85 11 [3,1,10,8,0,0,6,5,0,7,2] [] [] t113505 = true := by
  decide +kernel
def t113504 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t113504_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,6,5,0,7,2] [10] [] t113504 = true := by
  decide +kernel
def t113503 : CertTree := (.advance 6 8 t153173)
theorem t113503_ok : checkTreeNode 12 85 11 [3,1,0,0,9,7,6,5,0,8,2] [] [] t113503 = true := by
  dsimp only [t113503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153173_ok]
  decide +kernel
def t113502 : CertTree := (.advance 6 8 t153172)
theorem t113502_ok : checkTreeNode 12 85 11 [3,1,0,9,0,7,6,5,0,8,2] [] [] t113502 = true := by
  dsimp only [t113502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153172_ok]
  decide +kernel
def t113501 : CertTree := (.advance 6 8 t153171)
theorem t113501_ok : checkTreeNode 12 85 11 [3,1,0,0,7,9,6,5,0,8,2] [] [] t113501 = true := by
  dsimp only [t113501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153171_ok]
  decide +kernel
def t113500 : CertTree := (.advance 6 8 t153170)
theorem t113500_ok : checkTreeNode 12 85 11 [3,1,0,9,7,0,6,5,0,8,2] [] [] t113500 = true := by
  dsimp only [t113500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153170_ok]
  decide +kernel
def t113499 : CertTree := (.advance 6 8 t153169)
theorem t113499_ok : checkTreeNode 12 85 11 [3,1,0,7,0,9,6,5,0,8,2] [] [] t113499 = true := by
  dsimp only [t113499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153169_ok]
  decide +kernel
def t113498 : CertTree := (.advance 6 8 t153168)
theorem t113498_ok : checkTreeNode 12 85 11 [3,1,0,7,9,0,6,5,0,8,2] [] [] t113498 = true := by
  dsimp only [t113498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153168_ok]
  decide +kernel
def t74722 : CertTree := (.branch false t113514 [(2,t113515),(3,t113516),(4,t113517),(8,t113518)])
theorem t74722_ok : checkTreeNode 12 85 10 [3,1,0,0,0,8,6,5,0,7,2] [] [] t74722 = true := by
  dsimp only [t74722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113514_ok,t113515_ok,t113516_ok,t113517_ok,t113518_ok]
  decide +kernel
def t74721 : CertTree := (.branch false t113509 [(2,t113510),(3,t113511),(5,t113512),(8,t113513)])
theorem t74721_ok : checkTreeNode 12 85 10 [3,1,0,0,8,0,6,5,0,7,2] [] [] t74721 = true := by
  dsimp only [t74721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113509_ok,t113510_ok,t113511_ok,t113512_ok,t113513_ok]
  decide +kernel
def t74720 : CertTree := (.branch false t113504 [(2,t113505),(4,t113506),(5,t113507),(8,t113508)])
theorem t74720_ok : checkTreeNode 12 85 10 [3,1,0,8,0,0,6,5,0,7,2] [] [] t74720 = true := by
  dsimp only [t74720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113504_ok,t113505_ok,t113506_ok,t113507_ok,t113508_ok]
  decide +kernel
def t74719 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t74719_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,6,5,9,8,2] [] [] t74719 = true := by
  decide +kernel
def t74718 : CertTree := (.advance 9 11 t113503)
theorem t74718_ok : checkTreeNode 12 85 10 [3,1,0,0,9,7,6,5,0,8,2] [] [] t74718 = true := by
  dsimp only [t74718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113503_ok]
  decide +kernel
def t74717 : CertTree := (.advance 9 11 t113502)
theorem t74717_ok : checkTreeNode 12 85 10 [3,1,0,9,0,7,6,5,0,8,2] [] [] t74717 = true := by
  dsimp only [t74717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113502_ok]
  decide +kernel
def t74716 : CertTree := (.conflictDup 1 3 9 11)
theorem t74716_ok : checkTreeNode 12 85 10 [3,1,9,0,0,7,6,5,0,8,2] [] [] t74716 = true := by
  decide +kernel
def t74715 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t74715_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,6,5,0,8,2] [9] [] t74715 = true := by
  decide +kernel
def t74714 : CertTree := (.conflictDup 6 8 9 11)
theorem t74714_ok : checkTreeNode 12 85 10 [3,1,0,0,8,7,6,5,0,9,2] [] [] t74714 = true := by
  decide +kernel
def t74713 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t74713_ok : checkTreeNode 12 85 10 [3,1,0,0,8,7,6,5,9,0,2] [] [] t74713 = true := by
  decide +kernel
def t74712 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t74712_ok : checkTreeNode 12 85 10 [3,1,0,9,8,7,6,5,0,0,2] [] [] t74712 = true := by
  decide +kernel
def t74711 : CertTree := (.conflictDup 0 3 5 7)
theorem t74711_ok : checkTreeNode 12 85 10 [3,1,9,0,8,7,6,5,0,0,2] [] [] t74711 = true := by
  decide +kernel
def t74710 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t74710_ok : checkTreeNode 12 85 10 [3,1,0,0,8,7,6,5,0,0,2] [9] [] t74710 = true := by
  decide +kernel
def t74709 : CertTree := (.conflictDup 6 8 9 11)
theorem t74709_ok : checkTreeNode 12 85 10 [3,1,0,8,0,7,6,5,0,9,2] [] [] t74709 = true := by
  decide +kernel
def t74708 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74708_ok : checkTreeNode 12 85 10 [3,1,0,8,0,7,6,5,9,0,2] [] [] t74708 = true := by
  decide +kernel
def t74707 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t74707_ok : checkTreeNode 12 85 10 [3,1,0,8,9,7,6,5,0,0,2] [] [] t74707 = true := by
  decide +kernel
def t74706 : CertTree := (.conflictDup 1 4 5 8)
theorem t74706_ok : checkTreeNode 12 85 10 [3,1,9,8,0,7,6,5,0,0,2] [] [] t74706 = true := by
  decide +kernel
def t74705 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t74705_ok : checkTreeNode 12 85 10 [3,1,0,8,0,7,6,5,0,0,2] [9] [] t74705 = true := by
  decide +kernel
def t74704 : CertTree := (.dual 8 [(1,p 0x990628d2c518820c2)] [])
theorem t74704_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,6,5,9,8,2] [] [] t74704 = true := by
  decide +kernel
def t74703 : CertTree := (.advance 9 11 t113501)
theorem t74703_ok : checkTreeNode 12 85 10 [3,1,0,0,7,9,6,5,0,8,2] [] [] t74703 = true := by
  dsimp only [t74703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113501_ok]
  decide +kernel
def t74702 : CertTree := (.advance 9 11 t113500)
theorem t74702_ok : checkTreeNode 12 85 10 [3,1,0,9,7,0,6,5,0,8,2] [] [] t74702 = true := by
  dsimp only [t74702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113500_ok]
  decide +kernel
def t74701 : CertTree := (.conflictDup 1 3 9 11)
theorem t74701_ok : checkTreeNode 12 85 10 [3,1,9,0,7,0,6,5,0,8,2] [] [] t74701 = true := by
  decide +kernel
def t74700 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t74700_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,6,5,0,8,2] [9] [] t74700 = true := by
  decide +kernel
def t74699 : CertTree := (.conflictDup 6 8 9 11)
theorem t74699_ok : checkTreeNode 12 85 10 [3,1,0,0,7,8,6,5,0,9,2] [] [] t74699 = true := by
  decide +kernel
def t74698 : CertTree := (.conflictDup 5 7 7 9)
theorem t74698_ok : checkTreeNode 12 85 10 [3,1,0,0,7,8,6,5,9,0,2] [] [] t74698 = true := by
  decide +kernel
def t74697 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t74697_ok : checkTreeNode 12 85 10 [3,1,0,9,7,8,6,5,0,0,2] [] [] t74697 = true := by
  decide +kernel
def t74696 : CertTree := (.dual 10000 [(625,p 0x5d72d2812938949868c41862082902),(1875,p 0x174c94a02108),(1250,p 0x5c94a42108)] [])
theorem t74696_ok : checkTreeNode 12 85 10 [3,1,9,0,7,8,6,5,0,0,2] [] [] t74696 = true := by
  decide +kernel
def t74695 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t74695_ok : checkTreeNode 12 85 10 [3,1,0,0,7,8,6,5,0,0,2] [9] [] t74695 = true := by
  decide +kernel
def t74694 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t74694_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,6,5,9,8,2] [] [] t74694 = true := by
  decide +kernel
def t74693 : CertTree := (.advance 9 11 t113499)
theorem t74693_ok : checkTreeNode 12 85 10 [3,1,0,7,0,9,6,5,0,8,2] [] [] t74693 = true := by
  dsimp only [t74693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113499_ok]
  decide +kernel
def t74692 : CertTree := (.advance 9 11 t113498)
theorem t74692_ok : checkTreeNode 12 85 10 [3,1,0,7,9,0,6,5,0,8,2] [] [] t74692 = true := by
  dsimp only [t74692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113498_ok]
  decide +kernel
def t74691 : CertTree := (.conflictDup 1 3 9 11)
theorem t74691_ok : checkTreeNode 12 85 10 [3,1,9,7,0,0,6,5,0,8,2] [] [] t74691 = true := by
  decide +kernel
def t74690 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t74690_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,6,5,0,8,2] [9] [] t74690 = true := by
  decide +kernel
def t74689 : CertTree := (.conflictDup 6 8 9 11)
theorem t74689_ok : checkTreeNode 12 85 10 [3,1,0,7,0,8,6,5,0,9,2] [] [] t74689 = true := by
  decide +kernel
def t74688 : CertTree := (.conflictDup 5 7 7 9)
theorem t74688_ok : checkTreeNode 12 85 10 [3,1,0,7,0,8,6,5,9,0,2] [] [] t74688 = true := by
  decide +kernel
def t74687 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t74687_ok : checkTreeNode 12 85 10 [3,1,0,7,9,8,6,5,0,0,2] [] [] t74687 = true := by
  decide +kernel
def t74686 : CertTree := (.dual 4 [(1,p 0x174c94a0314a),(1,p 0x5c94a4314a)] [])
theorem t74686_ok : checkTreeNode 12 85 10 [3,1,9,7,0,8,6,5,0,0,2] [] [] t74686 = true := by
  decide +kernel
def t74685 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t74685_ok : checkTreeNode 12 85 10 [3,1,0,7,0,8,6,5,0,0,2] [9] [] t74685 = true := by
  decide +kernel
def t40216 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t40216_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,6,5,8,7,2] [] [] t40216 = true := by
  decide +kernel
def t40215 : CertTree := (.advance 9 11 t74722)
theorem t40215_ok : checkTreeNode 12 85 9 [3,1,0,0,0,8,6,5,0,7,2] [] [] t40215 = true := by
  dsimp only [t40215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74722_ok]
  decide +kernel
def t40214 : CertTree := (.advance 9 11 t74721)
theorem t40214_ok : checkTreeNode 12 85 9 [3,1,0,0,8,0,6,5,0,7,2] [] [] t40214 = true := by
  dsimp only [t40214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74721_ok]
  decide +kernel
def t40213 : CertTree := (.advance 9 11 t74720)
theorem t40213_ok : checkTreeNode 12 85 9 [3,1,0,8,0,0,6,5,0,7,2] [] [] t40213 = true := by
  dsimp only [t40213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74720_ok]
  decide +kernel
def t40212 : CertTree := (.conflictDup 1 3 9 11)
theorem t40212_ok : checkTreeNode 12 85 9 [3,1,8,0,0,0,6,5,0,7,2] [] [] t40212 = true := by
  decide +kernel
def t40211 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t40211_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,6,5,0,7,2] [8] [] t40211 = true := by
  decide +kernel
def t40210 : CertTree := (.branch false t74715 [(2,t74716),(3,t74717),(4,t74718),(8,t74719)])
theorem t40210_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,6,5,0,8,2] [] [] t40210 = true := by
  dsimp only [t40210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74715_ok,t74716_ok,t74717_ok,t74718_ok,t74719_ok]
  decide +kernel
def t40209 : CertTree := (.conflictDup 5 7 7 9)
theorem t40209_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,6,5,8,0,2] [] [] t40209 = true := by
  decide +kernel
def t40208 : CertTree := (.branch false t74710 [(2,t74711),(3,t74712),(8,t74713),(9,t74714)])
theorem t40208_ok : checkTreeNode 12 85 9 [3,1,0,0,8,7,6,5,0,0,2] [] [] t40208 = true := by
  dsimp only [t40208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74710_ok,t74711_ok,t74712_ok,t74713_ok,t74714_ok]
  decide +kernel
def t40207 : CertTree := (.branch false t74705 [(2,t74706),(4,t74707),(8,t74708),(9,t74709)])
theorem t40207_ok : checkTreeNode 12 85 9 [3,1,0,8,0,7,6,5,0,0,2] [] [] t40207 = true := by
  dsimp only [t40207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74705_ok,t74706_ok,t74707_ok,t74708_ok,t74709_ok]
  decide +kernel
def t40206 : CertTree := (.dual 9999 [(250,p 0x175cb4a05a4e2d262688e41872083902),(937,p 0x5d525281a48841842082102),(688,p 0x5d525281a2108),(937,p 0x5d325281a2108),(375,p 0x2d4a162108)] [])
theorem t40206_ok : checkTreeNode 12 85 9 [3,1,8,0,0,7,6,5,0,0,2] [] [] t40206 = true := by
  decide +kernel
def t40205 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t40205_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,6,5,0,0,2] [8] [] t40205 = true := by
  decide +kernel
def t40204 : CertTree := (.branch false t74700 [(2,t74701),(3,t74702),(5,t74703),(8,t74704)])
theorem t40204_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,6,5,0,8,2] [] [] t40204 = true := by
  dsimp only [t40204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74700_ok,t74701_ok,t74702_ok,t74703_ok,t74704_ok]
  decide +kernel
def t40203 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40203_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,6,5,8,0,2] [] [] t40203 = true := by
  decide +kernel
def t40202 : CertTree := (.branch false t74695 [(2,t74696),(3,t74697),(8,t74698),(9,t74699)])
theorem t40202_ok : checkTreeNode 12 85 9 [3,1,0,0,7,8,6,5,0,0,2] [] [] t40202 = true := by
  dsimp only [t40202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74695_ok,t74696_ok,t74697_ok,t74698_ok,t74699_ok]
  decide +kernel
def t40201 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t40201_ok : checkTreeNode 12 85 9 [3,1,0,8,7,0,6,5,0,0,2] [] [] t40201 = true := by
  decide +kernel
def t40200 : CertTree := (.dual 10000 [(270,p 0x175cb4a0524e4c831468a41852082902),(811,p 0x175cb4a04a4e44831468a41852082902),(270,p 0xba64a503c63142108),(1352,p 0x5c94a4318c)] [])
theorem t40200_ok : checkTreeNode 12 85 9 [3,1,8,0,7,0,6,5,0,0,2] [] [] t40200 = true := by
  decide +kernel
def t40199 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t40199_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,6,5,0,0,2] [8] [] t40199 = true := by
  decide +kernel
def t40198 : CertTree := (.branch false t74690 [(2,t74691),(4,t74692),(5,t74693),(8,t74694)])
theorem t40198_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,6,5,0,8,2] [] [] t40198 = true := by
  dsimp only [t40198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74690_ok,t74691_ok,t74692_ok,t74693_ok,t74694_ok]
  decide +kernel
def t40197 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t40197_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,6,5,8,0,2] [] [] t40197 = true := by
  decide +kernel
def t40196 : CertTree := (.branch false t74685 [(2,t74686),(4,t74687),(8,t74688),(9,t74689)])
theorem t40196_ok : checkTreeNode 12 85 9 [3,1,0,7,0,8,6,5,0,0,2] [] [] t40196 = true := by
  dsimp only [t40196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74685_ok,t74686_ok,t74687_ok,t74688_ok,t74689_ok]
  decide +kernel
def t40195 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t40195_ok : checkTreeNode 12 85 9 [3,1,0,7,8,0,6,5,0,0,2] [] [] t40195 = true := by
  decide +kernel
def t40194 : CertTree := (.dual 10002 [(55,p 0x175cb4a05a4e4d11ca40c51862883142),(164,p 0x175cb4a05a4e4d11ca40c51852882942),(54,p 0x175cb4a04a4e45118a40c51852882942),(765,p 0x5d72d281293913c62902946),(55,p 0x2eb9494113c62902946),(492,p 0x5cb4a479a2948),(328,p 0x1725291e294a),(218,p 0x2d4a1a294a)] [])
theorem t40194_ok : checkTreeNode 12 85 9 [3,1,8,7,0,0,6,5,0,0,2] [] [] t40194 = true := by
  decide +kernel
def t40193 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t40193_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,6,5,0,0,2] [8] [] t40193 = true := by
  decide +kernel
def t19804 : CertTree := (.branch false t40211 [(2,t40212),(3,t40213),(4,t40214),(5,t40215),(8,t40216)])
theorem t19804_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,6,5,0,7,2] [] [] t19804 = true := by
  dsimp only [t19804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40211_ok,t40212_ok,t40213_ok,t40214_ok,t40215_ok,t40216_ok]
  decide +kernel
def t19803 : CertTree := (.dual 73 [(3,p 0x2e5a922d4816a3954cf2c518828c2),(1,p 0x2e5a922d4816a3933cd2c518828c2),(3,p 0x2e5a922d4816a3933cd2c518820c2),(1,p 0x172d4916a4113cd24418820c2),(2,p 0xb96a48f34b1c318818c2)] [])
theorem t19803_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,6,5,7,0,2] [] [] t19803 = true := by
  decide +kernel
def t19802 : CertTree := (.branch false t40205 [(2,t40206),(3,t40207),(4,t40208),(8,t40209),(9,t40210)])
theorem t19802_ok : checkTreeNode 12 85 8 [3,1,0,0,0,7,6,5,0,0,2] [] [] t19802 = true := by
  dsimp only [t19802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40205_ok,t40206_ok,t40207_ok,t40208_ok,t40209_ok,t40210_ok]
  decide +kernel
def t19801 : CertTree := (.branch false t40199 [(2,t40200),(3,t40201),(5,t40202),(8,t40203),(9,t40204)])
theorem t19801_ok : checkTreeNode 12 85 8 [3,1,0,0,7,0,6,5,0,0,2] [] [] t19801 = true := by
  dsimp only [t19801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40199_ok,t40200_ok,t40201_ok,t40202_ok,t40203_ok,t40204_ok]
  decide +kernel
def t19800 : CertTree := (.branch false t40193 [(2,t40194),(4,t40195),(5,t40196),(8,t40197),(9,t40198)])
theorem t19800_ok : checkTreeNode 12 85 8 [3,1,0,7,0,0,6,5,0,0,2] [] [] t19800 = true := by
  dsimp only [t19800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40193_ok,t40194_ok,t40195_ok,t40196_ok,t40197_ok,t40198_ok]
  decide +kernel
def t19799 : CertTree := (.conflictDup 0 3 6 8)
theorem t19799_ok : checkTreeNode 12 85 8 [3,1,7,0,0,0,6,5,0,0,2] [] [] t19799 = true := by
  decide +kernel
def t19798 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f34518828c2),(1,p 0x5d72d281293913cd2c418820c2),(2,p 0x2eb9694113cd24418820c2),(3,p 0xb96948f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t19798_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,6,5,0,0,2] [7] [] t19798 = true := by
  decide +kernel
def t9086 : CertTree := (.branch false t19798 [(2,t19799),(3,t19800),(4,t19801),(5,t19802),(8,t19803),(9,t19804)])
theorem t9086_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,6,5,0,0,2] [] [] t9086 = true := by
  dsimp only [t9086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19798_ok,t19799_ok,t19800_ok,t19801_ok,t19802_ok,t19803_ok,t19804_ok]
  decide +kernel
end Pure12L85
