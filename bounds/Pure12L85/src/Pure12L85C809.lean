import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t204420 : CertTree := (.conflictDup 0 4 7 10)
theorem t204420_ok : checkTreeNode 12 85 15 [1,3,14,6,9,13,7,5,11,8,2] [] [] t204420 = true := by
  decide +kernel
def t204419 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204419_ok : checkTreeNode 12 85 15 [1,3,0,6,9,13,7,5,11,8,2] [14] [] t204419 = true := by
  decide +kernel
def t204418 : CertTree := (.conflictDup 4 6 7 11)
theorem t204418_ok : checkTreeNode 12 85 15 [1,3,0,6,10,14,7,5,8,9,2] [] [] t204418 = true := by
  decide +kernel
def t204417 : CertTree := (.conflictDup 1 3 8 10)
theorem t204417_ok : checkTreeNode 12 85 15 [1,3,14,6,10,0,7,5,8,9,2] [] [] t204417 = true := by
  decide +kernel
def t204416 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204416_ok : checkTreeNode 12 85 15 [1,3,0,6,10,0,7,5,8,9,2] [14] [] t204416 = true := by
  decide +kernel
def t193238 : CertTree := (.conflictDup 5 7 7 11)
theorem t193238_ok : checkTreeNode 12 85 14 [1,3,0,6,8,13,10,5,7,9,2] [] [] t193238 = true := by
  decide +kernel
def t193237 : CertTree := (.conflictDup 1 3 8 10)
theorem t193237_ok : checkTreeNode 12 85 14 [1,3,13,6,8,0,10,5,7,9,2] [] [] t193237 = true := by
  decide +kernel
def t193236 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193236_ok : checkTreeNode 12 85 14 [1,3,0,6,8,0,10,5,7,9,2] [13] [] t193236 = true := by
  decide +kernel
def t193235 : CertTree := (.conflictDup 5 8 8 10)
theorem t193235_ok : checkTreeNode 12 85 14 [1,3,0,6,11,9,7,5,13,8,2] [] [] t193235 = true := by
  decide +kernel
def t193234 : CertTree := (.conflictDup 1 3 5 7)
theorem t193234_ok : checkTreeNode 12 85 14 [1,3,13,6,11,9,7,5,0,8,2] [] [] t193234 = true := by
  decide +kernel
def t193233 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193233_ok : checkTreeNode 12 85 14 [1,3,0,6,11,9,7,5,0,8,2] [13] [] t193233 = true := by
  decide +kernel
def t193232 : CertTree := (.branch false t204419 [(2,t204420)])
theorem t193232_ok : checkTreeNode 12 85 14 [1,3,0,6,9,13,7,5,11,8,2] [] [] t193232 = true := by
  dsimp only [t193232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204419_ok,t204420_ok]
  decide +kernel
def t193231 : CertTree := (.conflictDup 2 4 8 10)
theorem t193231_ok : checkTreeNode 12 85 14 [1,3,13,6,9,0,7,5,11,8,2] [] [] t193231 = true := by
  decide +kernel
def t193230 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193230_ok : checkTreeNode 12 85 14 [1,3,0,6,9,0,7,5,11,8,2] [13] [] t193230 = true := by
  decide +kernel
def t193229 : CertTree := (.conflictDup 5 8 8 11)
theorem t193229_ok : checkTreeNode 12 85 14 [1,3,0,6,9,11,7,5,13,8,2] [] [] t193229 = true := by
  decide +kernel
def t193228 : CertTree := (.conflictDup 0 4 5 8)
theorem t193228_ok : checkTreeNode 12 85 14 [1,3,13,6,9,11,7,5,0,8,2] [] [] t193228 = true := by
  decide +kernel
def t193227 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193227_ok : checkTreeNode 12 85 14 [1,3,0,6,9,11,7,5,0,8,2] [13] [] t193227 = true := by
  decide +kernel
def t193226 : CertTree := (.branch false t204416 [(2,t204417),(5,t204418)])
theorem t193226_ok : checkTreeNode 12 85 14 [1,3,0,6,10,0,7,5,8,9,2] [] [] t193226 = true := by
  dsimp only [t193226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204416_ok,t204417_ok,t204418_ok]
  decide +kernel
def t193225 : CertTree := (.conflictDup 3 6 8 11)
theorem t193225_ok : checkTreeNode 12 85 14 [1,3,0,6,10,8,7,5,13,9,2] [] [] t193225 = true := by
  decide +kernel
def t193224 : CertTree := (.conflictDup 1 3 3 5)
theorem t193224_ok : checkTreeNode 12 85 14 [1,3,13,6,10,8,7,5,0,9,2] [] [] t193224 = true := by
  decide +kernel
def t193223 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193223_ok : checkTreeNode 12 85 14 [1,3,0,6,10,8,7,5,0,9,2] [13] [] t193223 = true := by
  decide +kernel
def t193222 : CertTree := (.conflictDup 4 6 8 11)
theorem t193222_ok : checkTreeNode 12 85 14 [1,3,0,6,8,13,7,5,10,9,2] [] [] t193222 = true := by
  decide +kernel
def t193221 : CertTree := (.conflictDup 2 4 8 10)
theorem t193221_ok : checkTreeNode 12 85 14 [1,3,13,6,8,0,7,5,10,9,2] [] [] t193221 = true := by
  decide +kernel
def t193220 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193220_ok : checkTreeNode 12 85 14 [1,3,0,6,8,0,7,5,10,9,2] [13] [] t193220 = true := by
  decide +kernel
def t193219 : CertTree := (.conflictDup 3 6 8 11)
theorem t193219_ok : checkTreeNode 12 85 14 [1,3,0,6,8,10,7,5,13,9,2] [] [] t193219 = true := by
  decide +kernel
def t193218 : CertTree := (.conflictDup 1 4 5 8)
theorem t193218_ok : checkTreeNode 12 85 14 [1,3,13,6,8,10,7,5,0,9,2] [] [] t193218 = true := by
  decide +kernel
def t193217 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193217_ok : checkTreeNode 12 85 14 [1,3,0,6,8,10,7,5,0,9,2] [13] [] t193217 = true := by
  decide +kernel
def t170155 : CertTree := (.conflictDup 4 6 7 11)
theorem t170155_ok : checkTreeNode 12 85 13 [1,3,0,6,12,10,11,5,8,7,2] [] [] t170155 = true := by
  decide +kernel
def t170154 : CertTree := (.conflictDup 1 3 8 10)
theorem t170154_ok : checkTreeNode 12 85 13 [1,3,12,6,0,10,11,5,8,7,2] [] [] t170154 = true := by
  decide +kernel
def t170153 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170153_ok : checkTreeNode 12 85 13 [1,3,0,6,0,10,11,5,8,7,2] [12] [] t170153 = true := by
  decide +kernel
def t170152 : CertTree := (.conflictDup 6 8 8 11)
theorem t170152_ok : checkTreeNode 12 85 13 [1,3,0,6,10,11,12,5,8,7,2] [] [] t170152 = true := by
  decide +kernel
def t170151 : CertTree := (.conflictDup 1 3 8 10)
theorem t170151_ok : checkTreeNode 12 85 13 [1,3,12,6,10,11,0,5,8,7,2] [] [] t170151 = true := by
  decide +kernel
def t170150 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t170150_ok : checkTreeNode 12 85 13 [1,3,0,6,10,11,0,5,8,7,2] [12] [] t170150 = true := by
  decide +kernel
def t170149 : CertTree := (.conflictDup 4 6 8 11)
theorem t170149_ok : checkTreeNode 12 85 13 [1,3,0,6,11,10,8,5,12,7,2] [] [] t170149 = true := by
  decide +kernel
def t170148 : CertTree := (.conflictDup 2 4 5 7)
theorem t170148_ok : checkTreeNode 12 85 13 [1,3,12,6,11,10,8,5,0,7,2] [] [] t170148 = true := by
  decide +kernel
def t170147 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170147_ok : checkTreeNode 12 85 13 [1,3,0,6,11,10,8,5,0,7,2] [12] [] t170147 = true := by
  decide +kernel
def t170146 : CertTree := (.conflictDup 0 4 8 11)
theorem t170146_ok : checkTreeNode 12 85 13 [1,3,11,6,0,10,8,5,12,7,2] [] [] t170146 = true := by
  decide +kernel
def t170145 : CertTree := (.conflictDup 3 5 5 7)
theorem t170145_ok : checkTreeNode 12 85 13 [1,3,11,6,12,10,8,5,0,7,2] [] [] t170145 = true := by
  decide +kernel
def t170144 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t170144_ok : checkTreeNode 12 85 13 [1,3,11,6,0,10,8,5,0,7,2] [12] [] t170144 = true := by
  decide +kernel
def t170143 : CertTree := (.conflictDup 4 6 8 11)
theorem t170143_ok : checkTreeNode 12 85 13 [1,3,0,6,10,11,8,5,12,7,2] [] [] t170143 = true := by
  decide +kernel
def t170142 : CertTree := (.conflictDup 1 4 4 6)
theorem t170142_ok : checkTreeNode 12 85 13 [1,3,12,6,10,11,8,5,0,7,2] [] [] t170142 = true := by
  decide +kernel
def t170141 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170141_ok : checkTreeNode 12 85 13 [1,3,0,6,10,11,8,5,0,7,2] [12] [] t170141 = true := by
  decide +kernel
def t170140 : CertTree := (.conflictDup 0 4 8 11)
theorem t170140_ok : checkTreeNode 12 85 13 [1,3,11,6,10,0,8,5,12,7,2] [] [] t170140 = true := by
  decide +kernel
def t170139 : CertTree := (.conflictDup 1 4 5 7)
theorem t170139_ok : checkTreeNode 12 85 13 [1,3,11,6,10,12,8,5,0,7,2] [] [] t170139 = true := by
  decide +kernel
def t170138 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t170138_ok : checkTreeNode 12 85 13 [1,3,11,6,10,0,8,5,0,7,2] [12] [] t170138 = true := by
  decide +kernel
def t170137 : CertTree := (.conflictDup 4 6 8 10)
theorem t170137_ok : checkTreeNode 12 85 13 [1,3,0,6,11,8,10,5,12,7,2] [] [] t170137 = true := by
  decide +kernel
def t170136 : CertTree := (.conflictDup 1 3 6 8)
theorem t170136_ok : checkTreeNode 12 85 13 [1,3,12,6,11,8,10,5,0,7,2] [] [] t170136 = true := by
  decide +kernel
def t170135 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170135_ok : checkTreeNode 12 85 13 [1,3,0,6,11,8,10,5,0,7,2] [12] [] t170135 = true := by
  decide +kernel
def t170134 : CertTree := (.conflictDup 0 4 8 11)
theorem t170134_ok : checkTreeNode 12 85 13 [1,3,11,6,10,8,0,5,12,7,2] [] [] t170134 = true := by
  decide +kernel
def t170133 : CertTree := (.conflictDup 2 4 6 8)
theorem t170133_ok : checkTreeNode 12 85 13 [1,3,11,6,10,8,12,5,0,7,2] [] [] t170133 = true := by
  decide +kernel
def t170132 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t170132_ok : checkTreeNode 12 85 13 [1,3,11,6,10,8,0,5,0,7,2] [12] [] t170132 = true := by
  decide +kernel
def t170131 : CertTree := (.conflictDup 3 6 6 9)
theorem t170131_ok : checkTreeNode 12 85 13 [1,3,0,6,8,12,11,5,10,7,2] [] [] t170131 = true := by
  decide +kernel
def t170130 : CertTree := (.conflictDup 0 4 7 10)
theorem t170130_ok : checkTreeNode 12 85 13 [1,3,12,6,8,0,11,5,10,7,2] [] [] t170130 = true := by
  decide +kernel
def t170129 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170129_ok : checkTreeNode 12 85 13 [1,3,0,6,8,0,11,5,10,7,2] [12] [] t170129 = true := by
  decide +kernel
def t170128 : CertTree := (.conflictDup 4 6 8 11)
theorem t170128_ok : checkTreeNode 12 85 13 [1,3,0,6,8,12,10,5,11,7,2] [] [] t170128 = true := by
  decide +kernel
def t170127 : CertTree := (.conflictDup 2 4 8 10)
theorem t170127_ok : checkTreeNode 12 85 13 [1,3,12,6,8,0,10,5,11,7,2] [] [] t170127 = true := by
  decide +kernel
def t170126 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170126_ok : checkTreeNode 12 85 13 [1,3,0,6,8,0,10,5,11,7,2] [12] [] t170126 = true := by
  decide +kernel
def t170125 : CertTree := (.conflictDup 5 7 8 11)
theorem t170125_ok : checkTreeNode 12 85 13 [1,3,0,6,8,11,10,5,12,7,2] [] [] t170125 = true := by
  decide +kernel
def t170124 : CertTree := (.conflictDup 1 3 6 8)
theorem t170124_ok : checkTreeNode 12 85 13 [1,3,12,6,8,11,10,5,0,7,2] [] [] t170124 = true := by
  decide +kernel
def t170123 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170123_ok : checkTreeNode 12 85 13 [1,3,0,6,8,11,10,5,0,7,2] [12] [] t170123 = true := by
  decide +kernel
def t170122 : CertTree := (.conflictDup 5 7 8 11)
theorem t170122_ok : checkTreeNode 12 85 13 [1,3,0,6,8,10,11,5,12,7,2] [] [] t170122 = true := by
  decide +kernel
def t170121 : CertTree := (.conflictDup 0 3 6 8)
theorem t170121_ok : checkTreeNode 12 85 13 [1,3,12,6,8,10,11,5,0,7,2] [] [] t170121 = true := by
  decide +kernel
def t170120 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170120_ok : checkTreeNode 12 85 13 [1,3,0,6,8,10,11,5,0,7,2] [12] [] t170120 = true := by
  decide +kernel
def t170119 : CertTree := (.branch false t193236 [(2,t193237),(5,t193238)])
theorem t170119_ok : checkTreeNode 12 85 13 [1,3,0,6,8,0,10,5,7,9,2] [] [] t170119 = true := by
  dsimp only [t170119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193236_ok,t193237_ok,t193238_ok]
  decide +kernel
def t170118 : CertTree := (.branch false t193233 [(2,t193234),(8,t193235)])
theorem t170118_ok : checkTreeNode 12 85 13 [1,3,0,6,11,9,7,5,0,8,2] [] [] t170118 = true := by
  dsimp only [t170118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193233_ok,t193234_ok,t193235_ok]
  decide +kernel
def t170117 : CertTree := (.branch false t193230 [(2,t193231),(5,t193232)])
theorem t170117_ok : checkTreeNode 12 85 13 [1,3,0,6,9,0,7,5,11,8,2] [] [] t170117 = true := by
  dsimp only [t170117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193230_ok,t193231_ok,t193232_ok]
  decide +kernel
def t170116 : CertTree := (.branch false t193227 [(2,t193228),(8,t193229)])
theorem t170116_ok : checkTreeNode 12 85 13 [1,3,0,6,9,11,7,5,0,8,2] [] [] t170116 = true := by
  dsimp only [t170116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193227_ok,t193228_ok,t193229_ok]
  decide +kernel
def t170115 : CertTree := (.advance 7 9 t193226)
theorem t170115_ok : checkTreeNode 12 85 13 [1,3,0,6,10,0,7,5,8,9,2] [] [] t170115 = true := by
  dsimp only [t170115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193226_ok]
  decide +kernel
def t170114 : CertTree := (.branch false t193223 [(2,t193224),(8,t193225)])
theorem t170114_ok : checkTreeNode 12 85 13 [1,3,0,6,10,8,7,5,0,9,2] [] [] t170114 = true := by
  dsimp only [t170114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193223_ok,t193224_ok,t193225_ok]
  decide +kernel
def t170113 : CertTree := (.branch false t193220 [(2,t193221),(5,t193222)])
theorem t170113_ok : checkTreeNode 12 85 13 [1,3,0,6,8,0,7,5,10,9,2] [] [] t170113 = true := by
  dsimp only [t170113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193220_ok,t193221_ok,t193222_ok]
  decide +kernel
def t170112 : CertTree := (.branch false t193217 [(2,t193218),(8,t193219)])
theorem t170112_ok : checkTreeNode 12 85 13 [1,3,0,6,8,10,7,5,0,9,2] [] [] t170112 = true := by
  dsimp only [t170112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193217_ok,t193218_ok,t193219_ok]
  decide +kernel
def t170111 : CertTree := (.conflictDup 4 6 8 11)
theorem t170111_ok : checkTreeNode 12 85 13 [1,3,0,6,12,7,11,5,9,8,2] [] [] t170111 = true := by
  decide +kernel
def t170110 : CertTree := (.conflictDup 0 4 7 10)
theorem t170110_ok : checkTreeNode 12 85 13 [1,3,12,6,0,7,11,5,9,8,2] [] [] t170110 = true := by
  decide +kernel
def t170109 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170109_ok : checkTreeNode 12 85 13 [1,3,0,6,0,7,11,5,9,8,2] [12] [] t170109 = true := by
  decide +kernel
def t170108 : CertTree := (.conflictDup 4 7 7 11)
theorem t170108_ok : checkTreeNode 12 85 13 [1,3,0,6,11,7,9,5,12,8,2] [] [] t170108 = true := by
  decide +kernel
def t170107 : CertTree := (.conflictDup 1 4 5 8)
theorem t170107_ok : checkTreeNode 12 85 13 [1,3,12,6,11,7,9,5,0,8,2] [] [] t170107 = true := by
  decide +kernel
def t170106 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170106_ok : checkTreeNode 12 85 13 [1,3,0,6,11,7,9,5,0,8,2] [12] [] t170106 = true := by
  decide +kernel
def t170105 : CertTree := (.conflictDup 3 6 8 11)
theorem t170105_ok : checkTreeNode 12 85 13 [1,3,0,6,10,7,8,5,12,9,2] [] [] t170105 = true := by
  decide +kernel
def t170104 : CertTree := (.conflictDup 1 3 5 7)
theorem t170104_ok : checkTreeNode 12 85 13 [1,3,12,6,10,7,8,5,0,9,2] [] [] t170104 = true := by
  decide +kernel
def t170103 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170103_ok : checkTreeNode 12 85 13 [1,3,0,6,10,7,8,5,0,9,2] [12] [] t170103 = true := by
  decide +kernel
def t135007 : CertTree := (.branch false t170153 [(2,t170154),(4,t170155)])
theorem t135007_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,11,5,8,7,2] [] [] t135007 = true := by
  dsimp only [t135007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170153_ok,t170154_ok,t170155_ok]
  decide +kernel
def t135006 : CertTree := (.conflictDup 3 5 8 11)
theorem t135006_ok : checkTreeNode 12 85 12 [1,3,0,6,11,10,0,5,8,7,2] [] [] t135006 = true := by
  decide +kernel
def t135005 : CertTree := (.conflictDup 2 4 8 11)
theorem t135005_ok : checkTreeNode 12 85 12 [1,3,11,6,0,10,0,5,8,7,2] [] [] t135005 = true := by
  decide +kernel
def t135004 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135004_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,0,5,8,7,2] [11] [] t135004 = true := by
  decide +kernel
def t135003 : CertTree := (.conflictDup 3 5 6 8)
theorem t135003_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,11,5,8,7,2] [] [] t135003 = true := by
  decide +kernel
def t135002 : CertTree := (.branch false t170150 [(2,t170151),(6,t170152)])
theorem t135002_ok : checkTreeNode 12 85 12 [1,3,0,6,10,11,0,5,8,7,2] [] [] t135002 = true := by
  dsimp only [t135002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170150_ok,t170151_ok,t170152_ok]
  decide +kernel
def t135001 : CertTree := (.conflictDup 2 4 8 11)
theorem t135001_ok : checkTreeNode 12 85 12 [1,3,11,6,10,0,0,5,8,7,2] [] [] t135001 = true := by
  decide +kernel
def t135000 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t135000_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,0,5,8,7,2] [11] [] t135000 = true := by
  decide +kernel
def t134999 : CertTree := (.conflictDup 5 7 8 11)
theorem t134999_ok : checkTreeNode 12 85 12 [1,3,0,6,0,11,8,5,10,7,2] [] [] t134999 = true := by
  decide +kernel
def t134998 : CertTree := (.conflictDup 3 5 8 10)
theorem t134998_ok : checkTreeNode 12 85 12 [1,3,0,6,11,0,8,5,10,7,2] [] [] t134998 = true := by
  decide +kernel
def t134997 : CertTree := (.conflictDup 2 4 8 10)
theorem t134997_ok : checkTreeNode 12 85 12 [1,3,11,6,0,0,8,5,10,7,2] [] [] t134997 = true := by
  decide +kernel
def t134996 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t134996_ok : checkTreeNode 12 85 12 [1,3,0,6,0,0,8,5,10,7,2] [11] [] t134996 = true := by
  decide +kernel
def t134995 : CertTree := (.conflictDup 5 7 8 10)
theorem t134995_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,8,5,11,7,2] [] [] t134995 = true := by
  decide +kernel
def t134994 : CertTree := (.branch false t170147 [(2,t170148),(8,t170149)])
theorem t134994_ok : checkTreeNode 12 85 12 [1,3,0,6,11,10,8,5,0,7,2] [] [] t134994 = true := by
  dsimp only [t134994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170147_ok,t170148_ok,t170149_ok]
  decide +kernel
def t134993 : CertTree := (.branch false t170144 [(4,t170145),(8,t170146)])
theorem t134993_ok : checkTreeNode 12 85 12 [1,3,11,6,0,10,8,5,0,7,2] [] [] t134993 = true := by
  dsimp only [t134993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170144_ok,t170145_ok,t170146_ok]
  decide +kernel
def t134992 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134992_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,8,5,0,7,2] [11] [] t134992 = true := by
  decide +kernel
def t134991 : CertTree := (.conflictDup 3 5 7 9)
theorem t134991_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,8,5,11,7,2] [] [] t134991 = true := by
  decide +kernel
def t134990 : CertTree := (.branch false t170141 [(2,t170142),(8,t170143)])
theorem t134990_ok : checkTreeNode 12 85 12 [1,3,0,6,10,11,8,5,0,7,2] [] [] t134990 = true := by
  dsimp only [t134990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170141_ok,t170142_ok,t170143_ok]
  decide +kernel
def t134989 : CertTree := (.branch false t170138 [(5,t170139),(8,t170140)])
theorem t134989_ok : checkTreeNode 12 85 12 [1,3,11,6,10,0,8,5,0,7,2] [] [] t134989 = true := by
  dsimp only [t134989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170138_ok,t170139_ok,t170140_ok]
  decide +kernel
def t134988 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t134988_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,8,5,0,7,2] [11] [] t134988 = true := by
  decide +kernel
def t134987 : CertTree := (.conflictDup 5 7 8 11)
theorem t134987_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,11,5,10,7,2] [] [] t134987 = true := by
  decide +kernel
def t134986 : CertTree := (.conflictDup 4 6 8 11)
theorem t134986_ok : checkTreeNode 12 85 12 [1,3,0,6,11,8,0,5,10,7,2] [] [] t134986 = true := by
  decide +kernel
def t134985 : CertTree := (.conflictDup 2 4 8 10)
theorem t134985_ok : checkTreeNode 12 85 12 [1,3,11,6,0,8,0,5,10,7,2] [] [] t134985 = true := by
  decide +kernel
def t134984 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134984_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,0,5,10,7,2] [11] [] t134984 = true := by
  decide +kernel
def t134983 : CertTree := (.conflictDup 5 7 8 10)
theorem t134983_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,10,5,11,7,2] [] [] t134983 = true := by
  decide +kernel
def t134982 : CertTree := (.branch false t170135 [(2,t170136),(8,t170137)])
theorem t134982_ok : checkTreeNode 12 85 12 [1,3,0,6,11,8,10,5,0,7,2] [] [] t134982 = true := by
  dsimp only [t134982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170135_ok,t170136_ok,t170137_ok]
  decide +kernel
def t134981 : CertTree := (.conflictDup 0 3 6 8)
theorem t134981_ok : checkTreeNode 12 85 12 [1,3,11,6,0,8,10,5,0,7,2] [] [] t134981 = true := by
  decide +kernel
def t134980 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134980_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,10,5,0,7,2] [11] [] t134980 = true := by
  decide +kernel
def t134979 : CertTree := (.conflictDup 4 6 8 10)
theorem t134979_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,0,5,11,7,2] [] [] t134979 = true := by
  decide +kernel
def t134978 : CertTree := (.conflictDup 3 5 6 8)
theorem t134978_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,11,5,0,7,2] [] [] t134978 = true := by
  decide +kernel
def t134977 : CertTree := (.branch false t170132 [(6,t170133),(8,t170134)])
theorem t134977_ok : checkTreeNode 12 85 12 [1,3,11,6,10,8,0,5,0,7,2] [] [] t134977 = true := by
  dsimp only [t134977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170132_ok,t170133_ok,t170134_ok]
  decide +kernel
def t134976 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t134976_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,0,5,0,7,2] [11] [] t134976 = true := by
  decide +kernel
def t134975 : CertTree := (.conflictDup 0 4 8 11)
theorem t134975_ok : checkTreeNode 12 85 12 [1,3,10,6,0,8,0,5,11,7,2] [] [] t134975 = true := by
  decide +kernel
def t134974 : CertTree := (.conflictDup 2 4 6 8)
theorem t134974_ok : checkTreeNode 12 85 12 [1,3,10,6,0,8,11,5,0,7,2] [] [] t134974 = true := by
  decide +kernel
def t134973 : CertTree := (.conflictDup 1 4 4 6)
theorem t134973_ok : checkTreeNode 12 85 12 [1,3,10,6,11,8,0,5,0,7,2] [] [] t134973 = true := by
  decide +kernel
def t134972 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t134972_ok : checkTreeNode 12 85 12 [1,3,10,6,0,8,0,5,0,7,2] [11] [] t134972 = true := by
  decide +kernel
def t134971 : CertTree := (.branch false t170129 [(2,t170130),(5,t170131)])
theorem t134971_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,11,5,10,7,2] [] [] t134971 = true := by
  dsimp only [t134971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170129_ok,t170130_ok,t170131_ok]
  decide +kernel
def t134970 : CertTree := (.conflictDup 4 6 8 11)
theorem t134970_ok : checkTreeNode 12 85 12 [1,3,0,6,8,11,0,5,10,7,2] [] [] t134970 = true := by
  decide +kernel
def t134969 : CertTree := (.conflictDup 2 4 8 10)
theorem t134969_ok : checkTreeNode 12 85 12 [1,3,11,6,8,0,0,5,10,7,2] [] [] t134969 = true := by
  decide +kernel
def t134968 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t134968_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,0,5,10,7,2] [11] [] t134968 = true := by
  decide +kernel
def t134967 : CertTree := (.branch false t170126 [(2,t170127),(5,t170128)])
theorem t134967_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,10,5,11,7,2] [] [] t134967 = true := by
  dsimp only [t134967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170126_ok,t170127_ok,t170128_ok]
  decide +kernel
def t134966 : CertTree := (.branch false t170123 [(2,t170124),(8,t170125)])
theorem t134966_ok : checkTreeNode 12 85 12 [1,3,0,6,8,11,10,5,0,7,2] [] [] t134966 = true := by
  dsimp only [t134966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170123_ok,t170124_ok,t170125_ok]
  decide +kernel
def t134965 : CertTree := (.conflictDup 0 3 6 8)
theorem t134965_ok : checkTreeNode 12 85 12 [1,3,11,6,8,0,10,5,0,7,2] [] [] t134965 = true := by
  decide +kernel
def t134964 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t134964_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,10,5,0,7,2] [11] [] t134964 = true := by
  decide +kernel
def t134963 : CertTree := (.conflictDup 4 6 8 10)
theorem t134963_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,0,5,11,7,2] [] [] t134963 = true := by
  decide +kernel
def t134962 : CertTree := (.branch false t170120 [(2,t170121),(8,t170122)])
theorem t134962_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,11,5,0,7,2] [] [] t134962 = true := by
  dsimp only [t134962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170120_ok,t170121_ok,t170122_ok]
  decide +kernel
def t134961 : CertTree := (.conflictDup 1 3 3 5)
theorem t134961_ok : checkTreeNode 12 85 12 [1,3,11,6,8,10,0,5,0,7,2] [] [] t134961 = true := by
  decide +kernel
def t134960 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t134960_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,0,5,0,7,2] [11] [] t134960 = true := by
  decide +kernel
def t134959 : CertTree := (.conflictDup 5 7 7 10)
theorem t134959_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,11,5,7,8,2] [] [] t134959 = true := by
  decide +kernel
def t134958 : CertTree := (.conflictDup 3 5 8 11)
theorem t134958_ok : checkTreeNode 12 85 12 [1,3,0,6,11,9,0,5,7,8,2] [] [] t134958 = true := by
  decide +kernel
def t134957 : CertTree := (.conflictDup 2 4 8 11)
theorem t134957_ok : checkTreeNode 12 85 12 [1,3,11,6,0,9,0,5,7,8,2] [] [] t134957 = true := by
  decide +kernel
def t134956 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134956_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,0,5,7,8,2] [11] [] t134956 = true := by
  decide +kernel
def t134955 : CertTree := (.advance 7 9 t170119)
theorem t134955_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,10,5,7,9,2] [] [] t134955 = true := by
  dsimp only [t134955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170119_ok]
  decide +kernel
def t134954 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t134954_ok : checkTreeNode 12 85 12 [1,3,0,6,0,11,7,5,9,8,2] [] [] t134954 = true := by
  decide +kernel
def t134953 : CertTree := (.conflictDup 3 5 8 10)
theorem t134953_ok : checkTreeNode 12 85 12 [1,3,0,6,11,0,7,5,9,8,2] [] [] t134953 = true := by
  decide +kernel
def t134952 : CertTree := (.conflictDup 2 4 8 10)
theorem t134952_ok : checkTreeNode 12 85 12 [1,3,11,6,0,0,7,5,9,8,2] [] [] t134952 = true := by
  decide +kernel
def t134951 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t134951_ok : checkTreeNode 12 85 12 [1,3,0,6,0,0,7,5,9,8,2] [11] [] t134951 = true := by
  decide +kernel
def t134950 : CertTree := (.conflictDup 5 8 8 11)
theorem t134950_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,7,5,11,8,2] [] [] t134950 = true := by
  decide +kernel
def t134949 : CertTree := (.advance 6 8 t170118)
theorem t134949_ok : checkTreeNode 12 85 12 [1,3,0,6,11,9,7,5,0,8,2] [] [] t134949 = true := by
  dsimp only [t134949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170118_ok]
  decide +kernel
def t134948 : CertTree := (.conflictDup 0 4 5 8)
theorem t134948_ok : checkTreeNode 12 85 12 [1,3,11,6,0,9,7,5,0,8,2] [] [] t134948 = true := by
  decide +kernel
def t134947 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134947_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,7,5,0,8,2] [11] [] t134947 = true := by
  decide +kernel
def t134946 : CertTree := (.advance 6 8 t170117)
theorem t134946_ok : checkTreeNode 12 85 12 [1,3,0,6,9,0,7,5,11,8,2] [] [] t134946 = true := by
  dsimp only [t134946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170117_ok]
  decide +kernel
def t134945 : CertTree := (.advance 6 8 t170116)
theorem t134945_ok : checkTreeNode 12 85 12 [1,3,0,6,9,11,7,5,0,8,2] [] [] t134945 = true := by
  dsimp only [t134945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170116_ok]
  decide +kernel
def t134944 : CertTree := (.conflictDup 0 3 3 5)
theorem t134944_ok : checkTreeNode 12 85 12 [1,3,11,6,9,0,7,5,0,8,2] [] [] t134944 = true := by
  decide +kernel
def t134943 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t134943_ok : checkTreeNode 12 85 12 [1,3,0,6,9,0,7,5,0,8,2] [11] [] t134943 = true := by
  decide +kernel
def t134942 : CertTree := (.advance 6 8 t170115)
theorem t134942_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,7,5,8,9,2] [] [] t134942 = true := by
  dsimp only [t134942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170115_ok]
  decide +kernel
def t134941 : CertTree := (.advance 6 8 t170114)
theorem t134941_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,7,5,0,9,2] [] [] t134941 = true := by
  dsimp only [t134941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170114_ok]
  decide +kernel
def t134940 : CertTree := (.advance 6 8 t170113)
theorem t134940_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,7,5,10,9,2] [] [] t134940 = true := by
  dsimp only [t134940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170113_ok]
  decide +kernel
def t134939 : CertTree := (.advance 6 8 t170112)
theorem t134939_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,7,5,0,9,2] [] [] t134939 = true := by
  dsimp only [t134939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170112_ok]
  decide +kernel
def t134938 : CertTree := (.branch false t170109 [(2,t170110),(4,t170111)])
theorem t134938_ok : checkTreeNode 12 85 12 [1,3,0,6,0,7,11,5,9,8,2] [] [] t134938 = true := by
  dsimp only [t134938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170109_ok,t170110_ok,t170111_ok]
  decide +kernel
def t134937 : CertTree := (.conflictDup 3 5 8 10)
theorem t134937_ok : checkTreeNode 12 85 12 [1,3,0,6,11,7,0,5,9,8,2] [] [] t134937 = true := by
  decide +kernel
def t134936 : CertTree := (.conflictDup 2 4 8 10)
theorem t134936_ok : checkTreeNode 12 85 12 [1,3,11,6,0,7,0,5,9,8,2] [] [] t134936 = true := by
  decide +kernel
def t134935 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134935_ok : checkTreeNode 12 85 12 [1,3,0,6,0,7,0,5,9,8,2] [11] [] t134935 = true := by
  decide +kernel
def t134934 : CertTree := (.conflictDup 5 8 8 11)
theorem t134934_ok : checkTreeNode 12 85 12 [1,3,0,6,0,7,9,5,11,8,2] [] [] t134934 = true := by
  decide +kernel
def t134933 : CertTree := (.branch false t170106 [(2,t170107),(8,t170108)])
theorem t134933_ok : checkTreeNode 12 85 12 [1,3,0,6,11,7,9,5,0,8,2] [] [] t134933 = true := by
  dsimp only [t134933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170106_ok,t170107_ok,t170108_ok]
  decide +kernel
def t134932 : CertTree := (.conflictDup 1 3 6 8)
theorem t134932_ok : checkTreeNode 12 85 12 [1,3,11,6,0,7,9,5,0,8,2] [] [] t134932 = true := by
  decide +kernel
def t134931 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134931_ok : checkTreeNode 12 85 12 [1,3,0,6,0,7,9,5,0,8,2] [11] [] t134931 = true := by
  decide +kernel
def t134930 : CertTree := (.conflictDup 4 6 7 9)
theorem t134930_ok : checkTreeNode 12 85 12 [1,3,0,6,9,7,0,5,11,8,2] [] [] t134930 = true := by
  decide +kernel
def t134929 : CertTree := (.conflictDup 4 6 6 8)
theorem t134929_ok : checkTreeNode 12 85 12 [1,3,0,6,9,7,11,5,0,8,2] [] [] t134929 = true := by
  decide +kernel
def t134928 : CertTree := (.conflictDup 0 3 3 5)
theorem t134928_ok : checkTreeNode 12 85 12 [1,3,11,6,9,7,0,5,0,8,2] [] [] t134928 = true := by
  decide +kernel
def t134927 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t134927_ok : checkTreeNode 12 85 12 [1,3,0,6,9,7,0,5,0,8,2] [11] [] t134927 = true := by
  decide +kernel
def t134926 : CertTree := (.conflictDup 5 7 8 10)
theorem t134926_ok : checkTreeNode 12 85 12 [1,3,0,6,9,7,11,5,8,10,2] [] [] t134926 = true := by
  decide +kernel
def t134925 : CertTree := (.conflictDup 1 4 8 11)
theorem t134925_ok : checkTreeNode 12 85 12 [1,3,11,6,9,7,0,5,8,10,2] [] [] t134925 = true := by
  decide +kernel
def t134924 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t134924_ok : checkTreeNode 12 85 12 [1,3,0,6,9,7,0,5,8,10,2] [11] [] t134924 = true := by
  decide +kernel
def t134923 : CertTree := (.branch false t170103 [(2,t170104),(8,t170105)])
theorem t134923_ok : checkTreeNode 12 85 12 [1,3,0,6,10,7,8,5,0,9,2] [] [] t134923 = true := by
  dsimp only [t134923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170103_ok,t170104_ok,t170105_ok]
  decide +kernel
def t96745 : CertTree := (.conflictDup 6 8 8 10)
theorem t96745_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,10,5,8,7,2] [] [] t96745 = true := by
  decide +kernel
def t96744 : CertTree := (.branch false t135004 [(2,t135005),(4,t135006),(6,t135007)])
theorem t96744_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,0,5,8,7,2] [] [] t96744 = true := by
  dsimp only [t96744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135004_ok,t135005_ok,t135006_ok,t135007_ok]
  decide +kernel
def t96743 : CertTree := (.branch false t135000 [(2,t135001),(5,t135002),(6,t135003)])
theorem t96743_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,0,5,8,7,2] [] [] t96743 = true := by
  dsimp only [t96743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135000_ok,t135001_ok,t135002_ok,t135003_ok]
  decide +kernel
def t96742 : CertTree := (.conflictDup 0 4 7 10)
theorem t96742_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,0,5,8,7,2] [] [] t96742 = true := by
  decide +kernel
def t96741 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t96741_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,0,5,8,7,2] [10] [] t96741 = true := by
  decide +kernel
def t96740 : CertTree := (.branch false t134996 [(2,t134997),(4,t134998),(5,t134999)])
theorem t96740_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,8,5,10,7,2] [] [] t96740 = true := by
  dsimp only [t96740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134996_ok,t134997_ok,t134998_ok,t134999_ok]
  decide +kernel
def t96739 : CertTree := (.branch false t134992 [(2,t134993),(4,t134994),(8,t134995)])
theorem t96739_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,8,5,0,7,2] [] [] t96739 = true := by
  dsimp only [t96739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134992_ok,t134993_ok,t134994_ok,t134995_ok]
  decide +kernel
def t96738 : CertTree := (.branch false t134988 [(2,t134989),(5,t134990),(8,t134991)])
theorem t96738_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,8,5,0,7,2] [] [] t96738 = true := by
  dsimp only [t96738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134988_ok,t134989_ok,t134990_ok,t134991_ok]
  decide +kernel
def t96737 : CertTree := (.conflictDup 1 3 6 8)
theorem t96737_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,8,5,0,7,2] [] [] t96737 = true := by
  decide +kernel
def t96736 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96736_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,8,5,0,7,2] [10] [] t96736 = true := by
  decide +kernel
def t96735 : CertTree := (.branch false t134984 [(2,t134985),(4,t134986),(6,t134987)])
theorem t96735_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,0,5,10,7,2] [] [] t96735 = true := by
  dsimp only [t96735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134984_ok,t134985_ok,t134986_ok,t134987_ok]
  decide +kernel
def t96734 : CertTree := (.branch false t134980 [(2,t134981),(4,t134982),(8,t134983)])
theorem t96734_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,10,5,0,7,2] [] [] t96734 = true := by
  dsimp only [t96734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134980_ok,t134981_ok,t134982_ok,t134983_ok]
  decide +kernel
def t96733 : CertTree := (.branch false t134976 [(2,t134977),(6,t134978),(8,t134979)])
theorem t96733_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,0,5,0,7,2] [] [] t96733 = true := by
  dsimp only [t96733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134976_ok,t134977_ok,t134978_ok,t134979_ok]
  decide +kernel
def t96732 : CertTree := (.branch false t134972 [(4,t134973),(6,t134974),(8,t134975)])
theorem t96732_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,0,5,0,7,2] [] [] t96732 = true := by
  dsimp only [t96732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134972_ok,t134973_ok,t134974_ok,t134975_ok]
  decide +kernel
def t96731 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96731_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,0,5,0,7,2] [10] [] t96731 = true := by
  decide +kernel
def t96730 : CertTree := (.branch false t134968 [(2,t134969),(5,t134970),(6,t134971)])
theorem t96730_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,0,5,10,7,2] [] [] t96730 = true := by
  dsimp only [t96730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134968_ok,t134969_ok,t134970_ok,t134971_ok]
  decide +kernel
def t96729 : CertTree := (.branch false t134964 [(2,t134965),(5,t134966),(8,t134967)])
theorem t96729_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,10,5,0,7,2] [] [] t96729 = true := by
  dsimp only [t96729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134964_ok,t134965_ok,t134966_ok,t134967_ok]
  decide +kernel
def t96728 : CertTree := (.branch false t134960 [(2,t134961),(6,t134962),(8,t134963)])
theorem t96728_ok : checkTreeNode 12 85 11 [1,3,0,6,8,10,0,5,0,7,2] [] [] t96728 = true := by
  dsimp only [t96728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134960_ok,t134961_ok,t134962_ok,t134963_ok]
  decide +kernel
def t96727 : CertTree := (.conflictDup 0 3 3 5)
theorem t96727_ok : checkTreeNode 12 85 11 [1,3,10,6,8,0,0,5,0,7,2] [] [] t96727 = true := by
  decide +kernel
def t96726 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t96726_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,0,5,0,7,2] [10] [] t96726 = true := by
  decide +kernel
def t96725 : CertTree := (.branch false t134956 [(2,t134957),(4,t134958),(6,t134959)])
theorem t96725_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,0,5,7,8,2] [] [] t96725 = true := by
  dsimp only [t96725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134956_ok,t134957_ok,t134958_ok,t134959_ok]
  decide +kernel
def t96724 : CertTree := (.conflictDup 5 7 8 11)
theorem t96724_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,10,5,7,9,2] [] [] t96724 = true := by
  decide +kernel
def t96723 : CertTree := (.conflictDup 4 6 8 11)
theorem t96723_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,0,5,7,9,2] [] [] t96723 = true := by
  decide +kernel
def t96722 : CertTree := (.conflictDup 2 4 8 10)
theorem t96722_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,0,5,7,9,2] [] [] t96722 = true := by
  decide +kernel
def t96721 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96721_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,0,5,7,9,2] [10] [] t96721 = true := by
  decide +kernel
def t96720 : CertTree := (.conflictDup 7 9 9 11)
theorem t96720_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,0,5,7,10,2] [] [] t96720 = true := by
  decide +kernel
def t96719 : CertTree := (.conflictDup 3 5 6 8)
theorem t96719_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,10,5,7,0,2] [] [] t96719 = true := by
  decide +kernel
def t96718 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t96718_ok : checkTreeNode 12 85 11 [1,3,10,6,9,8,0,5,7,0,2] [] [] t96718 = true := by
  decide +kernel
def t96717 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t96717_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,0,5,7,0,2] [10] [] t96717 = true := by
  decide +kernel
def t96716 : CertTree := (.advance 9 11 t134955)
theorem t96716_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,10,5,7,9,2] [] [] t96716 = true := by
  dsimp only [t96716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134955_ok]
  decide +kernel
def t96715 : CertTree := (.conflictDup 4 6 8 11)
theorem t96715_ok : checkTreeNode 12 85 11 [1,3,0,6,8,10,0,5,7,9,2] [] [] t96715 = true := by
  decide +kernel
def t96714 : CertTree := (.conflictDup 2 4 8 10)
theorem t96714_ok : checkTreeNode 12 85 11 [1,3,10,6,8,0,0,5,7,9,2] [] [] t96714 = true := by
  decide +kernel
def t96713 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t96713_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,0,5,7,9,2] [10] [] t96713 = true := by
  decide +kernel
def t96712 : CertTree := (.conflictDup 7 9 9 11)
theorem t96712_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,0,5,7,10,2] [] [] t96712 = true := by
  decide +kernel
def t96711 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t96711_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,10,5,7,0,2] [] [] t96711 = true := by
  decide +kernel
def t96710 : CertTree := (.conflictDup 0 3 3 5)
theorem t96710_ok : checkTreeNode 12 85 11 [1,3,10,6,8,9,0,5,7,0,2] [] [] t96710 = true := by
  decide +kernel
def t96709 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t96709_ok : checkTreeNode 12 85 11 [1,3,0,6,8,9,0,5,7,0,2] [10] [] t96709 = true := by
  decide +kernel
def t96708 : CertTree := (.branch false t134951 [(2,t134952),(4,t134953),(5,t134954)])
theorem t96708_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,7,5,9,8,2] [] [] t96708 = true := by
  dsimp only [t96708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134951_ok,t134952_ok,t134953_ok,t134954_ok]
  decide +kernel
def t96707 : CertTree := (.branch false t134947 [(2,t134948),(4,t134949),(8,t134950)])
theorem t96707_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,7,5,0,8,2] [] [] t96707 = true := by
  dsimp only [t96707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134947_ok,t134948_ok,t134949_ok,t134950_ok]
  decide +kernel
def t96706 : CertTree := (.branch false t134943 [(2,t134944),(5,t134945),(8,t134946)])
theorem t96706_ok : checkTreeNode 12 85 11 [1,3,0,6,9,0,7,5,0,8,2] [] [] t96706 = true := by
  dsimp only [t96706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134943_ok,t134944_ok,t134945_ok,t134946_ok]
  decide +kernel
def t96705 : CertTree := (.conflictDup 5 7 8 10)
theorem t96705_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,7,5,8,9,2] [] [] t96705 = true := by
  decide +kernel
def t96704 : CertTree := (.advance 9 11 t134942)
theorem t96704_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,7,5,8,9,2] [] [] t96704 = true := by
  dsimp only [t96704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134942_ok]
  decide +kernel
def t96703 : CertTree := (.conflictDup 1 4 8 11)
theorem t96703_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,7,5,8,9,2] [] [] t96703 = true := by
  decide +kernel
def t96702 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96702_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,7,5,8,9,2] [10] [] t96702 = true := by
  decide +kernel
def t96701 : CertTree := (.conflictDup 5 7 7 9)
theorem t96701_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,7,5,10,9,2] [] [] t96701 = true := by
  decide +kernel
def t96700 : CertTree := (.advance 9 11 t134941)
theorem t96700_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,7,5,0,9,2] [] [] t96700 = true := by
  dsimp only [t96700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134941_ok]
  decide +kernel
def t96699 : CertTree := (.conflictDup 0 4 5 8)
theorem t96699_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,7,5,0,9,2] [] [] t96699 = true := by
  decide +kernel
def t96698 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t96698_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,7,5,0,9,2] [10] [] t96698 = true := by
  decide +kernel
def t96697 : CertTree := (.advance 9 11 t134940)
theorem t96697_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,7,5,10,9,2] [] [] t96697 = true := by
  dsimp only [t96697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134940_ok]
  decide +kernel
def t96696 : CertTree := (.advance 9 11 t134939)
theorem t96696_ok : checkTreeNode 12 85 11 [1,3,0,6,8,10,7,5,0,9,2] [] [] t96696 = true := by
  dsimp only [t96696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134939_ok]
  decide +kernel
def t96695 : CertTree := (.conflictDup 0 3 3 5)
theorem t96695_ok : checkTreeNode 12 85 11 [1,3,10,6,8,0,7,5,0,9,2] [] [] t96695 = true := by
  decide +kernel
def t96694 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t96694_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,7,5,0,9,2] [10] [] t96694 = true := by
  decide +kernel
def t96693 : CertTree := (.branch false t134935 [(2,t134936),(4,t134937),(6,t134938)])
theorem t96693_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,0,5,9,8,2] [] [] t96693 = true := by
  dsimp only [t96693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134935_ok,t134936_ok,t134937_ok,t134938_ok]
  decide +kernel
def t96692 : CertTree := (.branch false t134931 [(2,t134932),(4,t134933),(8,t134934)])
theorem t96692_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,9,5,0,8,2] [] [] t96692 = true := by
  dsimp only [t96692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134931_ok,t134932_ok,t134933_ok,t134934_ok]
  decide +kernel
def t96691 : CertTree := (.branch false t134927 [(2,t134928),(6,t134929),(8,t134930)])
theorem t96691_ok : checkTreeNode 12 85 11 [1,3,0,6,9,7,0,5,0,8,2] [] [] t96691 = true := by
  dsimp only [t96691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134927_ok,t134928_ok,t134929_ok,t134930_ok]
  decide +kernel
def t96690 : CertTree := (.conflictDup 5 7 8 10)
theorem t96690_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,10,5,8,9,2] [] [] t96690 = true := by
  decide +kernel
def t96689 : CertTree := (.conflictDup 4 6 8 10)
theorem t96689_ok : checkTreeNode 12 85 11 [1,3,0,6,10,7,0,5,8,9,2] [] [] t96689 = true := by
  decide +kernel
def t96688 : CertTree := (.conflictDup 1 4 8 11)
theorem t96688_ok : checkTreeNode 12 85 11 [1,3,10,6,0,7,0,5,8,9,2] [] [] t96688 = true := by
  decide +kernel
def t96687 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96687_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,0,5,8,9,2] [10] [] t96687 = true := by
  decide +kernel
def t96686 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t96686_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,9,5,8,10,2] [] [] t96686 = true := by
  decide +kernel
def t96685 : CertTree := (.conflictDup 3 5 5 7)
theorem t96685_ok : checkTreeNode 12 85 11 [1,3,0,6,10,7,9,5,8,0,2] [] [] t96685 = true := by
  decide +kernel
def t96684 : CertTree := (.conflictDup 1 3 7 9)
theorem t96684_ok : checkTreeNode 12 85 11 [1,3,10,6,0,7,9,5,8,0,2] [] [] t96684 = true := by
  decide +kernel
def t96683 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t96683_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,9,5,8,0,2] [10] [] t96683 = true := by
  decide +kernel
def t96682 : CertTree := (.branch false t134924 [(2,t134925),(6,t134926)])
theorem t96682_ok : checkTreeNode 12 85 11 [1,3,0,6,9,7,0,5,8,10,2] [] [] t96682 = true := by
  dsimp only [t96682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134924_ok,t134925_ok,t134926_ok]
  decide +kernel
def t96681 : CertTree := (.conflictDup 3 5 6 8)
theorem t96681_ok : checkTreeNode 12 85 11 [1,3,0,6,9,7,10,5,8,0,2] [] [] t96681 = true := by
  decide +kernel
def t96680 : CertTree := (.conflictDup 1 3 7 9)
theorem t96680_ok : checkTreeNode 12 85 11 [1,3,10,6,9,7,0,5,8,0,2] [] [] t96680 = true := by
  decide +kernel
def t96679 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t96679_ok : checkTreeNode 12 85 11 [1,3,0,6,9,7,0,5,8,0,2] [10] [] t96679 = true := by
  decide +kernel
def t96678 : CertTree := (.conflictDup 5 7 7 9)
theorem t96678_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,8,5,10,9,2] [] [] t96678 = true := by
  decide +kernel
def t96677 : CertTree := (.advance 9 11 t134923)
theorem t96677_ok : checkTreeNode 12 85 11 [1,3,0,6,10,7,8,5,0,9,2] [] [] t96677 = true := by
  dsimp only [t96677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134923_ok]
  decide +kernel
def t96676 : CertTree := (.conflictDup 1 3 6 8)
theorem t96676_ok : checkTreeNode 12 85 11 [1,3,10,6,0,7,8,5,0,9,2] [] [] t96676 = true := by
  decide +kernel
def t96675 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t96675_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,8,5,0,9,2] [10] [] t96675 = true := by
  decide +kernel
def t96674 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t96674_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,8,5,9,10,2] [] [] t96674 = true := by
  decide +kernel
def t96673 : CertTree := (.dual 12 [(1,p 0x2e5a922d4816a38b518528a34618830c2)] [])
theorem t96673_ok : checkTreeNode 12 85 11 [1,3,0,6,10,7,8,5,9,0,2] [] [] t96673 = true := by
  decide +kernel
def t96672 : CertTree := (.conflictDup 0 3 7 9)
theorem t96672_ok : checkTreeNode 12 85 11 [1,3,10,6,0,7,8,5,9,0,2] [] [] t96672 = true := by
  decide +kernel
def t96671 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t96671_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,8,5,9,0,2] [10] [] t96671 = true := by
  decide +kernel
def t96670 : CertTree := (.conflictDup 3 6 8 11)
theorem t96670_ok : checkTreeNode 12 85 11 [1,3,0,6,8,7,0,5,10,9,2] [] [] t96670 = true := by
  decide +kernel
def t96669 : CertTree := (.conflictDup 4 6 6 8)
theorem t96669_ok : checkTreeNode 12 85 11 [1,3,0,6,8,7,10,5,0,9,2] [] [] t96669 = true := by
  decide +kernel
def t96668 : CertTree := (.conflictDup 0 3 3 5)
theorem t96668_ok : checkTreeNode 12 85 11 [1,3,10,6,8,7,0,5,0,9,2] [] [] t96668 = true := by
  decide +kernel
def t96667 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t96667_ok : checkTreeNode 12 85 11 [1,3,0,6,8,7,0,5,0,9,2] [10] [] t96667 = true := by
  decide +kernel
def t59232 : CertTree := (.branch false t96741 [(2,t96742),(4,t96743),(5,t96744),(6,t96745)])
theorem t59232_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,0,5,8,7,2] [] [] t59232 = true := by
  dsimp only [t59232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96741_ok,t96742_ok,t96743_ok,t96744_ok,t96745_ok]
  decide +kernel
def t59231 : CertTree := (.branch false t96736 [(2,t96737),(4,t96738),(5,t96739),(8,t96740)])
theorem t59231_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,8,5,0,7,2] [] [] t59231 = true := by
  dsimp only [t59231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96736_ok,t96737_ok,t96738_ok,t96739_ok,t96740_ok]
  decide +kernel
def t59230 : CertTree := (.branch false t96731 [(2,t96732),(4,t96733),(6,t96734),(8,t96735)])
theorem t59230_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,0,5,0,7,2] [] [] t59230 = true := by
  dsimp only [t59230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96731_ok,t96732_ok,t96733_ok,t96734_ok,t96735_ok]
  decide +kernel
def t59229 : CertTree := (.branch false t96726 [(2,t96727),(5,t96728),(6,t96729),(8,t96730)])
theorem t59229_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,0,5,0,7,2] [] [] t59229 = true := by
  dsimp only [t59229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96726_ok,t96727_ok,t96728_ok,t96729_ok,t96730_ok]
  decide +kernel
def t59228 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t59228_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,9,5,7,8,2] [] [] t59228 = true := by
  decide +kernel
def t59227 : CertTree := (.advance 9 11 t96725)
theorem t59227_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,0,5,7,8,2] [] [] t59227 = true := by
  dsimp only [t59227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96725_ok]
  decide +kernel
def t59226 : CertTree := (.conflictDup 3 5 8 10)
theorem t59226_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,0,5,7,8,2] [] [] t59226 = true := by
  decide +kernel
def t59225 : CertTree := (.conflictDup 2 4 8 10)
theorem t59225_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,0,5,7,8,2] [] [] t59225 = true := by
  decide +kernel
def t59224 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59224_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,0,5,7,8,2] [9] [] t59224 = true := by
  decide +kernel
def t59223 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t59223_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,8,5,7,9,2] [] [] t59223 = true := by
  decide +kernel
def t59222 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t59222_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,8,5,7,0,2] [] [] t59222 = true := by
  decide +kernel
def t59221 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t59221_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,8,5,7,0,2] [] [] t59221 = true := by
  decide +kernel
def t59220 : CertTree := (.conflictDup 1 3 7 9)
theorem t59220_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,8,5,7,0,2] [] [] t59220 = true := by
  decide +kernel
def t59219 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t59219_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,8,5,7,0,2] [9] [] t59219 = true := by
  decide +kernel
def t59218 : CertTree := (.branch false t96721 [(2,t96722),(4,t96723),(6,t96724)])
theorem t59218_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,0,5,7,9,2] [] [] t59218 = true := by
  dsimp only [t59218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96721_ok,t96722_ok,t96723_ok,t96724_ok]
  decide +kernel
def t59217 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t59217_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,9,5,7,0,2] [] [] t59217 = true := by
  decide +kernel
def t59216 : CertTree := (.branch false t96717 [(2,t96718),(6,t96719),(9,t96720)])
theorem t59216_ok : checkTreeNode 12 85 10 [1,3,0,6,9,8,0,5,7,0,2] [] [] t59216 = true := by
  dsimp only [t59216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96717_ok,t96718_ok,t96719_ok,t96720_ok]
  decide +kernel
def t59215 : CertTree := (.conflictDup 1 3 7 9)
theorem t59215_ok : checkTreeNode 12 85 10 [1,3,9,6,0,8,0,5,7,0,2] [] [] t59215 = true := by
  decide +kernel
def t59214 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t59214_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,0,5,7,0,2] [9] [] t59214 = true := by
  decide +kernel
def t59213 : CertTree := (.branch false t96713 [(2,t96714),(5,t96715),(6,t96716)])
theorem t59213_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,0,5,7,9,2] [] [] t59213 = true := by
  dsimp only [t59213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96713_ok,t96714_ok,t96715_ok,t96716_ok]
  decide +kernel
def t59212 : CertTree := (.conflictDup 3 5 6 8)
theorem t59212_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,9,5,7,0,2] [] [] t59212 = true := by
  decide +kernel
def t59211 : CertTree := (.branch false t96709 [(2,t96710),(6,t96711),(9,t96712)])
theorem t59211_ok : checkTreeNode 12 85 10 [1,3,0,6,8,9,0,5,7,0,2] [] [] t59211 = true := by
  dsimp only [t59211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96709_ok,t96710_ok,t96711_ok,t96712_ok]
  decide +kernel
def t59210 : CertTree := (.conflictDup 1 3 7 9)
theorem t59210_ok : checkTreeNode 12 85 10 [1,3,9,6,8,0,0,5,7,0,2] [] [] t59210 = true := by
  decide +kernel
def t59209 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t59209_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,0,5,7,0,2] [9] [] t59209 = true := by
  decide +kernel
def t59208 : CertTree := (.advance 9 11 t96708)
theorem t59208_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,7,5,9,8,2] [] [] t59208 = true := by
  dsimp only [t59208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96708_ok]
  decide +kernel
def t59207 : CertTree := (.advance 9 11 t96707)
theorem t59207_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,7,5,0,8,2] [] [] t59207 = true := by
  dsimp only [t59207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96707_ok]
  decide +kernel
def t59206 : CertTree := (.advance 9 11 t96706)
theorem t59206_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,7,5,0,8,2] [] [] t59206 = true := by
  dsimp only [t59206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96706_ok]
  decide +kernel
def t59205 : CertTree := (.conflictDup 1 3 6 8)
theorem t59205_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,7,5,0,8,2] [] [] t59205 = true := by
  decide +kernel
def t59204 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t59204_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,7,5,0,8,2] [9] [] t59204 = true := by
  decide +kernel
def t59203 : CertTree := (.branch false t96702 [(2,t96703),(4,t96704),(5,t96705)])
theorem t59203_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,7,5,8,9,2] [] [] t59203 = true := by
  dsimp only [t59203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96702_ok,t96703_ok,t96704_ok,t96705_ok]
  decide +kernel
def t59202 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t59202_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,7,5,8,0,2] [] [] t59202 = true := by
  decide +kernel
def t59201 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t59201_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,7,5,8,0,2] [] [] t59201 = true := by
  decide +kernel
def t59200 : CertTree := (.conflictDup 0 3 7 9)
theorem t59200_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,7,5,8,0,2] [] [] t59200 = true := by
  decide +kernel
def t59199 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t59199_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,7,5,8,0,2] [9] [] t59199 = true := by
  decide +kernel
def t59198 : CertTree := (.branch false t96698 [(2,t96699),(4,t96700),(8,t96701)])
theorem t59198_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,7,5,0,9,2] [] [] t59198 = true := by
  dsimp only [t59198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96698_ok,t96699_ok,t96700_ok,t96701_ok]
  decide +kernel
def t59197 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t59197_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,7,5,9,0,2] [] [] t59197 = true := by
  decide +kernel
def t59196 : CertTree := (.conflictDup 3 5 5 7)
theorem t59196_ok : checkTreeNode 12 85 10 [1,3,0,6,9,8,7,5,0,0,2] [] [] t59196 = true := by
  decide +kernel
def t59195 : CertTree := (.conflictDup 1 3 6 8)
theorem t59195_ok : checkTreeNode 12 85 10 [1,3,9,6,0,8,7,5,0,0,2] [] [] t59195 = true := by
  decide +kernel
def t59194 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t59194_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,7,5,0,0,2] [9] [] t59194 = true := by
  decide +kernel
def t59193 : CertTree := (.branch false t96694 [(2,t96695),(5,t96696),(8,t96697)])
theorem t59193_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,7,5,0,9,2] [] [] t59193 = true := by
  dsimp only [t59193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96694_ok,t96695_ok,t96696_ok,t96697_ok]
  decide +kernel
def t59192 : CertTree := (.conflictDup 3 5 7 9)
theorem t59192_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,7,5,9,0,2] [] [] t59192 = true := by
  decide +kernel
def t59191 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t59191_ok : checkTreeNode 12 85 10 [1,3,0,6,8,9,7,5,0,0,2] [] [] t59191 = true := by
  decide +kernel
def t59190 : CertTree := (.conflictDup 1 3 6 8)
theorem t59190_ok : checkTreeNode 12 85 10 [1,3,9,6,8,0,7,5,0,0,2] [] [] t59190 = true := by
  decide +kernel
def t59189 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c8314398834518828c2),(1,p 0x175cb4a04a4e44731431882c418820c2),(2,p 0xbae5a50447314318824418820c2),(3,p 0x172d291e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t59189_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,7,5,0,0,2] [9] [] t59189 = true := by
  decide +kernel
def t59188 : CertTree := (.advance 9 11 t96693)
theorem t59188_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,0,5,9,8,2] [] [] t59188 = true := by
  dsimp only [t59188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96693_ok]
  decide +kernel
def t59187 : CertTree := (.advance 9 11 t96692)
theorem t59187_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,9,5,0,8,2] [] [] t59187 = true := by
  dsimp only [t59187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96692_ok]
  decide +kernel
def t59186 : CertTree := (.advance 9 11 t96691)
theorem t59186_ok : checkTreeNode 12 85 10 [1,3,0,6,9,7,0,5,0,8,2] [] [] t59186 = true := by
  dsimp only [t59186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96691_ok]
  decide +kernel
def t59185 : CertTree := (.dual 10000 [(1429,p 0xb92941120e61a3148),(1428,p 0xa9294111ce61a2948)] [])
theorem t59185_ok : checkTreeNode 12 85 10 [1,3,9,6,0,7,0,5,0,8,2] [] [] t59185 = true := by
  decide +kernel
def t59184 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59184_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,0,5,0,8,2] [9] [] t59184 = true := by
  decide +kernel
def t59183 : CertTree := (.branch false t96687 [(2,t96688),(4,t96689),(6,t96690)])
theorem t59183_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,0,5,8,9,2] [] [] t59183 = true := by
  dsimp only [t59183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96687_ok,t96688_ok,t96689_ok,t96690_ok]
  decide +kernel
def t59182 : CertTree := (.branch false t96683 [(2,t96684),(4,t96685),(9,t96686)])
theorem t59182_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,9,5,8,0,2] [] [] t59182 = true := by
  dsimp only [t59182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96683_ok,t96684_ok,t96685_ok,t96686_ok]
  decide +kernel
def t59181 : CertTree := (.branch false t96679 [(2,t96680),(6,t96681),(9,t96682)])
theorem t59181_ok : checkTreeNode 12 85 10 [1,3,0,6,9,7,0,5,8,0,2] [] [] t59181 = true := by
  dsimp only [t59181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96679_ok,t96680_ok,t96681_ok,t96682_ok]
  decide +kernel
def t59180 : CertTree := (.conflictDup 0 3 7 9)
theorem t59180_ok : checkTreeNode 12 85 10 [1,3,9,6,0,7,0,5,8,0,2] [] [] t59180 = true := by
  decide +kernel
def t59179 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t59179_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,0,5,8,0,2] [9] [] t59179 = true := by
  decide +kernel
def t59178 : CertTree := (.branch false t96675 [(2,t96676),(4,t96677),(8,t96678)])
theorem t59178_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,8,5,0,9,2] [] [] t59178 = true := by
  dsimp only [t59178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96675_ok,t96676_ok,t96677_ok,t96678_ok]
  decide +kernel
def t59177 : CertTree := (.branch false t96671 [(2,t96672),(4,t96673),(9,t96674)])
theorem t59177_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,8,5,9,0,2] [] [] t59177 = true := by
  dsimp only [t59177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96671_ok,t96672_ok,t96673_ok,t96674_ok]
  decide +kernel
def t59176 : CertTree := (.conflictDup 3 5 5 7)
theorem t59176_ok : checkTreeNode 12 85 10 [1,3,0,6,9,7,8,5,0,0,2] [] [] t59176 = true := by
  decide +kernel
def t59175 : CertTree := (.conflictDup 0 3 6 8)
theorem t59175_ok : checkTreeNode 12 85 10 [1,3,9,6,0,7,8,5,0,0,2] [] [] t59175 = true := by
  decide +kernel
def t59174 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t59174_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,8,5,0,0,2] [9] [] t59174 = true := by
  decide +kernel
def t59173 : CertTree := (.branch false t96667 [(2,t96668),(6,t96669),(8,t96670)])
theorem t59173_ok : checkTreeNode 12 85 10 [1,3,0,6,8,7,0,5,0,9,2] [] [] t59173 = true := by
  dsimp only [t59173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96667_ok,t96668_ok,t96669_ok,t96670_ok]
  decide +kernel
def t59172 : CertTree := (.conflictDup 3 5 7 9)
theorem t59172_ok : checkTreeNode 12 85 10 [1,3,0,6,8,7,0,5,9,0,2] [] [] t59172 = true := by
  decide +kernel
def t59171 : CertTree := (.conflictDup 3 5 6 8)
theorem t59171_ok : checkTreeNode 12 85 10 [1,3,0,6,8,7,9,5,0,0,2] [] [] t59171 = true := by
  decide +kernel
def t59170 : CertTree := (.conflictDup 2 4 4 6)
theorem t59170_ok : checkTreeNode 12 85 10 [1,3,9,6,8,7,0,5,0,0,2] [] [] t59170 = true := by
  decide +kernel
def t59169 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t59169_ok : checkTreeNode 12 85 10 [1,3,0,6,8,7,0,5,0,0,2] [9] [] t59169 = true := by
  decide +kernel
def t31380 : CertTree := (.advance 9 11 t59232)
theorem t31380_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,5,8,7,2] [] [] t31380 = true := by
  dsimp only [t31380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59232_ok]
  decide +kernel
def t31379 : CertTree := (.advance 9 11 t59231)
theorem t31379_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,8,5,0,7,2] [] [] t31379 = true := by
  dsimp only [t31379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59231_ok]
  decide +kernel
def t31378 : CertTree := (.advance 9 11 t59230)
theorem t31378_ok : checkTreeNode 12 85 9 [1,3,0,6,0,8,0,5,0,7,2] [] [] t31378 = true := by
  dsimp only [t31378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59230_ok]
  decide +kernel
def t31377 : CertTree := (.advance 9 11 t59229)
theorem t31377_ok : checkTreeNode 12 85 9 [1,3,0,6,8,0,0,5,0,7,2] [] [] t31377 = true := by
  dsimp only [t31377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59229_ok]
  decide +kernel
def t31376 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x89a294a)] [])
theorem t31376_ok : checkTreeNode 12 85 9 [1,3,8,6,0,0,0,5,0,7,2] [] [] t31376 = true := by
  decide +kernel
def t31375 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t31375_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,5,0,7,2] [8] [] t31375 = true := by
  decide +kernel
def t31374 : CertTree := (.branch false t59224 [(2,t59225),(4,t59226),(5,t59227),(6,t59228)])
theorem t31374_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,5,7,8,2] [] [] t31374 = true := by
  dsimp only [t31374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59224_ok,t59225_ok,t59226_ok,t59227_ok,t59228_ok]
  decide +kernel
def t31373 : CertTree := (.branch false t59219 [(2,t59220),(4,t59221),(5,t59222),(9,t59223)])
theorem t31373_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,8,5,7,0,2] [] [] t31373 = true := by
  dsimp only [t31373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59219_ok,t59220_ok,t59221_ok,t59222_ok,t59223_ok]
  decide +kernel
def t31372 : CertTree := (.branch false t59214 [(2,t59215),(4,t59216),(6,t59217),(9,t59218)])
theorem t31372_ok : checkTreeNode 12 85 9 [1,3,0,6,0,8,0,5,7,0,2] [] [] t31372 = true := by
  dsimp only [t31372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59214_ok,t59215_ok,t59216_ok,t59217_ok,t59218_ok]
  decide +kernel
def t31371 : CertTree := (.branch false t59209 [(2,t59210),(5,t59211),(6,t59212),(9,t59213)])
theorem t31371_ok : checkTreeNode 12 85 9 [1,3,0,6,8,0,0,5,7,0,2] [] [] t31371 = true := by
  dsimp only [t31371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59209_ok,t59210_ok,t59211_ok,t59212_ok,t59213_ok]
  decide +kernel
def t31370 : CertTree := (.conflictDup 0 3 7 9)
theorem t31370_ok : checkTreeNode 12 85 9 [1,3,8,6,0,0,0,5,7,0,2] [] [] t31370 = true := by
  decide +kernel
def t31369 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t31369_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,5,7,0,2] [8] [] t31369 = true := by
  decide +kernel
def t31368 : CertTree := (.branch false t59204 [(2,t59205),(4,t59206),(5,t59207),(8,t59208)])
theorem t31368_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,7,5,0,8,2] [] [] t31368 = true := by
  dsimp only [t31368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59204_ok,t59205_ok,t59206_ok,t59207_ok,t59208_ok]
  decide +kernel
def t31367 : CertTree := (.branch false t59199 [(2,t59200),(4,t59201),(5,t59202),(9,t59203)])
theorem t31367_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,7,5,8,0,2] [] [] t31367 = true := by
  dsimp only [t31367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59199_ok,t59200_ok,t59201_ok,t59202_ok,t59203_ok]
  decide +kernel
def t31366 : CertTree := (.branch false t59194 [(2,t59195),(4,t59196),(8,t59197),(9,t59198)])
theorem t31366_ok : checkTreeNode 12 85 9 [1,3,0,6,0,8,7,5,0,0,2] [] [] t31366 = true := by
  dsimp only [t31366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59194_ok,t59195_ok,t59196_ok,t59197_ok,t59198_ok]
  decide +kernel
def t31365 : CertTree := (.branch false t59189 [(2,t59190),(5,t59191),(8,t59192),(9,t59193)])
theorem t31365_ok : checkTreeNode 12 85 9 [1,3,0,6,8,0,7,5,0,0,2] [] [] t31365 = true := by
  dsimp only [t31365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59189_ok,t59190_ok,t59191_ok,t59192_ok,t59193_ok]
  decide +kernel
def t31364 : CertTree := (.conflictDup 0 3 6 8)
theorem t31364_ok : checkTreeNode 12 85 9 [1,3,8,6,0,0,7,5,0,0,2] [] [] t31364 = true := by
  decide +kernel
def t31363 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t31363_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,7,5,0,0,2] [8] [] t31363 = true := by
  decide +kernel
def t31362 : CertTree := (.branch false t59184 [(2,t59185),(4,t59186),(6,t59187),(8,t59188)])
theorem t31362_ok : checkTreeNode 12 85 9 [1,3,0,6,0,7,0,5,0,8,2] [] [] t31362 = true := by
  dsimp only [t31362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59184_ok,t59185_ok,t59186_ok,t59187_ok,t59188_ok]
  decide +kernel
def t31361 : CertTree := (.branch false t59179 [(2,t59180),(4,t59181),(6,t59182),(9,t59183)])
theorem t31361_ok : checkTreeNode 12 85 9 [1,3,0,6,0,7,0,5,8,0,2] [] [] t31361 = true := by
  dsimp only [t31361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59179_ok,t59180_ok,t59181_ok,t59182_ok,t59183_ok]
  decide +kernel
def t31360 : CertTree := (.branch false t59174 [(2,t59175),(4,t59176),(8,t59177),(9,t59178)])
theorem t31360_ok : checkTreeNode 12 85 9 [1,3,0,6,0,7,8,5,0,0,2] [] [] t31360 = true := by
  dsimp only [t31360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59174_ok,t59175_ok,t59176_ok,t59177_ok,t59178_ok]
  decide +kernel
def t31359 : CertTree := (.branch false t59169 [(2,t59170),(6,t59171),(8,t59172),(9,t59173)])
theorem t31359_ok : checkTreeNode 12 85 9 [1,3,0,6,8,7,0,5,0,0,2] [] [] t31359 = true := by
  dsimp only [t31359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59169_ok,t59170_ok,t59171_ok,t59172_ok,t59173_ok]
  decide +kernel
def t31358 : CertTree := (.dual 10000 [(238,p 0x175cb4a0990730f18a40c51862883142),(952,p 0x2eb92941120e61a2948),(477,p 0x2ea92941120e61a2948),(952,p 0x2ea9294111ce61a2948),(238,p 0x5c94a4294a)] [])
theorem t31358_ok : checkTreeNode 12 85 9 [1,3,8,6,0,7,0,5,0,0,2] [] [] t31358 = true := by
  decide +kernel
def t31357 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t31357_ok : checkTreeNode 12 85 9 [1,3,0,6,0,7,0,5,0,0,2] [8] [] t31357 = true := by
  decide +kernel
def t15638 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t15638_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,0,5,0,0,2] [7] [] t15638 = true := by
  decide +kernel
def t15637 : CertTree := (.branch false t31375 [(2,t31376),(4,t31377),(5,t31378),(6,t31379),(8,t31380)])
theorem t15637_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,0,5,0,7,2] [] [] t15637 = true := by
  dsimp only [t15637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31375_ok,t31376_ok,t31377_ok,t31378_ok,t31379_ok,t31380_ok]
  decide +kernel
def t15636 : CertTree := (.branch false t31369 [(2,t31370),(4,t31371),(5,t31372),(6,t31373),(9,t31374)])
theorem t15636_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,0,5,7,0,2] [] [] t15636 = true := by
  dsimp only [t15636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31369_ok,t31370_ok,t31371_ok,t31372_ok,t31373_ok,t31374_ok]
  decide +kernel
def t15635 : CertTree := (.branch false t31363 [(2,t31364),(4,t31365),(5,t31366),(8,t31367),(9,t31368)])
theorem t15635_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,7,5,0,0,2] [] [] t15635 = true := by
  dsimp only [t15635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31363_ok,t31364_ok,t31365_ok,t31366_ok,t31367_ok,t31368_ok]
  decide +kernel
def t15634 : CertTree := (.branch false t31357 [(2,t31358),(4,t31359),(6,t31360),(8,t31361),(9,t31362)])
theorem t15634_ok : checkTreeNode 12 85 8 [1,3,0,6,0,7,0,5,0,0,2] [] [] t15634 = true := by
  dsimp only [t15634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31357_ok,t31358_ok,t31359_ok,t31360_ok,t31361_ok,t31362_ok]
  decide +kernel
end Pure12L85
