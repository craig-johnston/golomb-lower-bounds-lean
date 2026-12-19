import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t204020 : CertTree := (.conflictDup 1 3 8 11)
theorem t204020_ok : checkTreeNode 12 85 15 [1,3,14,5,6,12,13,9,7,8,2] [] [] t204020 = true := by
  decide +kernel
def t204019 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204019_ok : checkTreeNode 12 85 15 [1,3,0,5,6,12,13,9,7,8,2] [14] [] t204019 = true := by
  decide +kernel
def t204018 : CertTree := (.conflictDup 1 3 8 11)
theorem t204018_ok : checkTreeNode 12 85 15 [1,3,14,5,6,12,9,13,7,8,2] [] [] t204018 = true := by
  decide +kernel
def t204017 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204017_ok : checkTreeNode 12 85 15 [1,3,0,5,6,12,9,13,7,8,2] [14] [] t204017 = true := by
  decide +kernel
def t204016 : CertTree := (.conflictDup 2 4 8 11)
theorem t204016_ok : checkTreeNode 12 85 15 [1,3,14,5,6,12,13,7,9,8,2] [] [] t204016 = true := by
  decide +kernel
def t204015 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204015_ok : checkTreeNode 12 85 15 [1,3,0,5,6,12,13,7,9,8,2] [14] [] t204015 = true := by
  decide +kernel
def t204014 : CertTree := (.conflictDup 0 4 8 11)
theorem t204014_ok : checkTreeNode 12 85 15 [1,3,14,5,6,9,7,12,13,8,2] [] [] t204014 = true := by
  decide +kernel
def t204013 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204013_ok : checkTreeNode 12 85 15 [1,3,0,5,6,9,7,12,13,8,2] [14] [] t204013 = true := by
  decide +kernel
def t192204 : CertTree := (.conflictDup 3 6 7 10)
theorem t192204_ok : checkTreeNode 12 85 14 [1,3,0,5,6,13,12,9,7,8,2] [] [] t192204 = true := by
  decide +kernel
def t192203 : CertTree := (.conflictDup 0 3 8 11)
theorem t192203_ok : checkTreeNode 12 85 14 [1,3,13,5,6,0,12,9,7,8,2] [] [] t192203 = true := by
  decide +kernel
def t192202 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192202_ok : checkTreeNode 12 85 14 [1,3,0,5,6,0,12,9,7,8,2] [13] [] t192202 = true := by
  decide +kernel
def t192201 : CertTree := (.branch false t204019 [(2,t204020)])
theorem t192201_ok : checkTreeNode 12 85 14 [1,3,0,5,6,12,13,9,7,8,2] [] [] t192201 = true := by
  dsimp only [t192201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204019_ok,t204020_ok]
  decide +kernel
def t192200 : CertTree := (.conflictDup 0 3 8 11)
theorem t192200_ok : checkTreeNode 12 85 14 [1,3,13,5,6,12,0,9,7,8,2] [] [] t192200 = true := by
  decide +kernel
def t192199 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192199_ok : checkTreeNode 12 85 14 [1,3,0,5,6,12,0,9,7,8,2] [13] [] t192199 = true := by
  decide +kernel
def t192198 : CertTree := (.conflictDup 4 6 7 9)
theorem t192198_ok : checkTreeNode 12 85 14 [1,3,0,5,6,13,9,12,7,8,2] [] [] t192198 = true := by
  decide +kernel
def t192197 : CertTree := (.conflictDup 0 3 8 11)
theorem t192197_ok : checkTreeNode 12 85 14 [1,3,13,5,6,0,9,12,7,8,2] [] [] t192197 = true := by
  decide +kernel
def t192196 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192196_ok : checkTreeNode 12 85 14 [1,3,0,5,6,0,9,12,7,8,2] [13] [] t192196 = true := by
  decide +kernel
def t192195 : CertTree := (.branch false t204017 [(2,t204018)])
theorem t192195_ok : checkTreeNode 12 85 14 [1,3,0,5,6,12,9,13,7,8,2] [] [] t192195 = true := by
  dsimp only [t192195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204017_ok,t204018_ok]
  decide +kernel
def t192194 : CertTree := (.conflictDup 0 3 8 11)
theorem t192194_ok : checkTreeNode 12 85 14 [1,3,13,5,6,12,9,0,7,8,2] [] [] t192194 = true := by
  decide +kernel
def t192193 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t192193_ok : checkTreeNode 12 85 14 [1,3,0,5,6,12,9,0,7,8,2] [13] [] t192193 = true := by
  decide +kernel
def t192192 : CertTree := (.branch false t204015 [(2,t204016)])
theorem t192192_ok : checkTreeNode 12 85 14 [1,3,0,5,6,12,13,7,9,8,2] [] [] t192192 = true := by
  dsimp only [t192192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204015_ok,t204016_ok]
  decide +kernel
def t192191 : CertTree := (.conflictDup 0 3 8 10)
theorem t192191_ok : checkTreeNode 12 85 14 [1,3,13,5,6,12,0,7,9,8,2] [] [] t192191 = true := by
  decide +kernel
def t192190 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192190_ok : checkTreeNode 12 85 14 [1,3,0,5,6,12,0,7,9,8,2] [13] [] t192190 = true := by
  decide +kernel
def t192189 : CertTree := (.conflictDup 5 7 8 11)
theorem t192189_ok : checkTreeNode 12 85 14 [1,3,0,5,6,13,9,7,12,8,2] [] [] t192189 = true := by
  decide +kernel
def t192188 : CertTree := (.conflictDup 0 4 8 11)
theorem t192188_ok : checkTreeNode 12 85 14 [1,3,13,5,6,0,9,7,12,8,2] [] [] t192188 = true := by
  decide +kernel
def t192187 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192187_ok : checkTreeNode 12 85 14 [1,3,0,5,6,0,9,7,12,8,2] [13] [] t192187 = true := by
  decide +kernel
def t192186 : CertTree := (.conflictDup 3 6 8 11)
theorem t192186_ok : checkTreeNode 12 85 14 [1,3,0,5,6,12,9,7,13,8,2] [] [] t192186 = true := by
  decide +kernel
def t192185 : CertTree := (.conflictDup 1 3 6 8)
theorem t192185_ok : checkTreeNode 12 85 14 [1,3,13,5,6,12,9,7,0,8,2] [] [] t192185 = true := by
  decide +kernel
def t192184 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192184_ok : checkTreeNode 12 85 14 [1,3,0,5,6,12,9,7,0,8,2] [13] [] t192184 = true := by
  decide +kernel
def t192183 : CertTree := (.conflictDup 5 7 8 10)
theorem t192183_ok : checkTreeNode 12 85 14 [1,3,0,5,6,9,12,7,13,8,2] [] [] t192183 = true := by
  decide +kernel
def t192182 : CertTree := (.conflictDup 0 5 5 8)
theorem t192182_ok : checkTreeNode 12 85 14 [1,3,13,5,6,9,12,7,0,8,2] [] [] t192182 = true := by
  decide +kernel
def t192181 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192181_ok : checkTreeNode 12 85 14 [1,3,0,5,6,9,12,7,0,8,2] [13] [] t192181 = true := by
  decide +kernel
def t192180 : CertTree := (.conflictDup 3 6 6 9)
theorem t192180_ok : checkTreeNode 12 85 14 [1,3,0,5,6,13,9,7,8,10,2] [] [] t192180 = true := by
  decide +kernel
def t192179 : CertTree := (.conflictDup 2 4 8 10)
theorem t192179_ok : checkTreeNode 12 85 14 [1,3,13,5,6,0,9,7,8,10,2] [] [] t192179 = true := by
  decide +kernel
def t192178 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192178_ok : checkTreeNode 12 85 14 [1,3,0,5,6,0,9,7,8,10,2] [13] [] t192178 = true := by
  decide +kernel
def t192177 : CertTree := (.conflictDup 5 7 8 11)
theorem t192177_ok : checkTreeNode 12 85 14 [1,3,0,5,6,13,8,7,9,10,2] [] [] t192177 = true := by
  decide +kernel
def t192176 : CertTree := (.conflictDup 1 4 8 11)
theorem t192176_ok : checkTreeNode 12 85 14 [1,3,13,5,6,0,8,7,9,10,2] [] [] t192176 = true := by
  decide +kernel
def t192175 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192175_ok : checkTreeNode 12 85 14 [1,3,0,5,6,0,8,7,9,10,2] [13] [] t192175 = true := by
  decide +kernel
def t192174 : CertTree := (.conflictDup 5 7 8 10)
theorem t192174_ok : checkTreeNode 12 85 14 [1,3,0,5,6,13,7,9,12,8,2] [] [] t192174 = true := by
  decide +kernel
def t192173 : CertTree := (.conflictDup 0 4 8 11)
theorem t192173_ok : checkTreeNode 12 85 14 [1,3,13,5,6,0,7,9,12,8,2] [] [] t192173 = true := by
  decide +kernel
def t192172 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192172_ok : checkTreeNode 12 85 14 [1,3,0,5,6,0,7,9,12,8,2] [13] [] t192172 = true := by
  decide +kernel
def t192171 : CertTree := (.conflictDup 3 6 8 11)
theorem t192171_ok : checkTreeNode 12 85 14 [1,3,0,5,6,12,7,9,13,8,2] [] [] t192171 = true := by
  decide +kernel
def t192170 : CertTree := (.conflictDup 1 3 6 8)
theorem t192170_ok : checkTreeNode 12 85 14 [1,3,13,5,6,12,7,9,0,8,2] [] [] t192170 = true := by
  decide +kernel
def t192169 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192169_ok : checkTreeNode 12 85 14 [1,3,0,5,6,12,7,9,0,8,2] [13] [] t192169 = true := by
  decide +kernel
def t192168 : CertTree := (.branch false t204013 [(2,t204014)])
theorem t192168_ok : checkTreeNode 12 85 14 [1,3,0,5,6,9,7,12,13,8,2] [] [] t192168 = true := by
  dsimp only [t192168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204013_ok,t204014_ok]
  decide +kernel
def t192167 : CertTree := (.conflictDup 0 5 5 8)
theorem t192167_ok : checkTreeNode 12 85 14 [1,3,13,5,6,9,7,12,0,8,2] [] [] t192167 = true := by
  decide +kernel
def t192166 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192166_ok : checkTreeNode 12 85 14 [1,3,0,5,6,9,7,12,0,8,2] [13] [] t192166 = true := by
  decide +kernel
def t192165 : CertTree := (.conflictDup 5 7 8 11)
theorem t192165_ok : checkTreeNode 12 85 14 [1,3,0,5,6,13,7,9,8,10,2] [] [] t192165 = true := by
  decide +kernel
def t192164 : CertTree := (.conflictDup 2 4 8 10)
theorem t192164_ok : checkTreeNode 12 85 14 [1,3,13,5,6,0,7,9,8,10,2] [] [] t192164 = true := by
  decide +kernel
def t192163 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192163_ok : checkTreeNode 12 85 14 [1,3,0,5,6,0,7,9,8,10,2] [13] [] t192163 = true := by
  decide +kernel
def t192162 : CertTree := (.conflictDup 4 6 8 10)
theorem t192162_ok : checkTreeNode 12 85 14 [1,3,0,5,6,13,7,8,9,10,2] [] [] t192162 = true := by
  decide +kernel
def t192161 : CertTree := (.conflictDup 1 4 8 11)
theorem t192161_ok : checkTreeNode 12 85 14 [1,3,13,5,6,0,7,8,9,10,2] [] [] t192161 = true := by
  decide +kernel
def t192160 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192160_ok : checkTreeNode 12 85 14 [1,3,0,5,6,0,7,8,9,10,2] [13] [] t192160 = true := by
  decide +kernel
def t168376 : CertTree := (.branch false t192202 [(2,t192203),(5,t192204)])
theorem t168376_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,12,9,7,8,2] [] [] t168376 = true := by
  dsimp only [t168376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192202_ok,t192203_ok,t192204_ok]
  decide +kernel
def t168375 : CertTree := (.branch false t192199 [(2,t192200),(6,t192201)])
theorem t168375_ok : checkTreeNode 12 85 13 [1,3,0,5,6,12,0,9,7,8,2] [] [] t168375 = true := by
  dsimp only [t168375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192199_ok,t192200_ok,t192201_ok]
  decide +kernel
def t168374 : CertTree := (.conflictDup 2 4 8 11)
theorem t168374_ok : checkTreeNode 12 85 13 [1,3,12,5,6,0,0,9,7,8,2] [] [] t168374 = true := by
  decide +kernel
def t168373 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t168373_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,0,9,7,8,2] [12] [] t168373 = true := by
  decide +kernel
def t168372 : CertTree := (.branch false t192196 [(2,t192197),(5,t192198)])
theorem t168372_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,9,12,7,8,2] [] [] t168372 = true := by
  dsimp only [t168372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192196_ok,t192197_ok,t192198_ok]
  decide +kernel
def t168371 : CertTree := (.branch false t192193 [(2,t192194),(7,t192195)])
theorem t168371_ok : checkTreeNode 12 85 13 [1,3,0,5,6,12,9,0,7,8,2] [] [] t168371 = true := by
  dsimp only [t168371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192193_ok,t192194_ok,t192195_ok]
  decide +kernel
def t168370 : CertTree := (.conflictDup 2 4 8 11)
theorem t168370_ok : checkTreeNode 12 85 13 [1,3,12,5,6,0,9,0,7,8,2] [] [] t168370 = true := by
  decide +kernel
def t168369 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t168369_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,9,0,7,8,2] [12] [] t168369 = true := by
  decide +kernel
def t168368 : CertTree := (.conflictDup 6 8 8 11)
theorem t168368_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,12,7,9,8,2] [] [] t168368 = true := by
  decide +kernel
def t168367 : CertTree := (.branch false t192190 [(2,t192191),(6,t192192)])
theorem t168367_ok : checkTreeNode 12 85 13 [1,3,0,5,6,12,0,7,9,8,2] [] [] t168367 = true := by
  dsimp only [t168367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192190_ok,t192191_ok,t192192_ok]
  decide +kernel
def t168366 : CertTree := (.conflictDup 2 4 8 10)
theorem t168366_ok : checkTreeNode 12 85 13 [1,3,12,5,6,0,0,7,9,8,2] [] [] t168366 = true := by
  decide +kernel
def t168365 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t168365_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,0,7,9,8,2] [12] [] t168365 = true := by
  decide +kernel
def t168364 : CertTree := (.branch false t192187 [(2,t192188),(5,t192189)])
theorem t168364_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,9,7,12,8,2] [] [] t168364 = true := by
  dsimp only [t168364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192187_ok,t192188_ok,t192189_ok]
  decide +kernel
def t168363 : CertTree := (.branch false t192184 [(2,t192185),(8,t192186)])
theorem t168363_ok : checkTreeNode 12 85 13 [1,3,0,5,6,12,9,7,0,8,2] [] [] t168363 = true := by
  dsimp only [t168363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192184_ok,t192185_ok,t192186_ok]
  decide +kernel
def t168362 : CertTree := (.conflictDup 0 3 6 8)
theorem t168362_ok : checkTreeNode 12 85 13 [1,3,12,5,6,0,9,7,0,8,2] [] [] t168362 = true := by
  decide +kernel
def t168361 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t168361_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,9,7,0,8,2] [12] [] t168361 = true := by
  decide +kernel
def t168360 : CertTree := (.conflictDup 3 6 8 10)
theorem t168360_ok : checkTreeNode 12 85 13 [1,3,0,5,6,9,0,7,12,8,2] [] [] t168360 = true := by
  decide +kernel
def t168359 : CertTree := (.branch false t192181 [(2,t192182),(8,t192183)])
theorem t168359_ok : checkTreeNode 12 85 13 [1,3,0,5,6,9,12,7,0,8,2] [] [] t168359 = true := by
  dsimp only [t168359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192181_ok,t192182_ok,t192183_ok]
  decide +kernel
def t168358 : CertTree := (.conflictDup 1 3 4 6)
theorem t168358_ok : checkTreeNode 12 85 13 [1,3,12,5,6,9,0,7,0,8,2] [] [] t168358 = true := by
  decide +kernel
def t168357 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t168357_ok : checkTreeNode 12 85 13 [1,3,0,5,6,9,0,7,0,8,2] [12] [] t168357 = true := by
  decide +kernel
def t168356 : CertTree := (.branch false t192178 [(2,t192179),(5,t192180)])
theorem t168356_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,9,7,8,10,2] [] [] t168356 = true := by
  dsimp only [t168356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192178_ok,t192179_ok,t192180_ok]
  decide +kernel
def t168355 : CertTree := (.branch false t192175 [(2,t192176),(5,t192177)])
theorem t168355_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,8,7,9,10,2] [] [] t168355 = true := by
  dsimp only [t168355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192175_ok,t192176_ok,t192177_ok]
  decide +kernel
def t168354 : CertTree := (.conflictDup 6 8 8 11)
theorem t168354_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,7,12,9,8,2] [] [] t168354 = true := by
  decide +kernel
def t168353 : CertTree := (.conflictDup 5 7 8 11)
theorem t168353_ok : checkTreeNode 12 85 13 [1,3,0,5,6,12,7,0,9,8,2] [] [] t168353 = true := by
  decide +kernel
def t168352 : CertTree := (.conflictDup 2 4 8 10)
theorem t168352_ok : checkTreeNode 12 85 13 [1,3,12,5,6,0,7,0,9,8,2] [] [] t168352 = true := by
  decide +kernel
def t168351 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t168351_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,7,0,9,8,2] [12] [] t168351 = true := by
  decide +kernel
def t168350 : CertTree := (.branch false t192172 [(2,t192173),(5,t192174)])
theorem t168350_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,7,9,12,8,2] [] [] t168350 = true := by
  dsimp only [t168350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192172_ok,t192173_ok,t192174_ok]
  decide +kernel
def t168349 : CertTree := (.branch false t192169 [(2,t192170),(8,t192171)])
theorem t168349_ok : checkTreeNode 12 85 13 [1,3,0,5,6,12,7,9,0,8,2] [] [] t168349 = true := by
  dsimp only [t168349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192169_ok,t192170_ok,t192171_ok]
  decide +kernel
def t168348 : CertTree := (.conflictDup 0 3 6 8)
theorem t168348_ok : checkTreeNode 12 85 13 [1,3,12,5,6,0,7,9,0,8,2] [] [] t168348 = true := by
  decide +kernel
def t168347 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t168347_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,7,9,0,8,2] [12] [] t168347 = true := by
  decide +kernel
def t168346 : CertTree := (.conflictDup 4 7 8 11)
theorem t168346_ok : checkTreeNode 12 85 13 [1,3,0,5,6,9,7,0,12,8,2] [] [] t168346 = true := by
  decide +kernel
def t168345 : CertTree := (.branch false t192166 [(2,t192167),(8,t192168)])
theorem t168345_ok : checkTreeNode 12 85 13 [1,3,0,5,6,9,7,12,0,8,2] [] [] t168345 = true := by
  dsimp only [t168345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192166_ok,t192167_ok,t192168_ok]
  decide +kernel
def t168344 : CertTree := (.conflictDup 0 3 5 7)
theorem t168344_ok : checkTreeNode 12 85 13 [1,3,12,5,6,9,7,0,0,8,2] [] [] t168344 = true := by
  decide +kernel
def t168343 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t168343_ok : checkTreeNode 12 85 13 [1,3,0,5,6,9,7,0,0,8,2] [12] [] t168343 = true := by
  decide +kernel
def t168342 : CertTree := (.branch false t192163 [(2,t192164),(5,t192165)])
theorem t168342_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,7,9,8,10,2] [] [] t168342 = true := by
  dsimp only [t168342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192163_ok,t192164_ok,t192165_ok]
  decide +kernel
def t168341 : CertTree := (.branch false t192160 [(2,t192161),(5,t192162)])
theorem t168341_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,7,8,9,10,2] [] [] t168341 = true := by
  dsimp only [t168341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192160_ok,t192161_ok,t192162_ok]
  decide +kernel
def t132880 : CertTree := (.branch false t168373 [(2,t168374),(5,t168375),(6,t168376)])
theorem t132880_ok : checkTreeNode 12 85 12 [1,3,0,5,6,0,0,9,7,8,2] [] [] t132880 = true := by
  dsimp only [t132880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168373_ok,t168374_ok,t168375_ok,t168376_ok]
  decide +kernel
def t132879 : CertTree := (.branch false t168369 [(2,t168370),(5,t168371),(7,t168372)])
theorem t132879_ok : checkTreeNode 12 85 12 [1,3,0,5,6,0,9,0,7,8,2] [] [] t132879 = true := by
  dsimp only [t132879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168369_ok,t168370_ok,t168371_ok,t168372_ok]
  decide +kernel
def t132878 : CertTree := (.branch false t168365 [(2,t168366),(5,t168367),(6,t168368)])
theorem t132878_ok : checkTreeNode 12 85 12 [1,3,0,5,6,0,0,7,9,8,2] [] [] t132878 = true := by
  dsimp only [t132878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168365_ok,t168366_ok,t168367_ok,t168368_ok]
  decide +kernel
def t132877 : CertTree := (.branch false t168361 [(2,t168362),(5,t168363),(8,t168364)])
theorem t132877_ok : checkTreeNode 12 85 12 [1,3,0,5,6,0,9,7,0,8,2] [] [] t132877 = true := by
  dsimp only [t132877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168361_ok,t168362_ok,t168363_ok,t168364_ok]
  decide +kernel
def t132876 : CertTree := (.branch false t168357 [(2,t168358),(6,t168359),(8,t168360)])
theorem t132876_ok : checkTreeNode 12 85 12 [1,3,0,5,6,9,0,7,0,8,2] [] [] t132876 = true := by
  dsimp only [t132876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168357_ok,t168358_ok,t168359_ok,t168360_ok]
  decide +kernel
def t132875 : CertTree := (.advance 9 11 t168356)
theorem t132875_ok : checkTreeNode 12 85 12 [1,3,0,5,6,0,9,7,8,10,2] [] [] t132875 = true := by
  dsimp only [t132875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168356_ok]
  decide +kernel
def t132874 : CertTree := (.advance 9 11 t168355)
theorem t132874_ok : checkTreeNode 12 85 12 [1,3,0,5,6,0,8,7,9,10,2] [] [] t132874 = true := by
  dsimp only [t132874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168355_ok]
  decide +kernel
def t132873 : CertTree := (.branch false t168351 [(2,t168352),(5,t168353),(7,t168354)])
theorem t132873_ok : checkTreeNode 12 85 12 [1,3,0,5,6,0,7,0,9,8,2] [] [] t132873 = true := by
  dsimp only [t132873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168351_ok,t168352_ok,t168353_ok,t168354_ok]
  decide +kernel
def t132872 : CertTree := (.branch false t168347 [(2,t168348),(5,t168349),(8,t168350)])
theorem t132872_ok : checkTreeNode 12 85 12 [1,3,0,5,6,0,7,9,0,8,2] [] [] t132872 = true := by
  dsimp only [t132872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168347_ok,t168348_ok,t168349_ok,t168350_ok]
  decide +kernel
def t132871 : CertTree := (.branch false t168343 [(2,t168344),(7,t168345),(8,t168346)])
theorem t132871_ok : checkTreeNode 12 85 12 [1,3,0,5,6,9,7,0,0,8,2] [] [] t132871 = true := by
  dsimp only [t132871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168343_ok,t168344_ok,t168345_ok,t168346_ok]
  decide +kernel
def t132870 : CertTree := (.advance 9 11 t168342)
theorem t132870_ok : checkTreeNode 12 85 12 [1,3,0,5,6,0,7,9,8,10,2] [] [] t132870 = true := by
  dsimp only [t132870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168342_ok]
  decide +kernel
def t132869 : CertTree := (.advance 9 11 t168341)
theorem t132869_ok : checkTreeNode 12 85 12 [1,3,0,5,6,0,7,8,9,10,2] [] [] t132869 = true := by
  dsimp only [t132869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168341_ok]
  decide +kernel
def t94366 : CertTree := (.advance 3 5 t132880)
theorem t94366_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,0,9,7,8,2] [] [] t94366 = true := by
  dsimp only [t94366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132880_ok]
  decide +kernel
def t94365 : CertTree := (.advance 3 5 t132879)
theorem t94365_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,9,0,7,8,2] [] [] t94365 = true := by
  dsimp only [t94365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132879_ok]
  decide +kernel
def t94364 : CertTree := (.conflictDup 6 8 8 10)
theorem t94364_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,9,8,7,10,2] [] [] t94364 = true := by
  decide +kernel
def t94363 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2),(1,p 0x5a94)] [])
theorem t94363_ok : checkTreeNode 12 85 11 [1,3,0,5,6,10,9,8,7,0,2] [] [] t94363 = true := by
  decide +kernel
def t94362 : CertTree := (.conflictDup 2 4 7 9)
theorem t94362_ok : checkTreeNode 12 85 11 [1,3,10,5,6,0,9,8,7,0,2] [] [] t94362 = true := by
  decide +kernel
def t94361 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t94361_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,9,8,7,0,2] [10] [] t94361 = true := by
  decide +kernel
def t94360 : CertTree := (.conflictDup 6 8 8 10)
theorem t94360_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,8,9,7,10,2] [] [] t94360 = true := by
  decide +kernel
def t94359 : CertTree := (.conflictDup 4 6 7 9)
theorem t94359_ok : checkTreeNode 12 85 11 [1,3,0,5,6,10,8,9,7,0,2] [] [] t94359 = true := by
  decide +kernel
def t94358 : CertTree := (.conflictDup 1 5 6 9)
theorem t94358_ok : checkTreeNode 12 85 11 [1,3,10,5,6,0,8,9,7,0,2] [] [] t94358 = true := by
  decide +kernel
def t94357 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t94357_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,8,9,7,0,2] [10] [] t94357 = true := by
  decide +kernel
def t94356 : CertTree := (.conflictDup 5 7 8 10)
theorem t94356_ok : checkTreeNode 12 85 11 [1,3,0,5,6,9,8,0,7,10,2] [] [] t94356 = true := by
  decide +kernel
def t94355 : CertTree := (.conflictDup 5 7 7 9)
theorem t94355_ok : checkTreeNode 12 85 11 [1,3,0,5,6,9,8,10,7,0,2] [] [] t94355 = true := by
  decide +kernel
def t94354 : CertTree := (.conflictDup 2 4 4 6)
theorem t94354_ok : checkTreeNode 12 85 11 [1,3,10,5,6,9,8,0,7,0,2] [] [] t94354 = true := by
  decide +kernel
def t94353 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94353_ok : checkTreeNode 12 85 11 [1,3,0,5,6,9,8,0,7,0,2] [10] [] t94353 = true := by
  decide +kernel
def t94352 : CertTree := (.conflictDup 3 6 8 11)
theorem t94352_ok : checkTreeNode 12 85 11 [1,3,0,5,6,8,0,9,7,10,2] [] [] t94352 = true := by
  decide +kernel
def t94351 : CertTree := (.conflictDup 3 6 6 8)
theorem t94351_ok : checkTreeNode 12 85 11 [1,3,0,5,6,8,10,9,7,0,2] [] [] t94351 = true := by
  decide +kernel
def t94350 : CertTree := (.conflictDup 0 3 4 6)
theorem t94350_ok : checkTreeNode 12 85 11 [1,3,10,5,6,8,0,9,7,0,2] [] [] t94350 = true := by
  decide +kernel
def t94349 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t94349_ok : checkTreeNode 12 85 11 [1,3,0,5,6,8,0,9,7,0,2] [10] [] t94349 = true := by
  decide +kernel
def t94348 : CertTree := (.conflictDup 3 6 8 11)
theorem t94348_ok : checkTreeNode 12 85 11 [1,3,0,5,6,8,9,0,7,10,2] [] [] t94348 = true := by
  decide +kernel
def t94347 : CertTree := (.conflictDup 5 7 7 9)
theorem t94347_ok : checkTreeNode 12 85 11 [1,3,0,5,6,8,9,10,7,0,2] [] [] t94347 = true := by
  decide +kernel
def t94346 : CertTree := (.conflictDup 0 3 4 6)
theorem t94346_ok : checkTreeNode 12 85 11 [1,3,10,5,6,8,9,0,7,0,2] [] [] t94346 = true := by
  decide +kernel
def t94345 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94345_ok : checkTreeNode 12 85 11 [1,3,0,5,6,8,9,0,7,0,2] [10] [] t94345 = true := by
  decide +kernel
def t94344 : CertTree := (.advance 3 5 t132878)
theorem t94344_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,0,7,9,8,2] [] [] t94344 = true := by
  dsimp only [t94344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132878_ok]
  decide +kernel
def t94343 : CertTree := (.advance 3 5 t132877)
theorem t94343_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,9,7,0,8,2] [] [] t94343 = true := by
  dsimp only [t94343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132877_ok]
  decide +kernel
def t94342 : CertTree := (.advance 3 5 t132876)
theorem t94342_ok : checkTreeNode 12 85 11 [1,3,0,5,6,9,0,7,0,8,2] [] [] t94342 = true := by
  dsimp only [t94342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132876_ok]
  decide +kernel
def t94341 : CertTree := (.advance 3 5 t132875)
theorem t94341_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,9,7,8,10,2] [] [] t94341 = true := by
  dsimp only [t94341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132875_ok]
  decide +kernel
def t94340 : CertTree := (.conflictDup 4 6 6 8)
theorem t94340_ok : checkTreeNode 12 85 11 [1,3,0,5,6,10,9,7,8,0,2] [] [] t94340 = true := by
  decide +kernel
def t94339 : CertTree := (.conflictDup 2 4 7 9)
theorem t94339_ok : checkTreeNode 12 85 11 [1,3,10,5,6,0,9,7,8,0,2] [] [] t94339 = true := by
  decide +kernel
def t94338 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t94338_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,9,7,8,0,2] [10] [] t94338 = true := by
  decide +kernel
def t94337 : CertTree := (.advance 3 5 t132874)
theorem t94337_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,8,7,9,10,2] [] [] t94337 = true := by
  dsimp only [t94337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132874_ok]
  decide +kernel
def t94336 : CertTree := (.conflictDup 4 6 7 9)
theorem t94336_ok : checkTreeNode 12 85 11 [1,3,0,5,6,10,8,7,9,0,2] [] [] t94336 = true := by
  decide +kernel
def t94335 : CertTree := (.conflictDup 1 5 6 9)
theorem t94335_ok : checkTreeNode 12 85 11 [1,3,10,5,6,0,8,7,9,0,2] [] [] t94335 = true := by
  decide +kernel
def t94334 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t94334_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,8,7,9,0,2] [10] [] t94334 = true := by
  decide +kernel
def t94333 : CertTree := (.conflictDup 3 6 8 10)
theorem t94333_ok : checkTreeNode 12 85 11 [1,3,0,5,6,8,0,7,9,10,2] [] [] t94333 = true := by
  decide +kernel
def t94332 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2),(1,p 0x5a94)] [])
theorem t94332_ok : checkTreeNode 12 85 11 [1,3,0,5,6,8,10,7,9,0,2] [] [] t94332 = true := by
  decide +kernel
def t94331 : CertTree := (.conflictDup 0 3 4 6)
theorem t94331_ok : checkTreeNode 12 85 11 [1,3,10,5,6,8,0,7,9,0,2] [] [] t94331 = true := by
  decide +kernel
def t94330 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t94330_ok : checkTreeNode 12 85 11 [1,3,0,5,6,8,0,7,9,0,2] [10] [] t94330 = true := by
  decide +kernel
def t94329 : CertTree := (.advance 3 5 t132873)
theorem t94329_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,7,0,9,8,2] [] [] t94329 = true := by
  dsimp only [t94329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132873_ok]
  decide +kernel
def t94328 : CertTree := (.advance 3 5 t132872)
theorem t94328_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,7,9,0,8,2] [] [] t94328 = true := by
  dsimp only [t94328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132872_ok]
  decide +kernel
def t94327 : CertTree := (.advance 3 5 t132871)
theorem t94327_ok : checkTreeNode 12 85 11 [1,3,0,5,6,9,7,0,0,8,2] [] [] t94327 = true := by
  dsimp only [t94327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132871_ok]
  decide +kernel
def t94326 : CertTree := (.advance 3 5 t132870)
theorem t94326_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,7,9,8,10,2] [] [] t94326 = true := by
  dsimp only [t94326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132870_ok]
  decide +kernel
def t94325 : CertTree := (.conflictDup 5 7 7 9)
theorem t94325_ok : checkTreeNode 12 85 11 [1,3,0,5,6,10,7,9,8,0,2] [] [] t94325 = true := by
  decide +kernel
def t94324 : CertTree := (.conflictDup 1 5 6 9)
theorem t94324_ok : checkTreeNode 12 85 11 [1,3,10,5,6,0,7,9,8,0,2] [] [] t94324 = true := by
  decide +kernel
def t94323 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t94323_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,7,9,8,0,2] [10] [] t94323 = true := by
  decide +kernel
def t94322 : CertTree := (.conflictDup 3 6 8 11)
theorem t94322_ok : checkTreeNode 12 85 11 [1,3,0,5,6,9,7,0,8,10,2] [] [] t94322 = true := by
  decide +kernel
def t94321 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2),(1,p 0x5a94)] [])
theorem t94321_ok : checkTreeNode 12 85 11 [1,3,0,5,6,9,7,10,8,0,2] [] [] t94321 = true := by
  decide +kernel
def t94320 : CertTree := (.conflictDup 2 4 4 6)
theorem t94320_ok : checkTreeNode 12 85 11 [1,3,10,5,6,9,7,0,8,0,2] [] [] t94320 = true := by
  decide +kernel
def t94319 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94319_ok : checkTreeNode 12 85 11 [1,3,0,5,6,9,7,0,8,0,2] [10] [] t94319 = true := by
  decide +kernel
def t94318 : CertTree := (.advance 3 5 t132869)
theorem t94318_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,7,8,9,10,2] [] [] t94318 = true := by
  dsimp only [t94318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132869_ok]
  decide +kernel
def t94317 : CertTree := (.conflictDup 5 7 7 9)
theorem t94317_ok : checkTreeNode 12 85 11 [1,3,0,5,6,10,7,8,9,0,2] [] [] t94317 = true := by
  decide +kernel
def t94316 : CertTree := (.conflictDup 1 5 6 9)
theorem t94316_ok : checkTreeNode 12 85 11 [1,3,10,5,6,0,7,8,9,0,2] [] [] t94316 = true := by
  decide +kernel
def t94315 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t94315_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,7,8,9,0,2] [10] [] t94315 = true := by
  decide +kernel
def t94314 : CertTree := (.conflictDup 4 7 8 11)
theorem t94314_ok : checkTreeNode 12 85 11 [1,3,0,5,6,8,7,0,9,10,2] [] [] t94314 = true := by
  decide +kernel
def t94313 : CertTree := (.conflictDup 3 6 7 9)
theorem t94313_ok : checkTreeNode 12 85 11 [1,3,0,5,6,8,7,10,9,0,2] [] [] t94313 = true := by
  decide +kernel
def t94312 : CertTree := (.conflictDup 2 4 5 7)
theorem t94312_ok : checkTreeNode 12 85 11 [1,3,10,5,6,8,7,0,9,0,2] [] [] t94312 = true := by
  decide +kernel
def t94311 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94311_ok : checkTreeNode 12 85 11 [1,3,0,5,6,8,7,0,9,0,2] [10] [] t94311 = true := by
  decide +kernel
def t57524 : CertTree := (.advance 9 11 t94366)
theorem t57524_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,0,9,7,8,2] [] [] t57524 = true := by
  dsimp only [t57524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94366_ok]
  decide +kernel
def t57523 : CertTree := (.advance 9 11 t94365)
theorem t57523_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,9,0,7,8,2] [] [] t57523 = true := by
  dsimp only [t57523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94365_ok]
  decide +kernel
def t57522 : CertTree := (.conflictDup 4 6 8 10)
theorem t57522_ok : checkTreeNode 12 85 10 [1,3,0,5,6,9,0,0,7,8,2] [] [] t57522 = true := by
  decide +kernel
def t57521 : CertTree := (.conflictDup 1 4 8 11)
theorem t57521_ok : checkTreeNode 12 85 10 [1,3,9,5,6,0,0,0,7,8,2] [] [] t57521 = true := by
  decide +kernel
def t57520 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t57520_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,0,0,7,8,2] [9] [] t57520 = true := by
  decide +kernel
def t57519 : CertTree := (.conflictDup 3 5 9 11)
theorem t57519_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,0,8,7,9,2] [] [] t57519 = true := by
  decide +kernel
def t57518 : CertTree := (.branch false t94361 [(2,t94362),(5,t94363),(9,t94364)])
theorem t57518_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,9,8,7,0,2] [] [] t57518 = true := by
  dsimp only [t57518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94361_ok,t94362_ok,t94363_ok,t94364_ok]
  decide +kernel
def t57517 : CertTree := (.conflictDup 4 6 7 9)
theorem t57517_ok : checkTreeNode 12 85 10 [1,3,0,5,6,9,0,8,7,0,2] [] [] t57517 = true := by
  decide +kernel
def t57516 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t57516_ok : checkTreeNode 12 85 10 [1,3,9,5,6,0,0,8,7,0,2] [] [] t57516 = true := by
  decide +kernel
def t57515 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t57515_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,0,8,7,0,2] [9] [] t57515 = true := by
  decide +kernel
def t57514 : CertTree := (.conflictDup 3 5 9 11)
theorem t57514_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,8,0,7,9,2] [] [] t57514 = true := by
  decide +kernel
def t57513 : CertTree := (.branch false t94357 [(2,t94358),(5,t94359),(9,t94360)])
theorem t57513_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,8,9,7,0,2] [] [] t57513 = true := by
  dsimp only [t57513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94357_ok,t94358_ok,t94359_ok,t94360_ok]
  decide +kernel
def t57512 : CertTree := (.branch false t94353 [(2,t94354),(7,t94355),(9,t94356)])
theorem t57512_ok : checkTreeNode 12 85 10 [1,3,0,5,6,9,8,0,7,0,2] [] [] t57512 = true := by
  dsimp only [t57512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94353_ok,t94354_ok,t94355_ok,t94356_ok]
  decide +kernel
def t57511 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t57511_ok : checkTreeNode 12 85 10 [1,3,9,5,6,0,8,0,7,0,2] [] [] t57511 = true := by
  decide +kernel
def t57510 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t57510_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,8,0,7,0,2] [9] [] t57510 = true := by
  decide +kernel
def t57509 : CertTree := (.conflictDup 3 5 9 11)
theorem t57509_ok : checkTreeNode 12 85 10 [1,3,0,5,6,8,0,0,7,9,2] [] [] t57509 = true := by
  decide +kernel
def t57508 : CertTree := (.branch false t94349 [(2,t94350),(6,t94351),(9,t94352)])
theorem t57508_ok : checkTreeNode 12 85 10 [1,3,0,5,6,8,0,9,7,0,2] [] [] t57508 = true := by
  dsimp only [t57508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94349_ok,t94350_ok,t94351_ok,t94352_ok]
  decide +kernel
def t57507 : CertTree := (.branch false t94345 [(2,t94346),(7,t94347),(9,t94348)])
theorem t57507_ok : checkTreeNode 12 85 10 [1,3,0,5,6,8,9,0,7,0,2] [] [] t57507 = true := by
  dsimp only [t57507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94345_ok,t94346_ok,t94347_ok,t94348_ok]
  decide +kernel
def t57506 : CertTree := (.conflictDup 2 4 4 6)
theorem t57506_ok : checkTreeNode 12 85 10 [1,3,9,5,6,8,0,0,7,0,2] [] [] t57506 = true := by
  decide +kernel
def t57505 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t57505_ok : checkTreeNode 12 85 10 [1,3,0,5,6,8,0,0,7,0,2] [9] [] t57505 = true := by
  decide +kernel
def t57504 : CertTree := (.advance 9 11 t94344)
theorem t57504_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,0,7,9,8,2] [] [] t57504 = true := by
  dsimp only [t57504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94344_ok]
  decide +kernel
def t57503 : CertTree := (.advance 9 11 t94343)
theorem t57503_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,9,7,0,8,2] [] [] t57503 = true := by
  dsimp only [t57503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94343_ok]
  decide +kernel
def t57502 : CertTree := (.advance 9 11 t94342)
theorem t57502_ok : checkTreeNode 12 85 10 [1,3,0,5,6,9,0,7,0,8,2] [] [] t57502 = true := by
  dsimp only [t57502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94342_ok]
  decide +kernel
def t57501 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t57501_ok : checkTreeNode 12 85 10 [1,3,9,5,6,0,0,7,0,8,2] [] [] t57501 = true := by
  decide +kernel
def t57500 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t57500_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,0,7,0,8,2] [9] [] t57500 = true := by
  decide +kernel
def t57499 : CertTree := (.conflictDup 3 5 9 11)
theorem t57499_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,0,7,8,9,2] [] [] t57499 = true := by
  decide +kernel
def t57498 : CertTree := (.branch false t94338 [(2,t94339),(5,t94340),(9,t94341)])
theorem t57498_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,9,7,8,0,2] [] [] t57498 = true := by
  dsimp only [t57498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94338_ok,t94339_ok,t94340_ok,t94341_ok]
  decide +kernel
def t57497 : CertTree := (.conflictDup 4 6 7 9)
theorem t57497_ok : checkTreeNode 12 85 10 [1,3,0,5,6,9,0,7,8,0,2] [] [] t57497 = true := by
  decide +kernel
def t57496 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t57496_ok : checkTreeNode 12 85 10 [1,3,9,5,6,0,0,7,8,0,2] [] [] t57496 = true := by
  decide +kernel
def t57495 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t57495_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,0,7,8,0,2] [9] [] t57495 = true := by
  decide +kernel
def t57494 : CertTree := (.conflictDup 3 5 9 11)
theorem t57494_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,8,7,0,9,2] [] [] t57494 = true := by
  decide +kernel
def t57493 : CertTree := (.branch false t94334 [(2,t94335),(5,t94336),(9,t94337)])
theorem t57493_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,8,7,9,0,2] [] [] t57493 = true := by
  dsimp only [t57493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94334_ok,t94335_ok,t94336_ok,t94337_ok]
  decide +kernel
def t57492 : CertTree := (.conflictDup 4 6 6 8)
theorem t57492_ok : checkTreeNode 12 85 10 [1,3,0,5,6,9,8,7,0,0,2] [] [] t57492 = true := by
  decide +kernel
def t57491 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c99062873103186),(1,p 0x175cb4a04a4e4473143188),(2,p 0xbae5a504473143188),(3,p 0x172d291e318a),(1,p 0xb528318c)] [])
theorem t57491_ok : checkTreeNode 12 85 10 [1,3,9,5,6,0,8,7,0,0,2] [] [] t57491 = true := by
  decide +kernel
def t57490 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c8314398834518828c2),(1,p 0x175cb4a04a4e44731431882c418820c2),(2,p 0xbae5a50447314318824418820c2),(3,p 0x172d291e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t57490_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,8,7,0,0,2] [9] [] t57490 = true := by
  decide +kernel
def t57489 : CertTree := (.conflictDup 3 5 9 11)
theorem t57489_ok : checkTreeNode 12 85 10 [1,3,0,5,6,8,0,7,0,9,2] [] [] t57489 = true := by
  decide +kernel
def t57488 : CertTree := (.branch false t94330 [(2,t94331),(6,t94332),(9,t94333)])
theorem t57488_ok : checkTreeNode 12 85 10 [1,3,0,5,6,8,0,7,9,0,2] [] [] t57488 = true := by
  dsimp only [t57488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94330_ok,t94331_ok,t94332_ok,t94333_ok]
  decide +kernel
def t57487 : CertTree := (.dual 9997 [(833,p 0x5d72d281693894984a4a34618830c2),(834,p 0x2e4a52)] [])
theorem t57487_ok : checkTreeNode 12 85 10 [1,3,0,5,6,8,9,7,0,0,2] [] [] t57487 = true := by
  decide +kernel
def t57486 : CertTree := (.conflictDup 2 4 4 6)
theorem t57486_ok : checkTreeNode 12 85 10 [1,3,9,5,6,8,0,7,0,0,2] [] [] t57486 = true := by
  decide +kernel
def t57485 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t57485_ok : checkTreeNode 12 85 10 [1,3,0,5,6,8,0,7,0,0,2] [9] [] t57485 = true := by
  decide +kernel
def t57484 : CertTree := (.advance 9 11 t94329)
theorem t57484_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,7,0,9,8,2] [] [] t57484 = true := by
  dsimp only [t57484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94329_ok]
  decide +kernel
def t57483 : CertTree := (.advance 9 11 t94328)
theorem t57483_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,7,9,0,8,2] [] [] t57483 = true := by
  dsimp only [t57483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94328_ok]
  decide +kernel
def t57482 : CertTree := (.advance 9 11 t94327)
theorem t57482_ok : checkTreeNode 12 85 10 [1,3,0,5,6,9,7,0,0,8,2] [] [] t57482 = true := by
  dsimp only [t57482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94327_ok]
  decide +kernel
def t57481 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t57481_ok : checkTreeNode 12 85 10 [1,3,9,5,6,0,7,0,0,8,2] [] [] t57481 = true := by
  decide +kernel
def t57480 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t57480_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,7,0,0,8,2] [9] [] t57480 = true := by
  decide +kernel
def t57479 : CertTree := (.conflictDup 3 5 9 11)
theorem t57479_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,7,0,8,9,2] [] [] t57479 = true := by
  decide +kernel
def t57478 : CertTree := (.branch false t94323 [(2,t94324),(5,t94325),(9,t94326)])
theorem t57478_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,7,9,8,0,2] [] [] t57478 = true := by
  dsimp only [t57478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94323_ok,t94324_ok,t94325_ok,t94326_ok]
  decide +kernel
def t57477 : CertTree := (.branch false t94319 [(2,t94320),(7,t94321),(9,t94322)])
theorem t57477_ok : checkTreeNode 12 85 10 [1,3,0,5,6,9,7,0,8,0,2] [] [] t57477 = true := by
  dsimp only [t57477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94319_ok,t94320_ok,t94321_ok,t94322_ok]
  decide +kernel
def t57476 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t57476_ok : checkTreeNode 12 85 10 [1,3,9,5,6,0,7,0,8,0,2] [] [] t57476 = true := by
  decide +kernel
def t57475 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t57475_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,7,0,8,0,2] [9] [] t57475 = true := by
  decide +kernel
def t57474 : CertTree := (.conflictDup 3 5 9 11)
theorem t57474_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,7,8,0,9,2] [] [] t57474 = true := by
  decide +kernel
def t57473 : CertTree := (.branch false t94315 [(2,t94316),(5,t94317),(9,t94318)])
theorem t57473_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,7,8,9,0,2] [] [] t57473 = true := by
  dsimp only [t57473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94315_ok,t94316_ok,t94317_ok,t94318_ok]
  decide +kernel
def t57472 : CertTree := (.conflictDup 4 6 6 8)
theorem t57472_ok : checkTreeNode 12 85 10 [1,3,0,5,6,9,7,8,0,0,2] [] [] t57472 = true := by
  decide +kernel
def t57471 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c99062873103186),(1,p 0x175cb4a04a4e4473143188),(2,p 0xbae5a504473143188),(3,p 0x172d291e318a),(1,p 0xb528318c)] [])
theorem t57471_ok : checkTreeNode 12 85 10 [1,3,9,5,6,0,7,8,0,0,2] [] [] t57471 = true := by
  decide +kernel
def t57470 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c8314398834518828c2),(1,p 0x175cb4a04a4e44731431882c418820c2),(2,p 0xbae5a50447314318824418820c2),(3,p 0x172d291e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t57470_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,7,8,0,0,2] [9] [] t57470 = true := by
  decide +kernel
def t57469 : CertTree := (.conflictDup 3 5 9 11)
theorem t57469_ok : checkTreeNode 12 85 10 [1,3,0,5,6,8,7,0,0,9,2] [] [] t57469 = true := by
  decide +kernel
def t57468 : CertTree := (.branch false t94311 [(2,t94312),(7,t94313),(9,t94314)])
theorem t57468_ok : checkTreeNode 12 85 10 [1,3,0,5,6,8,7,0,9,0,2] [] [] t57468 = true := by
  dsimp only [t57468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94311_ok,t94312_ok,t94313_ok,t94314_ok]
  decide +kernel
def t57467 : CertTree := (.dual 9997 [(833,p 0x5d72d281693894984a4a34618830c2),(834,p 0x2e4a52)] [])
theorem t57467_ok : checkTreeNode 12 85 10 [1,3,0,5,6,8,7,9,0,0,2] [] [] t57467 = true := by
  decide +kernel
def t57466 : CertTree := (.conflictDup 2 4 4 6)
theorem t57466_ok : checkTreeNode 12 85 10 [1,3,9,5,6,8,7,0,0,0,2] [] [] t57466 = true := by
  decide +kernel
def t57465 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t57465_ok : checkTreeNode 12 85 10 [1,3,0,5,6,8,7,0,0,0,2] [9] [] t57465 = true := by
  decide +kernel
def t30670 : CertTree := (.branch false t57520 [(2,t57521),(5,t57522),(6,t57523),(7,t57524)])
theorem t30670_ok : checkTreeNode 12 85 9 [1,3,0,5,6,0,0,0,7,8,2] [] [] t30670 = true := by
  dsimp only [t30670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57520_ok,t57521_ok,t57522_ok,t57523_ok,t57524_ok]
  decide +kernel
def t30669 : CertTree := (.branch false t57515 [(2,t57516),(5,t57517),(6,t57518),(9,t57519)])
theorem t30669_ok : checkTreeNode 12 85 9 [1,3,0,5,6,0,0,8,7,0,2] [] [] t30669 = true := by
  dsimp only [t30669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57515_ok,t57516_ok,t57517_ok,t57518_ok,t57519_ok]
  decide +kernel
def t30668 : CertTree := (.branch false t57510 [(2,t57511),(5,t57512),(7,t57513),(9,t57514)])
theorem t30668_ok : checkTreeNode 12 85 9 [1,3,0,5,6,0,8,0,7,0,2] [] [] t30668 = true := by
  dsimp only [t30668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57510_ok,t57511_ok,t57512_ok,t57513_ok,t57514_ok]
  decide +kernel
def t30667 : CertTree := (.branch false t57505 [(2,t57506),(6,t57507),(7,t57508),(9,t57509)])
theorem t30667_ok : checkTreeNode 12 85 9 [1,3,0,5,6,8,0,0,7,0,2] [] [] t30667 = true := by
  dsimp only [t30667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57505_ok,t57506_ok,t57507_ok,t57508_ok,t57509_ok]
  decide +kernel
def t30666 : CertTree := (.conflictDup 1 3 3 5)
theorem t30666_ok : checkTreeNode 12 85 9 [1,3,8,5,6,0,0,0,7,0,2] [] [] t30666 = true := by
  decide +kernel
def t30665 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t30665_ok : checkTreeNode 12 85 9 [1,3,0,5,6,0,0,0,7,0,2] [8] [] t30665 = true := by
  decide +kernel
def t30664 : CertTree := (.branch false t57500 [(2,t57501),(5,t57502),(6,t57503),(8,t57504)])
theorem t30664_ok : checkTreeNode 12 85 9 [1,3,0,5,6,0,0,7,0,8,2] [] [] t30664 = true := by
  dsimp only [t30664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57500_ok,t57501_ok,t57502_ok,t57503_ok,t57504_ok]
  decide +kernel
def t30663 : CertTree := (.branch false t57495 [(2,t57496),(5,t57497),(6,t57498),(9,t57499)])
theorem t30663_ok : checkTreeNode 12 85 9 [1,3,0,5,6,0,0,7,8,0,2] [] [] t30663 = true := by
  dsimp only [t30663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57495_ok,t57496_ok,t57497_ok,t57498_ok,t57499_ok]
  decide +kernel
def t30662 : CertTree := (.branch false t57490 [(2,t57491),(5,t57492),(8,t57493),(9,t57494)])
theorem t30662_ok : checkTreeNode 12 85 9 [1,3,0,5,6,0,8,7,0,0,2] [] [] t30662 = true := by
  dsimp only [t30662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57490_ok,t57491_ok,t57492_ok,t57493_ok,t57494_ok]
  decide +kernel
def t30661 : CertTree := (.branch false t57485 [(2,t57486),(6,t57487),(8,t57488),(9,t57489)])
theorem t30661_ok : checkTreeNode 12 85 9 [1,3,0,5,6,8,0,7,0,0,2] [] [] t30661 = true := by
  dsimp only [t30661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57485_ok,t57486_ok,t57487_ok,t57488_ok,t57489_ok]
  decide +kernel
def t30660 : CertTree := (.conflictDup 1 3 3 5)
theorem t30660_ok : checkTreeNode 12 85 9 [1,3,8,5,6,0,0,7,0,0,2] [] [] t30660 = true := by
  decide +kernel
def t30659 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t30659_ok : checkTreeNode 12 85 9 [1,3,0,5,6,0,0,7,0,0,2] [8] [] t30659 = true := by
  decide +kernel
def t30658 : CertTree := (.branch false t57480 [(2,t57481),(5,t57482),(7,t57483),(8,t57484)])
theorem t30658_ok : checkTreeNode 12 85 9 [1,3,0,5,6,0,7,0,0,8,2] [] [] t30658 = true := by
  dsimp only [t30658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57480_ok,t57481_ok,t57482_ok,t57483_ok,t57484_ok]
  decide +kernel
def t30657 : CertTree := (.branch false t57475 [(2,t57476),(5,t57477),(7,t57478),(9,t57479)])
theorem t30657_ok : checkTreeNode 12 85 9 [1,3,0,5,6,0,7,0,8,0,2] [] [] t30657 = true := by
  dsimp only [t30657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57475_ok,t57476_ok,t57477_ok,t57478_ok,t57479_ok]
  decide +kernel
def t30656 : CertTree := (.branch false t57470 [(2,t57471),(5,t57472),(8,t57473),(9,t57474)])
theorem t30656_ok : checkTreeNode 12 85 9 [1,3,0,5,6,0,7,8,0,0,2] [] [] t30656 = true := by
  dsimp only [t30656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57470_ok,t57471_ok,t57472_ok,t57473_ok,t57474_ok]
  decide +kernel
def t30655 : CertTree := (.branch false t57465 [(2,t57466),(7,t57467),(8,t57468),(9,t57469)])
theorem t30655_ok : checkTreeNode 12 85 9 [1,3,0,5,6,8,7,0,0,0,2] [] [] t30655 = true := by
  dsimp only [t30655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57465_ok,t57466_ok,t57467_ok,t57468_ok,t57469_ok]
  decide +kernel
def t30654 : CertTree := (.conflictDup 1 3 3 5)
theorem t30654_ok : checkTreeNode 12 85 9 [1,3,8,5,6,0,7,0,0,0,2] [] [] t30654 = true := by
  decide +kernel
def t30653 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t30653_ok : checkTreeNode 12 85 9 [1,3,0,5,6,0,7,0,0,0,2] [8] [] t30653 = true := by
  decide +kernel
def t15440 : CertTree := (.branch false t30665 [(2,t30666),(5,t30667),(6,t30668),(7,t30669),(9,t30670)])
theorem t15440_ok : checkTreeNode 12 85 8 [1,3,0,5,6,0,0,0,7,0,2] [] [] t15440 = true := by
  dsimp only [t15440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30665_ok,t30666_ok,t30667_ok,t30668_ok,t30669_ok,t30670_ok]
  decide +kernel
def t15439 : CertTree := (.branch false t30659 [(2,t30660),(5,t30661),(6,t30662),(8,t30663),(9,t30664)])
theorem t15439_ok : checkTreeNode 12 85 8 [1,3,0,5,6,0,0,7,0,0,2] [] [] t15439 = true := by
  dsimp only [t15439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30659_ok,t30660_ok,t30661_ok,t30662_ok,t30663_ok,t30664_ok]
  decide +kernel
def t15438 : CertTree := (.branch false t30653 [(2,t30654),(5,t30655),(7,t30656),(8,t30657),(9,t30658)])
theorem t15438_ok : checkTreeNode 12 85 8 [1,3,0,5,6,0,7,0,0,0,2] [] [] t15438 = true := by
  dsimp only [t15438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30653_ok,t30654_ok,t30655_ok,t30656_ok,t30657_ok,t30658_ok]
  decide +kernel
end Pure12L85
