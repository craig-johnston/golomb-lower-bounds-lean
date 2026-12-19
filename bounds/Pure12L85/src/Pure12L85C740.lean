import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t186855 : CertTree := (.conflictDup 4 6 7 10)
theorem t186855_ok : checkTreeNode 12 85 14 [1,2,0,6,13,10,8,12,7,4,5] [] [] t186855 = true := by
  decide +kernel
def t186854 : CertTree := (.conflictDup 0 3 8 11)
theorem t186854_ok : checkTreeNode 12 85 14 [1,2,13,6,0,10,8,12,7,4,5] [] [] t186854 = true := by
  decide +kernel
def t186853 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t186853_ok : checkTreeNode 12 85 14 [1,2,0,6,0,10,8,12,7,4,5] [13] [] t186853 = true := by
  decide +kernel
def t186852 : CertTree := (.conflictDup 3 5 7 9)
theorem t186852_ok : checkTreeNode 12 85 14 [1,2,0,6,13,8,10,12,7,4,5] [] [] t186852 = true := by
  decide +kernel
def t186851 : CertTree := (.conflictDup 0 3 8 11)
theorem t186851_ok : checkTreeNode 12 85 14 [1,2,13,6,0,8,10,12,7,4,5] [] [] t186851 = true := by
  decide +kernel
def t186850 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t186850_ok : checkTreeNode 12 85 14 [1,2,0,6,0,8,10,12,7,4,5] [13] [] t186850 = true := by
  decide +kernel
def t186849 : CertTree := (.conflictDup 5 7 7 10)
theorem t186849_ok : checkTreeNode 12 85 14 [1,2,0,6,8,13,10,12,7,4,5] [] [] t186849 = true := by
  decide +kernel
def t186848 : CertTree := (.conflictDup 0 3 8 11)
theorem t186848_ok : checkTreeNode 12 85 14 [1,2,13,6,8,0,10,12,7,4,5] [] [] t186848 = true := by
  decide +kernel
def t186847 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186847_ok : checkTreeNode 12 85 14 [1,2,0,6,8,0,10,12,7,4,5] [13] [] t186847 = true := by
  decide +kernel
def t186846 : CertTree := (.conflictDup 4 6 7 9)
theorem t186846_ok : checkTreeNode 12 85 14 [1,2,0,6,8,12,10,13,7,4,5] [] [] t186846 = true := by
  decide +kernel
def t186845 : CertTree := (.conflictDup 0 3 8 11)
theorem t186845_ok : checkTreeNode 12 85 14 [1,2,13,6,8,12,10,0,7,4,5] [] [] t186845 = true := by
  decide +kernel
def t186844 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186844_ok : checkTreeNode 12 85 14 [1,2,0,6,8,12,10,0,7,4,5] [13] [] t186844 = true := by
  decide +kernel
def t186843 : CertTree := (.conflictDup 3 6 7 10)
theorem t186843_ok : checkTreeNode 12 85 14 [1,2,0,6,8,10,12,13,7,4,5] [] [] t186843 = true := by
  decide +kernel
def t186842 : CertTree := (.conflictDup 0 3 8 11)
theorem t186842_ok : checkTreeNode 12 85 14 [1,2,13,6,8,10,12,0,7,4,5] [] [] t186842 = true := by
  decide +kernel
def t186841 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186841_ok : checkTreeNode 12 85 14 [1,2,0,6,8,10,12,0,7,4,5] [13] [] t186841 = true := by
  decide +kernel
def t186840 : CertTree := (.conflictDup 4 6 7 10)
theorem t186840_ok : checkTreeNode 12 85 14 [1,2,0,6,10,13,7,11,8,4,5] [] [] t186840 = true := by
  decide +kernel
def t186839 : CertTree := (.conflictDup 2 4 7 9)
theorem t186839_ok : checkTreeNode 12 85 14 [1,2,13,6,10,0,7,11,8,4,5] [] [] t186839 = true := by
  decide +kernel
def t186838 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186838_ok : checkTreeNode 12 85 14 [1,2,0,6,10,0,7,11,8,4,5] [13] [] t186838 = true := by
  decide +kernel
def t186837 : CertTree := (.conflictDup 4 6 7 9)
theorem t186837_ok : checkTreeNode 12 85 14 [1,2,0,6,10,11,7,13,8,4,5] [] [] t186837 = true := by
  decide +kernel
def t186836 : CertTree := (.conflictDup 1 4 4 6)
theorem t186836_ok : checkTreeNode 12 85 14 [1,2,13,6,10,11,7,0,8,4,5] [] [] t186836 = true := by
  decide +kernel
def t186835 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186835_ok : checkTreeNode 12 85 14 [1,2,0,6,10,11,7,0,8,4,5] [13] [] t186835 = true := by
  decide +kernel
def t186834 : CertTree := (.conflictDup 1 3 8 10)
theorem t186834_ok : checkTreeNode 12 85 14 [1,2,13,6,8,10,7,12,11,4,5] [] [] t186834 = true := by
  decide +kernel
def t186833 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t186833_ok : checkTreeNode 12 85 14 [1,2,0,6,8,10,7,12,11,4,5] [13] [] t186833 = true := by
  decide +kernel
def t158228 : CertTree := (.branch false t186853 [(2,t186854),(4,t186855)])
theorem t158228_ok : checkTreeNode 12 85 13 [1,2,0,6,0,10,8,12,7,4,5] [] [] t158228 = true := by
  dsimp only [t158228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186853_ok,t186854_ok,t186855_ok]
  decide +kernel
def t158227 : CertTree := (.conflictDup 3 5 5 7)
theorem t158227_ok : checkTreeNode 12 85 13 [1,2,0,6,12,10,8,0,7,4,5] [] [] t158227 = true := by
  decide +kernel
def t158226 : CertTree := (.conflictDup 2 4 5 7)
theorem t158226_ok : checkTreeNode 12 85 13 [1,2,12,6,0,10,8,0,7,4,5] [] [] t158226 = true := by
  decide +kernel
def t158225 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t158225_ok : checkTreeNode 12 85 13 [1,2,0,6,0,10,8,0,7,4,5] [12] [] t158225 = true := by
  decide +kernel
def t158224 : CertTree := (.branch false t186850 [(2,t186851),(4,t186852)])
theorem t158224_ok : checkTreeNode 12 85 13 [1,2,0,6,0,8,10,12,7,4,5] [] [] t158224 = true := by
  dsimp only [t158224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186850_ok,t186851_ok,t186852_ok]
  decide +kernel
def t158223 : CertTree := (.conflictDup 3 5 5 7)
theorem t158223_ok : checkTreeNode 12 85 13 [1,2,0,6,12,8,10,0,7,4,5] [] [] t158223 = true := by
  decide +kernel
def t158222 : CertTree := (.conflictDup 2 4 5 7)
theorem t158222_ok : checkTreeNode 12 85 13 [1,2,12,6,0,8,10,0,7,4,5] [] [] t158222 = true := by
  decide +kernel
def t158221 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t158221_ok : checkTreeNode 12 85 13 [1,2,0,6,0,8,10,0,7,4,5] [12] [] t158221 = true := by
  decide +kernel
def t158220 : CertTree := (.branch false t186847 [(2,t186848),(5,t186849)])
theorem t158220_ok : checkTreeNode 12 85 13 [1,2,0,6,8,0,10,12,7,4,5] [] [] t158220 = true := by
  dsimp only [t158220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186847_ok,t186848_ok,t186849_ok]
  decide +kernel
def t158219 : CertTree := (.branch false t186844 [(2,t186845),(7,t186846)])
theorem t158219_ok : checkTreeNode 12 85 13 [1,2,0,6,8,12,10,0,7,4,5] [] [] t158219 = true := by
  dsimp only [t158219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186844_ok,t186845_ok,t186846_ok]
  decide +kernel
def t158218 : CertTree := (.conflictDup 1 3 3 5)
theorem t158218_ok : checkTreeNode 12 85 13 [1,2,12,6,8,0,10,0,7,4,5] [] [] t158218 = true := by
  decide +kernel
def t158217 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t158217_ok : checkTreeNode 12 85 13 [1,2,0,6,8,0,10,0,7,4,5] [12] [] t158217 = true := by
  decide +kernel
def t158216 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t158216_ok : checkTreeNode 12 85 13 [1,2,0,6,8,10,0,12,7,4,5] [] [] t158216 = true := by
  decide +kernel
def t158215 : CertTree := (.branch false t186841 [(2,t186842),(7,t186843)])
theorem t158215_ok : checkTreeNode 12 85 13 [1,2,0,6,8,10,12,0,7,4,5] [] [] t158215 = true := by
  dsimp only [t158215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186841_ok,t186842_ok,t186843_ok]
  decide +kernel
def t158214 : CertTree := (.conflictDup 2 4 4 6)
theorem t158214_ok : checkTreeNode 12 85 13 [1,2,12,6,8,10,0,0,7,4,5] [] [] t158214 = true := by
  decide +kernel
def t158213 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t158213_ok : checkTreeNode 12 85 13 [1,2,0,6,8,10,0,0,7,4,5] [12] [] t158213 = true := by
  decide +kernel
def t158212 : CertTree := (.conflictDup 4 6 8 11)
theorem t158212_ok : checkTreeNode 12 85 13 [1,2,0,6,11,10,8,7,12,4,5] [] [] t158212 = true := by
  decide +kernel
def t158211 : CertTree := (.conflictDup 0 3 6 8)
theorem t158211_ok : checkTreeNode 12 85 13 [1,2,12,6,11,10,8,7,0,4,5] [] [] t158211 = true := by
  decide +kernel
def t158210 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158210_ok : checkTreeNode 12 85 13 [1,2,0,6,11,10,8,7,0,4,5] [12] [] t158210 = true := by
  decide +kernel
def t158209 : CertTree := (.conflictDup 4 6 8 11)
theorem t158209_ok : checkTreeNode 12 85 13 [1,2,0,6,10,11,8,7,12,4,5] [] [] t158209 = true := by
  decide +kernel
def t158208 : CertTree := (.conflictDup 0 3 6 8)
theorem t158208_ok : checkTreeNode 12 85 13 [1,2,12,6,10,11,8,7,0,4,5] [] [] t158208 = true := by
  decide +kernel
def t158207 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158207_ok : checkTreeNode 12 85 13 [1,2,0,6,10,11,8,7,0,4,5] [12] [] t158207 = true := by
  decide +kernel
def t158206 : CertTree := (.conflictDup 4 6 8 11)
theorem t158206_ok : checkTreeNode 12 85 13 [1,2,0,6,8,12,10,7,11,4,5] [] [] t158206 = true := by
  decide +kernel
def t158205 : CertTree := (.conflictDup 1 4 8 11)
theorem t158205_ok : checkTreeNode 12 85 13 [1,2,12,6,8,0,10,7,11,4,5] [] [] t158205 = true := by
  decide +kernel
def t158204 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158204_ok : checkTreeNode 12 85 13 [1,2,0,6,8,0,10,7,11,4,5] [12] [] t158204 = true := by
  decide +kernel
def t158203 : CertTree := (.conflictDup 5 7 8 11)
theorem t158203_ok : checkTreeNode 12 85 13 [1,2,0,6,8,11,10,7,12,4,5] [] [] t158203 = true := by
  decide +kernel
def t158202 : CertTree := (.conflictDup 1 5 5 8)
theorem t158202_ok : checkTreeNode 12 85 13 [1,2,12,6,8,11,10,7,0,4,5] [] [] t158202 = true := by
  decide +kernel
def t158201 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158201_ok : checkTreeNode 12 85 13 [1,2,0,6,8,11,10,7,0,4,5] [12] [] t158201 = true := by
  decide +kernel
def t158200 : CertTree := (.branch false t186838 [(2,t186839),(5,t186840)])
theorem t158200_ok : checkTreeNode 12 85 13 [1,2,0,6,10,0,7,11,8,4,5] [] [] t158200 = true := by
  dsimp only [t158200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186838_ok,t186839_ok,t186840_ok]
  decide +kernel
def t158199 : CertTree := (.branch false t186835 [(2,t186836),(7,t186837)])
theorem t158199_ok : checkTreeNode 12 85 13 [1,2,0,6,10,11,7,0,8,4,5] [] [] t158199 = true := by
  dsimp only [t158199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186835_ok,t186836_ok,t186837_ok]
  decide +kernel
def t158198 : CertTree := (.conflictDup 5 7 8 11)
theorem t158198_ok : checkTreeNode 12 85 13 [1,2,0,6,11,12,7,8,10,4,5] [] [] t158198 = true := by
  decide +kernel
def t158197 : CertTree := (.conflictDup 1 3 8 10)
theorem t158197_ok : checkTreeNode 12 85 13 [1,2,12,6,11,0,7,8,10,4,5] [] [] t158197 = true := by
  decide +kernel
def t158196 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158196_ok : checkTreeNode 12 85 13 [1,2,0,6,11,0,7,8,10,4,5] [12] [] t158196 = true := by
  decide +kernel
def t158195 : CertTree := (.conflictDup 4 6 8 11)
theorem t158195_ok : checkTreeNode 12 85 13 [1,2,0,6,10,11,7,8,12,4,5] [] [] t158195 = true := by
  decide +kernel
def t158194 : CertTree := (.conflictDup 0 3 6 8)
theorem t158194_ok : checkTreeNode 12 85 13 [1,2,12,6,10,11,7,8,0,4,5] [] [] t158194 = true := by
  decide +kernel
def t158193 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158193_ok : checkTreeNode 12 85 13 [1,2,0,6,10,11,7,8,0,4,5] [12] [] t158193 = true := by
  decide +kernel
def t158192 : CertTree := (.conflictDup 3 5 6 8)
theorem t158192_ok : checkTreeNode 12 85 13 [1,2,0,6,12,8,7,11,10,4,5] [] [] t158192 = true := by
  decide +kernel
def t158191 : CertTree := (.conflictDup 1 3 8 10)
theorem t158191_ok : checkTreeNode 12 85 13 [1,2,12,6,0,8,7,11,10,4,5] [] [] t158191 = true := by
  decide +kernel
def t158190 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158190_ok : checkTreeNode 12 85 13 [1,2,0,6,0,8,7,11,10,4,5] [12] [] t158190 = true := by
  decide +kernel
def t158189 : CertTree := (.conflictDup 4 6 8 11)
theorem t158189_ok : checkTreeNode 12 85 13 [1,2,0,6,8,12,7,10,11,4,5] [] [] t158189 = true := by
  decide +kernel
def t158188 : CertTree := (.conflictDup 1 4 8 11)
theorem t158188_ok : checkTreeNode 12 85 13 [1,2,12,6,8,0,7,10,11,4,5] [] [] t158188 = true := by
  decide +kernel
def t158187 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158187_ok : checkTreeNode 12 85 13 [1,2,0,6,8,0,7,10,11,4,5] [12] [] t158187 = true := by
  decide +kernel
def t158186 : CertTree := (.conflictDup 4 7 7 10)
theorem t158186_ok : checkTreeNode 12 85 13 [1,2,0,6,8,11,7,10,12,4,5] [] [] t158186 = true := by
  decide +kernel
def t158185 : CertTree := (.conflictDup 1 5 5 8)
theorem t158185_ok : checkTreeNode 12 85 13 [1,2,12,6,8,11,7,10,0,4,5] [] [] t158185 = true := by
  decide +kernel
def t158184 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158184_ok : checkTreeNode 12 85 13 [1,2,0,6,8,11,7,10,0,4,5] [12] [] t158184 = true := by
  decide +kernel
def t158183 : CertTree := (.branch false t186833 [(2,t186834)])
theorem t158183_ok : checkTreeNode 12 85 13 [1,2,0,6,8,10,7,12,11,4,5] [] [] t158183 = true := by
  dsimp only [t158183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186833_ok,t186834_ok]
  decide +kernel
def t158182 : CertTree := (.conflictDup 1 4 8 11)
theorem t158182_ok : checkTreeNode 12 85 13 [1,2,12,6,8,10,7,0,11,4,5] [] [] t158182 = true := by
  decide +kernel
def t158181 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158181_ok : checkTreeNode 12 85 13 [1,2,0,6,8,10,7,0,11,4,5] [12] [] t158181 = true := by
  decide +kernel
def t158180 : CertTree := (.conflictDup 4 6 7 9)
theorem t158180_ok : checkTreeNode 12 85 13 [1,2,0,6,12,7,10,8,11,4,5] [] [] t158180 = true := by
  decide +kernel
def t158179 : CertTree := (.conflictDup 1 4 8 11)
theorem t158179_ok : checkTreeNode 12 85 13 [1,2,12,6,0,7,10,8,11,4,5] [] [] t158179 = true := by
  decide +kernel
def t158178 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158178_ok : checkTreeNode 12 85 13 [1,2,0,6,0,7,10,8,11,4,5] [12] [] t158178 = true := by
  decide +kernel
def t158177 : CertTree := (.conflictDup 3 5 8 10)
theorem t158177_ok : checkTreeNode 12 85 13 [1,2,0,6,10,7,11,8,12,4,5] [] [] t158177 = true := by
  decide +kernel
def t158176 : CertTree := (.conflictDup 2 4 5 7)
theorem t158176_ok : checkTreeNode 12 85 13 [1,2,12,6,10,7,11,8,0,4,5] [] [] t158176 = true := by
  decide +kernel
def t158175 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158175_ok : checkTreeNode 12 85 13 [1,2,0,6,10,7,11,8,0,4,5] [12] [] t158175 = true := by
  decide +kernel
def t158174 : CertTree := (.conflictDup 4 7 7 10)
theorem t158174_ok : checkTreeNode 12 85 13 [1,2,0,6,11,7,8,12,10,4,5] [] [] t158174 = true := by
  decide +kernel
def t158173 : CertTree := (.conflictDup 1 3 8 10)
theorem t158173_ok : checkTreeNode 12 85 13 [1,2,12,6,11,7,8,0,10,4,5] [] [] t158173 = true := by
  decide +kernel
def t158172 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158172_ok : checkTreeNode 12 85 13 [1,2,0,6,11,7,8,0,10,4,5] [12] [] t158172 = true := by
  decide +kernel
def t158171 : CertTree := (.conflictDup 3 5 8 10)
theorem t158171_ok : checkTreeNode 12 85 13 [1,2,0,6,10,7,8,11,12,4,5] [] [] t158171 = true := by
  decide +kernel
def t158170 : CertTree := (.conflictDup 0 3 5 7)
theorem t158170_ok : checkTreeNode 12 85 13 [1,2,12,6,10,7,8,11,0,4,5] [] [] t158170 = true := by
  decide +kernel
def t158169 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158169_ok : checkTreeNode 12 85 13 [1,2,0,6,10,7,8,11,0,4,5] [12] [] t158169 = true := by
  decide +kernel
def t118738 : CertTree := (.branch false t158225 [(2,t158226),(4,t158227),(7,t158228)])
theorem t118738_ok : checkTreeNode 12 85 12 [1,2,0,6,0,10,8,0,7,4,5] [] [] t118738 = true := by
  dsimp only [t118738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158225_ok,t158226_ok,t158227_ok,t158228_ok]
  decide +kernel
def t118737 : CertTree := (.branch false t158221 [(2,t158222),(4,t158223),(7,t158224)])
theorem t118737_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,10,0,7,4,5] [] [] t118737 = true := by
  dsimp only [t118737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158221_ok,t158222_ok,t158223_ok,t158224_ok]
  decide +kernel
def t118736 : CertTree := (.branch false t158217 [(2,t158218),(5,t158219),(7,t158220)])
theorem t118736_ok : checkTreeNode 12 85 12 [1,2,0,6,8,0,10,0,7,4,5] [] [] t118736 = true := by
  dsimp only [t118736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158217_ok,t158218_ok,t158219_ok,t158220_ok]
  decide +kernel
def t118735 : CertTree := (.branch false t158213 [(2,t158214),(6,t158215),(7,t158216)])
theorem t118735_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,0,0,7,4,5] [] [] t118735 = true := by
  dsimp only [t118735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158213_ok,t158214_ok,t158215_ok,t158216_ok]
  decide +kernel
def t118734 : CertTree := (.conflictDup 6 8 8 10)
theorem t118734_ok : checkTreeNode 12 85 12 [1,2,0,6,0,10,8,7,11,4,5] [] [] t118734 = true := by
  decide +kernel
def t118733 : CertTree := (.branch false t158210 [(2,t158211),(8,t158212)])
theorem t118733_ok : checkTreeNode 12 85 12 [1,2,0,6,11,10,8,7,0,4,5] [] [] t118733 = true := by
  dsimp only [t118733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158210_ok,t158211_ok,t158212_ok]
  decide +kernel
def t118732 : CertTree := (.dual 3 [(1,p 0x1525281a2948)] [])
theorem t118732_ok : checkTreeNode 12 85 12 [1,2,11,6,0,10,8,7,0,4,5] [] [] t118732 = true := by
  decide +kernel
def t118731 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118731_ok : checkTreeNode 12 85 12 [1,2,0,6,0,10,8,7,0,4,5] [11] [] t118731 = true := by
  decide +kernel
def t118730 : CertTree := (.conflictDup 6 8 8 10)
theorem t118730_ok : checkTreeNode 12 85 12 [1,2,0,6,10,0,8,7,11,4,5] [] [] t118730 = true := by
  decide +kernel
def t118729 : CertTree := (.branch false t158207 [(2,t158208),(8,t158209)])
theorem t118729_ok : checkTreeNode 12 85 12 [1,2,0,6,10,11,8,7,0,4,5] [] [] t118729 = true := by
  dsimp only [t118729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158207_ok,t158208_ok,t158209_ok]
  decide +kernel
def t118728 : CertTree := (.dual 7 [(1,p 0x5cb4a04a4e4473143188)] [])
theorem t118728_ok : checkTreeNode 12 85 12 [1,2,11,6,10,0,8,7,0,4,5] [] [] t118728 = true := by
  decide +kernel
def t118727 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t118727_ok : checkTreeNode 12 85 12 [1,2,0,6,10,0,8,7,0,4,5] [11] [] t118727 = true := by
  decide +kernel
def t118726 : CertTree := (.conflictDup 5 7 8 11)
theorem t118726_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,11,7,10,4,5] [] [] t118726 = true := by
  decide +kernel
def t118725 : CertTree := (.conflictDup 4 6 8 11)
theorem t118725_ok : checkTreeNode 12 85 12 [1,2,0,6,11,8,0,7,10,4,5] [] [] t118725 = true := by
  decide +kernel
def t118724 : CertTree := (.conflictDup 1 4 8 11)
theorem t118724_ok : checkTreeNode 12 85 12 [1,2,11,6,0,8,0,7,10,4,5] [] [] t118724 = true := by
  decide +kernel
def t118723 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t118723_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,0,7,10,4,5] [11] [] t118723 = true := by
  decide +kernel
def t118722 : CertTree := (.conflictDup 5 7 7 9)
theorem t118722_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,10,7,11,4,5] [] [] t118722 = true := by
  decide +kernel
def t118721 : CertTree := (.conflictDup 3 5 6 8)
theorem t118721_ok : checkTreeNode 12 85 12 [1,2,0,6,11,8,10,7,0,4,5] [] [] t118721 = true := by
  decide +kernel
def t118720 : CertTree := (.conflictDup 2 4 6 8)
theorem t118720_ok : checkTreeNode 12 85 12 [1,2,11,6,0,8,10,7,0,4,5] [] [] t118720 = true := by
  decide +kernel
def t118719 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118719_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,10,7,0,4,5] [11] [] t118719 = true := by
  decide +kernel
def t118718 : CertTree := (.conflictDup 4 6 7 9)
theorem t118718_ok : checkTreeNode 12 85 12 [1,2,0,6,10,8,0,7,11,4,5] [] [] t118718 = true := by
  decide +kernel
def t118717 : CertTree := (.conflictDup 4 6 6 8)
theorem t118717_ok : checkTreeNode 12 85 12 [1,2,0,6,10,8,11,7,0,4,5] [] [] t118717 = true := by
  decide +kernel
def t118716 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t118716_ok : checkTreeNode 12 85 12 [1,2,11,6,10,8,0,7,0,4,5] [] [] t118716 = true := by
  decide +kernel
def t118715 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118715_ok : checkTreeNode 12 85 12 [1,2,0,6,10,8,0,7,0,4,5] [11] [] t118715 = true := by
  decide +kernel
def t118714 : CertTree := (.branch false t158204 [(2,t158205),(5,t158206)])
theorem t118714_ok : checkTreeNode 12 85 12 [1,2,0,6,8,0,10,7,11,4,5] [] [] t118714 = true := by
  dsimp only [t118714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158204_ok,t158205_ok,t158206_ok]
  decide +kernel
def t118713 : CertTree := (.branch false t158201 [(2,t158202),(8,t158203)])
theorem t118713_ok : checkTreeNode 12 85 12 [1,2,0,6,8,11,10,7,0,4,5] [] [] t118713 = true := by
  dsimp only [t118713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158201_ok,t158202_ok,t158203_ok]
  decide +kernel
def t118712 : CertTree := (.conflictDup 2 4 6 8)
theorem t118712_ok : checkTreeNode 12 85 12 [1,2,11,6,8,0,10,7,0,4,5] [] [] t118712 = true := by
  decide +kernel
def t118711 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t118711_ok : checkTreeNode 12 85 12 [1,2,0,6,8,0,10,7,0,4,5] [11] [] t118711 = true := by
  decide +kernel
def t118710 : CertTree := (.conflictDup 4 6 7 9)
theorem t118710_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,0,7,11,4,5] [] [] t118710 = true := by
  decide +kernel
def t118709 : CertTree := (.conflictDup 4 6 6 8)
theorem t118709_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,11,7,0,4,5] [] [] t118709 = true := by
  decide +kernel
def t118708 : CertTree := (.conflictDup 0 3 3 5)
theorem t118708_ok : checkTreeNode 12 85 12 [1,2,11,6,8,10,0,7,0,4,5] [] [] t118708 = true := by
  decide +kernel
def t118707 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118707_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,0,7,0,4,5] [11] [] t118707 = true := by
  decide +kernel
def t118706 : CertTree := (.advance 8 10 t158200)
theorem t118706_ok : checkTreeNode 12 85 12 [1,2,0,6,10,0,7,11,8,4,5] [] [] t118706 = true := by
  dsimp only [t118706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158200_ok]
  decide +kernel
def t118705 : CertTree := (.advance 8 10 t158199)
theorem t118705_ok : checkTreeNode 12 85 12 [1,2,0,6,10,11,7,0,8,4,5] [] [] t118705 = true := by
  dsimp only [t118705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158199_ok]
  decide +kernel
def t118704 : CertTree := (.conflictDup 2 4 8 11)
theorem t118704_ok : checkTreeNode 12 85 12 [1,2,11,6,10,0,7,0,8,4,5] [] [] t118704 = true := by
  decide +kernel
def t118703 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t118703_ok : checkTreeNode 12 85 12 [1,2,0,6,10,0,7,0,8,4,5] [11] [] t118703 = true := by
  decide +kernel
def t118702 : CertTree := (.conflictDup 5 7 7 9)
theorem t118702_ok : checkTreeNode 12 85 12 [1,2,0,6,0,11,7,8,10,4,5] [] [] t118702 = true := by
  decide +kernel
def t118701 : CertTree := (.branch false t158196 [(2,t158197),(5,t158198)])
theorem t118701_ok : checkTreeNode 12 85 12 [1,2,0,6,11,0,7,8,10,4,5] [] [] t118701 = true := by
  dsimp only [t118701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158196_ok,t158197_ok,t158198_ok]
  decide +kernel
def t118700 : CertTree := (.conflictDup 1 4 8 11)
theorem t118700_ok : checkTreeNode 12 85 12 [1,2,11,6,0,0,7,8,10,4,5] [] [] t118700 = true := by
  decide +kernel
def t118699 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t118699_ok : checkTreeNode 12 85 12 [1,2,0,6,0,0,7,8,10,4,5] [11] [] t118699 = true := by
  decide +kernel
def t118698 : CertTree := (.conflictDup 6 8 8 10)
theorem t118698_ok : checkTreeNode 12 85 12 [1,2,0,6,0,10,7,8,11,4,5] [] [] t118698 = true := by
  decide +kernel
def t118697 : CertTree := (.conflictDup 3 5 5 7)
theorem t118697_ok : checkTreeNode 12 85 12 [1,2,0,6,11,10,7,8,0,4,5] [] [] t118697 = true := by
  decide +kernel
def t118696 : CertTree := (.conflictDup 2 4 5 7)
theorem t118696_ok : checkTreeNode 12 85 12 [1,2,11,6,0,10,7,8,0,4,5] [] [] t118696 = true := by
  decide +kernel
def t118695 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118695_ok : checkTreeNode 12 85 12 [1,2,0,6,0,10,7,8,0,4,5] [11] [] t118695 = true := by
  decide +kernel
def t118694 : CertTree := (.conflictDup 6 8 8 10)
theorem t118694_ok : checkTreeNode 12 85 12 [1,2,0,6,10,0,7,8,11,4,5] [] [] t118694 = true := by
  decide +kernel
def t118693 : CertTree := (.branch false t158193 [(2,t158194),(8,t158195)])
theorem t118693_ok : checkTreeNode 12 85 12 [1,2,0,6,10,11,7,8,0,4,5] [] [] t118693 = true := by
  dsimp only [t118693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158193_ok,t158194_ok,t158195_ok]
  decide +kernel
def t118692 : CertTree := (.dual 7 [(1,p 0x5cb4a04a4e4473143188)] [])
theorem t118692_ok : checkTreeNode 12 85 12 [1,2,11,6,10,0,7,8,0,4,5] [] [] t118692 = true := by
  decide +kernel
def t118691 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t118691_ok : checkTreeNode 12 85 12 [1,2,0,6,10,0,7,8,0,4,5] [11] [] t118691 = true := by
  decide +kernel
def t118690 : CertTree := (.branch false t158190 [(2,t158191),(4,t158192)])
theorem t118690_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,7,11,10,4,5] [] [] t118690 = true := by
  dsimp only [t118690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158190_ok,t158191_ok,t158192_ok]
  decide +kernel
def t118689 : CertTree := (.conflictDup 4 6 8 11)
theorem t118689_ok : checkTreeNode 12 85 12 [1,2,0,6,11,8,7,0,10,4,5] [] [] t118689 = true := by
  decide +kernel
def t118688 : CertTree := (.conflictDup 1 4 8 11)
theorem t118688_ok : checkTreeNode 12 85 12 [1,2,11,6,0,8,7,0,10,4,5] [] [] t118688 = true := by
  decide +kernel
def t118687 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t118687_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,7,0,10,4,5] [11] [] t118687 = true := by
  decide +kernel
def t118686 : CertTree := (.conflictDup 5 7 8 10)
theorem t118686_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,7,10,11,4,5] [] [] t118686 = true := by
  decide +kernel
def t118685 : CertTree := (.conflictDup 3 5 6 8)
theorem t118685_ok : checkTreeNode 12 85 12 [1,2,0,6,11,8,7,10,0,4,5] [] [] t118685 = true := by
  decide +kernel
def t118684 : CertTree := (.conflictDup 2 4 6 8)
theorem t118684_ok : checkTreeNode 12 85 12 [1,2,11,6,0,8,7,10,0,4,5] [] [] t118684 = true := by
  decide +kernel
def t118683 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118683_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,7,10,0,4,5] [11] [] t118683 = true := by
  decide +kernel
def t118682 : CertTree := (.conflictDup 5 7 8 10)
theorem t118682_ok : checkTreeNode 12 85 12 [1,2,0,6,10,8,7,0,11,4,5] [] [] t118682 = true := by
  decide +kernel
def t118681 : CertTree := (.conflictDup 4 6 6 8)
theorem t118681_ok : checkTreeNode 12 85 12 [1,2,0,6,10,8,7,11,0,4,5] [] [] t118681 = true := by
  decide +kernel
def t118680 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t118680_ok : checkTreeNode 12 85 12 [1,2,11,6,10,8,7,0,0,4,5] [] [] t118680 = true := by
  decide +kernel
def t118679 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118679_ok : checkTreeNode 12 85 12 [1,2,0,6,10,8,7,0,0,4,5] [11] [] t118679 = true := by
  decide +kernel
def t118678 : CertTree := (.branch false t158187 [(2,t158188),(5,t158189)])
theorem t118678_ok : checkTreeNode 12 85 12 [1,2,0,6,8,0,7,10,11,4,5] [] [] t118678 = true := by
  dsimp only [t118678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158187_ok,t158188_ok,t158189_ok]
  decide +kernel
def t118677 : CertTree := (.branch false t158184 [(2,t158185),(8,t158186)])
theorem t118677_ok : checkTreeNode 12 85 12 [1,2,0,6,8,11,7,10,0,4,5] [] [] t118677 = true := by
  dsimp only [t118677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158184_ok,t158185_ok,t158186_ok]
  decide +kernel
def t118676 : CertTree := (.conflictDup 2 4 6 8)
theorem t118676_ok : checkTreeNode 12 85 12 [1,2,11,6,8,0,7,10,0,4,5] [] [] t118676 = true := by
  decide +kernel
def t118675 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t118675_ok : checkTreeNode 12 85 12 [1,2,0,6,8,0,7,10,0,4,5] [11] [] t118675 = true := by
  decide +kernel
def t118674 : CertTree := (.branch false t158181 [(2,t158182),(7,t158183)])
theorem t118674_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,7,0,11,4,5] [] [] t118674 = true := by
  dsimp only [t118674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158181_ok,t158182_ok,t158183_ok]
  decide +kernel
def t118673 : CertTree := (.conflictDup 4 6 6 8)
theorem t118673_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,7,11,0,4,5] [] [] t118673 = true := by
  decide +kernel
def t118672 : CertTree := (.conflictDup 2 4 5 7)
theorem t118672_ok : checkTreeNode 12 85 12 [1,2,11,6,8,10,7,0,0,4,5] [] [] t118672 = true := by
  decide +kernel
def t118671 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118671_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,7,0,0,4,5] [11] [] t118671 = true := by
  decide +kernel
def t118670 : CertTree := (.conflictDup 5 7 7 9)
theorem t118670_ok : checkTreeNode 12 85 12 [1,2,0,6,0,7,11,10,8,4,5] [] [] t118670 = true := by
  decide +kernel
def t118669 : CertTree := (.conflictDup 3 5 8 11)
theorem t118669_ok : checkTreeNode 12 85 12 [1,2,0,6,11,7,0,10,8,4,5] [] [] t118669 = true := by
  decide +kernel
def t118668 : CertTree := (.conflictDup 2 4 8 11)
theorem t118668_ok : checkTreeNode 12 85 12 [1,2,11,6,0,7,0,10,8,4,5] [] [] t118668 = true := by
  decide +kernel
def t118667 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t118667_ok : checkTreeNode 12 85 12 [1,2,0,6,0,7,0,10,8,4,5] [11] [] t118667 = true := by
  decide +kernel
def t118666 : CertTree := (.conflictDup 6 8 8 11)
theorem t118666_ok : checkTreeNode 12 85 12 [1,2,0,6,0,7,11,8,10,4,5] [] [] t118666 = true := by
  decide +kernel
def t118665 : CertTree := (.conflictDup 4 6 7 9)
theorem t118665_ok : checkTreeNode 12 85 12 [1,2,0,6,11,7,0,8,10,4,5] [] [] t118665 = true := by
  decide +kernel
def t118664 : CertTree := (.conflictDup 1 4 8 11)
theorem t118664_ok : checkTreeNode 12 85 12 [1,2,11,6,0,7,0,8,10,4,5] [] [] t118664 = true := by
  decide +kernel
def t118663 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t118663_ok : checkTreeNode 12 85 12 [1,2,0,6,0,7,0,8,10,4,5] [11] [] t118663 = true := by
  decide +kernel
def t118662 : CertTree := (.branch false t158178 [(2,t158179),(4,t158180)])
theorem t118662_ok : checkTreeNode 12 85 12 [1,2,0,6,0,7,10,8,11,4,5] [] [] t118662 = true := by
  dsimp only [t118662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158178_ok,t158179_ok,t158180_ok]
  decide +kernel
def t118661 : CertTree := (.conflictDup 4 6 6 8)
theorem t118661_ok : checkTreeNode 12 85 12 [1,2,0,6,11,7,10,8,0,4,5] [] [] t118661 = true := by
  decide +kernel
def t118660 : CertTree := (.conflictDup 2 4 5 7)
theorem t118660_ok : checkTreeNode 12 85 12 [1,2,11,6,0,7,10,8,0,4,5] [] [] t118660 = true := by
  decide +kernel
def t118659 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118659_ok : checkTreeNode 12 85 12 [1,2,0,6,0,7,10,8,0,4,5] [11] [] t118659 = true := by
  decide +kernel
def t118658 : CertTree := (.conflictDup 3 6 7 10)
theorem t118658_ok : checkTreeNode 12 85 12 [1,2,0,6,10,7,0,8,11,4,5] [] [] t118658 = true := by
  decide +kernel
def t118657 : CertTree := (.branch false t158175 [(2,t158176),(8,t158177)])
theorem t118657_ok : checkTreeNode 12 85 12 [1,2,0,6,10,7,11,8,0,4,5] [] [] t118657 = true := by
  dsimp only [t118657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158175_ok,t158176_ok,t158177_ok]
  decide +kernel
def t118656 : CertTree := (.conflictDup 2 4 4 6)
theorem t118656_ok : checkTreeNode 12 85 12 [1,2,11,6,10,7,0,8,0,4,5] [] [] t118656 = true := by
  decide +kernel
def t118655 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118655_ok : checkTreeNode 12 85 12 [1,2,0,6,10,7,0,8,0,4,5] [11] [] t118655 = true := by
  decide +kernel
def t118654 : CertTree := (.conflictDup 6 8 8 11)
theorem t118654_ok : checkTreeNode 12 85 12 [1,2,0,6,0,7,8,11,10,4,5] [] [] t118654 = true := by
  decide +kernel
def t118653 : CertTree := (.branch false t158172 [(2,t158173),(7,t158174)])
theorem t118653_ok : checkTreeNode 12 85 12 [1,2,0,6,11,7,8,0,10,4,5] [] [] t118653 = true := by
  dsimp only [t118653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158172_ok,t158173_ok,t158174_ok]
  decide +kernel
def t118652 : CertTree := (.conflictDup 1 4 8 11)
theorem t118652_ok : checkTreeNode 12 85 12 [1,2,11,6,0,7,8,0,10,4,5] [] [] t118652 = true := by
  decide +kernel
def t118651 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t118651_ok : checkTreeNode 12 85 12 [1,2,0,6,0,7,8,0,10,4,5] [11] [] t118651 = true := by
  decide +kernel
def t118650 : CertTree := (.conflictDup 5 7 8 10)
theorem t118650_ok : checkTreeNode 12 85 12 [1,2,0,6,0,7,8,10,11,4,5] [] [] t118650 = true := by
  decide +kernel
def t118649 : CertTree := (.conflictDup 4 6 6 8)
theorem t118649_ok : checkTreeNode 12 85 12 [1,2,0,6,11,7,8,10,0,4,5] [] [] t118649 = true := by
  decide +kernel
def t118648 : CertTree := (.dual 3 [(1,p 0x1525281a2948)] [])
theorem t118648_ok : checkTreeNode 12 85 12 [1,2,11,6,0,7,8,10,0,4,5] [] [] t118648 = true := by
  decide +kernel
def t118647 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118647_ok : checkTreeNode 12 85 12 [1,2,0,6,0,7,8,10,0,4,5] [11] [] t118647 = true := by
  decide +kernel
def t118646 : CertTree := (.conflictDup 5 7 8 10)
theorem t118646_ok : checkTreeNode 12 85 12 [1,2,0,6,10,7,8,0,11,4,5] [] [] t118646 = true := by
  decide +kernel
def t118645 : CertTree := (.branch false t158169 [(2,t158170),(8,t158171)])
theorem t118645_ok : checkTreeNode 12 85 12 [1,2,0,6,10,7,8,11,0,4,5] [] [] t118645 = true := by
  dsimp only [t118645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158169_ok,t158170_ok,t158171_ok]
  decide +kernel
def t118644 : CertTree := (.conflictDup 2 4 4 6)
theorem t118644_ok : checkTreeNode 12 85 12 [1,2,11,6,10,7,8,0,0,4,5] [] [] t118644 = true := by
  decide +kernel
def t118643 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118643_ok : checkTreeNode 12 85 12 [1,2,0,6,10,7,8,0,0,4,5] [11] [] t118643 = true := by
  decide +kernel
def t118642 : CertTree := (.conflictDup 4 6 8 10)
theorem t118642_ok : checkTreeNode 12 85 12 [1,2,0,6,8,7,0,10,11,4,5] [] [] t118642 = true := by
  decide +kernel
def t118641 : CertTree := (.conflictDup 3 6 6 8)
theorem t118641_ok : checkTreeNode 12 85 12 [1,2,0,6,8,7,11,10,0,4,5] [] [] t118641 = true := by
  decide +kernel
def t118640 : CertTree := (.conflictDup 0 3 3 5)
theorem t118640_ok : checkTreeNode 12 85 12 [1,2,11,6,8,7,0,10,0,4,5] [] [] t118640 = true := by
  decide +kernel
def t118639 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118639_ok : checkTreeNode 12 85 12 [1,2,0,6,8,7,0,10,0,4,5] [11] [] t118639 = true := by
  decide +kernel
def t118638 : CertTree := (.conflictDup 4 6 8 10)
theorem t118638_ok : checkTreeNode 12 85 12 [1,2,0,6,8,7,10,0,11,4,5] [] [] t118638 = true := by
  decide +kernel
def t118637 : CertTree := (.conflictDup 3 6 6 8)
theorem t118637_ok : checkTreeNode 12 85 12 [1,2,0,6,8,7,10,11,0,4,5] [] [] t118637 = true := by
  decide +kernel
def t118636 : CertTree := (.conflictDup 2 4 5 7)
theorem t118636_ok : checkTreeNode 12 85 12 [1,2,11,6,8,7,10,0,0,4,5] [] [] t118636 = true := by
  decide +kernel
def t118635 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118635_ok : checkTreeNode 12 85 12 [1,2,0,6,8,7,10,0,0,4,5] [11] [] t118635 = true := by
  decide +kernel
def t80962 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t80962_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,8,10,7,4,5] [] [] t80962 = true := by
  decide +kernel
def t80961 : CertTree := (.advance 8 10 t118738)
theorem t80961_ok : checkTreeNode 12 85 11 [1,2,0,6,0,10,8,0,7,4,5] [] [] t80961 = true := by
  dsimp only [t80961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118738_ok]
  decide +kernel
def t80960 : CertTree := (.conflictDup 3 5 8 11)
theorem t80960_ok : checkTreeNode 12 85 11 [1,2,0,6,10,0,8,0,7,4,5] [] [] t80960 = true := by
  decide +kernel
def t80959 : CertTree := (.conflictDup 2 4 8 11)
theorem t80959_ok : checkTreeNode 12 85 11 [1,2,10,6,0,0,8,0,7,4,5] [] [] t80959 = true := by
  decide +kernel
def t80958 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t80958_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,8,0,7,4,5] [10] [] t80958 = true := by
  decide +kernel
def t80957 : CertTree := (.dual 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t80957_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,0,10,7,4,5] [] [] t80957 = true := by
  decide +kernel
def t80956 : CertTree := (.advance 8 10 t118737)
theorem t80956_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,10,0,7,4,5] [] [] t80956 = true := by
  dsimp only [t80956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118737_ok]
  decide +kernel
def t80955 : CertTree := (.conflictDup 3 5 8 11)
theorem t80955_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,0,0,7,4,5] [] [] t80955 = true := by
  decide +kernel
def t80954 : CertTree := (.conflictDup 2 4 8 11)
theorem t80954_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,0,0,7,4,5] [] [] t80954 = true := by
  decide +kernel
def t80953 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t80953_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,0,0,7,4,5] [10] [] t80953 = true := by
  decide +kernel
def t80952 : CertTree := (.dual 10003 [(1429,p 0x133c631431882c418820c2),(4285,p 0x1e318c)] [])
theorem t80952_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,0,10,7,4,5] [] [] t80952 = true := by
  decide +kernel
def t80951 : CertTree := (.advance 8 10 t118736)
theorem t80951_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,10,0,7,4,5] [] [] t80951 = true := by
  dsimp only [t80951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118736_ok]
  decide +kernel
def t80950 : CertTree := (.advance 8 10 t118735)
theorem t80950_ok : checkTreeNode 12 85 11 [1,2,0,6,8,10,0,0,7,4,5] [] [] t80950 = true := by
  dsimp only [t80950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118735_ok]
  decide +kernel
def t80949 : CertTree := (.conflictDup 2 4 8 11)
theorem t80949_ok : checkTreeNode 12 85 11 [1,2,10,6,8,0,0,0,7,4,5] [] [] t80949 = true := by
  decide +kernel
def t80948 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t80948_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,0,0,7,4,5] [10] [] t80948 = true := by
  decide +kernel
def t80947 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t80947_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,8,7,10,4,5] [] [] t80947 = true := by
  decide +kernel
def t80946 : CertTree := (.branch false t118731 [(2,t118732),(4,t118733),(8,t118734)])
theorem t80946_ok : checkTreeNode 12 85 11 [1,2,0,6,0,10,8,7,0,4,5] [] [] t80946 = true := by
  dsimp only [t80946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118731_ok,t118732_ok,t118733_ok,t118734_ok]
  decide +kernel
def t80945 : CertTree := (.branch false t118727 [(2,t118728),(5,t118729),(8,t118730)])
theorem t80945_ok : checkTreeNode 12 85 11 [1,2,0,6,10,0,8,7,0,4,5] [] [] t80945 = true := by
  dsimp only [t80945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118727_ok,t118728_ok,t118729_ok,t118730_ok]
  decide +kernel
def t80944 : CertTree := (.dual 3 [(1,p 0xb4a479a2948)] [])
theorem t80944_ok : checkTreeNode 12 85 11 [1,2,10,6,0,0,8,7,0,4,5] [] [] t80944 = true := by
  decide +kernel
def t80943 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t80943_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,8,7,0,4,5] [10] [] t80943 = true := by
  decide +kernel
def t80942 : CertTree := (.branch false t118723 [(2,t118724),(4,t118725),(6,t118726)])
theorem t80942_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,0,7,10,4,5] [] [] t80942 = true := by
  dsimp only [t80942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118723_ok,t118724_ok,t118725_ok,t118726_ok]
  decide +kernel
def t80941 : CertTree := (.branch false t118719 [(2,t118720),(4,t118721),(8,t118722)])
theorem t80941_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,10,7,0,4,5] [] [] t80941 = true := by
  dsimp only [t80941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118719_ok,t118720_ok,t118721_ok,t118722_ok]
  decide +kernel
def t80940 : CertTree := (.branch false t118715 [(2,t118716),(6,t118717),(8,t118718)])
theorem t80940_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,0,7,0,4,5] [] [] t80940 = true := by
  dsimp only [t80940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118715_ok,t118716_ok,t118717_ok,t118718_ok]
  decide +kernel
def t80939 : CertTree := (.dual 3 [(1,p 0x1694911ce61a2948)] [])
theorem t80939_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,0,7,0,4,5] [] [] t80939 = true := by
  decide +kernel
def t80938 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80938_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,0,7,0,4,5] [10] [] t80938 = true := by
  decide +kernel
def t80937 : CertTree := (.conflictDup 3 5 8 10)
theorem t80937_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,0,7,10,4,5] [] [] t80937 = true := by
  decide +kernel
def t80936 : CertTree := (.branch false t118711 [(2,t118712),(5,t118713),(8,t118714)])
theorem t80936_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,10,7,0,4,5] [] [] t80936 = true := by
  dsimp only [t80936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118711_ok,t118712_ok,t118713_ok,t118714_ok]
  decide +kernel
def t80935 : CertTree := (.branch false t118707 [(2,t118708),(6,t118709),(8,t118710)])
theorem t80935_ok : checkTreeNode 12 85 11 [1,2,0,6,8,10,0,7,0,4,5] [] [] t80935 = true := by
  dsimp only [t80935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118707_ok,t118708_ok,t118709_ok,t118710_ok]
  decide +kernel
def t80934 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t80934_ok : checkTreeNode 12 85 11 [1,2,10,6,8,0,0,7,0,4,5] [] [] t80934 = true := by
  decide +kernel
def t80933 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t80933_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,0,7,0,4,5] [10] [] t80933 = true := by
  decide +kernel
def t80932 : CertTree := (.conflictDup 6 8 8 11)
theorem t80932_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,7,10,8,4,5] [] [] t80932 = true := by
  decide +kernel
def t80931 : CertTree := (.conflictDup 5 7 8 11)
theorem t80931_ok : checkTreeNode 12 85 11 [1,2,0,6,0,10,7,0,8,4,5] [] [] t80931 = true := by
  decide +kernel
def t80930 : CertTree := (.branch false t118703 [(2,t118704),(5,t118705),(7,t118706)])
theorem t80930_ok : checkTreeNode 12 85 11 [1,2,0,6,10,0,7,0,8,4,5] [] [] t80930 = true := by
  dsimp only [t80930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118703_ok,t118704_ok,t118705_ok,t118706_ok]
  decide +kernel
def t80929 : CertTree := (.conflictDup 1 3 8 10)
theorem t80929_ok : checkTreeNode 12 85 11 [1,2,10,6,0,0,7,0,8,4,5] [] [] t80929 = true := by
  decide +kernel
def t80928 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t80928_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,7,0,8,4,5] [10] [] t80928 = true := by
  decide +kernel
def t80927 : CertTree := (.branch false t118699 [(2,t118700),(4,t118701),(5,t118702)])
theorem t80927_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,7,8,10,4,5] [] [] t80927 = true := by
  dsimp only [t80927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118699_ok,t118700_ok,t118701_ok,t118702_ok]
  decide +kernel
def t80926 : CertTree := (.branch false t118695 [(2,t118696),(4,t118697),(8,t118698)])
theorem t80926_ok : checkTreeNode 12 85 11 [1,2,0,6,0,10,7,8,0,4,5] [] [] t80926 = true := by
  dsimp only [t80926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118695_ok,t118696_ok,t118697_ok,t118698_ok]
  decide +kernel
def t80925 : CertTree := (.branch false t118691 [(2,t118692),(5,t118693),(8,t118694)])
theorem t80925_ok : checkTreeNode 12 85 11 [1,2,0,6,10,0,7,8,0,4,5] [] [] t80925 = true := by
  dsimp only [t80925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118691_ok,t118692_ok,t118693_ok,t118694_ok]
  decide +kernel
def t80924 : CertTree := (.dual 3 [(1,p 0xb4a479a2948)] [])
theorem t80924_ok : checkTreeNode 12 85 11 [1,2,10,6,0,0,7,8,0,4,5] [] [] t80924 = true := by
  decide +kernel
def t80923 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t80923_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,7,8,0,4,5] [10] [] t80923 = true := by
  decide +kernel
def t80922 : CertTree := (.branch false t118687 [(2,t118688),(4,t118689),(7,t118690)])
theorem t80922_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,7,0,10,4,5] [] [] t80922 = true := by
  dsimp only [t80922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118687_ok,t118688_ok,t118689_ok,t118690_ok]
  decide +kernel
def t80921 : CertTree := (.branch false t118683 [(2,t118684),(4,t118685),(8,t118686)])
theorem t80921_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,7,10,0,4,5] [] [] t80921 = true := by
  dsimp only [t80921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118683_ok,t118684_ok,t118685_ok,t118686_ok]
  decide +kernel
def t80920 : CertTree := (.branch false t118679 [(2,t118680),(7,t118681),(8,t118682)])
theorem t80920_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,7,0,0,4,5] [] [] t80920 = true := by
  dsimp only [t80920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118679_ok,t118680_ok,t118681_ok,t118682_ok]
  decide +kernel
def t80919 : CertTree := (.dual 10000 [(3333,p 0x548420314a),(3334,p 0x4c8420294a),(3333,p 0x4210)] [])
theorem t80919_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,7,0,0,4,5] [] [] t80919 = true := by
  decide +kernel
def t80918 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80918_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,7,0,0,4,5] [10] [] t80918 = true := by
  decide +kernel
def t80917 : CertTree := (.conflictDup 3 5 8 10)
theorem t80917_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,7,0,10,4,5] [] [] t80917 = true := by
  decide +kernel
def t80916 : CertTree := (.branch false t118675 [(2,t118676),(5,t118677),(8,t118678)])
theorem t80916_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,7,10,0,4,5] [] [] t80916 = true := by
  dsimp only [t80916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118675_ok,t118676_ok,t118677_ok,t118678_ok]
  decide +kernel
def t80915 : CertTree := (.branch false t118671 [(2,t118672),(7,t118673),(8,t118674)])
theorem t80915_ok : checkTreeNode 12 85 11 [1,2,0,6,8,10,7,0,0,4,5] [] [] t80915 = true := by
  dsimp only [t80915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118671_ok,t118672_ok,t118673_ok,t118674_ok]
  decide +kernel
def t80914 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t80914_ok : checkTreeNode 12 85 11 [1,2,10,6,8,0,7,0,0,4,5] [] [] t80914 = true := by
  decide +kernel
def t80913 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80913_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,7,0,0,4,5] [10] [] t80913 = true := by
  decide +kernel
def t80912 : CertTree := (.branch false t118667 [(2,t118668),(4,t118669),(6,t118670)])
theorem t80912_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,0,10,8,4,5] [] [] t80912 = true := by
  dsimp only [t80912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118667_ok,t118668_ok,t118669_ok,t118670_ok]
  decide +kernel
def t80911 : CertTree := (.conflictDup 5 7 8 11)
theorem t80911_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,10,0,8,4,5] [] [] t80911 = true := by
  decide +kernel
def t80910 : CertTree := (.conflictDup 4 6 8 11)
theorem t80910_ok : checkTreeNode 12 85 11 [1,2,0,6,10,7,0,0,8,4,5] [] [] t80910 = true := by
  decide +kernel
def t80909 : CertTree := (.conflictDup 1 3 8 10)
theorem t80909_ok : checkTreeNode 12 85 11 [1,2,10,6,0,7,0,0,8,4,5] [] [] t80909 = true := by
  decide +kernel
def t80908 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t80908_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,0,0,8,4,5] [10] [] t80908 = true := by
  decide +kernel
def t80907 : CertTree := (.branch false t118663 [(2,t118664),(4,t118665),(6,t118666)])
theorem t80907_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,0,8,10,4,5] [] [] t80907 = true := by
  dsimp only [t80907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118663_ok,t118664_ok,t118665_ok,t118666_ok]
  decide +kernel
def t80906 : CertTree := (.branch false t118659 [(2,t118660),(4,t118661),(8,t118662)])
theorem t80906_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,10,8,0,4,5] [] [] t80906 = true := by
  dsimp only [t80906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118659_ok,t118660_ok,t118661_ok,t118662_ok]
  decide +kernel
def t80905 : CertTree := (.branch false t118655 [(2,t118656),(6,t118657),(8,t118658)])
theorem t80905_ok : checkTreeNode 12 85 11 [1,2,0,6,10,7,0,8,0,4,5] [] [] t80905 = true := by
  dsimp only [t80905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118655_ok,t118656_ok,t118657_ok,t118658_ok]
  decide +kernel
def t80904 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t80904_ok : checkTreeNode 12 85 11 [1,2,10,6,0,7,0,8,0,4,5] [] [] t80904 = true := by
  decide +kernel
def t80903 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80903_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,0,8,0,4,5] [10] [] t80903 = true := by
  decide +kernel
def t80902 : CertTree := (.branch false t118651 [(2,t118652),(4,t118653),(7,t118654)])
theorem t80902_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,8,0,10,4,5] [] [] t80902 = true := by
  dsimp only [t80902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118651_ok,t118652_ok,t118653_ok,t118654_ok]
  decide +kernel
def t80901 : CertTree := (.branch false t118647 [(2,t118648),(4,t118649),(8,t118650)])
theorem t80901_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,8,10,0,4,5] [] [] t80901 = true := by
  dsimp only [t80901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118647_ok,t118648_ok,t118649_ok,t118650_ok]
  decide +kernel
def t80900 : CertTree := (.branch false t118643 [(2,t118644),(7,t118645),(8,t118646)])
theorem t80900_ok : checkTreeNode 12 85 11 [1,2,0,6,10,7,8,0,0,4,5] [] [] t80900 = true := by
  dsimp only [t80900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118643_ok,t118644_ok,t118645_ok,t118646_ok]
  decide +kernel
def t80899 : CertTree := (.dual 10000 [(3333,p 0x548420314a),(3334,p 0x4c8420294a),(3333,p 0x4210)] [])
theorem t80899_ok : checkTreeNode 12 85 11 [1,2,10,6,0,7,8,0,0,4,5] [] [] t80899 = true := by
  decide +kernel
def t80898 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t80898_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,8,0,0,4,5] [10] [] t80898 = true := by
  decide +kernel
def t80897 : CertTree := (.conflictDup 3 5 8 10)
theorem t80897_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,0,0,10,4,5] [] [] t80897 = true := by
  decide +kernel
def t80896 : CertTree := (.branch false t118639 [(2,t118640),(6,t118641),(8,t118642)])
theorem t80896_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,0,10,0,4,5] [] [] t80896 = true := by
  dsimp only [t80896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118639_ok,t118640_ok,t118641_ok,t118642_ok]
  decide +kernel
def t80895 : CertTree := (.branch false t118635 [(2,t118636),(7,t118637),(8,t118638)])
theorem t80895_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,10,0,0,4,5] [] [] t80895 = true := by
  dsimp only [t80895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118635_ok,t118636_ok,t118637_ok,t118638_ok]
  decide +kernel
def t80894 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t80894_ok : checkTreeNode 12 85 11 [1,2,10,6,8,7,0,0,0,4,5] [] [] t80894 = true := by
  decide +kernel
def t80893 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t80893_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,0,0,0,4,5] [10] [] t80893 = true := by
  decide +kernel
def t45388 : CertTree := (.branch false t80958 [(2,t80959),(4,t80960),(5,t80961),(7,t80962)])
theorem t45388_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,8,0,7,4,5] [] [] t45388 = true := by
  dsimp only [t45388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80958_ok,t80959_ok,t80960_ok,t80961_ok,t80962_ok]
  decide +kernel
def t45387 : CertTree := (.branch false t80953 [(2,t80954),(4,t80955),(6,t80956),(7,t80957)])
theorem t45387_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,0,0,7,4,5] [] [] t45387 = true := by
  dsimp only [t45387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80953_ok,t80954_ok,t80955_ok,t80956_ok,t80957_ok]
  decide +kernel
def t45386 : CertTree := (.branch false t80948 [(2,t80949),(5,t80950),(6,t80951),(7,t80952)])
theorem t45386_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,0,0,7,4,5] [] [] t45386 = true := by
  dsimp only [t45386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80948_ok,t80949_ok,t80950_ok,t80951_ok,t80952_ok]
  decide +kernel
def t45385 : CertTree := (.branch false t80943 [(2,t80944),(4,t80945),(5,t80946),(8,t80947)])
theorem t45385_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,8,7,0,4,5] [] [] t45385 = true := by
  dsimp only [t45385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80943_ok,t80944_ok,t80945_ok,t80946_ok,t80947_ok]
  decide +kernel
def t45384 : CertTree := (.branch false t80938 [(2,t80939),(4,t80940),(6,t80941),(8,t80942)])
theorem t45384_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,0,7,0,4,5] [] [] t45384 = true := by
  dsimp only [t45384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80938_ok,t80939_ok,t80940_ok,t80941_ok,t80942_ok]
  decide +kernel
def t45383 : CertTree := (.branch false t80933 [(2,t80934),(5,t80935),(6,t80936),(8,t80937)])
theorem t45383_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,0,7,0,4,5] [] [] t45383 = true := by
  dsimp only [t45383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80933_ok,t80934_ok,t80935_ok,t80936_ok,t80937_ok]
  decide +kernel
def t45382 : CertTree := (.branch false t80928 [(2,t80929),(4,t80930),(5,t80931),(7,t80932)])
theorem t45382_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,7,0,8,4,5] [] [] t45382 = true := by
  dsimp only [t45382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80928_ok,t80929_ok,t80930_ok,t80931_ok,t80932_ok]
  decide +kernel
def t45381 : CertTree := (.branch false t80923 [(2,t80924),(4,t80925),(5,t80926),(8,t80927)])
theorem t45381_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,7,8,0,4,5] [] [] t45381 = true := by
  dsimp only [t45381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80923_ok,t80924_ok,t80925_ok,t80926_ok,t80927_ok]
  decide +kernel
def t45380 : CertTree := (.branch false t80918 [(2,t80919),(4,t80920),(7,t80921),(8,t80922)])
theorem t45380_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,7,0,0,4,5] [] [] t45380 = true := by
  dsimp only [t45380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80918_ok,t80919_ok,t80920_ok,t80921_ok,t80922_ok]
  decide +kernel
def t45379 : CertTree := (.branch false t80913 [(2,t80914),(5,t80915),(7,t80916),(8,t80917)])
theorem t45379_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,7,0,0,4,5] [] [] t45379 = true := by
  dsimp only [t45379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80913_ok,t80914_ok,t80915_ok,t80916_ok,t80917_ok]
  decide +kernel
def t45378 : CertTree := (.branch false t80908 [(2,t80909),(4,t80910),(6,t80911),(7,t80912)])
theorem t45378_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,0,0,8,4,5] [] [] t45378 = true := by
  dsimp only [t45378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80908_ok,t80909_ok,t80910_ok,t80911_ok,t80912_ok]
  decide +kernel
def t45377 : CertTree := (.branch false t80903 [(2,t80904),(4,t80905),(6,t80906),(8,t80907)])
theorem t45377_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,0,8,0,4,5] [] [] t45377 = true := by
  dsimp only [t45377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80903_ok,t80904_ok,t80905_ok,t80906_ok,t80907_ok]
  decide +kernel
def t45376 : CertTree := (.branch false t80898 [(2,t80899),(4,t80900),(7,t80901),(8,t80902)])
theorem t45376_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,8,0,0,4,5] [] [] t45376 = true := by
  dsimp only [t45376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80898_ok,t80899_ok,t80900_ok,t80901_ok,t80902_ok]
  decide +kernel
def t45375 : CertTree := (.branch false t80893 [(2,t80894),(6,t80895),(7,t80896),(8,t80897)])
theorem t45375_ok : checkTreeNode 12 85 10 [1,2,0,6,8,7,0,0,0,4,5] [] [] t45375 = true := by
  dsimp only [t45375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80893_ok,t80894_ok,t80895_ok,t80896_ok,t80897_ok]
  decide +kernel
def t23030 : CertTree := (.dual 9998 [(769,p 0x2a89a31482c418820c2),(769,p 0x2279a314824418820c2),(3077,p 0x79a294a)] [])
theorem t23030_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,8,7,4,5] [] [] t23030 = true := by
  decide +kernel
def t23029 : CertTree := (.advance 9 11 t45388)
theorem t23029_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,8,0,7,4,5] [] [] t23029 = true := by
  dsimp only [t23029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45388_ok]
  decide +kernel
def t23028 : CertTree := (.advance 9 11 t45387)
theorem t23028_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,0,0,7,4,5] [] [] t23028 = true := by
  dsimp only [t23028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45387_ok]
  decide +kernel
def t23027 : CertTree := (.advance 9 11 t45386)
theorem t23027_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,0,0,7,4,5] [] [] t23027 = true := by
  dsimp only [t23027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45386_ok]
  decide +kernel
def t23026 : CertTree := (.conflictDup 1 4 8 11)
theorem t23026_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,0,0,7,4,5] [] [] t23026 = true := by
  decide +kernel
def t23025 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t23025_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,0,7,4,5] [8] [] t23025 = true := by
  decide +kernel
def t23024 : CertTree := (.dual 9998 [(769,p 0x2a89a31482c418820c2),(769,p 0x2279a314824418820c2),(3077,p 0x79a294a)] [])
theorem t23024_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,7,8,4,5] [] [] t23024 = true := by
  decide +kernel
def t23023 : CertTree := (.advance 9 11 t45385)
theorem t23023_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,8,7,0,4,5] [] [] t23023 = true := by
  dsimp only [t23023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45385_ok]
  decide +kernel
def t23022 : CertTree := (.advance 9 11 t45384)
theorem t23022_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,0,7,0,4,5] [] [] t23022 = true := by
  dsimp only [t23022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45384_ok]
  decide +kernel
def t23021 : CertTree := (.advance 9 11 t45383)
theorem t23021_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,0,7,0,4,5] [] [] t23021 = true := by
  dsimp only [t23021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45383_ok]
  decide +kernel
def t23020 : CertTree := (.dual 10000 [(64,p 0xb96941344f18a40c51852882942),(1019,p 0x2e5a504d13c62902946),(63,p 0x2e4a504d13c62902946),(128,p 0x1725282289e2948),(382,p 0x2d292279a2948),(446,p 0x94a479a314a),(382,p 0x79a294a)] [])
theorem t23020_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,0,7,0,4,5] [] [] t23020 = true := by
  decide +kernel
def t23019 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t23019_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,7,0,4,5] [8] [] t23019 = true := by
  decide +kernel
def t23018 : CertTree := (.advance 9 11 t45382)
theorem t23018_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,7,0,8,4,5] [] [] t23018 = true := by
  dsimp only [t23018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45382_ok]
  decide +kernel
def t23017 : CertTree := (.advance 9 11 t45381)
theorem t23017_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,7,8,0,4,5] [] [] t23017 = true := by
  dsimp only [t23017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45381_ok]
  decide +kernel
def t23016 : CertTree := (.advance 9 11 t45380)
theorem t23016_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,7,0,0,4,5] [] [] t23016 = true := by
  dsimp only [t23016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45380_ok]
  decide +kernel
def t23015 : CertTree := (.advance 9 11 t45379)
theorem t23015_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,7,0,0,4,5] [] [] t23015 = true := by
  dsimp only [t23015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45379_ok]
  decide +kernel
def t23014 : CertTree := (.dual 10000 [(64,p 0xbae4a0e44f18a40c51852882942),(1019,p 0x2eb9283913c62902946),(63,p 0x2e99283913c62902946),(128,p 0x174c841c89e2948),(382,p 0x1744841c79a2948),(446,p 0x1321081a314a),(382,p 0x21081a294a)] [])
theorem t23014_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,7,0,0,4,5] [] [] t23014 = true := by
  decide +kernel
def t23013 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t23013_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,7,0,0,4,5] [8] [] t23013 = true := by
  decide +kernel
def t23012 : CertTree := (.advance 9 11 t45378)
theorem t23012_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,0,0,8,4,5] [] [] t23012 = true := by
  dsimp only [t23012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45378_ok]
  decide +kernel
def t23011 : CertTree := (.advance 9 11 t45377)
theorem t23011_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,0,8,0,4,5] [] [] t23011 = true := by
  dsimp only [t23011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45377_ok]
  decide +kernel
def t23010 : CertTree := (.advance 9 11 t45376)
theorem t23010_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,8,0,0,4,5] [] [] t23010 = true := by
  dsimp only [t23010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45376_ok]
  decide +kernel
def t23009 : CertTree := (.advance 9 11 t45375)
theorem t23009_ok : checkTreeNode 12 85 9 [1,2,0,6,8,7,0,0,0,4,5] [] [] t23009 = true := by
  dsimp only [t23009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45375_ok]
  decide +kernel
def t23008 : CertTree := (.dual 10001 [(909,p 0x2eba641cc3c62902946),(455,p 0x174d120e61a3148),(454,p 0x174511ce61a2948),(455,p 0x134511ce61a2948)] [])
theorem t23008_ok : checkTreeNode 12 85 9 [1,2,8,6,0,7,0,0,0,4,5] [] [] t23008 = true := by
  decide +kernel
def t23007 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t23007_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,0,0,0,4,5] [8] [] t23007 = true := by
  decide +kernel
def t11177 : CertTree := (.conflictDup 1 3 9 11)
theorem t11177_ok : checkTreeNode 12 85 8 [1,2,7,0,6,0,0,0,0,4,5] [] [] t11177 = true := by
  decide +kernel
def t11176 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t11176_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,0,0,4,5] [7] [] t11176 = true := by
  decide +kernel
def t11175 : CertTree := (.branch false t23025 [(2,t23026),(4,t23027),(5,t23028),(6,t23029),(7,t23030)])
theorem t11175_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,0,0,7,4,5] [] [] t11175 = true := by
  dsimp only [t11175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23025_ok,t23026_ok,t23027_ok,t23028_ok,t23029_ok,t23030_ok]
  decide +kernel
def t11174 : CertTree := (.branch false t23019 [(2,t23020),(4,t23021),(5,t23022),(6,t23023),(8,t23024)])
theorem t11174_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,0,7,0,4,5] [] [] t11174 = true := by
  dsimp only [t11174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23019_ok,t23020_ok,t23021_ok,t23022_ok,t23023_ok,t23024_ok]
  decide +kernel
def t11173 : CertTree := (.branch false t23013 [(2,t23014),(4,t23015),(5,t23016),(7,t23017),(8,t23018)])
theorem t11173_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,7,0,0,4,5] [] [] t11173 = true := by
  dsimp only [t11173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23013_ok,t23014_ok,t23015_ok,t23016_ok,t23017_ok,t23018_ok]
  decide +kernel
def t11172 : CertTree := (.branch false t23007 [(2,t23008),(4,t23009),(6,t23010),(7,t23011),(8,t23012)])
theorem t11172_ok : checkTreeNode 12 85 8 [1,2,0,6,0,7,0,0,0,4,5] [] [] t11172 = true := by
  dsimp only [t11172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23007_ok,t23008_ok,t23009_ok,t23010_ok,t23011_ok,t23012_ok]
  decide +kernel
end Pure12L85
