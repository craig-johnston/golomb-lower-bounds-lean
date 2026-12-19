import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210437 : CertTree := (.conflictDup 2 4 8 11)
theorem t210437_ok : checkTreeNode 12 85 17 [1,3,16,5,7,6,9,14,11,8,2] [] [] t210437 = true := by
  decide +kernel
def t210436 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210436_ok : checkTreeNode 12 85 17 [1,3,0,5,7,6,9,14,11,8,2] [16] [] t210436 = true := by
  decide +kernel
def t208918 : CertTree := (.branch false t210436 [(2,t210437)])
theorem t208918_ok : checkTreeNode 12 85 16 [1,3,0,5,7,6,9,14,11,8,2] [] [] t208918 = true := by
  dsimp only [t208918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210436_ok,t210437_ok]
  decide +kernel
def t208917 : CertTree := (.conflictDup 0 3 8 11)
theorem t208917_ok : checkTreeNode 12 85 16 [1,3,15,5,7,6,10,14,8,9,2] [] [] t208917 = true := by
  decide +kernel
def t208916 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208916_ok : checkTreeNode 12 85 16 [1,3,0,5,7,6,10,14,8,9,2] [15] [] t208916 = true := by
  decide +kernel
def t204038 : CertTree := (.conflictDup 5 7 7 9)
theorem t204038_ok : checkTreeNode 12 85 15 [1,3,0,5,7,6,14,11,9,8,2] [] [] t204038 = true := by
  decide +kernel
def t204037 : CertTree := (.conflictDup 2 4 8 11)
theorem t204037_ok : checkTreeNode 12 85 15 [1,3,14,5,7,6,0,11,9,8,2] [] [] t204037 = true := by
  decide +kernel
def t204036 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204036_ok : checkTreeNode 12 85 15 [1,3,0,5,7,6,0,11,9,8,2] [14] [] t204036 = true := by
  decide +kernel
def t204035 : CertTree := (.conflictDup 5 7 7 9)
theorem t204035_ok : checkTreeNode 12 85 15 [1,3,0,5,7,6,14,9,11,8,2] [] [] t204035 = true := by
  decide +kernel
def t204034 : CertTree := (.conflictDup 2 4 8 10)
theorem t204034_ok : checkTreeNode 12 85 15 [1,3,14,5,7,6,0,9,11,8,2] [] [] t204034 = true := by
  decide +kernel
def t204033 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204033_ok : checkTreeNode 12 85 15 [1,3,0,5,7,6,0,9,11,8,2] [14] [] t204033 = true := by
  decide +kernel
def t204032 : CertTree := (.conflictDup 4 7 8 11)
theorem t204032_ok : checkTreeNode 12 85 15 [1,3,0,5,7,6,11,9,14,8,2] [] [] t204032 = true := by
  decide +kernel
def t204031 : CertTree := (.conflictDup 2 5 5 8)
theorem t204031_ok : checkTreeNode 12 85 15 [1,3,14,5,7,6,11,9,0,8,2] [] [] t204031 = true := by
  decide +kernel
def t204030 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204030_ok : checkTreeNode 12 85 15 [1,3,0,5,7,6,11,9,0,8,2] [14] [] t204030 = true := by
  decide +kernel
def t204029 : CertTree := (.advance 5 7 t208918)
theorem t204029_ok : checkTreeNode 12 85 15 [1,3,0,5,7,6,9,14,11,8,2] [] [] t204029 = true := by
  dsimp only [t204029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208918_ok]
  decide +kernel
def t204028 : CertTree := (.conflictDup 2 4 8 10)
theorem t204028_ok : checkTreeNode 12 85 15 [1,3,14,5,7,6,9,0,11,8,2] [] [] t204028 = true := by
  decide +kernel
def t204027 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204027_ok : checkTreeNode 12 85 15 [1,3,0,5,7,6,9,0,11,8,2] [14] [] t204027 = true := by
  decide +kernel
def t204026 : CertTree := (.conflictDup 4 7 8 10)
theorem t204026_ok : checkTreeNode 12 85 15 [1,3,0,5,7,6,9,11,14,8,2] [] [] t204026 = true := by
  decide +kernel
def t204025 : CertTree := (.conflictDup 2 5 5 8)
theorem t204025_ok : checkTreeNode 12 85 15 [1,3,14,5,7,6,9,11,0,8,2] [] [] t204025 = true := by
  decide +kernel
def t204024 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204024_ok : checkTreeNode 12 85 15 [1,3,0,5,7,6,9,11,0,8,2] [14] [] t204024 = true := by
  decide +kernel
def t204023 : CertTree := (.branch false t208916 [(2,t208917)])
theorem t204023_ok : checkTreeNode 12 85 15 [1,3,0,5,7,6,10,14,8,9,2] [] [] t204023 = true := by
  dsimp only [t204023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208916_ok,t208917_ok]
  decide +kernel
def t204022 : CertTree := (.conflictDup 2 4 8 11)
theorem t204022_ok : checkTreeNode 12 85 15 [1,3,14,5,7,6,10,0,8,9,2] [] [] t204022 = true := by
  decide +kernel
def t204021 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204021_ok : checkTreeNode 12 85 15 [1,3,0,5,7,6,10,0,8,9,2] [14] [] t204021 = true := by
  decide +kernel
def t192252 : CertTree := (.branch false t204036 [(2,t204037),(6,t204038)])
theorem t192252_ok : checkTreeNode 12 85 14 [1,3,0,5,7,6,0,11,9,8,2] [] [] t192252 = true := by
  dsimp only [t192252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204036_ok,t204037_ok,t204038_ok]
  decide +kernel
def t192251 : CertTree := (.branch false t204033 [(2,t204034),(6,t204035)])
theorem t192251_ok : checkTreeNode 12 85 14 [1,3,0,5,7,6,0,9,11,8,2] [] [] t192251 = true := by
  dsimp only [t192251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204033_ok,t204034_ok,t204035_ok]
  decide +kernel
def t192250 : CertTree := (.branch false t204030 [(2,t204031),(8,t204032)])
theorem t192250_ok : checkTreeNode 12 85 14 [1,3,0,5,7,6,11,9,0,8,2] [] [] t192250 = true := by
  dsimp only [t192250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204030_ok,t204031_ok,t204032_ok]
  decide +kernel
def t192249 : CertTree := (.branch false t204027 [(2,t204028),(7,t204029)])
theorem t192249_ok : checkTreeNode 12 85 14 [1,3,0,5,7,6,9,0,11,8,2] [] [] t192249 = true := by
  dsimp only [t192249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204027_ok,t204028_ok,t204029_ok]
  decide +kernel
def t192248 : CertTree := (.branch false t204024 [(2,t204025),(8,t204026)])
theorem t192248_ok : checkTreeNode 12 85 14 [1,3,0,5,7,6,9,11,0,8,2] [] [] t192248 = true := by
  dsimp only [t192248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204024_ok,t204025_ok,t204026_ok]
  decide +kernel
def t192247 : CertTree := (.branch false t204021 [(2,t204022),(7,t204023)])
theorem t192247_ok : checkTreeNode 12 85 14 [1,3,0,5,7,6,10,0,8,9,2] [] [] t192247 = true := by
  dsimp only [t192247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204021_ok,t204022_ok,t204023_ok]
  decide +kernel
def t192246 : CertTree := (.conflictDup 5 7 7 10)
theorem t192246_ok : checkTreeNode 12 85 14 [1,3,0,5,6,13,12,10,8,7,2] [] [] t192246 = true := by
  decide +kernel
def t192245 : CertTree := (.conflictDup 0 3 8 11)
theorem t192245_ok : checkTreeNode 12 85 14 [1,3,13,5,6,0,12,10,8,7,2] [] [] t192245 = true := by
  decide +kernel
def t192244 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192244_ok : checkTreeNode 12 85 14 [1,3,0,5,6,0,12,10,8,7,2] [13] [] t192244 = true := by
  decide +kernel
def t192243 : CertTree := (.conflictDup 4 7 7 11)
theorem t192243_ok : checkTreeNode 12 85 14 [1,3,0,5,6,13,10,12,8,7,2] [] [] t192243 = true := by
  decide +kernel
def t192242 : CertTree := (.conflictDup 0 3 8 11)
theorem t192242_ok : checkTreeNode 12 85 14 [1,3,13,5,6,0,10,12,8,7,2] [] [] t192242 = true := by
  decide +kernel
def t192241 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192241_ok : checkTreeNode 12 85 14 [1,3,0,5,6,0,10,12,8,7,2] [13] [] t192241 = true := by
  decide +kernel
def t192240 : CertTree := (.conflictDup 4 7 7 10)
theorem t192240_ok : checkTreeNode 12 85 14 [1,3,0,5,6,12,10,13,8,7,2] [] [] t192240 = true := by
  decide +kernel
def t192239 : CertTree := (.conflictDup 0 3 8 11)
theorem t192239_ok : checkTreeNode 12 85 14 [1,3,13,5,6,12,10,0,8,7,2] [] [] t192239 = true := by
  decide +kernel
def t192238 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t192238_ok : checkTreeNode 12 85 14 [1,3,0,5,6,12,10,0,8,7,2] [13] [] t192238 = true := by
  decide +kernel
def t192237 : CertTree := (.conflictDup 4 7 7 11)
theorem t192237_ok : checkTreeNode 12 85 14 [1,3,0,5,6,10,13,12,8,7,2] [] [] t192237 = true := by
  decide +kernel
def t192236 : CertTree := (.conflictDup 0 3 8 11)
theorem t192236_ok : checkTreeNode 12 85 14 [1,3,13,5,6,10,0,12,8,7,2] [] [] t192236 = true := by
  decide +kernel
def t192235 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192235_ok : checkTreeNode 12 85 14 [1,3,0,5,6,10,0,12,8,7,2] [13] [] t192235 = true := by
  decide +kernel
def t192234 : CertTree := (.conflictDup 4 7 7 10)
theorem t192234_ok : checkTreeNode 12 85 14 [1,3,0,5,6,10,12,13,8,7,2] [] [] t192234 = true := by
  decide +kernel
def t192233 : CertTree := (.conflictDup 0 3 8 11)
theorem t192233_ok : checkTreeNode 12 85 14 [1,3,13,5,6,10,12,0,8,7,2] [] [] t192233 = true := by
  decide +kernel
def t192232 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t192232_ok : checkTreeNode 12 85 14 [1,3,0,5,6,10,12,0,8,7,2] [13] [] t192232 = true := by
  decide +kernel
def t192231 : CertTree := (.conflictDup 4 6 8 11)
theorem t192231_ok : checkTreeNode 12 85 14 [1,3,0,5,6,13,12,8,10,7,2] [] [] t192231 = true := by
  decide +kernel
def t192230 : CertTree := (.conflictDup 0 3 8 10)
theorem t192230_ok : checkTreeNode 12 85 14 [1,3,13,5,6,0,12,8,10,7,2] [] [] t192230 = true := by
  decide +kernel
def t192229 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192229_ok : checkTreeNode 12 85 14 [1,3,0,5,6,0,12,8,10,7,2] [13] [] t192229 = true := by
  decide +kernel
def t192228 : CertTree := (.conflictDup 4 6 8 10)
theorem t192228_ok : checkTreeNode 12 85 14 [1,3,0,5,6,13,10,8,12,7,2] [] [] t192228 = true := by
  decide +kernel
def t192227 : CertTree := (.conflictDup 1 4 8 11)
theorem t192227_ok : checkTreeNode 12 85 14 [1,3,13,5,6,0,10,8,12,7,2] [] [] t192227 = true := by
  decide +kernel
def t192226 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192226_ok : checkTreeNode 12 85 14 [1,3,0,5,6,0,10,8,12,7,2] [13] [] t192226 = true := by
  decide +kernel
def t192225 : CertTree := (.conflictDup 5 7 8 11)
theorem t192225_ok : checkTreeNode 12 85 14 [1,3,0,5,6,10,12,8,13,7,2] [] [] t192225 = true := by
  decide +kernel
def t192224 : CertTree := (.conflictDup 0 4 5 7)
theorem t192224_ok : checkTreeNode 12 85 14 [1,3,13,5,6,10,12,8,0,7,2] [] [] t192224 = true := by
  decide +kernel
def t192223 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192223_ok : checkTreeNode 12 85 14 [1,3,0,5,6,10,12,8,0,7,2] [13] [] t192223 = true := by
  decide +kernel
def t192222 : CertTree := (.conflictDup 4 6 8 11)
theorem t192222_ok : checkTreeNode 12 85 14 [1,3,0,5,6,13,8,12,10,7,2] [] [] t192222 = true := by
  decide +kernel
def t192221 : CertTree := (.conflictDup 0 3 8 10)
theorem t192221_ok : checkTreeNode 12 85 14 [1,3,13,5,6,0,8,12,10,7,2] [] [] t192221 = true := by
  decide +kernel
def t192220 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192220_ok : checkTreeNode 12 85 14 [1,3,0,5,6,0,8,12,10,7,2] [13] [] t192220 = true := by
  decide +kernel
def t192219 : CertTree := (.conflictDup 3 6 7 9)
theorem t192219_ok : checkTreeNode 12 85 14 [1,3,0,5,6,12,8,13,10,7,2] [] [] t192219 = true := by
  decide +kernel
def t192218 : CertTree := (.conflictDup 0 3 8 10)
theorem t192218_ok : checkTreeNode 12 85 14 [1,3,13,5,6,12,8,0,10,7,2] [] [] t192218 = true := by
  decide +kernel
def t192217 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t192217_ok : checkTreeNode 12 85 14 [1,3,0,5,6,12,8,0,10,7,2] [13] [] t192217 = true := by
  decide +kernel
def t192216 : CertTree := (.conflictDup 5 7 8 11)
theorem t192216_ok : checkTreeNode 12 85 14 [1,3,0,5,6,13,8,10,12,7,2] [] [] t192216 = true := by
  decide +kernel
def t192215 : CertTree := (.conflictDup 1 4 8 11)
theorem t192215_ok : checkTreeNode 12 85 14 [1,3,13,5,6,0,8,10,12,7,2] [] [] t192215 = true := by
  decide +kernel
def t192214 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192214_ok : checkTreeNode 12 85 14 [1,3,0,5,6,0,8,10,12,7,2] [13] [] t192214 = true := by
  decide +kernel
def t192213 : CertTree := (.conflictDup 6 8 8 10)
theorem t192213_ok : checkTreeNode 12 85 14 [1,3,0,5,6,10,8,12,13,7,2] [] [] t192213 = true := by
  decide +kernel
def t192212 : CertTree := (.conflictDup 2 4 5 7)
theorem t192212_ok : checkTreeNode 12 85 14 [1,3,13,5,6,10,8,12,0,7,2] [] [] t192212 = true := by
  decide +kernel
def t192211 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192211_ok : checkTreeNode 12 85 14 [1,3,0,5,6,10,8,12,0,7,2] [13] [] t192211 = true := by
  decide +kernel
def t192210 : CertTree := (.conflictDup 6 8 8 11)
theorem t192210_ok : checkTreeNode 12 85 14 [1,3,0,5,6,8,12,10,13,7,2] [] [] t192210 = true := by
  decide +kernel
def t192209 : CertTree := (.conflictDup 0 4 6 8)
theorem t192209_ok : checkTreeNode 12 85 14 [1,3,13,5,6,8,12,10,0,7,2] [] [] t192209 = true := by
  decide +kernel
def t192208 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192208_ok : checkTreeNode 12 85 14 [1,3,0,5,6,8,12,10,0,7,2] [13] [] t192208 = true := by
  decide +kernel
def t192207 : CertTree := (.conflictDup 6 8 8 11)
theorem t192207_ok : checkTreeNode 12 85 14 [1,3,0,5,6,8,10,12,13,7,2] [] [] t192207 = true := by
  decide +kernel
def t192206 : CertTree := (.conflictDup 0 4 6 8)
theorem t192206_ok : checkTreeNode 12 85 14 [1,3,13,5,6,8,10,12,0,7,2] [] [] t192206 = true := by
  decide +kernel
def t192205 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192205_ok : checkTreeNode 12 85 14 [1,3,0,5,6,8,10,12,0,7,2] [13] [] t192205 = true := by
  decide +kernel
def t168441 : CertTree := (.conflictDup 3 5 8 10)
theorem t168441_ok : checkTreeNode 12 85 13 [1,3,0,5,12,6,7,11,9,8,2] [] [] t168441 = true := by
  decide +kernel
def t168440 : CertTree := (.conflictDup 2 4 8 10)
theorem t168440_ok : checkTreeNode 12 85 13 [1,3,12,5,0,6,7,11,9,8,2] [] [] t168440 = true := by
  decide +kernel
def t168439 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168439_ok : checkTreeNode 12 85 13 [1,3,0,5,0,6,7,11,9,8,2] [12] [] t168439 = true := by
  decide +kernel
def t168438 : CertTree := (.conflictDup 3 7 7 11)
theorem t168438_ok : checkTreeNode 12 85 13 [1,3,0,5,12,6,7,9,11,8,2] [] [] t168438 = true := by
  decide +kernel
def t168437 : CertTree := (.conflictDup 0 4 8 11)
theorem t168437_ok : checkTreeNode 12 85 13 [1,3,12,5,0,6,7,9,11,8,2] [] [] t168437 = true := by
  decide +kernel
def t168436 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168436_ok : checkTreeNode 12 85 13 [1,3,0,5,0,6,7,9,11,8,2] [12] [] t168436 = true := by
  decide +kernel
def t168435 : CertTree := (.conflictDup 6 8 8 10)
theorem t168435_ok : checkTreeNode 12 85 13 [1,3,0,5,9,6,7,12,11,8,2] [] [] t168435 = true := by
  decide +kernel
def t168434 : CertTree := (.conflictDup 0 4 8 11)
theorem t168434_ok : checkTreeNode 12 85 13 [1,3,12,5,9,6,7,0,11,8,2] [] [] t168434 = true := by
  decide +kernel
def t168433 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t168433_ok : checkTreeNode 12 85 13 [1,3,0,5,9,6,7,0,11,8,2] [12] [] t168433 = true := by
  decide +kernel
def t168432 : CertTree := (.conflictDup 4 7 8 11)
theorem t168432_ok : checkTreeNode 12 85 13 [1,3,0,5,9,6,7,11,12,8,2] [] [] t168432 = true := by
  decide +kernel
def t168431 : CertTree := (.conflictDup 1 3 4 6)
theorem t168431_ok : checkTreeNode 12 85 13 [1,3,12,5,9,6,7,11,0,8,2] [] [] t168431 = true := by
  decide +kernel
def t168430 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168430_ok : checkTreeNode 12 85 13 [1,3,0,5,9,6,7,11,0,8,2] [12] [] t168430 = true := by
  decide +kernel
def t168429 : CertTree := (.conflictDup 6 8 8 11)
theorem t168429_ok : checkTreeNode 12 85 13 [1,3,0,5,10,6,7,12,8,9,2] [] [] t168429 = true := by
  decide +kernel
def t168428 : CertTree := (.conflictDup 2 4 8 10)
theorem t168428_ok : checkTreeNode 12 85 13 [1,3,12,5,10,6,7,0,8,9,2] [] [] t168428 = true := by
  decide +kernel
def t168427 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t168427_ok : checkTreeNode 12 85 13 [1,3,0,5,10,6,7,0,8,9,2] [12] [] t168427 = true := by
  decide +kernel
def t168426 : CertTree := (.advance 4 6 t192252)
theorem t168426_ok : checkTreeNode 12 85 13 [1,3,0,5,7,6,0,11,9,8,2] [] [] t168426 = true := by
  dsimp only [t168426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192252_ok]
  decide +kernel
def t168425 : CertTree := (.advance 4 6 t192251)
theorem t168425_ok : checkTreeNode 12 85 13 [1,3,0,5,7,6,0,9,11,8,2] [] [] t168425 = true := by
  dsimp only [t168425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192251_ok]
  decide +kernel
def t168424 : CertTree := (.advance 4 6 t192250)
theorem t168424_ok : checkTreeNode 12 85 13 [1,3,0,5,7,6,11,9,0,8,2] [] [] t168424 = true := by
  dsimp only [t168424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192250_ok]
  decide +kernel
def t168423 : CertTree := (.advance 4 6 t192249)
theorem t168423_ok : checkTreeNode 12 85 13 [1,3,0,5,7,6,9,0,11,8,2] [] [] t168423 = true := by
  dsimp only [t168423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192249_ok]
  decide +kernel
def t168422 : CertTree := (.advance 4 6 t192248)
theorem t168422_ok : checkTreeNode 12 85 13 [1,3,0,5,7,6,9,11,0,8,2] [] [] t168422 = true := by
  dsimp only [t168422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192248_ok]
  decide +kernel
def t168421 : CertTree := (.advance 4 6 t192247)
theorem t168421_ok : checkTreeNode 12 85 13 [1,3,0,5,7,6,10,0,8,9,2] [] [] t168421 = true := by
  dsimp only [t168421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192247_ok]
  decide +kernel
def t168420 : CertTree := (.branch false t192244 [(2,t192245),(5,t192246)])
theorem t168420_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,12,10,8,7,2] [] [] t168420 = true := by
  dsimp only [t168420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192244_ok,t192245_ok,t192246_ok]
  decide +kernel
def t168419 : CertTree := (.conflictDup 4 6 7 9)
theorem t168419_ok : checkTreeNode 12 85 13 [1,3,0,5,6,12,0,10,8,7,2] [] [] t168419 = true := by
  decide +kernel
def t168418 : CertTree := (.conflictDup 2 4 8 11)
theorem t168418_ok : checkTreeNode 12 85 13 [1,3,12,5,6,0,0,10,8,7,2] [] [] t168418 = true := by
  decide +kernel
def t168417 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t168417_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,0,10,8,7,2] [12] [] t168417 = true := by
  decide +kernel
def t168416 : CertTree := (.branch false t192241 [(2,t192242),(5,t192243)])
theorem t168416_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,10,12,8,7,2] [] [] t168416 = true := by
  dsimp only [t168416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192241_ok,t192242_ok,t192243_ok]
  decide +kernel
def t168415 : CertTree := (.branch false t192238 [(2,t192239),(7,t192240)])
theorem t168415_ok : checkTreeNode 12 85 13 [1,3,0,5,6,12,10,0,8,7,2] [] [] t168415 = true := by
  dsimp only [t168415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192238_ok,t192239_ok,t192240_ok]
  decide +kernel
def t168414 : CertTree := (.conflictDup 2 4 8 11)
theorem t168414_ok : checkTreeNode 12 85 13 [1,3,12,5,6,0,10,0,8,7,2] [] [] t168414 = true := by
  decide +kernel
def t168413 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t168413_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,10,0,8,7,2] [12] [] t168413 = true := by
  decide +kernel
def t168412 : CertTree := (.branch false t192235 [(2,t192236),(6,t192237)])
theorem t168412_ok : checkTreeNode 12 85 13 [1,3,0,5,6,10,0,12,8,7,2] [] [] t168412 = true := by
  dsimp only [t168412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192235_ok,t192236_ok,t192237_ok]
  decide +kernel
def t168411 : CertTree := (.branch false t192232 [(2,t192233),(7,t192234)])
theorem t168411_ok : checkTreeNode 12 85 13 [1,3,0,5,6,10,12,0,8,7,2] [] [] t168411 = true := by
  dsimp only [t168411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192232_ok,t192233_ok,t192234_ok]
  decide +kernel
def t168410 : CertTree := (.conflictDup 2 4 8 11)
theorem t168410_ok : checkTreeNode 12 85 13 [1,3,12,5,6,10,0,0,8,7,2] [] [] t168410 = true := by
  decide +kernel
def t168409 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t168409_ok : checkTreeNode 12 85 13 [1,3,0,5,6,10,0,0,8,7,2] [12] [] t168409 = true := by
  decide +kernel
def t168408 : CertTree := (.branch false t192229 [(2,t192230),(5,t192231)])
theorem t168408_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,12,8,10,7,2] [] [] t168408 = true := by
  dsimp only [t168408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192229_ok,t192230_ok,t192231_ok]
  decide +kernel
def t168407 : CertTree := (.conflictDup 4 6 7 9)
theorem t168407_ok : checkTreeNode 12 85 13 [1,3,0,5,6,12,0,8,10,7,2] [] [] t168407 = true := by
  decide +kernel
def t168406 : CertTree := (.conflictDup 2 4 8 10)
theorem t168406_ok : checkTreeNode 12 85 13 [1,3,12,5,6,0,0,8,10,7,2] [] [] t168406 = true := by
  decide +kernel
def t168405 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t168405_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,0,8,10,7,2] [12] [] t168405 = true := by
  decide +kernel
def t168404 : CertTree := (.branch false t192226 [(2,t192227),(5,t192228)])
theorem t168404_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,10,8,12,7,2] [] [] t168404 = true := by
  dsimp only [t168404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192226_ok,t192227_ok,t192228_ok]
  decide +kernel
def t168403 : CertTree := (.conflictDup 4 6 6 8)
theorem t168403_ok : checkTreeNode 12 85 13 [1,3,0,5,6,12,10,8,0,7,2] [] [] t168403 = true := by
  decide +kernel
def t168402 : CertTree := (.dual 20 [(1,p 0xb96940a49c89062873103186),(1,p 0x5cb4a04a4e4473143188),(1,p 0x2e52503c73143188)] [])
theorem t168402_ok : checkTreeNode 12 85 13 [1,3,12,5,6,0,10,8,0,7,2] [] [] t168402 = true := by
  decide +kernel
def t168401 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t168401_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,10,8,0,7,2] [12] [] t168401 = true := by
  decide +kernel
def t168400 : CertTree := (.conflictDup 3 6 8 11)
theorem t168400_ok : checkTreeNode 12 85 13 [1,3,0,5,6,10,0,8,12,7,2] [] [] t168400 = true := by
  decide +kernel
def t168399 : CertTree := (.branch false t192223 [(2,t192224),(8,t192225)])
theorem t168399_ok : checkTreeNode 12 85 13 [1,3,0,5,6,10,12,8,0,7,2] [] [] t168399 = true := by
  dsimp only [t168399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192223_ok,t192224_ok,t192225_ok]
  decide +kernel
def t168398 : CertTree := (.conflictDup 0 3 4 6)
theorem t168398_ok : checkTreeNode 12 85 13 [1,3,12,5,6,10,0,8,0,7,2] [] [] t168398 = true := by
  decide +kernel
def t168397 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t168397_ok : checkTreeNode 12 85 13 [1,3,0,5,6,10,0,8,0,7,2] [12] [] t168397 = true := by
  decide +kernel
def t168396 : CertTree := (.branch false t192220 [(2,t192221),(5,t192222)])
theorem t168396_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,8,12,10,7,2] [] [] t168396 = true := by
  dsimp only [t168396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192220_ok,t192221_ok,t192222_ok]
  decide +kernel
def t168395 : CertTree := (.branch false t192217 [(2,t192218),(7,t192219)])
theorem t168395_ok : checkTreeNode 12 85 13 [1,3,0,5,6,12,8,0,10,7,2] [] [] t168395 = true := by
  dsimp only [t168395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192217_ok,t192218_ok,t192219_ok]
  decide +kernel
def t168394 : CertTree := (.conflictDup 2 4 8 10)
theorem t168394_ok : checkTreeNode 12 85 13 [1,3,12,5,6,0,8,0,10,7,2] [] [] t168394 = true := by
  decide +kernel
def t168393 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t168393_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,8,0,10,7,2] [12] [] t168393 = true := by
  decide +kernel
def t168392 : CertTree := (.branch false t192214 [(2,t192215),(5,t192216)])
theorem t168392_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,8,10,12,7,2] [] [] t168392 = true := by
  dsimp only [t168392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192214_ok,t192215_ok,t192216_ok]
  decide +kernel
def t168391 : CertTree := (.conflictDup 4 6 6 8)
theorem t168391_ok : checkTreeNode 12 85 13 [1,3,0,5,6,12,8,10,0,7,2] [] [] t168391 = true := by
  decide +kernel
def t168390 : CertTree := (.dual 20 [(1,p 0xb96940a49c89062873103186),(1,p 0x5cb4a04a4e4473143188),(1,p 0x2e52503c73143188)] [])
theorem t168390_ok : checkTreeNode 12 85 13 [1,3,12,5,6,0,8,10,0,7,2] [] [] t168390 = true := by
  decide +kernel
def t168389 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t168389_ok : checkTreeNode 12 85 13 [1,3,0,5,6,0,8,10,0,7,2] [12] [] t168389 = true := by
  decide +kernel
def t168388 : CertTree := (.conflictDup 3 6 8 11)
theorem t168388_ok : checkTreeNode 12 85 13 [1,3,0,5,6,10,8,0,12,7,2] [] [] t168388 = true := by
  decide +kernel
def t168387 : CertTree := (.branch false t192211 [(2,t192212),(8,t192213)])
theorem t168387_ok : checkTreeNode 12 85 13 [1,3,0,5,6,10,8,12,0,7,2] [] [] t168387 = true := by
  dsimp only [t168387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192211_ok,t192212_ok,t192213_ok]
  decide +kernel
def t168386 : CertTree := (.conflictDup 0 3 4 6)
theorem t168386_ok : checkTreeNode 12 85 13 [1,3,12,5,6,10,8,0,0,7,2] [] [] t168386 = true := by
  decide +kernel
def t168385 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t168385_ok : checkTreeNode 12 85 13 [1,3,0,5,6,10,8,0,0,7,2] [12] [] t168385 = true := by
  decide +kernel
def t168384 : CertTree := (.conflictDup 3 6 8 10)
theorem t168384_ok : checkTreeNode 12 85 13 [1,3,0,5,6,8,0,10,12,7,2] [] [] t168384 = true := by
  decide +kernel
def t168383 : CertTree := (.branch false t192208 [(2,t192209),(8,t192210)])
theorem t168383_ok : checkTreeNode 12 85 13 [1,3,0,5,6,8,12,10,0,7,2] [] [] t168383 = true := by
  dsimp only [t168383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192208_ok,t192209_ok,t192210_ok]
  decide +kernel
def t168382 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168382_ok : checkTreeNode 12 85 13 [1,3,12,5,6,8,0,10,0,7,2] [] [] t168382 = true := by
  decide +kernel
def t168381 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t168381_ok : checkTreeNode 12 85 13 [1,3,0,5,6,8,0,10,0,7,2] [12] [] t168381 = true := by
  decide +kernel
def t168380 : CertTree := (.conflictDup 3 6 8 10)
theorem t168380_ok : checkTreeNode 12 85 13 [1,3,0,5,6,8,10,0,12,7,2] [] [] t168380 = true := by
  decide +kernel
def t168379 : CertTree := (.branch false t192205 [(2,t192206),(8,t192207)])
theorem t168379_ok : checkTreeNode 12 85 13 [1,3,0,5,6,8,10,12,0,7,2] [] [] t168379 = true := by
  dsimp only [t168379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192205_ok,t192206_ok,t192207_ok]
  decide +kernel
def t168378 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t168378_ok : checkTreeNode 12 85 13 [1,3,12,5,6,8,10,0,0,7,2] [] [] t168378 = true := by
  decide +kernel
def t168377 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t168377_ok : checkTreeNode 12 85 13 [1,3,0,5,6,8,10,0,0,7,2] [12] [] t168377 = true := by
  decide +kernel
def t132920 : CertTree := (.branch false t168439 [(2,t168440),(4,t168441)])
theorem t132920_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,7,11,9,8,2] [] [] t132920 = true := by
  dsimp only [t132920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168439_ok,t168440_ok,t168441_ok]
  decide +kernel
def t132919 : CertTree := (.conflictDup 4 6 8 10)
theorem t132919_ok : checkTreeNode 12 85 12 [1,3,0,5,11,6,7,0,9,8,2] [] [] t132919 = true := by
  decide +kernel
def t132918 : CertTree := (.conflictDup 1 4 8 11)
theorem t132918_ok : checkTreeNode 12 85 12 [1,3,11,5,0,6,7,0,9,8,2] [] [] t132918 = true := by
  decide +kernel
def t132917 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t132917_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,7,0,9,8,2] [11] [] t132917 = true := by
  decide +kernel
def t132916 : CertTree := (.branch false t168436 [(2,t168437),(4,t168438)])
theorem t132916_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,7,9,11,8,2] [] [] t132916 = true := by
  dsimp only [t132916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168436_ok,t168437_ok,t168438_ok]
  decide +kernel
def t132915 : CertTree := (.conflictDup 3 5 6 8)
theorem t132915_ok : checkTreeNode 12 85 12 [1,3,0,5,11,6,7,9,0,8,2] [] [] t132915 = true := by
  decide +kernel
def t132914 : CertTree := (.conflictDup 2 4 6 8)
theorem t132914_ok : checkTreeNode 12 85 12 [1,3,11,5,0,6,7,9,0,8,2] [] [] t132914 = true := by
  decide +kernel
def t132913 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t132913_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,7,9,0,8,2] [11] [] t132913 = true := by
  decide +kernel
def t132912 : CertTree := (.branch false t168433 [(2,t168434),(7,t168435)])
theorem t132912_ok : checkTreeNode 12 85 12 [1,3,0,5,9,6,7,0,11,8,2] [] [] t132912 = true := by
  dsimp only [t132912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168433_ok,t168434_ok,t168435_ok]
  decide +kernel
def t132911 : CertTree := (.branch false t168430 [(2,t168431),(8,t168432)])
theorem t132911_ok : checkTreeNode 12 85 12 [1,3,0,5,9,6,7,11,0,8,2] [] [] t132911 = true := by
  dsimp only [t132911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168430_ok,t168431_ok,t168432_ok]
  decide +kernel
def t132910 : CertTree := (.conflictDup 0 3 4 6)
theorem t132910_ok : checkTreeNode 12 85 12 [1,3,11,5,9,6,7,0,0,8,2] [] [] t132910 = true := by
  decide +kernel
def t132909 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t132909_ok : checkTreeNode 12 85 12 [1,3,0,5,9,6,7,0,0,8,2] [11] [] t132909 = true := by
  decide +kernel
def t132908 : CertTree := (.branch false t168427 [(2,t168428),(7,t168429)])
theorem t132908_ok : checkTreeNode 12 85 12 [1,3,0,5,10,6,7,0,8,9,2] [] [] t132908 = true := by
  dsimp only [t132908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168427_ok,t168428_ok,t168429_ok]
  decide +kernel
def t132907 : CertTree := (.conflictDup 3 7 7 11)
theorem t132907_ok : checkTreeNode 12 85 12 [1,3,0,5,11,6,7,9,8,10,2] [] [] t132907 = true := by
  decide +kernel
def t132906 : CertTree := (.conflictDup 0 4 8 11)
theorem t132906_ok : checkTreeNode 12 85 12 [1,3,11,5,0,6,7,9,8,10,2] [] [] t132906 = true := by
  decide +kernel
def t132905 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132905_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,7,9,8,10,2] [11] [] t132905 = true := by
  decide +kernel
def t132904 : CertTree := (.advance 3 5 t168426)
theorem t132904_ok : checkTreeNode 12 85 12 [1,3,0,5,7,6,0,11,9,8,2] [] [] t132904 = true := by
  dsimp only [t132904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168426_ok]
  decide +kernel
def t132903 : CertTree := (.conflictDup 5 7 8 10)
theorem t132903_ok : checkTreeNode 12 85 12 [1,3,0,5,7,6,11,0,9,8,2] [] [] t132903 = true := by
  decide +kernel
def t132902 : CertTree := (.conflictDup 1 4 8 11)
theorem t132902_ok : checkTreeNode 12 85 12 [1,3,11,5,7,6,0,0,9,8,2] [] [] t132902 = true := by
  decide +kernel
def t132901 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t132901_ok : checkTreeNode 12 85 12 [1,3,0,5,7,6,0,0,9,8,2] [11] [] t132901 = true := by
  decide +kernel
def t132900 : CertTree := (.advance 3 5 t168425)
theorem t132900_ok : checkTreeNode 12 85 12 [1,3,0,5,7,6,0,9,11,8,2] [] [] t132900 = true := by
  dsimp only [t132900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168425_ok]
  decide +kernel
def t132899 : CertTree := (.advance 3 5 t168424)
theorem t132899_ok : checkTreeNode 12 85 12 [1,3,0,5,7,6,11,9,0,8,2] [] [] t132899 = true := by
  dsimp only [t132899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168424_ok]
  decide +kernel
def t132898 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t132898_ok : checkTreeNode 12 85 12 [1,3,11,5,7,6,0,9,0,8,2] [] [] t132898 = true := by
  decide +kernel
def t132897 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132897_ok : checkTreeNode 12 85 12 [1,3,0,5,7,6,0,9,0,8,2] [11] [] t132897 = true := by
  decide +kernel
def t132896 : CertTree := (.advance 3 5 t168423)
theorem t132896_ok : checkTreeNode 12 85 12 [1,3,0,5,7,6,9,0,11,8,2] [] [] t132896 = true := by
  dsimp only [t132896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168423_ok]
  decide +kernel
def t132895 : CertTree := (.advance 3 5 t168422)
theorem t132895_ok : checkTreeNode 12 85 12 [1,3,0,5,7,6,9,11,0,8,2] [] [] t132895 = true := by
  dsimp only [t132895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168422_ok]
  decide +kernel
def t132894 : CertTree := (.conflictDup 0 3 5 7)
theorem t132894_ok : checkTreeNode 12 85 12 [1,3,11,5,7,6,9,0,0,8,2] [] [] t132894 = true := by
  decide +kernel
def t132893 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t132893_ok : checkTreeNode 12 85 12 [1,3,0,5,7,6,9,0,0,8,2] [11] [] t132893 = true := by
  decide +kernel
def t132892 : CertTree := (.advance 3 5 t168421)
theorem t132892_ok : checkTreeNode 12 85 12 [1,3,0,5,7,6,10,0,8,9,2] [] [] t132892 = true := by
  dsimp only [t132892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168421_ok]
  decide +kernel
def t132891 : CertTree := (.branch false t168417 [(2,t168418),(5,t168419),(6,t168420)])
theorem t132891_ok : checkTreeNode 12 85 12 [1,3,0,5,6,0,0,10,8,7,2] [] [] t132891 = true := by
  dsimp only [t132891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168417_ok,t168418_ok,t168419_ok,t168420_ok]
  decide +kernel
def t132890 : CertTree := (.branch false t168413 [(2,t168414),(5,t168415),(7,t168416)])
theorem t132890_ok : checkTreeNode 12 85 12 [1,3,0,5,6,0,10,0,8,7,2] [] [] t132890 = true := by
  dsimp only [t132890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168413_ok,t168414_ok,t168415_ok,t168416_ok]
  decide +kernel
def t132889 : CertTree := (.branch false t168409 [(2,t168410),(6,t168411),(7,t168412)])
theorem t132889_ok : checkTreeNode 12 85 12 [1,3,0,5,6,10,0,0,8,7,2] [] [] t132889 = true := by
  dsimp only [t132889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168409_ok,t168410_ok,t168411_ok,t168412_ok]
  decide +kernel
def t132888 : CertTree := (.branch false t168405 [(2,t168406),(5,t168407),(6,t168408)])
theorem t132888_ok : checkTreeNode 12 85 12 [1,3,0,5,6,0,0,8,10,7,2] [] [] t132888 = true := by
  dsimp only [t132888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168405_ok,t168406_ok,t168407_ok,t168408_ok]
  decide +kernel
def t132887 : CertTree := (.branch false t168401 [(2,t168402),(5,t168403),(8,t168404)])
theorem t132887_ok : checkTreeNode 12 85 12 [1,3,0,5,6,0,10,8,0,7,2] [] [] t132887 = true := by
  dsimp only [t132887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168401_ok,t168402_ok,t168403_ok,t168404_ok]
  decide +kernel
def t132886 : CertTree := (.branch false t168397 [(2,t168398),(6,t168399),(8,t168400)])
theorem t132886_ok : checkTreeNode 12 85 12 [1,3,0,5,6,10,0,8,0,7,2] [] [] t132886 = true := by
  dsimp only [t132886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168397_ok,t168398_ok,t168399_ok,t168400_ok]
  decide +kernel
def t132885 : CertTree := (.branch false t168393 [(2,t168394),(5,t168395),(7,t168396)])
theorem t132885_ok : checkTreeNode 12 85 12 [1,3,0,5,6,0,8,0,10,7,2] [] [] t132885 = true := by
  dsimp only [t132885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168393_ok,t168394_ok,t168395_ok,t168396_ok]
  decide +kernel
def t132884 : CertTree := (.branch false t168389 [(2,t168390),(5,t168391),(8,t168392)])
theorem t132884_ok : checkTreeNode 12 85 12 [1,3,0,5,6,0,8,10,0,7,2] [] [] t132884 = true := by
  dsimp only [t132884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168389_ok,t168390_ok,t168391_ok,t168392_ok]
  decide +kernel
def t132883 : CertTree := (.branch false t168385 [(2,t168386),(7,t168387),(8,t168388)])
theorem t132883_ok : checkTreeNode 12 85 12 [1,3,0,5,6,10,8,0,0,7,2] [] [] t132883 = true := by
  dsimp only [t132883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168385_ok,t168386_ok,t168387_ok,t168388_ok]
  decide +kernel
def t132882 : CertTree := (.branch false t168381 [(2,t168382),(6,t168383),(8,t168384)])
theorem t132882_ok : checkTreeNode 12 85 12 [1,3,0,5,6,8,0,10,0,7,2] [] [] t132882 = true := by
  dsimp only [t132882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168381_ok,t168382_ok,t168383_ok,t168384_ok]
  decide +kernel
def t132881 : CertTree := (.branch false t168377 [(2,t168378),(7,t168379),(8,t168380)])
theorem t132881_ok : checkTreeNode 12 85 12 [1,3,0,5,6,8,10,0,0,7,2] [] [] t132881 = true := by
  dsimp only [t132881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168377_ok,t168378_ok,t168379_ok,t168380_ok]
  decide +kernel
def t94440 : CertTree := (.branch false t132917 [(2,t132918),(4,t132919),(7,t132920)])
theorem t94440_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,7,0,9,8,2] [] [] t94440 = true := by
  dsimp only [t94440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132917_ok,t132918_ok,t132919_ok,t132920_ok]
  decide +kernel
def t94439 : CertTree := (.branch false t132913 [(2,t132914),(4,t132915),(8,t132916)])
theorem t94439_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,7,9,0,8,2] [] [] t94439 = true := by
  dsimp only [t94439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132913_ok,t132914_ok,t132915_ok,t132916_ok]
  decide +kernel
def t94438 : CertTree := (.branch false t132909 [(2,t132910),(7,t132911),(8,t132912)])
theorem t94438_ok : checkTreeNode 12 85 11 [1,3,0,5,9,6,7,0,0,8,2] [] [] t94438 = true := by
  dsimp only [t94438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132909_ok,t132910_ok,t132911_ok,t132912_ok]
  decide +kernel
def t94437 : CertTree := (.conflictDup 6 8 8 10)
theorem t94437_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,7,10,8,9,2] [] [] t94437 = true := by
  decide +kernel
def t94436 : CertTree := (.advance 9 11 t132908)
theorem t94436_ok : checkTreeNode 12 85 11 [1,3,0,5,10,6,7,0,8,9,2] [] [] t94436 = true := by
  dsimp only [t94436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132908_ok]
  decide +kernel
def t94435 : CertTree := (.conflictDup 0 4 8 11)
theorem t94435_ok : checkTreeNode 12 85 11 [1,3,10,5,0,6,7,0,8,9,2] [] [] t94435 = true := by
  decide +kernel
def t94434 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t94434_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,7,0,8,9,2] [10] [] t94434 = true := by
  decide +kernel
def t94433 : CertTree := (.branch false t132905 [(2,t132906),(4,t132907)])
theorem t94433_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,7,9,8,10,2] [] [] t94433 = true := by
  dsimp only [t94433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132905_ok,t132906_ok,t132907_ok]
  decide +kernel
def t94432 : CertTree := (.conflictDup 4 6 6 8)
theorem t94432_ok : checkTreeNode 12 85 11 [1,3,0,5,10,6,7,9,8,0,2] [] [] t94432 = true := by
  decide +kernel
def t94431 : CertTree := (.conflictDup 1 3 5 7)
theorem t94431_ok : checkTreeNode 12 85 11 [1,3,10,5,0,6,7,9,8,0,2] [] [] t94431 = true := by
  decide +kernel
def t94430 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t94430_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,7,9,8,0,2] [10] [] t94430 = true := by
  decide +kernel
def t94429 : CertTree := (.conflictDup 3 6 8 11)
theorem t94429_ok : checkTreeNode 12 85 11 [1,3,0,5,9,6,7,0,8,10,2] [] [] t94429 = true := by
  decide +kernel
def t94428 : CertTree := (.dual 12 [(1,p 0x172d4916a40b51c5a8c34618830c2)] [])
theorem t94428_ok : checkTreeNode 12 85 11 [1,3,0,5,9,6,7,10,8,0,2] [] [] t94428 = true := by
  decide +kernel
def t94427 : CertTree := (.conflictDup 1 3 5 7)
theorem t94427_ok : checkTreeNode 12 85 11 [1,3,10,5,9,6,7,0,8,0,2] [] [] t94427 = true := by
  decide +kernel
def t94426 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94426_ok : checkTreeNode 12 85 11 [1,3,0,5,9,6,7,0,8,0,2] [10] [] t94426 = true := by
  decide +kernel
def t94425 : CertTree := (.conflictDup 5 8 8 11)
theorem t94425_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,7,8,10,9,2] [] [] t94425 = true := by
  decide +kernel
def t94424 : CertTree := (.conflictDup 3 5 6 8)
theorem t94424_ok : checkTreeNode 12 85 11 [1,3,0,5,10,6,7,8,0,9,2] [] [] t94424 = true := by
  decide +kernel
def t94423 : CertTree := (.conflictDup 2 4 6 8)
theorem t94423_ok : checkTreeNode 12 85 11 [1,3,10,5,0,6,7,8,0,9,2] [] [] t94423 = true := by
  decide +kernel
def t94422 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t94422_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,7,8,0,9,2] [10] [] t94422 = true := by
  decide +kernel
def t94421 : CertTree := (.conflictDup 5 8 8 11)
theorem t94421_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,7,8,9,10,2] [] [] t94421 = true := by
  decide +kernel
def t94420 : CertTree := (.conflictDup 3 5 6 8)
theorem t94420_ok : checkTreeNode 12 85 11 [1,3,0,5,10,6,7,8,9,0,2] [] [] t94420 = true := by
  decide +kernel
def t94419 : CertTree := (.conflictDup 2 4 6 8)
theorem t94419_ok : checkTreeNode 12 85 11 [1,3,10,5,0,6,7,8,9,0,2] [] [] t94419 = true := by
  decide +kernel
def t94418 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t94418_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,7,8,9,0,2] [10] [] t94418 = true := by
  decide +kernel
def t94417 : CertTree := (.branch false t132901 [(2,t132902),(6,t132903),(7,t132904)])
theorem t94417_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,0,0,9,8,2] [] [] t94417 = true := by
  dsimp only [t94417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132901_ok,t132902_ok,t132903_ok,t132904_ok]
  decide +kernel
def t94416 : CertTree := (.branch false t132897 [(2,t132898),(6,t132899),(8,t132900)])
theorem t94416_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,0,9,0,8,2] [] [] t94416 = true := by
  dsimp only [t94416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132897_ok,t132898_ok,t132899_ok,t132900_ok]
  decide +kernel
def t94415 : CertTree := (.branch false t132893 [(2,t132894),(7,t132895),(8,t132896)])
theorem t94415_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,9,0,0,8,2] [] [] t94415 = true := by
  dsimp only [t94415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132893_ok,t132894_ok,t132895_ok,t132896_ok]
  decide +kernel
def t94414 : CertTree := (.conflictDup 3 6 7 9)
theorem t94414_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,0,10,8,9,2] [] [] t94414 = true := by
  decide +kernel
def t94413 : CertTree := (.advance 9 11 t132892)
theorem t94413_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,10,0,8,9,2] [] [] t94413 = true := by
  dsimp only [t94413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132892_ok]
  decide +kernel
def t94412 : CertTree := (.conflictDup 0 4 8 11)
theorem t94412_ok : checkTreeNode 12 85 11 [1,3,10,5,7,6,0,0,8,9,2] [] [] t94412 = true := by
  decide +kernel
def t94411 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t94411_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,0,0,8,9,2] [10] [] t94411 = true := by
  decide +kernel
def t94410 : CertTree := (.conflictDup 3 5 9 11)
theorem t94410_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,0,9,8,10,2] [] [] t94410 = true := by
  decide +kernel
def t94409 : CertTree := (.dual 9998 [(833,p 0x172d4916a40b51c5a8c34618830c2),(834,p 0x5a94)] [])
theorem t94409_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,10,9,8,0,2] [] [] t94409 = true := by
  decide +kernel
def t94408 : CertTree := (.conflictDup 1 3 4 6)
theorem t94408_ok : checkTreeNode 12 85 11 [1,3,10,5,7,6,0,9,8,0,2] [] [] t94408 = true := by
  decide +kernel
def t94407 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t94407_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,0,9,8,0,2] [10] [] t94407 = true := by
  decide +kernel
def t94406 : CertTree := (.conflictDup 3 5 9 11)
theorem t94406_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,9,0,8,10,2] [] [] t94406 = true := by
  decide +kernel
def t94405 : CertTree := (.conflictDup 3 6 7 9)
theorem t94405_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,9,10,8,0,2] [] [] t94405 = true := by
  decide +kernel
def t94404 : CertTree := (.conflictDup 2 4 5 7)
theorem t94404_ok : checkTreeNode 12 85 11 [1,3,10,5,7,6,9,0,8,0,2] [] [] t94404 = true := by
  decide +kernel
def t94403 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94403_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,9,0,8,0,2] [10] [] t94403 = true := by
  decide +kernel
def t94402 : CertTree := (.conflictDup 3 6 7 9)
theorem t94402_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,0,8,10,9,2] [] [] t94402 = true := by
  decide +kernel
def t94401 : CertTree := (.conflictDup 3 6 6 8)
theorem t94401_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,10,8,0,9,2] [] [] t94401 = true := by
  decide +kernel
def t94400 : CertTree := (.conflictDup 1 3 4 6)
theorem t94400_ok : checkTreeNode 12 85 11 [1,3,10,5,7,6,0,8,0,9,2] [] [] t94400 = true := by
  decide +kernel
def t94399 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t94399_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,0,8,0,9,2] [10] [] t94399 = true := by
  decide +kernel
def t94398 : CertTree := (.conflictDup 3 5 9 11)
theorem t94398_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,0,8,9,10,2] [] [] t94398 = true := by
  decide +kernel
def t94397 : CertTree := (.conflictDup 3 6 6 8)
theorem t94397_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,10,8,9,0,2] [] [] t94397 = true := by
  decide +kernel
def t94396 : CertTree := (.conflictDup 1 3 4 6)
theorem t94396_ok : checkTreeNode 12 85 11 [1,3,10,5,7,6,0,8,9,0,2] [] [] t94396 = true := by
  decide +kernel
def t94395 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t94395_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,0,8,9,0,2] [10] [] t94395 = true := by
  decide +kernel
def t94394 : CertTree := (.conflictDup 4 7 8 11)
theorem t94394_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,8,0,10,9,2] [] [] t94394 = true := by
  decide +kernel
def t94393 : CertTree := (.conflictDup 3 6 6 8)
theorem t94393_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,8,10,0,9,2] [] [] t94393 = true := by
  decide +kernel
def t94392 : CertTree := (.conflictDup 0 3 5 7)
theorem t94392_ok : checkTreeNode 12 85 11 [1,3,10,5,7,6,8,0,0,9,2] [] [] t94392 = true := by
  decide +kernel
def t94391 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t94391_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,8,0,0,9,2] [10] [] t94391 = true := by
  decide +kernel
def t94390 : CertTree := (.conflictDup 3 5 9 11)
theorem t94390_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,8,0,9,10,2] [] [] t94390 = true := by
  decide +kernel
def t94389 : CertTree := (.conflictDup 3 6 6 8)
theorem t94389_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,8,10,9,0,2] [] [] t94389 = true := by
  decide +kernel
def t94388 : CertTree := (.conflictDup 0 3 5 7)
theorem t94388_ok : checkTreeNode 12 85 11 [1,3,10,5,7,6,8,0,9,0,2] [] [] t94388 = true := by
  decide +kernel
def t94387 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94387_ok : checkTreeNode 12 85 11 [1,3,0,5,7,6,8,0,9,0,2] [10] [] t94387 = true := by
  decide +kernel
def t94386 : CertTree := (.advance 3 5 t132891)
theorem t94386_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,0,10,8,7,2] [] [] t94386 = true := by
  dsimp only [t94386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132891_ok]
  decide +kernel
def t94385 : CertTree := (.advance 3 5 t132890)
theorem t94385_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,10,0,8,7,2] [] [] t94385 = true := by
  dsimp only [t94385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132890_ok]
  decide +kernel
def t94384 : CertTree := (.advance 3 5 t132889)
theorem t94384_ok : checkTreeNode 12 85 11 [1,3,0,5,6,10,0,0,8,7,2] [] [] t94384 = true := by
  dsimp only [t94384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132889_ok]
  decide +kernel
def t94383 : CertTree := (.conflictDup 2 4 8 10)
theorem t94383_ok : checkTreeNode 12 85 11 [1,3,10,5,6,0,0,0,8,7,2] [] [] t94383 = true := by
  decide +kernel
def t94382 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t94382_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,0,0,8,7,2] [10] [] t94382 = true := by
  decide +kernel
def t94381 : CertTree := (.advance 3 5 t132888)
theorem t94381_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,0,8,10,7,2] [] [] t94381 = true := by
  dsimp only [t94381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132888_ok]
  decide +kernel
def t94380 : CertTree := (.advance 3 5 t132887)
theorem t94380_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,10,8,0,7,2] [] [] t94380 = true := by
  dsimp only [t94380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132887_ok]
  decide +kernel
def t94379 : CertTree := (.advance 3 5 t132886)
theorem t94379_ok : checkTreeNode 12 85 11 [1,3,0,5,6,10,0,8,0,7,2] [] [] t94379 = true := by
  dsimp only [t94379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132886_ok]
  decide +kernel
def t94378 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t94378_ok : checkTreeNode 12 85 11 [1,3,10,5,6,0,0,8,0,7,2] [] [] t94378 = true := by
  decide +kernel
def t94377 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t94377_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,0,8,0,7,2] [10] [] t94377 = true := by
  decide +kernel
def t94376 : CertTree := (.advance 3 5 t132885)
theorem t94376_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,8,0,10,7,2] [] [] t94376 = true := by
  dsimp only [t94376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132885_ok]
  decide +kernel
def t94375 : CertTree := (.advance 3 5 t132884)
theorem t94375_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,8,10,0,7,2] [] [] t94375 = true := by
  dsimp only [t94375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132884_ok]
  decide +kernel
def t94374 : CertTree := (.advance 3 5 t132883)
theorem t94374_ok : checkTreeNode 12 85 11 [1,3,0,5,6,10,8,0,0,7,2] [] [] t94374 = true := by
  dsimp only [t94374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132883_ok]
  decide +kernel
def t94373 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t94373_ok : checkTreeNode 12 85 11 [1,3,10,5,6,0,8,0,0,7,2] [] [] t94373 = true := by
  decide +kernel
def t94372 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t94372_ok : checkTreeNode 12 85 11 [1,3,0,5,6,0,8,0,0,7,2] [10] [] t94372 = true := by
  decide +kernel
def t94371 : CertTree := (.conflictDup 3 6 8 11)
theorem t94371_ok : checkTreeNode 12 85 11 [1,3,0,5,6,8,0,0,10,7,2] [] [] t94371 = true := by
  decide +kernel
def t94370 : CertTree := (.advance 3 5 t132882)
theorem t94370_ok : checkTreeNode 12 85 11 [1,3,0,5,6,8,0,10,0,7,2] [] [] t94370 = true := by
  dsimp only [t94370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132882_ok]
  decide +kernel
def t94369 : CertTree := (.advance 3 5 t132881)
theorem t94369_ok : checkTreeNode 12 85 11 [1,3,0,5,6,8,10,0,0,7,2] [] [] t94369 = true := by
  dsimp only [t94369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132881_ok]
  decide +kernel
def t94368 : CertTree := (.conflictDup 0 3 4 6)
theorem t94368_ok : checkTreeNode 12 85 11 [1,3,10,5,6,8,0,0,0,7,2] [] [] t94368 = true := by
  decide +kernel
def t94367 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t94367_ok : checkTreeNode 12 85 11 [1,3,0,5,6,8,0,0,0,7,2] [10] [] t94367 = true := by
  decide +kernel
def t57563 : CertTree := (.advance 9 11 t94440)
theorem t57563_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,7,0,9,8,2] [] [] t57563 = true := by
  dsimp only [t57563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94440_ok]
  decide +kernel
def t57562 : CertTree := (.advance 9 11 t94439)
theorem t57562_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,7,9,0,8,2] [] [] t57562 = true := by
  dsimp only [t57562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94439_ok]
  decide +kernel
def t57561 : CertTree := (.advance 9 11 t94438)
theorem t57561_ok : checkTreeNode 12 85 10 [1,3,0,5,9,6,7,0,0,8,2] [] [] t57561 = true := by
  dsimp only [t57561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94438_ok]
  decide +kernel
def t57560 : CertTree := (.conflictDup 0 3 5 7)
theorem t57560_ok : checkTreeNode 12 85 10 [1,3,9,5,0,6,7,0,0,8,2] [] [] t57560 = true := by
  decide +kernel
def t57559 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t57559_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,7,0,0,8,2] [9] [] t57559 = true := by
  decide +kernel
def t57558 : CertTree := (.branch false t94434 [(2,t94435),(4,t94436),(7,t94437)])
theorem t57558_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,7,0,8,9,2] [] [] t57558 = true := by
  dsimp only [t57558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94434_ok,t94435_ok,t94436_ok,t94437_ok]
  decide +kernel
def t57557 : CertTree := (.branch false t94430 [(2,t94431),(4,t94432),(9,t94433)])
theorem t57557_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,7,9,8,0,2] [] [] t57557 = true := by
  dsimp only [t57557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94430_ok,t94431_ok,t94432_ok,t94433_ok]
  decide +kernel
def t57556 : CertTree := (.branch false t94426 [(2,t94427),(7,t94428),(9,t94429)])
theorem t57556_ok : checkTreeNode 12 85 10 [1,3,0,5,9,6,7,0,8,0,2] [] [] t57556 = true := by
  dsimp only [t57556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94426_ok,t94427_ok,t94428_ok,t94429_ok]
  decide +kernel
def t57555 : CertTree := (.conflictDup 0 3 5 7)
theorem t57555_ok : checkTreeNode 12 85 10 [1,3,9,5,0,6,7,0,8,0,2] [] [] t57555 = true := by
  decide +kernel
def t57554 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t57554_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,7,0,8,0,2] [9] [] t57554 = true := by
  decide +kernel
def t57553 : CertTree := (.branch false t94422 [(2,t94423),(4,t94424),(8,t94425)])
theorem t57553_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,7,8,0,9,2] [] [] t57553 = true := by
  dsimp only [t57553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94422_ok,t94423_ok,t94424_ok,t94425_ok]
  decide +kernel
def t57552 : CertTree := (.branch false t94418 [(2,t94419),(4,t94420),(9,t94421)])
theorem t57552_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,7,8,9,0,2] [] [] t57552 = true := by
  dsimp only [t57552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94418_ok,t94419_ok,t94420_ok,t94421_ok]
  decide +kernel
def t57551 : CertTree := (.conflictDup 4 6 6 8)
theorem t57551_ok : checkTreeNode 12 85 10 [1,3,0,5,9,6,7,8,0,0,2] [] [] t57551 = true := by
  decide +kernel
def t57550 : CertTree := (.conflictDup 0 3 5 7)
theorem t57550_ok : checkTreeNode 12 85 10 [1,3,9,5,0,6,7,8,0,0,2] [] [] t57550 = true := by
  decide +kernel
def t57549 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t57549_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,7,8,0,0,2] [9] [] t57549 = true := by
  decide +kernel
def t57548 : CertTree := (.advance 9 11 t94417)
theorem t57548_ok : checkTreeNode 12 85 10 [1,3,0,5,7,6,0,0,9,8,2] [] [] t57548 = true := by
  dsimp only [t57548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94417_ok]
  decide +kernel
def t57547 : CertTree := (.advance 9 11 t94416)
theorem t57547_ok : checkTreeNode 12 85 10 [1,3,0,5,7,6,0,9,0,8,2] [] [] t57547 = true := by
  dsimp only [t57547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94416_ok]
  decide +kernel
def t57546 : CertTree := (.advance 9 11 t94415)
theorem t57546_ok : checkTreeNode 12 85 10 [1,3,0,5,7,6,9,0,0,8,2] [] [] t57546 = true := by
  dsimp only [t57546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94415_ok]
  decide +kernel
def t57545 : CertTree := (.conflictDup 0 3 4 6)
theorem t57545_ok : checkTreeNode 12 85 10 [1,3,9,5,7,6,0,0,0,8,2] [] [] t57545 = true := by
  decide +kernel
def t57544 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t57544_ok : checkTreeNode 12 85 10 [1,3,0,5,7,6,0,0,0,8,2] [9] [] t57544 = true := by
  decide +kernel
def t57543 : CertTree := (.branch false t94411 [(2,t94412),(6,t94413),(7,t94414)])
theorem t57543_ok : checkTreeNode 12 85 10 [1,3,0,5,7,6,0,0,8,9,2] [] [] t57543 = true := by
  dsimp only [t57543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94411_ok,t94412_ok,t94413_ok,t94414_ok]
  decide +kernel
def t57542 : CertTree := (.branch false t94407 [(2,t94408),(6,t94409),(9,t94410)])
theorem t57542_ok : checkTreeNode 12 85 10 [1,3,0,5,7,6,0,9,8,0,2] [] [] t57542 = true := by
  dsimp only [t57542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94407_ok,t94408_ok,t94409_ok,t94410_ok]
  decide +kernel
def t57541 : CertTree := (.branch false t94403 [(2,t94404),(7,t94405),(9,t94406)])
theorem t57541_ok : checkTreeNode 12 85 10 [1,3,0,5,7,6,9,0,8,0,2] [] [] t57541 = true := by
  dsimp only [t57541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94403_ok,t94404_ok,t94405_ok,t94406_ok]
  decide +kernel
def t57540 : CertTree := (.conflictDup 0 3 4 6)
theorem t57540_ok : checkTreeNode 12 85 10 [1,3,9,5,7,6,0,0,8,0,2] [] [] t57540 = true := by
  decide +kernel
def t57539 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t57539_ok : checkTreeNode 12 85 10 [1,3,0,5,7,6,0,0,8,0,2] [9] [] t57539 = true := by
  decide +kernel
def t57538 : CertTree := (.branch false t94399 [(2,t94400),(6,t94401),(8,t94402)])
theorem t57538_ok : checkTreeNode 12 85 10 [1,3,0,5,7,6,0,8,0,9,2] [] [] t57538 = true := by
  dsimp only [t57538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94399_ok,t94400_ok,t94401_ok,t94402_ok]
  decide +kernel
def t57537 : CertTree := (.branch false t94395 [(2,t94396),(6,t94397),(9,t94398)])
theorem t57537_ok : checkTreeNode 12 85 10 [1,3,0,5,7,6,0,8,9,0,2] [] [] t57537 = true := by
  dsimp only [t57537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94395_ok,t94396_ok,t94397_ok,t94398_ok]
  decide +kernel
def t57536 : CertTree := (.dual 9997 [(833,p 0x5d72d281693894984a4a34618830c2),(834,p 0x2e4a52)] [])
theorem t57536_ok : checkTreeNode 12 85 10 [1,3,0,5,7,6,9,8,0,0,2] [] [] t57536 = true := by
  decide +kernel
def t57535 : CertTree := (.conflictDup 0 3 4 6)
theorem t57535_ok : checkTreeNode 12 85 10 [1,3,9,5,7,6,0,8,0,0,2] [] [] t57535 = true := by
  decide +kernel
def t57534 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t57534_ok : checkTreeNode 12 85 10 [1,3,0,5,7,6,0,8,0,0,2] [9] [] t57534 = true := by
  decide +kernel
def t57533 : CertTree := (.branch false t94391 [(2,t94392),(7,t94393),(8,t94394)])
theorem t57533_ok : checkTreeNode 12 85 10 [1,3,0,5,7,6,8,0,0,9,2] [] [] t57533 = true := by
  dsimp only [t57533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94391_ok,t94392_ok,t94393_ok,t94394_ok]
  decide +kernel
def t57532 : CertTree := (.branch false t94387 [(2,t94388),(7,t94389),(9,t94390)])
theorem t57532_ok : checkTreeNode 12 85 10 [1,3,0,5,7,6,8,0,9,0,2] [] [] t57532 = true := by
  dsimp only [t57532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94387_ok,t94388_ok,t94389_ok,t94390_ok]
  decide +kernel
def t57531 : CertTree := (.dual 9997 [(833,p 0x5d72d281693894984a4a34618830c2),(834,p 0x2e4a52)] [])
theorem t57531_ok : checkTreeNode 12 85 10 [1,3,0,5,7,6,8,9,0,0,2] [] [] t57531 = true := by
  decide +kernel
def t57530 : CertTree := (.conflictDup 2 4 5 7)
theorem t57530_ok : checkTreeNode 12 85 10 [1,3,9,5,7,6,8,0,0,0,2] [] [] t57530 = true := by
  decide +kernel
def t57529 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t57529_ok : checkTreeNode 12 85 10 [1,3,0,5,7,6,8,0,0,0,2] [9] [] t57529 = true := by
  decide +kernel
def t57528 : CertTree := (.branch false t94382 [(2,t94383),(5,t94384),(6,t94385),(7,t94386)])
theorem t57528_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,0,0,8,7,2] [] [] t57528 = true := by
  dsimp only [t57528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94382_ok,t94383_ok,t94384_ok,t94385_ok,t94386_ok]
  decide +kernel
def t57527 : CertTree := (.branch false t94377 [(2,t94378),(5,t94379),(6,t94380),(8,t94381)])
theorem t57527_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,0,8,0,7,2] [] [] t57527 = true := by
  dsimp only [t57527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94377_ok,t94378_ok,t94379_ok,t94380_ok,t94381_ok]
  decide +kernel
def t57526 : CertTree := (.branch false t94372 [(2,t94373),(5,t94374),(7,t94375),(8,t94376)])
theorem t57526_ok : checkTreeNode 12 85 10 [1,3,0,5,6,0,8,0,0,7,2] [] [] t57526 = true := by
  dsimp only [t57526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94372_ok,t94373_ok,t94374_ok,t94375_ok,t94376_ok]
  decide +kernel
def t57525 : CertTree := (.branch false t94367 [(2,t94368),(6,t94369),(7,t94370),(8,t94371)])
theorem t57525_ok : checkTreeNode 12 85 10 [1,3,0,5,6,8,0,0,0,7,2] [] [] t57525 = true := by
  dsimp only [t57525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94367_ok,t94368_ok,t94369_ok,t94370_ok,t94371_ok]
  decide +kernel
def t30688 : CertTree := (.branch false t57559 [(2,t57560),(4,t57561),(7,t57562),(8,t57563)])
theorem t30688_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,7,0,0,8,2] [] [] t30688 = true := by
  dsimp only [t30688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57559_ok,t57560_ok,t57561_ok,t57562_ok,t57563_ok]
  decide +kernel
def t30687 : CertTree := (.branch false t57554 [(2,t57555),(4,t57556),(7,t57557),(9,t57558)])
theorem t30687_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,7,0,8,0,2] [] [] t30687 = true := by
  dsimp only [t30687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57554_ok,t57555_ok,t57556_ok,t57557_ok,t57558_ok]
  decide +kernel
def t30686 : CertTree := (.branch false t57549 [(2,t57550),(4,t57551),(8,t57552),(9,t57553)])
theorem t30686_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,7,8,0,0,2] [] [] t30686 = true := by
  dsimp only [t30686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57549_ok,t57550_ok,t57551_ok,t57552_ok,t57553_ok]
  decide +kernel
def t30685 : CertTree := (.conflictDup 3 5 5 7)
theorem t30685_ok : checkTreeNode 12 85 9 [1,3,0,5,8,6,7,0,0,0,2] [] [] t30685 = true := by
  decide +kernel
def t30684 : CertTree := (.conflictDup 2 4 5 7)
theorem t30684_ok : checkTreeNode 12 85 9 [1,3,8,5,0,6,7,0,0,0,2] [] [] t30684 = true := by
  decide +kernel
def t30683 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t30683_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,7,0,0,0,2] [8] [] t30683 = true := by
  decide +kernel
def t30682 : CertTree := (.branch false t57544 [(2,t57545),(6,t57546),(7,t57547),(8,t57548)])
theorem t30682_ok : checkTreeNode 12 85 9 [1,3,0,5,7,6,0,0,0,8,2] [] [] t30682 = true := by
  dsimp only [t30682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57544_ok,t57545_ok,t57546_ok,t57547_ok,t57548_ok]
  decide +kernel
def t30681 : CertTree := (.branch false t57539 [(2,t57540),(6,t57541),(7,t57542),(9,t57543)])
theorem t30681_ok : checkTreeNode 12 85 9 [1,3,0,5,7,6,0,0,8,0,2] [] [] t30681 = true := by
  dsimp only [t30681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57539_ok,t57540_ok,t57541_ok,t57542_ok,t57543_ok]
  decide +kernel
def t30680 : CertTree := (.branch false t57534 [(2,t57535),(6,t57536),(8,t57537),(9,t57538)])
theorem t30680_ok : checkTreeNode 12 85 9 [1,3,0,5,7,6,0,8,0,0,2] [] [] t30680 = true := by
  dsimp only [t30680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57534_ok,t57535_ok,t57536_ok,t57537_ok,t57538_ok]
  decide +kernel
def t30679 : CertTree := (.branch false t57529 [(2,t57530),(7,t57531),(8,t57532),(9,t57533)])
theorem t30679_ok : checkTreeNode 12 85 9 [1,3,0,5,7,6,8,0,0,0,2] [] [] t30679 = true := by
  dsimp only [t30679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57529_ok,t57530_ok,t57531_ok,t57532_ok,t57533_ok]
  decide +kernel
def t30678 : CertTree := (.conflictDup 2 4 4 6)
theorem t30678_ok : checkTreeNode 12 85 9 [1,3,8,5,7,6,0,0,0,0,2] [] [] t30678 = true := by
  decide +kernel
def t30677 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t30677_ok : checkTreeNode 12 85 9 [1,3,0,5,7,6,0,0,0,0,2] [8] [] t30677 = true := by
  decide +kernel
def t30676 : CertTree := (.advance 9 11 t57528)
theorem t30676_ok : checkTreeNode 12 85 9 [1,3,0,5,6,0,0,0,8,7,2] [] [] t30676 = true := by
  dsimp only [t30676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57528_ok]
  decide +kernel
def t30675 : CertTree := (.advance 9 11 t57527)
theorem t30675_ok : checkTreeNode 12 85 9 [1,3,0,5,6,0,0,8,0,7,2] [] [] t30675 = true := by
  dsimp only [t30675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57527_ok]
  decide +kernel
def t30674 : CertTree := (.advance 9 11 t57526)
theorem t30674_ok : checkTreeNode 12 85 9 [1,3,0,5,6,0,8,0,0,7,2] [] [] t30674 = true := by
  dsimp only [t30674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57526_ok]
  decide +kernel
def t30673 : CertTree := (.advance 9 11 t57525)
theorem t30673_ok : checkTreeNode 12 85 9 [1,3,0,5,6,8,0,0,0,7,2] [] [] t30673 = true := by
  dsimp only [t30673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57525_ok]
  decide +kernel
def t30672 : CertTree := (.conflictDup 1 3 3 5)
theorem t30672_ok : checkTreeNode 12 85 9 [1,3,8,5,6,0,0,0,0,7,2] [] [] t30672 = true := by
  decide +kernel
def t30671 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t30671_ok : checkTreeNode 12 85 9 [1,3,0,5,6,0,0,0,0,7,2] [8] [] t30671 = true := by
  decide +kernel
def t15445 : CertTree := (.branch false t30683 [(2,t30684),(4,t30685),(7,t30686),(8,t30687),(9,t30688)])
theorem t15445_ok : checkTreeNode 12 85 8 [1,3,0,5,0,6,7,0,0,0,2] [] [] t15445 = true := by
  dsimp only [t15445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30683_ok,t30684_ok,t30685_ok,t30686_ok,t30687_ok,t30688_ok]
  decide +kernel
def t15444 : CertTree := (.branch false t30677 [(2,t30678),(6,t30679),(7,t30680),(8,t30681),(9,t30682)])
theorem t15444_ok : checkTreeNode 12 85 8 [1,3,0,5,7,6,0,0,0,0,2] [] [] t15444 = true := by
  dsimp only [t15444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30677_ok,t30678_ok,t30679_ok,t30680_ok,t30681_ok,t30682_ok]
  decide +kernel
def t15443 : CertTree := (.dual 8 [(1,p 0xbae9a641cc3462902946),(1,p 0x5d74511ce61a2948)] [])
theorem t15443_ok : checkTreeNode 12 85 8 [1,3,7,5,0,6,0,0,0,0,2] [] [] t15443 = true := by
  decide +kernel
def t15442 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t15442_ok : checkTreeNode 12 85 8 [1,3,0,5,0,6,0,0,0,0,2] [7] [] t15442 = true := by
  decide +kernel
def t15441 : CertTree := (.branch false t30671 [(2,t30672),(5,t30673),(6,t30674),(7,t30675),(8,t30676)])
theorem t15441_ok : checkTreeNode 12 85 8 [1,3,0,5,6,0,0,0,0,7,2] [] [] t15441 = true := by
  dsimp only [t15441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30671_ok,t30672_ok,t30673_ok,t30674_ok,t30675_ok,t30676_ok]
  decide +kernel
end Pure12L85
